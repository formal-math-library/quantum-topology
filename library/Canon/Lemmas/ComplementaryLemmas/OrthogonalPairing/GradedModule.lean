import Canon.FurtherTheory.StolzTeichner.HomotopyRing.Graded
import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing
import Canon.Lemmas.ComplementaryLemmas.RingSmash.Pairing
import Mathlib.Algebra.Module.GradedModule

/-!
# Graded modules over the homotopy ring of a ring spectrum

A bimorphism `a : (E, M) → M` from a ring spectrum `E` and a spectrum `M` that is associative and
unital makes the homotopy groups of `M` a graded module over the graded ring `π_*E`. For the product
of a ring spectrum the pairing of homotopy groups is the product of the homotopy ring.

## Main definitions

* `ComplementaryLemmas.OrthogonalPairing.homotopyModule`: the graded module `π_*M` over `π_*E`.

## Main results

* `ComplementaryLemmas.OrthogonalPairing.homotopyPairing_productPairing`: the pairing under
  `(x, y) ↦ f(x)g(y)` is the product of the images of the classes.
-/

open CategoryTheory DirectSum OrthogonalSpectrum FurtherNotions
open FurtherTheory FurtherTheory.StableConjugation FurtherNotions.StableSign

noncomputable section

namespace ComplementaryLemmas.OrthogonalPairing

variable {E Y R : OrthogonalRing} {M : OrthogonalSpectrum.{0}} {k l : ℤ}

/-- The pairing under `(x, y) ↦ f(x)g(y)`, for two maps `f` and `g` of ring spectra, is the product
in the homotopy ring of the images of the classes. -/
theorem homotopyPairing_productPairing (f : E ⟶ R) (g : Y ⟶ R) (x : HomotopyPiece E k)
    (y : HomotopyPiece Y l) :
    homotopyPairing (productPairing f g) k l x y =
      HomotopyPiece.pairing R k l (naiveMap f.toHom k x) (naiveMap g.toHom l y) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  rw [homotopyPairing_naiveClass, naiveMap_naiveClass, naiveMap_naiveClass]
  exact (HomotopyPiece.pairing_ofLoop (R := R) hd hn he hm (mapLoop f.toHom p)
    (mapLoop g.toHom q)).symm

/-- The pairing under the product of a ring spectrum is the product in the homotopy ring. -/
theorem homotopyPairing_mul (x : HomotopyPiece E k) (y : HomotopyPiece E l) :
    homotopyPairing (productPairing (𝟙 E) (𝟙 E)) k l x y = HomotopyPiece.pairing E k l x y :=
  (homotopyPairing_productPairing (𝟙 E) (𝟙 E) x y).trans
    (congrArg₂ (HomotopyPiece.pairing E k l · ·) (naiveMap_id x) (naiveMap_id y))

/-- Maps of ring spectra are multiplicative on homotopy groups. -/
theorem naiveMap_mul (f : E ⟶ R) (x : HomotopyPiece E k) (y : HomotopyPiece E l) :
    naiveMap f.toHom (k + l) (HomotopyPiece.pairing E k l x y) =
      HomotopyPiece.pairing R k l (naiveMap f.toHom k x) (naiveMap f.toHom l y) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  have h1 : mapLoop f.toHom (E.mulLoop p q) =
      R.mulLoop (mapLoop f.toHom p) (mapLoop f.toHom q) :=
    GenLoop.ext _ _ fun t => f.f_μ n m (n + m) rfl _ _
  refine (congrArg (naiveMap f.toHom (k + l))
    (HomotopyPiece.pairing_ofLoop (R := E) hd hn he hm p q)).trans ?_
  refine Eq.trans ?_ (congrArg₂ (HomotopyPiece.pairing R k l · ·)
    (naiveMap_naiveClass f.toHom hd hn p) (naiveMap_naiveClass f.toHom he hm q)).symm
  refine Eq.trans ?_ (HomotopyPiece.pairing_ofLoop (R := R) hd hn he hm _ _).symm
  refine (naiveMap_smul f.toHom _ _).trans (congrArg _ ?_)
  rw [← h1]
  exact naiveMap_naiveClass f.toHom _ _ _

/-- Maps of ring spectra are unital on homotopy groups. -/
theorem naiveMap_one (f : E ⟶ R) :
    naiveMap f.toHom 0 (GradedMonoid.GOne.one (A := HomotopyPiece E)) =
      GradedMonoid.GOne.one (A := HomotopyPiece R) := by
  have h1 : mapLoop f.toHom (unitLoop E) = unitLoop R := GenLoop.ext _ _ fun t => f.f_ι
  refine (naiveMap_naiveClass f.toHom (zero_add _).symm le_rfl _).trans ?_
  rw [mapLoop_stabilize, mapLoop_stabilize, h1]
  rfl

/-- The pairing with the unit of a ring spectrum is the identity, if the unit acts as the identity
under the bimorphism. -/
theorem mk_homotopyPairing_one (a : Bimorphism E.toMatrixGroupSpectrum M M)
    (h : ∀ n x, a.map 0 n n (Nat.zero_add n) E.ι x = x) (x : M.naiveHomotopyGroup k) :
    GradedMonoid.mk (A := fun k => M.naiveHomotopyGroup k) (0 + k)
      (homotopyPairing a 0 k (GradedMonoid.GOne.one (A := HomotopyPiece E)) x) =
        GradedMonoid.mk k x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  have h1 : pairLeft a (unitLoop E) k (0 + k) (by omega) (M.naiveClass k hd hn ⟦p⟧) =
      M.naiveClass (0 + k) (by omega) (by omega) ⟦p⟧ := by
    rw [pairLeft_naiveClass]
    refine naiveClass_congr (zero_add d) (zero_add n) _ p fun t =>
      (map_heq a (zero_add n) rfl (zero_add n) _ _).trans (heq_of_eq ?_)
    exact (h n _).trans (congrArg p (funext fun i => congrArg t (Fin.ext (zero_add _))))
  have h2 : homotopyPairing a 0 k (GradedMonoid.GOne.one (A := HomotopyPiece E))
      (M.naiveClass k hd hn ⟦p⟧) = (1 : ℤˣ) • M.naiveClass (0 + k) (by omega) (by omega) ⟦p⟧ := by
    refine (homotopyPairing_left a (zero_add _).symm le_rfl _ _).trans ?_
    rw [pairLeft_stabilize a _ (by omega), pairLeft_stabilize a _ (by omega), h1, smul_smul,
      smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add,
      Int.negOnePow_even _ ⟨2 * k, by push_cast; ring⟩]
  exact (congrArg _ h2).trans ((mk_naiveClass (zero_add k) _ _ _ 1).trans
    (congrArg _ (one_smul ℤˣ _)))

/-- The homotopy groups of `M` as a graded module over the homotopy ring of `E`, for an associative
and unital bimorphism `(E, M) → M`. -/
abbrev homotopyModule (a : Bimorphism E.toMatrixGroupSpectrum M M)
    (hmul : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y z,
      a.map k p l h₂ (E.μ n m k h₁ x y) z =
        a.map n (m + p) l (by omega) x (a.map m p (m + p) rfl y z))
    (hone : ∀ n x, a.map 0 n n (Nat.zero_add n) E.ι x = x) :
    Gmodule (HomotopyPiece E) fun k => M.naiveHomotopyGroup k where
  smul {k l} x y := homotopyPairing a k l x y
  smul_add x y z := map_add _ y z
  smul_zero x := map_zero _
  add_smul x y z := DFunLike.congr_fun (map_add (homotopyPairing a _ _) x y) z
  zero_smul x := DFunLike.congr_fun (map_zero (homotopyPairing a _ _)) x
  one_smul x := mk_homotopyPairing_one a hone x.2
  mul_smul x y z := by
    refine Eq.trans ?_
      (mk_homotopyPairing_assoc (productPairing (𝟙 E) (𝟙 E)) a a a hmul x.2 y.2 z.2)
    rw [homotopyPairing_mul]
    rfl

end ComplementaryLemmas.OrthogonalPairing
