import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.GradedModule

/-!
# Maps of ring spectra and their homotopy rings

A map of ring spectra induces a homomorphism of the graded rings of homotopy groups.  Homotopic maps
of spectra induce the same homomorphisms.

## Main definitions

* `ComplementaryLemmas.homotopyRingHom`: the homomorphism of graded rings.
-/

open CategoryTheory DirectSum FurtherTheory FurtherTheory.StableConjugation FurtherNotions
open ComplementaryLemmas.OrthogonalPairing
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {X Y : OrthogonalSpectrum.{0}} {k : ℤ}

/-- Homotopic maps induce the same homomorphism: it is enough that the homotopies of based maps are
continuous along maps from cubes. -/
theorem naiveMap_eq_of_homotopy {φ ψ : X ⟶ Y} (H : ∀ n, I → X.X n → Y.X n)
    (h₀ : ∀ n x, H n 0 x = φ.f n x) (h₁ : ∀ n x, H n 1 x = ψ.f n x)
    (hb : ∀ n t, H n t (X.base n) = Y.base n)
    (hH : ∀ (d n : ℕ) (p : C(Fin d → I, X.X n)), Continuous fun q : I × (Fin d → I) =>
      H n q.1 (p q.2)) : naiveMap φ k = naiveMap ψ k := by
  ext x
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  rw [naiveMap_naiveClass, naiveMap_naiveClass]
  refine congrArg (Y.naiveClass k hd hn) (Quotient.sound ⟨⟨⟨⟨fun q => H n q.1 (p q.2),
    hH d n p.1⟩, fun s => h₀ n _, fun s => h₁ n _⟩, fun t s hs => ?_⟩⟩)
  exact (congrArg (H n t) (p.2 s hs)).trans ((hb n t).trans
    ((congrArg (φ.f n) (p.2 s hs)).trans (φ.f_base n)).symm)

variable {A B C : OrthogonalRing}

/-- The homomorphism of the sums of all homotopy groups that a map of spectra induces. -/
def homotopySumMap (φ : A.toMatrixGroupSpectrum ⟶ B.toMatrixGroupSpectrum) :
    (⨁ k, HomotopyPiece A k) →+ ⨁ k, HomotopyPiece B k :=
  DirectSum.map (naiveMap φ)

theorem homotopySumMap_of (φ : A.toMatrixGroupSpectrum ⟶ B.toMatrixGroupSpectrum)
    (x : HomotopyPiece A k) :
    homotopySumMap φ (of _ k x) = of (HomotopyPiece B) k (naiveMap φ k x) :=
  DirectSum.map_of _ _ _

/-- **The homomorphism of graded rings** that a map of ring spectra induces. -/
def homotopyRingHom (φ : A ⟶ B) : (⨁ k, HomotopyPiece A k) →+* ⨁ k, HomotopyPiece B k :=
  toSemiring (fun k => (of (HomotopyPiece B) k).comp (naiveMap φ.toHom k))
    (congrArg (of _ 0) (naiveMap_one φ)) fun x y =>
      (congrArg (of (HomotopyPiece B) _) (naiveMap_mul φ x y)).trans (of_mul_of _ _).symm

theorem homotopyRingHom_of (φ : A ⟶ B) (x : HomotopyPiece A k) :
    homotopyRingHom φ (of _ k x) = of (HomotopyPiece B) k (naiveMap φ.toHom k x) :=
  toSemiring_of _ _ _ _ _

theorem homotopyRingHom_apply (φ : A ⟶ B) (x : ⨁ k, HomotopyPiece A k) :
    homotopyRingHom φ x = homotopySumMap φ.toHom x := by
  refine DFunLike.congr_fun (f := (homotopyRingHom φ).toAddMonoidHom) ?_ x
  ext k y : 2
  exact (homotopyRingHom_of φ y).trans (homotopySumMap_of φ.toHom y).symm

theorem homotopySumMap_id (x : ⨁ k, HomotopyPiece A k) : homotopySumMap (𝟙 _) x = x := by
  refine DFunLike.congr_fun (g := AddMonoidHom.id _) ?_ x
  ext k y : 2
  exact (homotopySumMap_of _ y).trans (congrArg (of (HomotopyPiece A) k) (naiveMap_id y))

theorem homotopySumMap_comp (φ : A.toMatrixGroupSpectrum ⟶ B.toMatrixGroupSpectrum)
    (ψ : B.toMatrixGroupSpectrum ⟶ C.toMatrixGroupSpectrum) (x : ⨁ k, HomotopyPiece A k) :
    homotopySumMap (φ ≫ ψ) x = homotopySumMap ψ (homotopySumMap φ x) := by
  refine DFunLike.congr_fun (g := (homotopySumMap ψ).comp (homotopySumMap φ)) ?_ x
  ext k y : 2
  refine (homotopySumMap_of _ y).trans
    ((congrArg (of (HomotopyPiece C) k) (naiveMap_comp φ ψ y)).trans ?_)
  exact ((congrArg (homotopySumMap ψ) (homotopySumMap_of φ y)).trans (homotopySumMap_of ψ _)).symm

end ComplementaryLemmas
