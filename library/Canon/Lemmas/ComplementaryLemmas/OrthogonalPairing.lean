import Canon.Lemmas.ComplementaryLemmas.OrthogonalPairing.Loops
import Mathlib.Algebra.GradedMonoid

/-!
# The pairing of homotopy groups under a bimorphism of orthogonal spectra

A bimorphism `b : (X, Y) → Z` of orthogonal spectra gives biadditive maps
`π_kX × π_lY → π_{k+l}Z`. On the classes of loops `p : Iᵈ → X_n` and `q : Iᵉ → Y_m`, of degrees
`k = d - n` and `l = e - m`, the value is `(-1)ⁿˡ` times the class of `(s, t) ↦ b(p(s), q(t))`.

## Main definitions

* `ComplementaryLemmas.OrthogonalPairing.naiveMap`: the homomorphism of homotopy groups of a map.
* `ComplementaryLemmas.OrthogonalPairing.homotopyPairing`: the pairing of homotopy groups.

## Main results

* `ComplementaryLemmas.OrthogonalPairing.homotopyPairing_naiveClass`: the value on the classes of loops.
* `ComplementaryLemmas.OrthogonalPairing.naiveMap_homotopyPairing`: naturality in the target.
* `ComplementaryLemmas.OrthogonalPairing.homotopyPairing_precomp`: naturality in the two factors.
* `ComplementaryLemmas.OrthogonalPairing.mk_homotopyPairing_assoc`: associativity.
-/

open CategoryTheory OrthogonalSpectrum
open FurtherTheory FurtherTheory.StableConjugation FurtherNotions.StableSign
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.OrthogonalPairing

variable {X X' Y Y' Z Z' W W' V : OrthogonalSpectrum.{0}} {d e f n m j : ℕ} {k l r : ℤ}

theorem mapLoop_transAt (φ : X ⟶ Y) (i : Fin d) (p q : GenLoop (Fin d) (X.X n) (X.base n)) :
    mapLoop φ (GenLoop.transAt i p q) = GenLoop.transAt i (mapLoop φ p) (mapLoop φ q) := by
  refine GenLoop.ext _ _ fun t => ?_
  change φ.f n (GenLoop.transAt i p q t) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- The homomorphism `π_kX → π_kY` of a map `X → Y` of orthogonal spectra. -/
def naiveMap (φ : X ⟶ Y) (k : ℤ) : X.naiveHomotopyGroup k →+ Y.naiveHomotopyGroup k :=
  classLift X k (fun _ _ hd he p => Y.naiveClass k hd he ⟦mapLoop φ p⟧)
    (fun _ _ _ _ _ _ ⟨H⟩ => congrArg _ (Quotient.sound ⟨H.compContinuousMap
      ⟨φ.f _, φ.continuous_f _⟩⟩))
    (fun _ _ _ _ i p q => by rw [mapLoop_transAt, naiveClass_transAt])
    fun _ _ _ _ p => by
      rw [mapLoop_stabilize]
      exact naiveClass_stabilize _ _ _ _ _

theorem naiveMap_naiveClass (φ : X ⟶ Y) (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) (X.X n) (X.base n)) :
    naiveMap φ k (X.naiveClass k hd hn ⟦p⟧) = Y.naiveClass k hd hn ⟦mapLoop φ p⟧ :=
  classLift_naiveClass _ _ _ _ hd hn p

theorem naiveMap_smul (φ : X ⟶ Y) (u : ℤˣ) (x : X.naiveHomotopyGroup k) :
    naiveMap φ k (u • x) = u • naiveMap φ k x :=
  map_zsmul _ _ _

theorem naiveMap_id (x : X.naiveHomotopyGroup k) : naiveMap (𝟙 X) k x = x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  exact naiveMap_naiveClass _ hd hn p

theorem naiveMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.naiveHomotopyGroup k) :
    naiveMap (φ ≫ ψ) k x = naiveMap ψ k (naiveMap φ k x) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  rw [naiveMap_naiveClass, naiveMap_naiveClass, naiveMap_naiveClass]
  rfl

/-- The homomorphism `π_lY → π_rZ` that sends the class of a loop `q` to the class of `b(p, q)`, for
a loop `p : Iᵈ → X_n` with `d + l = n + r`. -/
def pairLeft (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n)) (l r : ℤ)
    (h : d + l = n + r) : Y.naiveHomotopyGroup l →+ Z.naiveHomotopyGroup r :=
  classLift Y l (fun _ _ _ _ q => Z.naiveClass r (by omega) (by omega) ⟦pairLoop b p q⟧)
    (fun _ _ _ _ _ _ h => congrArg _ (Quotient.sound (pairLoop_homotopic b (.refl p) h)))
    (fun _ _ _ _ j q q' => by rw [pairLoop_transAt_right, naiveClass_transAt])
    fun _ _ _ _ q => by
      rw [pairLoop_stabilize_right]
      exact naiveClass_stabilize _ _ _ _ _

theorem pairLeft_naiveClass (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (h : d + l = n + r) (he : (e : ℤ) = l + m) (hm : (-l).toNat + 2 ≤ m)
    (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    pairLeft b p l r h (Y.naiveClass l he hm ⟦q⟧) =
      Z.naiveClass r (by omega) (by omega) ⟦pairLoop b p q⟧ :=
  classLift_naiveClass _ _ _ _ he hm q

/-- The suspension of `p` changes the pairing with `p` by the sign `(-1)ˡ`. -/
theorem pairLeft_stabilize (b : Bimorphism X Y Z) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (h : d + l = n + r) (y : Y.naiveHomotopyGroup l) :
    pairLeft b (stabilize X p) l r (by omega) y = l.negOnePow • pairLeft b p l r h y := by
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  rw [pairLeft_naiveClass, pairLeft_naiveClass]
  exact naiveClass_pairLoop_stabilize_left b he _ _ p q

/-- The pairing `π_kX × π_lY → π_{k+l}Z` under a bimorphism `(X, Y) → Z`. -/
def homotopyPairing (b : Bimorphism X Y Z) (k l : ℤ) :
    X.naiveHomotopyGroup k →+ Y.naiveHomotopyGroup l →+ Z.naiveHomotopyGroup (k + l) :=
  classLift X k (fun _ n _ _ p => (n * l).negOnePow • pairLeft b p l (k + l) (by omega))
    (fun _ _ _ _ p p' h => congrArg _ (AddMonoidHom.ext fun y => by
      obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
      rw [pairLeft_naiveClass, pairLeft_naiveClass]
      exact congrArg _ (Quotient.sound (pairLoop_homotopic b h (.refl q)))))
    (fun _ _ _ _ i p p' => by
      rw [← smul_add]
      refine congrArg _ (AddMonoidHom.ext fun y => ?_)
      obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
      rw [AddMonoidHom.add_apply, pairLeft_naiveClass, pairLeft_naiveClass, pairLeft_naiveClass,
        pairLoop_transAt_left, naiveClass_transAt])
    fun _ n hd _ p => by
      ext y
      rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, pairLeft_stabilize b p (by omega) y,
        smul_smul, ← Int.negOnePow_add]
      refine congrArg (· • _) ((Int.negOnePow_eq_iff _ _).2 ⟨l, ?_⟩)
      push_cast
      ring

theorem homotopyPairing_left (b : Bimorphism X Y Z) (hd : (d : ℤ) = k + n)
    (hn : (-k).toNat + 2 ≤ n) (p : GenLoop (Fin d) (X.X n) (X.base n))
    (y : Y.naiveHomotopyGroup l) :
    homotopyPairing b k l (X.naiveClass k hd hn ⟦p⟧) y =
      (n * l).negOnePow • pairLeft b p l (k + l) (by omega) y :=
  DFunLike.congr_fun (classLift_naiveClass _ _ _ _ hd hn p) y

/-- The pairing of the classes of two loops. -/
theorem homotopyPairing_naiveClass (b : Bimorphism X Y Z) (hd : (d : ℤ) = k + n)
    (hn : (-k).toNat + 2 ≤ n) (he : (e : ℤ) = l + m) (hm : (-l).toNat + 2 ≤ m)
    (p : GenLoop (Fin d) (X.X n) (X.base n)) (q : GenLoop (Fin e) (Y.X m) (Y.base m)) :
    homotopyPairing b k l (X.naiveClass k hd hn ⟦p⟧) (Y.naiveClass l he hm ⟦q⟧) =
      (n * l).negOnePow • Z.naiveClass (k + l) (by omega) (by omega) ⟦pairLoop b p q⟧ := by
  rw [homotopyPairing_left, pairLeft_naiveClass]

/-- The pairing is natural in the target. -/
theorem naiveMap_homotopyPairing (b : Bimorphism X Y Z) (φ : Z ⟶ Z') (x : X.naiveHomotopyGroup k)
    (y : Y.naiveHomotopyGroup l) :
    naiveMap φ (k + l) (homotopyPairing b k l x y) = homotopyPairing (b.postcomp φ) k l x y := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  rw [homotopyPairing_naiveClass, homotopyPairing_naiveClass, naiveMap_smul, naiveMap_naiveClass]
  rfl

/-- The pairing is natural in the two factors. -/
theorem homotopyPairing_precomp (b : Bimorphism X Y Z) (φ : X' ⟶ X) (ψ : Y' ⟶ Y)
    (x : X'.naiveHomotopyGroup k) (y : Y'.naiveHomotopyGroup l) :
    homotopyPairing (b.precomp φ ψ) k l x y =
      homotopyPairing b k l (naiveMap φ k x) (naiveMap ψ l y) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  rw [naiveMap_naiveClass, naiveMap_naiveClass, homotopyPairing_naiveClass,
    homotopyPairing_naiveClass]
  rfl

/-- The class of a loop in equal degrees. -/
theorem mk_naiveClass {k' : ℤ} (hk : k = k') (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (x : HomotopyGroup (Fin d) (X.X n) (X.base n)) (u : ℤˣ) :
    GradedMonoid.mk (A := fun k => X.naiveHomotopyGroup k) k (u • X.naiveClass k hd hn x) =
      GradedMonoid.mk k' (u • X.naiveClass k' (hk ▸ hd) (hk ▸ hn) x) := by
  subst hk
  rfl

/-- The pairing is associative, for bimorphisms with `c(b(x, y), z) = c'(x, b'(y, z))`. -/
theorem mk_homotopyPairing_assoc (b : Bimorphism X Y W) (c : Bimorphism W Z V)
    (b' : Bimorphism Y Z W') (c' : Bimorphism X W' V)
    (h : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y z,
      c.map k p l h₂ (b.map n m k h₁ x y) z =
        c'.map n (m + p) l (by omega) x (b'.map m p (m + p) rfl y z))
    (x : X.naiveHomotopyGroup k) (y : Y.naiveHomotopyGroup l) (z : Z.naiveHomotopyGroup r) :
    GradedMonoid.mk (A := fun k => V.naiveHomotopyGroup k) (k + l + r)
        (homotopyPairing c (k + l) r (homotopyPairing b k l x y) z) =
      GradedMonoid.mk (k + (l + r))
        (homotopyPairing c' k (l + r) x (homotopyPairing b' l r y z)) := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_naiveClass x
  obtain ⟨e, m, he, hm, q, rfl⟩ := exists_naiveClass y
  obtain ⟨f, j, hf, hj, s, rfl⟩ := exists_naiveClass z
  rw [homotopyPairing_naiveClass, homotopyPairing_naiveClass, Units.smul_def, Units.smul_def,
    map_zsmul, map_zsmul, AddMonoidHom.smul_apply, homotopyPairing_naiveClass,
    homotopyPairing_naiveClass, ← Units.smul_def, ← Units.smul_def, smul_smul, smul_smul]
  refine (mk_naiveClass (add_assoc k l r) _ _ _ _).trans (congrArg (GradedMonoid.mk _) ?_)
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    congr 1
    push_cast
    ring
  · refine naiveClass_congr (Nat.add_assoc d e f) (Nat.add_assoc n m j) _ _ fun t => ?_
    refine (heq_of_eq (h n m j (n + m) (n + m + j) rfl rfl _ _ _)).trans ?_
    refine (map_heq c' (Nat.add_assoc n m j) _ rfl _ _).trans (heq_of_eq ?_)
    refine congrArg (fun z => c'.map n (m + j) (n + (m + j)) rfl _
      (b'.map m j (m + j) rfl _ (s z))) ?_
    exact funext fun i => congrArg t (Fin.ext (Nat.add_assoc d e i))

end ComplementaryLemmas.OrthogonalPairing
