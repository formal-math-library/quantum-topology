/-
Tests for Levine's homomorphism.
-/
import Canon.Knot.AlgebraicConcordanceGroup.Sanity
import Canon.Knot.AlgebraicallySlice.Sanity
import Canon.Knot.Signature.Sanity
import Canon.Knot.Solvable.Statements.LevineHomomorphism
import Canon.Lemmas.FurtherTheory.RhoInvariant.Trefoil
import Canon.Lemmas.MixedLemmas.Levine.TwistKnot

/-!
# Tests for Levine's homomorphism

* The knot concordance group has exactly one Levine homomorphism, and the description of the group
  does not matter.
* It sends the class of a connected sum to the sum of the classes, that of a reversed mirror image
  to the opposite, and exactly the classes of the algebraically slice knots to zero, among them
  those of the slice knots.
* The signature and the Arf invariant of a knot are those of its class.
* The right-handed trefoil has a class of infinite order, the figure-eight knot one of order two
  and a twist knot one of order four.
* Neither the zero homomorphism nor the opposite of Levine's homomorphism is Levine's.
-/

namespace MixedLemmas.LevineHomomorphismSanity

open Knot Knot.AlgebraicConcordanceGroup AbstractSeifertForm Metric
open scoped Manifold

variable {G : Type} [AddCommGroup G]
  {c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G}
  {φ : G →+ Knot.AlgebraicConcordanceGroup}

/-- **There is exactly one Levine homomorphism** on the knot concordance group. -/
theorem existsUnique (hc : IsConcordanceGroup G c) :
    ∃! φ : G →+ Knot.AlgebraicConcordanceGroup, IsLevineHomomorphism c φ := by
  obtain ⟨φ, hφ, huniq⟩ := Levine.existsUnique_hom hc
  exact ⟨φ, ⟨hc, hφ⟩, fun ψ hψ => huniq ψ hψ.2⟩

/-- **The description of the concordance group does not matter**: the isomorphism between two
descriptions carries one Levine homomorphism to the other. -/
theorem exists_addEquiv (h : IsLevineHomomorphism c φ) {G' : Type} [AddCommGroup G']
    {c' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G'}
    {φ' : G' →+ Knot.AlgebraicConcordanceGroup} (h' : IsLevineHomomorphism c' φ') :
    ∃ e : G ≃+ G', (∀ K, e (c K) = c' K) ∧ ∀ g, φ' (e g) = φ g := by
  obtain ⟨e, he, -⟩ := h.1.existsUnique_addEquiv h'.1
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨K, rfl⟩ := h.1.surjective g
  obtain ⟨r, S, hS⟩ := exists_isSphereSeifertMatrix K
  obtain ⟨_, e₁⟩ := h.2 K r S hS
  obtain ⟨_, e₂⟩ := h'.2 K r S hS
  rw [he, e₁, e₂]

/-- **Exactly the algebraically slice knots have the class zero.** -/
theorem apply_eq_zero_iff (h : IsLevineHomomorphism c φ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    φ (c K) = 0 ↔ IsAlgebraicallySlice K :=
  Levine.eq_zero_iff (l := fun K => φ (c K)) h.2 K

/-- Slice knots have the class zero. -/
theorem apply_eq_zero_of_concordant_unknot (h : IsLevineHomomorphism c φ)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Concordant K unknot.toSphere) : φ (c K) = 0 :=
  (apply_eq_zero_iff h K).2 (Levine.isAlgebraicallySlice_of_concordant hK)

/-- **The class of a connected sum is the sum of the classes.** -/
theorem apply_connectedSum (h : IsLevineHomomorphism c φ)
    {K₁ K₂ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsSphereConnectedSum K₁ K₂ K) : φ (c K) = φ (c K₁) + φ (c K₂) :=
  Levine.eq_add (l := fun K => φ (c K)) h.2 hK

/-- The class of the reversed mirror image is the opposite of the class of the knot. -/
theorem apply_mirror_reverse (h : IsLevineHomomorphism c φ)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    φ (c k.mirror.reverse.toSphere) = -φ (c k.toSphere) := by
  rw [h.1.map_mirror_reverse, map_neg]

/-- **The signature of a knot is that of its class.** -/
theorem signature_apply (h : IsLevineHomomorphism c φ) {σ : Knot.AlgebraicConcordanceGroup →+ ℤ}
    (hσ : ∀ U, σ (mk U) = symmSignature U) {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {s : ℤ}
    (hs : IsSignature k s) : σ (φ (c k.toSphere)) = s := by
  obtain ⟨r, A, hA⟩ := hs.1
  obtain ⟨h', he⟩ := h.2 k.toSphere r A (hA.isSphereSeifertMatrix one_pos)
  rw [he, hσ, symmSignature, LinearMap.BilinForm.toMatrix'_toBilin']
  exact hs.2 r A hA

/-- **The Arf invariant of a knot is that of its class.** -/
theorem arf_apply (h : IsLevineHomomorphism c φ) {a : Knot.AlgebraicConcordanceGroup →+ ZMod 2}
    (ha : ∀ U, ((a (mk U) : ZMod 2) : WithTop (ZMod 2)) = gramArf U)
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x : WithTop (ZMod 2)}
    (hx : IsArfInvariant k x) : ((a (φ (c k.toSphere)) : ZMod 2) : WithTop (ZMod 2)) = x := by
  obtain ⟨r, S, hS, rfl⟩ := hx
  obtain ⟨h', he⟩ := h.2 k.toSphere r S (hS.isSphereSeifertMatrix one_pos)
  rw [he, ha, gramArf, LinearMap.BilinForm.toMatrix'_toBilin']

/-- The right-handed trefoil has the class of the form with rows `-1, 1` and `0, -1`. -/
theorem apply_rightTrefoil (h : IsLevineHomomorphism c φ) :
    φ (c rightTrefoil.toSphere) = mk trefoil := by
  have hS := FurtherTheory.Rho.isSphereSeifertMatrix_rightTrefoil.congr
    (P := (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)) (by simp [Matrix.det_fin_two])
  rw [show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).transpose * !![-1, -1; 0, -1] *
    !![1, 0; 0, -1] = !![-1, 1; 0, -1] by decide] at hS
  exact (h.2 _ 2 _ hS).2

/-- **The right-handed trefoil has infinite order.** -/
theorem nsmul_apply_rightTrefoil_ne_zero (h : IsLevineHomomorphism c φ) {n : ℕ} (hn : n ≠ 0) :
    n • φ (c rightTrefoil.toSphere) ≠ 0 := by
  rw [apply_rightTrefoil h]
  exact nsmul_mk_trefoil_ne_zero hn

/-- **The figure-eight knot has order two**; its class is that of the form with rows `1, 1` and
`0, -1`. -/
theorem apply_figureEight (h : IsLevineHomomorphism c φ) :
    φ (c Knot.figureEight.toSphere) = mk AlgebraicConcordanceGroup.figureEight ∧
      addOrderOf (φ (c Knot.figureEight.toSphere)) = 2 := by
  have e : φ (c Knot.figureEight.toSphere) = mk AlgebraicConcordanceGroup.figureEight :=
    (h.2 _ 2 _ Levine.isSphereSeifertMatrix_figureEight).2
  exact ⟨e, e ▸ addOrderOf_mk_figureEight⟩

/-- The edge of two plumbed bands with `-1` and `n` full twists has the opposite of the class of the
form with rows `1, 1` and `0, -n`. -/
theorem apply_twistedKnot (h : IsLevineHomomorphism c φ) (n : ℤ) :
    φ (c (TwistModel.twistedKnot n).toSphere) = -mk (twistForm 1 (-n)) :=
  Levine.eq_neg_mk_twistForm (l := fun K => φ (c K)) h.2 n

/-- **A twist knot of order four.** -/
theorem addOrderOf_apply_twistedKnot_five (h : IsLevineHomomorphism c φ) :
    addOrderOf (φ (c (TwistModel.twistedKnot 5).toSphere)) = 4 := by
  rw [apply_twistedKnot h, addOrderOf_neg, addOrderOf_mk_twistForm_one_neg_five]

/-- The zero homomorphism is not Levine's. -/
theorem not_isLevineHomomorphism_zero :
    ¬ IsLevineHomomorphism c (0 : G →+ Knot.AlgebraicConcordanceGroup) := fun h =>
  mk_trefoil_ne_zero (apply_rightTrefoil h).symm

/-- **The sign matters**: the opposite of Levine's homomorphism is not Levine's. -/
theorem not_isLevineHomomorphism_neg (h : IsLevineHomomorphism c φ) :
    ¬ IsLevineHomomorphism c (-φ) := fun h' => by
  have e := apply_rightTrefoil h'
  rw [AddMonoidHom.neg_apply, apply_rightTrefoil h, neg_eq_iff_add_eq_zero, ← two_nsmul] at e
  exact nsmul_mk_trefoil_ne_zero two_ne_zero e

end MixedLemmas.LevineHomomorphismSanity
