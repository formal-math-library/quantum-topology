/-
Dominance restricted to an idempotent.
-/
import Canon.Lemmas.Semisimple.Completeness
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Dominance restricted to an idempotent

Let `Z` be a finite direct sum of members of a Hom-orthogonal family `X` with scalar endomorphisms
and let `p` be an idempotent of `Z`. The morphisms `Z ⟶ X i` fixed by precomposition with `p` and
the morphisms `X i ⟶ Z` fixed by postcomposition with `p` pair perfectly under composition, and
dual bases of these spaces sum to `p`.

* `CategoryTheory.Semisimple.Decomposition.sum_comp_eq_idempotent`: the sum over dual spanning
  families is the idempotent.
* `CategoryTheory.Semisimple.Decomposition.exists_section_of_fixed`,
  `CategoryTheory.Semisimple.Decomposition.exists_retraction_of_fixed`: a nonzero fixed morphism
  has a fixed one-sided inverse.
* `CategoryTheory.Semisimple.Decomposition.injective_pairing_of_fixed`: a pairing of two spaces
  mapped bijectively onto the fixed morphisms, given by composition up to a nonzero factor, is
  perfect.
-/

namespace CategoryTheory.Semisimple.Decomposition

universe v u w w'

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w'} [Field k] [Linear k C]
  {I : Type w} {X : I → C} {Z : C}

/-- **Dominance restricted to an idempotent.** If `f i a : Z ⟶ X i` are fixed by `p` and span the
morphisms fixed by `p`, and `g i a : X i ⟶ Z` are fixed by `p` and dual to them, then
`∑ i a, f i a ≫ g i a = p`. -/
theorem sum_comp_eq_idempotent [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    {p : Z ⟶ Z} (hp : p ≫ p = p) {T : I → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : ∀ i, T i → (Z ⟶ X i)) (g : ∀ i, T i → (X i ⟶ Z))
    (hg : ∀ i a, g i a ≫ p = g i a)
    (hspan : ∀ i, ∀ x : Z ⟶ X i, p ≫ x = x → x ∈ Submodule.span k (Set.range (f i)))
    (hdual : ∀ i a b, g i b ≫ f i a = if a = b then 𝟙 (X i) else 0) :
    ∑ i, ∑ a, f i a ≫ g i a = p := by
  classical
  set q := ∑ i, ∑ a, f i a ≫ g i a with hq
  have hf : ∀ i a, q ≫ f i a = f i a := by
    intro i a
    rw [hq, Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Preadditive.sum_comp, Finset.sum_eq_single a]
      · rw [Category.assoc, hdual, if_pos rfl, Category.comp_id]
      · intro b _ hb
        rw [Category.assoc, hdual, if_neg (Ne.symm hb), Limits.comp_zero]
      · simp
    · intro j _ hj
      rw [Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Category.assoc, o.eq_zero hj (g j b ≫ f i a), Limits.comp_zero]
    · simp
  have hfix : ∀ i, ∀ x : Z ⟶ X i, p ≫ x = x → q ≫ x = x := by
    intro i x hx
    refine Submodule.span_induction (p := fun y _ => q ≫ y = y) ?_ ?_ ?_ ?_ (hspan i x hx)
    · rintro y ⟨a, rfl⟩
      exact hf i a
    · exact Limits.comp_zero
    · intro y y' _ _ hy hy'
      rw [Preadditive.comp_add, hy, hy']
    · intro c y _ hy
      rw [Linear.comp_smul, hy]
  have hqp : q ≫ p = q := by
    simp only [hq, Preadditive.sum_comp, Category.assoc, hg]
  have hqp' : q ≫ p = p := by
    rw [← Category.comp_id p, ← D.total]
    simp only [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc p, ← Category.assoc q,
      hfix (D.idx j) (p ≫ D.π j) (by rw [← Category.assoc, hp])]
  exact hqp.symm.trans hqp'

/-- A nonzero morphism onto a member of the family that is fixed by the idempotent `p` has a
section fixed by `p`. -/
theorem exists_section_of_fixed (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {p : Z ⟶ Z} (hp : p ≫ p = p) {i : I}
    {x : Z ⟶ X i} (hx : p ≫ x = x) (hx0 : x ≠ 0) :
    ∃ y : X i ⟶ Z, y ≫ p = y ∧ y ≫ x = 𝟙 (X i) := by
  obtain ⟨j, hj⟩ : ∃ j, D.ι j ≫ x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx0 (by rw [← D.total_comp x]; simp [h])
  have hi : D.idx j = i := by
    by_contra h
    exact hj (o.eq_zero h (D.ι j ≫ x))
  subst hi
  obtain ⟨c, hc⟩ := hs _ (D.ι j ≫ x)
  have hc0 : c ≠ 0 := fun h => hj (by rw [hc, h, zero_smul])
  refine ⟨c⁻¹ • (D.ι j ≫ p), by rw [Linear.smul_comp, Category.assoc, hp], ?_⟩
  rw [Linear.smul_comp, Category.assoc, hx, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- A nonzero morphism out of a member of the family that is fixed by the idempotent `p` has a
retraction fixed by `p`. -/
theorem exists_retraction_of_fixed (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {p : Z ⟶ Z} (hp : p ≫ p = p) {i : I}
    {y : X i ⟶ Z} (hy : y ≫ p = y) (hy0 : y ≠ 0) :
    ∃ x : Z ⟶ X i, p ≫ x = x ∧ y ≫ x = 𝟙 (X i) := by
  obtain ⟨j, hj⟩ : ∃ j, y ≫ D.π j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hy0 (by rw [← D.comp_total y]; simp [h])
  have hi : D.idx j = i := by
    by_contra h
    exact hj (o.eq_zero (Ne.symm h) (y ≫ D.π j))
  subst hi
  obtain ⟨c, hc⟩ := hs _ (y ≫ D.π j)
  have hc0 : c ≠ 0 := fun h => hj (by rw [hc, h, zero_smul])
  refine ⟨c⁻¹ • (p ≫ D.π j), by rw [Linear.comp_smul, ← Category.assoc, hp], ?_⟩
  rw [Linear.comp_smul, ← Category.assoc, hy, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The morphisms to and from a member of the family that are fixed by an idempotent pair
perfectly: a bilinear form of two spaces mapped injectively onto them, given by composition up to a
nonzero factor, separates the points of both. -/
theorem injective_pairing_of_fixed (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) {p : Z ⟶ Z} (hp : p ≫ p = p) {i : I}
    (hid : 𝟙 (X i) ≠ 0) {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (F : V →ₗ[k] (Z ⟶ X i)) (G : V' →ₗ[k] (X i ⟶ Z)) (hF : Function.Injective F)
    (hG : Function.Injective G) (hFp : ∀ v, p ≫ F v = F v) (hGp : ∀ v', G v' ≫ p = G v')
    (hFs : ∀ x, p ≫ x = x → ∃ v, F v = x) (hGs : ∀ y, y ≫ p = y → ∃ v', G v' = y)
    (P : V →ₗ[k] V' →ₗ[k] k) {c : k} (hP : ∀ v v', G v' ≫ F v = (c * P v v') • 𝟙 (X i)) :
    Function.Injective P ∧ Function.Injective P.flip := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
    (injective_iff_map_eq_zero _).2 fun v' hv' => ?_⟩
  · by_contra hv0
    obtain ⟨y, hy, h⟩ := D.exists_section_of_fixed o hs hp (hFp v)
      (fun h => hv0 (hF (h.trans (map_zero F).symm)))
    obtain ⟨v', rfl⟩ := hGs y hy
    exact hid (by rw [← h, hP, hv]; simp)
  · by_contra hv0
    obtain ⟨x, hx, h⟩ := D.exists_retraction_of_fixed o hs hp (hGp v')
      (fun h => hv0 (hG (h.trans (map_zero G).symm)))
    obtain ⟨v, rfl⟩ := hFs x hx
    have h0 : P v v' = 0 := LinearMap.congr_fun hv' v
    exact hid (by rw [← h, hP, h0]; simp)

end CategoryTheory.Semisimple.Decomposition
