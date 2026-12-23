/-
The correlators of a world sheet depend linearly on its fields.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CouponLinearity
import Canon.DefectTQFT.Proofs.FRS.Factorisation.WithFields
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Linearity of correlators in the fields

Changing one field changes the colour of one coupon, in which the vector of a filling is linear.
Where every world sheet with other fields has one correlator, the correlators form a map linear in
every field.

## Main results

* `DefectTQFT.FRS.exists_correlatorMap`: the multilinear map.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v

namespace DefectTQFT.FRS

open RT

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {A : C} [FrobeniusObj A]
  {X : WorldSheet k A} (Xd : Double X)

/-- Fields differing in one kind of coupon, with linearly dependent morphisms there, have
linearly dependent correlators. -/
theorem exists_correlators_sum_eq_zero
    {G : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c)}
    {G' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)}
    (hG : ∃ x, IsCorrelator Z (Xd.withFields G G') x)
    (κ₀ : CouponKind (X.withFields G G'))
    (hκ₀ : ∀ N : Network (X.withFields G G'), N.IsAssembled → ∃! c, N.kind c = κ₀)
    {P Q : C} {g₀ : P ⟶ Q} (hg₀ : κ₀.morphism = Arrow.mk g₀) {ι : Type} [Fintype ι]
    (F : ι → ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
    (F' : ι → ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
    (hsame : ∀ a κ, κ ≠ κ₀ → (κ.withFields (F a) (F' a)).morphism = κ.morphism) {g : ι → (P ⟶ Q)}
    (hg : ∀ a, (κ₀.withFields (F a) (F' a)).morphism = Arrow.mk (g a)) {t : ι → k}
    (ht : ∑ a, t a • g a = 0) :
    ∃ x : ι → Z.obj Xd.surface,
      (∀ a, IsCorrelator Z (Xd.withFields (F a) (F' a)) (x a)) ∧
        ∑ a, t a • x a = 0 := by
  obtain ⟨_, M, hM, -⟩ := hG
  obtain ⟨c, hc, hrec⟩ := exists_isFRSCobordism_withFields hM κ₀ hκ₀
  obtain ⟨f, hf, hlin⟩ := exists_castFamily (k := k) (hc.trans hg₀) g
  exact ⟨fun a => fillingVector Z.map Z.unit (cobordismWithCoupon M c (f a)),
    fun a => ⟨_, hrec (F a) (F' a) (f a) (hsame a) ((hf a).trans (hg a).symm), rfl⟩,
    sum_smul_vector_withCoupon_eq_zero Z M c (hlin t ht)⟩

variable (hW : ∀ (F : ∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c))
    (F' : ∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)),
    ∃! x, IsCorrelator Z (Xd.withFields F F') x)

include hW in
/-- A correlator as the value at the bulk fields is linear in each of them. -/
theorem sum_smul_correlator_update_bulk [DecidableEq X.Bulk] (F) (F') (b : X.Bulk) {ι : Type}
    [Fintype ι] {φ : ι → bulkFields k A (X.bulkLeft b) (X.bulkRight b)} {t : ι → k}
    (ht : ∑ a, t a • φ a = 0) {x : ι → Z.obj Xd.surface}
    (hx : ∀ a, IsCorrelator Z (Xd.withFields (Function.update F b (φ a)) F') (x a)) :
    ∑ a, t a • x a = 0 := by
  have hg : ∑ a, t a • ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ (φ a).1) = 0 := by
    have h := congrArg Subtype.val ht
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at h
    simp only [← Linear.comp_smul, ← Preadditive.comp_sum, h, Limits.comp_zero]
  have hne : ∀ a (c : X.Bulk), c ≠ b →
      Arrow.mk ((α_ (X.bulkLeft c) A (X.bulkRight c)).inv ≫ (Function.update F b (φ a) c).1) =
        Arrow.mk ((α_ (X.bulkLeft c) A (X.bulkRight c)).inv ≫ (F c).1) := fun a c h => by
    rw [Function.update_of_ne h]
  obtain ⟨y, hy, h0⟩ := exists_correlators_sum_eq_zero Z Xd (hW F F').exists (.bulkField b)
    (fun N hN => hN.2.1 b) rfl (fun a => Function.update F b (φ a)) (fun _ => F')
    (fun a κ hκ => by
      cases κ with
      | bulkField b' =>
        exact hne a b' fun e => hκ (congrArg _ e)
      | _ => rfl)
    (g := fun a => (α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ (φ a).1)
    (fun a => congrArg (fun φ : bulkFields k A (X.bulkLeft b) (X.bulkRight b) =>
      Arrow.mk ((α_ _ A _).inv ≫ φ.1)) (Function.update_self b (φ a) F))
    hg
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (t a • ·) ?_) h0
  exact (hW _ _).unique (hx a) (hy a)

include hW in
/-- A correlator as the value at the boundary fields is linear in each of them. -/
theorem sum_smul_correlator_update_bdry [DecidableEq X.Bdry] (F) (F') (b : X.Bdry) {ι : Type}
    [Fintype ι] {ψ : ι → boundaryFields k (X.bdrySource b) (X.bdryTarget b) (X.bdryColour b)}
    {t : ι → k} (ht : ∑ a, t a • ψ a = 0) {x : ι → Z.obj Xd.surface}
    (hx : ∀ a, IsCorrelator Z (Xd.withFields F (Function.update F' b (ψ a))) (x a)) :
    ∑ a, t a • x a = 0 := by
  have hg : ∑ a, t a • (ψ a).1 = 0 := by
    have h := congrArg Subtype.val ht
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] using h
  have hne : ∀ a (c : X.Bdry), c ≠ b →
      Arrow.mk (Function.update F' b (ψ a) c).1 = Arrow.mk (F' c).1 := fun a c h => by
    rw [Function.update_of_ne h]
  obtain ⟨y, hy, h0⟩ := exists_correlators_sum_eq_zero Z Xd (hW F F').exists (.boundaryField b)
    (fun N hN => hN.2.2.2.1 b) rfl (fun _ => F) (fun a => Function.update F' b (ψ a))
    (fun a κ hκ => by
      cases κ with
      | boundaryField b' =>
        exact hne a b' fun e => hκ (congrArg _ e)
      | _ => rfl)
    (g := fun a => (ψ a).1)
    (fun a => congrArg
      (fun ψ : boundaryFields k (X.bdrySource b) (X.bdryTarget b) (X.bdryColour b) => Arrow.mk ψ.1)
      (Function.update_self b (ψ a) F')) hg
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (t a • ·) ?_) h0
  exact (hW _ _).unique (hx a) (hy a)

omit Z Xd in
/-- A function which respects linear relations of three arguments is linear. -/
theorem map_add_smul_of_sum_eq_zero {M N : Type v} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {L : M → N}
    (h : ∀ (φ : Fin 3 → M) (t : Fin 3 → k), ∑ a, t a • φ a = 0 → ∑ a, t a • L (φ a) = 0) :
    (∀ x y, L (x + y) = L x + L y) ∧ ∀ (r : k) x, L (r • x) = r • L x := by
  refine ⟨fun x y => ?_, fun r x => ?_⟩
  · have := h ![x + y, x, y] ![1, -1, -1] (by simp [Fin.sum_univ_three])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, neg_smul] at this
    rw [← sub_eq_zero, ← this]
    abel
  · have := h ![r • x, x, x] ![1, -r, 0] (by simp [Fin.sum_univ_three])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, neg_smul, zero_smul, add_zero] at this
    rwa [← sub_eq_add_neg, sub_eq_zero] at this

include hW in
/-- **The correlators of the world sheets with other fields are one multilinear map.** -/
theorem exists_correlatorMap :
    ∃ L : MultilinearMap k (fun c => bulkFields k A (X.bulkLeft c) (X.bulkRight c))
        (MultilinearMap k
          (fun c => boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
          (Z.obj Xd.surface)),
      ∀ F F' x, IsCorrelator Z (Xd.withFields F F') x ↔ L F F' = x := by
  classical
  let x : (∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c)) →
      (∀ c, boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c)) →
        Z.obj Xd.surface := fun F F' => (hW F F').exists.choose
  have hx : ∀ F F', IsCorrelator Z (Xd.withFields F F') (x F F') :=
    fun F F' => (hW F F').exists.choose_spec
  have hbdry := fun F F' b => map_add_smul_of_sum_eq_zero (L := fun ψ => x F (Function.update F' b ψ))
    fun _ _ ht => sum_smul_correlator_update_bdry Z Xd hW F F' b ht fun _ => hx _ _
  have hbulk := fun F F' b => map_add_smul_of_sum_eq_zero (L := fun φ => x (Function.update F b φ) F')
    fun _ _ ht => sum_smul_correlator_update_bulk Z Xd hW F F' b ht fun _ => hx _ _
  let L : (∀ c, bulkFields k A (X.bulkLeft c) (X.bulkRight c)) → MultilinearMap k
      (fun c => boundaryFields k (X.bdrySource c) (X.bdryTarget c) (X.bdryColour c))
      (Z.obj Xd.surface) := fun F =>
    MultilinearMap.mk' (x F) (fun F' b => (hbdry F F' b).1) fun F' b => (hbdry F F' b).2
  refine ⟨MultilinearMap.mk' L (fun F b _ _ => ?_) (fun F b _ _ => ?_), fun F F' w => ?_⟩
  · exact MultilinearMap.ext fun F' => (hbulk F F' b).1 _ _
  · exact MultilinearMap.ext fun F' => (hbulk F F' b).2 _ _
  · refine ⟨fun h => (hW F F').unique (hx F F') h, fun h => ?_⟩
    subst h
    exact hx F F'

end DefectTQFT.FRS

end
