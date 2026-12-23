import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing

/-!
# Generation by the values of a left adjoint

Let `L ⊣ R` be an adjunction to a triangulated category with coproducts such that `R` preserves
coproducts and reflects isomorphisms.  Then the values of `L` lie in no proper triangulated
property closed under coproducts: the cones of the counits form a sequence whose steps `R` kills,
so that `R`, and hence the category itself, finds its telescope zero.  Neither compactness nor
small morphism sets are needed.  For sheaves this says that the pullbacks along an affine map
generate the sheaves on its source.

## Main results

* `CategoryTheory.Triangulated.isIso_oneSubShift_of_map_eq_zero`: such a telescope is zero.
* `CategoryTheory.Triangulated.prop_of_adjunction`: the generation.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

open CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] {R : C ⥤ B} [R.Additive]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R] [R.ReflectsIsomorphisms]

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- If a functor that preserves coproducts and reflects isomorphisms kills every step of a
sequence, one minus the shift is invertible on the coproduct of the sequence. -/
theorem isIso_oneSubShift_of_map_eq_zero {W : ℕ → C} (t : ∀ n, W n ⟶ W (n + 1))
    (ht : ∀ k, R.map (t k) = 0) : IsIso (oneSubShift.{w} W t) := by
  let T : ULift.{w} ℕ → C := fun n => W n.down
  have h : R.map (oneSubShift.{w} W t) = 𝟙 (R.obj (∐ T)) :=
    (isColimitOfPreserves R (coproductIsCoproduct T)).hom_ext fun ⟨⟨k⟩⟩ => by
      change R.map (Sigma.ι T ⟨k⟩) ≫ R.map (oneSubShift.{w} W t) = R.map (Sigma.ι T ⟨k⟩) ≫ 𝟙 _
      rw [← R.map_comp, ι_oneSubShift, R.map_sub, R.map_comp, ht, zero_comp, sub_zero,
        Category.comp_id]
  have : IsIso (R.map (oneSubShift.{w} W t)) := h ▸ inferInstance
  exact isIso_of_reflects_iso _ R

variable [IsTriangulated C] {L : B ⥤ C}

/-- **The values of a left adjoint generate** under triangles and coproducts when the right
adjoint preserves coproducts and reflects isomorphisms. -/
theorem prop_of_adjunction (adj : L ⊣ R) (Q : ObjectProperty C) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] (hL : ∀ b, Q (L.obj b)) (X : C) :
    Q X := by
  have hkill : ∀ Y : C, ∃ (Y' : C) (p : Y ⟶ Y'), Q.trW p ∧ R.map p = 0 := by
    intro Y
    let ε : L.obj (R.obj Y) ⟶ Y := adj.counit.app Y
    obtain ⟨Y', p, δ, hT⟩ := distinguished_cocone_triangle ε
    have h : R.map ε ≫ R.map p = 0 := by
      rw [← R.map_comp, show ε ≫ p = 0 from comp_distTriang_mor_zero₁₂ _ hT, R.map_zero]
    have hε : adj.unit.app (R.obj Y) ≫ R.map ε = 𝟙 (R.obj Y) := adj.right_triangle_components Y
    refine ⟨Y', p, ObjectProperty.trW.mk' _ hT (hL _), ?_⟩
    rw [← Category.id_comp (R.map p), ← hε, Category.assoc, h, comp_zero]
  choose next p hp hp0 using hkill
  let W : ℕ → C := fun n => Nat.rec X (fun _ Y => next Y) n
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => p (W n)
  let a : ∀ n, X ⟶ W n := fun n =>
    Nat.rec (motive := fun n => X ⟶ W n) (𝟙 X) (fun k g => g ≫ t k) n
  have ha : ∀ n, Q.trW (a n) := by
    intro n
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih (hp (W n))
  let u : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : Q.trW u := trW_sigmaMap Q _ fun n => ha n.down
  have hcomm : (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) ≫ u = u ≫ oneSubShift.{w} W t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← Category.assoc]
  have := isIso_oneSubShift_of_map_eq_zero.{w} (R := R) t fun k => hp0 (W k)
  have hd : Q.trW (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) := by
    refine trW_of_postcomp Q _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.RespectsIso.postcomp Q.trW (oneSubShift.{w} W t) u hu
  obtain ⟨δ, hT⟩ := exists_triangle_oneSubShift_const.{w} X
  exact (Q.trW_iff_of_distinguished _ hT).1 hd

end CategoryTheory.Triangulated
