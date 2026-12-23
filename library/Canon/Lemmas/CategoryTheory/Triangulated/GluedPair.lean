import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Triangulated categories glued from two parts

Let exact functors `R₀ : C ⥤ C₀` and `R₁ : C ⥤ C₁` agree after exact functors `S₀`, `S₁` to
`C₀₁`, such that compatible morphisms lift, isomorphisms are detected on the two parts and objects
glue.  Then the Čech differences compute the morphisms of `C` without any further structure, such
as extensions from the parts: a pair is compatible exactly when it lifts, a morphism vanishing on
both parts is killed by what kills its difference class, and every difference class is a
difference if there are no extensions.

## Main definitions and results

* `CategoryTheory.Triangulated.GluedPair`: the hypotheses.
* `CategoryTheory.Triangulated.GluedPair.difference`: the Čech difference.
* `CategoryTheory.Triangulated.GluedPair.exists_forall_comp_eq_zero`: morphisms vanishing on both
  parts.
* `CategoryTheory.Triangulated.GluedPair.difference_surjective`: classes without extensions.
-/

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated
open scoped ZeroObject

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C]
  {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁]
  {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀₁]

/-- Two functors out of `C` agreeing after two further functors, along which morphisms lift,
isomorphisms are detected and objects glue. -/
structure GluedPair (R₀ : C ⥤ C₀) (R₁ : C ⥤ C₁) (S₀ : C₀ ⥤ C₀₁) (S₁ : C₁ ⥤ C₀₁) where
  /-- The agreement on the intersection. -/
  iso : ∀ X, S₀.obj (R₀.obj X) ≅ S₁.obj (R₁.obj X)
  /-- The agreement is natural. -/
  natural : ∀ {X Y : C} (f : X ⟶ Y),
    S₀.map (R₀.map f) ≫ (iso Y).hom = (iso X).hom ≫ S₁.map (R₁.map f)
  lift : ∀ {X Y : C} (f₀ : R₀.obj X ⟶ R₀.obj Y) (f₁ : R₁.obj X ⟶ R₁.obj Y),
    S₀.map f₀ ≫ (iso Y).hom = (iso X).hom ≫ S₁.map f₁ →
      ∃ f : X ⟶ Y, R₀.map f = f₀ ∧ R₁.map f = f₁
  detect : ∀ {X Y : C} (f : X ⟶ Y), IsIso (R₀.map f) → IsIso (R₁.map f) → IsIso f
  glue : ∀ (X₀ : C₀) (X₁ : C₁) (φ : S₀.obj X₀ ≅ S₁.obj X₁),
    ∃ (X : C) (α : R₀.obj X ≅ X₀) (β : R₁.obj X ≅ X₁),
      S₀.map α.hom ≫ φ.hom = (iso X).hom ≫ S₁.map β.hom

namespace GluedPair

variable {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} (P : GluedPair R₀ R₁ S₀ S₁)
  [S₀.Additive] [S₁.Additive]

/-- The Čech difference of a pair of morphisms on the two parts. -/
def difference (X Y : C) : (R₀.obj X ⟶ R₀.obj Y) × (R₁.obj X ⟶ R₁.obj Y) →+
    (S₀.obj (R₀.obj X) ⟶ S₁.obj (R₁.obj Y)) :=
  AddMonoidHom.mk' (fun f => S₀.map f.1 ≫ (P.iso Y).hom - (P.iso X).hom ≫ S₁.map f.2)
    fun f g => by
      simp only [Prod.fst_add, Prod.snd_add, Functor.map_add, Preadditive.add_comp,
        Preadditive.comp_add]
      abel

theorem difference_apply {X Y : C} (f₀ : R₀.obj X ⟶ R₀.obj Y) (f₁ : R₁.obj X ⟶ R₁.obj Y) :
    P.difference X Y (f₀, f₁) = S₀.map f₀ ≫ (P.iso Y).hom - (P.iso X).hom ≫ S₁.map f₁ :=
  rfl

/-- Compatible pairs lift. -/
theorem exists_map_eq_of_difference_eq_zero {X Y : C} {f₀ : R₀.obj X ⟶ R₀.obj Y}
    {f₁ : R₁.obj X ⟶ R₁.obj Y} (h : P.difference X Y (f₀, f₁) = 0) :
    ∃ f : X ⟶ Y, R₀.map f = f₀ ∧ R₁.map f = f₁ :=
  P.lift f₀ f₁ (sub_eq_zero.1 h)

/-- The restrictions of a morphism are compatible. -/
theorem difference_map {X Y : C} (f : X ⟶ Y) : P.difference X Y (R₀.map f, R₁.map f) = 0 :=
  sub_eq_zero.2 (P.natural f)

/-- The difference is natural in the target. -/
theorem difference_comp {X Y Y' : C} (f₀ : R₀.obj X ⟶ R₀.obj Y) (f₁ : R₁.obj X ⟶ R₁.obj Y)
    (ψ : Y ⟶ Y') :
    P.difference X Y' (f₀ ≫ R₀.map ψ, f₁ ≫ R₁.map ψ) =
      P.difference X Y (f₀, f₁) ≫ S₁.map (R₁.map ψ) := by
  have h : S₀.map (R₀.map ψ) ≫ (P.iso Y').hom = (P.iso Y).hom ≫ S₁.map (R₁.map ψ) :=
    P.natural ψ
  rw [difference_apply, difference_apply, Preadditive.sub_comp, S₀.map_comp, S₁.map_comp, assoc,
    h, assoc, assoc]

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated]

omit [S₀.Additive] [S₁.Additive] [S₁.CommShift ℤ] [S₁.IsTriangulated] in
/-- An exact functor splits the third map of a triangle whose first map it kills. -/
theorem exists_section_of_map_eq_zero {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] (R : C ⥤ B)
    [R.CommShift ℤ] [R.IsTriangulated] (T : Triangle C) (hT : T ∈ distTriang C)
    (h : R.map T.mor₁ = 0) :
    ∃ s : R.obj (T.obj₁⟦(1 : ℤ)⟧) ⟶ R.obj T.obj₃, s ≫ R.map T.mor₃ = 𝟙 _ := by
  have hR := R.map_distinguished T hT
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hR ((R.commShiftIso (1 : ℤ)).hom.app T.obj₁)
    (by
      change _ ≫ (R.map T.mor₁)⟦(1 : ℤ)⟧' = 0
      rw [h, Functor.map_zero, comp_zero])
  refine ⟨s, ?_⟩
  rw [← cancel_mono ((R.commShiftIso (1 : ℤ)).hom.app T.obj₁)]
  exact ((assoc _ _ _).trans hs.symm).trans (id_comp _).symm

omit [S₀.Additive] [S₁.Additive] [S₁.CommShift ℤ] [S₁.IsTriangulated] in
/-- A triangle whose first map an exact functor identifies with the inclusion of a summand has the
other summand as third object there. -/
theorem exists_third_of_map_eq {B : Type*} [Category* B] [Preadditive B] [HasZeroObject B]
    [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] (R : C ⥤ B)
    [R.CommShift ℤ] [R.IsTriangulated] (T : Triangle C) (hT : T ∈ distTriang C) {X : C}
    (γ : R.obj T.obj₂ ≅ R.obj (T.obj₁ ⊞ X)) (h : R.map T.mor₁ = R.map biprod.inl ≫ γ.inv) :
    ∃ g : R.obj T.obj₃ ⟶ R.obj X, (∃ t, t ≫ R.map T.mor₂ = 𝟙 _) ∧
      R.map T.mor₂ ≫ g = γ.hom ≫ R.map biprod.snd ∧ IsIso g := by
  have hR := R.map_distinguished T hT
  have hi : R.map T.mor₁ ≫ γ.hom ≫ R.map biprod.fst = 𝟙 _ := by
    rw [h, assoc, γ.inv_hom_id_assoc, ← R.map_comp, biprod.inl_fst, R.map_id]
  have hip : R.map T.mor₁ ≫ γ.hom ≫ R.map biprod.snd = 0 := by
    rw [h, assoc, γ.inv_hom_id_assoc, ← R.map_comp, biprod.inl_snd, R.map_zero]
  have h₃ : (R.mapTriangle.obj T).mor₃ = 0 := by
    refine (Preadditive.IsIso.comp_right_eq_zero _ (𝟙 ((R.obj T.obj₁)⟦(1 : ℤ)⟧))).1 ?_
    rw [← CategoryTheory.Functor.map_id, ← hi, Functor.map_comp]
    refine (assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ?_).trans zero_comp
    exact comp_distTriang_mor_zero₃₁ _ hR
  obtain ⟨(t : R.obj T.obj₃ ⟶ R.obj T.obj₂), ht⟩ := Triangle.coyoneda_exact₃ _ hR (𝟙 _)
    ((congrArg (_ ≫ ·) h₃).trans comp_zero)
  have ht' : t ≫ R.map T.mor₂ = 𝟙 _ := ht.symm
  obtain ⟨(y : R.obj T.obj₂ ⟶ R.obj T.obj₁), hy⟩ := Triangle.coyoneda_exact₂ _
    hR (𝟙 (R.obj T.obj₂) - R.map T.mor₂ ≫ t) (by
    change (𝟙 _ - R.map T.mor₂ ≫ t) ≫ R.map T.mor₂ = 0
    rw [Preadditive.sub_comp, id_comp, assoc, ht', comp_id, sub_self])
  have hg : R.map T.mor₂ ≫ t ≫ γ.hom ≫ R.map biprod.snd = γ.hom ≫ R.map biprod.snd := by
    refine (sub_eq_zero.1 ?_).symm
    have e := Preadditive.sub_comp (𝟙 (R.obj T.obj₂)) (R.map T.mor₂ ≫ t)
      (γ.hom ≫ R.map biprod.snd)
    rw [id_comp, assoc] at e
    rw [← e, hy]
    exact (assoc _ _ _).trans ((congrArg (y ≫ ·) hip).trans comp_zero)
  refine ⟨t ≫ γ.hom ≫ R.map biprod.snd, ⟨t, ht'⟩, hg,
    ⟨R.map biprod.inr ≫ γ.inv ≫ R.map T.mor₂, ?_, ?_⟩⟩
  · have : IsSplitEpi (R.map T.mor₂) := ⟨⟨⟨t, ht'⟩⟩⟩
    rw [← cancel_epi (R.map T.mor₂), assoc, assoc, reassoc_of% hg, comp_id, ← R.map_comp_assoc,
      eq_sub_of_add_eq' biprod.total, R.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
      R.map_id, id_comp, γ.hom_inv_id_assoc, R.map_comp, assoc, ← reassoc_of% h,
      ← R.map_comp, comp_distTriang_mor_zero₁₂ T hT, R.map_zero, comp_zero, comp_zero, sub_zero]
  · rw [assoc, assoc, hg, γ.inv_hom_id_assoc, ← R.map_comp, biprod.inr_snd, R.map_id]

/-- **A morphism vanishing on both parts** has a class on the intersection: its composite with
`ψ` vanishes as soon as the image of the class is a difference, and the image in its cone is
one. -/
theorem exists_forall_comp_eq_zero {X Y : C} (f : X ⟶ Y) (h₀ : R₀.map f = 0)
    (h₁ : R₁.map f = 0) :
    ∃ w : S₀.obj (R₀.obj (X⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj Y),
      (∀ {Y' : C} (ψ : Y ⟶ Y'),
        w ≫ S₁.map (R₁.map ψ) ∈ (P.difference (X⟦(1 : ℤ)⟧) Y').range → f ≫ ψ = 0) ∧
      ∃ (E : C) (i : Y ⟶ E) (δ : E ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f i δ ∈ distTriang C ∧
        w ≫ S₁.map (R₁.map i) ∈ (P.difference (X⟦(1 : ℤ)⟧) E).range := by
  obtain ⟨E, i, δ, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨(s₀ : R₀.obj (X⟦(1 : ℤ)⟧) ⟶ R₀.obj E), hs₀⟩ :=
    exists_section_of_map_eq_zero R₀ _ hT h₀
  replace hs₀ : s₀ ≫ R₀.map δ = 𝟙 _ := hs₀
  obtain ⟨(s₁ : R₁.obj (X⟦(1 : ℤ)⟧) ⟶ R₁.obj E), hs₁⟩ :=
    exists_section_of_map_eq_zero R₁ _ hT h₁
  replace hs₁ : s₁ ≫ R₁.map δ = 𝟙 _ := hs₁
  -- the difference of the sections comes from `Y`
  obtain ⟨(w : _ ⟶ S₁.obj (R₁.obj Y)), hw⟩ := Triangle.coyoneda_exact₂ _
    (S₁.map_distinguished _ (R₁.map_distinguished _ (rot_of_distTriang _ hT)))
    (P.difference _ E (s₀, s₁))
    (by
      change P.difference (X⟦(1 : ℤ)⟧) E (s₀, s₁) ≫ S₁.map (R₁.map δ) = 0
      rw [← P.difference_comp, ← P.difference_map (𝟙 (X⟦(1 : ℤ)⟧)), R₀.map_id, R₁.map_id]
      exact congrArg (P.difference _ _) (Prod.ext hs₀ hs₁))
  replace hw : P.difference (X⟦(1 : ℤ)⟧) E (s₀, s₁) = w ≫ S₁.map (R₁.map i) := hw
  refine ⟨w, fun {Y'} ψ ⟨⟨k₀, k₁⟩, hk⟩ => ?_, E, i, δ, hT, (s₀, s₁), hw⟩
  obtain ⟨E', i', δ', hT'⟩ := distinguished_cocone_triangle (f ≫ ψ)
  obtain ⟨(ε : E ⟶ E'), hε₁, hε₂⟩ := complete_distinguished_triangle_morphism
    _ _ hT hT' (𝟙 X) ψ (id_comp (f ≫ ψ)).symm
  change i ≫ ε = ψ ≫ i' at hε₁
  change δ ≫ (𝟙 X)⟦(1 : ℤ)⟧' = ε ≫ δ' at hε₂
  rw [CategoryTheory.Functor.map_id, comp_id] at hε₂
  have hzero : i' ≫ δ' = 0 := comp_distTriang_mor_zero₂₃ _ hT'
  obtain ⟨s, hs, hs'⟩ := P.exists_map_eq_of_difference_eq_zero
    (f₀ := s₀ ≫ R₀.map ε - k₀ ≫ R₀.map i') (f₁ := s₁ ≫ R₁.map ε - k₁ ≫ R₁.map i') (by
      refine (map_sub (P.difference (X⟦(1 : ℤ)⟧) E') (s₀ ≫ R₀.map ε, s₁ ≫ R₁.map ε)
        (k₀ ≫ R₀.map i', k₁ ≫ R₁.map i')).trans (sub_eq_zero.2 ?_)
      rw [P.difference_comp, P.difference_comp, hk, hw, assoc, assoc]
      refine congrArg (w ≫ ·) ?_
      simp only [← Functor.map_comp, hε₁])
  have e₀ : R₀.map (s ≫ δ') = 𝟙 _ := by
    rw [R₀.map_comp, hs, Preadditive.sub_comp, assoc, assoc, ← R₀.map_comp, ← R₀.map_comp,
      ← hε₂, hzero, R₀.map_zero, comp_zero, sub_zero]
    exact hs₀
  have e₁ : R₁.map (s ≫ δ') = 𝟙 _ := by
    rw [R₁.map_comp, hs', Preadditive.sub_comp, assoc, assoc, ← R₁.map_comp, ← R₁.map_comp,
      ← hε₂, hzero, R₁.map_zero, comp_zero, sub_zero]
    exact hs₁
  have := P.detect (s ≫ δ') (by rw [e₀]; infer_instance) (by rw [e₁]; infer_instance)
  have hk : δ' ≫ (f ≫ ψ)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT'
  apply (shiftFunctor C (1 : ℤ)).map_injective
  rw [Functor.map_zero, ← cancel_epi (s ≫ δ'), assoc, hk, comp_zero, comp_zero]

/-- A morphism vanishing on both parts vanishes when every class is a difference. -/
theorem eq_zero_of_map_eq_zero {X Y : C} (f : X ⟶ Y) (h₀ : R₀.map f = 0) (h₁ : R₁.map f = 0)
    (h : Function.Surjective (P.difference (X⟦(1 : ℤ)⟧) Y)) : f = 0 := by
  obtain ⟨w, hw, -⟩ := P.exists_forall_comp_eq_zero f h₀ h₁
  simpa using hw (𝟙 Y) (h _)

/-- **Every class is a difference when there are no extensions**: the class twists the sum to an
extension, and a retraction of that writes it as a difference. -/
theorem difference_surjective {X Y : C} (hX : ∀ f : X ⟶ Y⟦(1 : ℤ)⟧, f = 0) :
    Function.Surjective (P.difference X Y) := by
  intro h
  let a : Y ⟶ Y ⊞ X := biprod.inl
  let p : Y ⊞ X ⟶ X := biprod.snd
  let c : X ⟶ Y ⊞ X := biprod.inr
  have hap : a ≫ p = 0 := biprod.inl_snd
  let n : S₁.obj (R₁.obj (Y ⊞ X)) ⟶ S₁.obj (R₁.obj (Y ⊞ X)) :=
    S₁.map (R₁.map p) ≫ (P.iso X).inv ≫ h ≫ S₁.map (R₁.map a)
  have han : S₁.map (R₁.map a) ≫ n = 0 := by
    rw [← assoc, ← S₁.map_comp, ← R₁.map_comp, hap, R₁.map_zero, S₁.map_zero, zero_comp]
  have hnp : n ≫ S₁.map (R₁.map p) = 0 := by
    simp only [n, assoc, ← Functor.map_comp, hap, Functor.map_zero, comp_zero]
  have hnn : n ≫ n = 0 := by
    simp only [n, assoc]
    rw [show S₁.map (R₁.map a) ≫ S₁.map (R₁.map p) ≫ _ = (0 : _ ⟶ _) from han]
    simp
  let u : S₁.obj (R₁.obj (Y ⊞ X)) ≅ S₁.obj (R₁.obj (Y ⊞ X)) :=
    { hom := 𝟙 _ + n
      inv := 𝟙 _ - n
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_sub, id_comp, comp_id, hnn]
        abel
      inv_hom_id := by
        simp only [Preadditive.comp_add, Preadditive.sub_comp, id_comp, comp_id, hnn]
        abel }
  obtain ⟨E, α, β, hαβ⟩ := P.glue _ _ (P.iso (Y ⊞ X) ≪≫ u)
  change S₀.map α.hom ≫ (P.iso (Y ⊞ X)).hom ≫ u.hom = (P.iso E).hom ≫ S₁.map β.hom at hαβ
  have hαβ' : S₀.map α.inv ≫ (P.iso E).hom = (P.iso (Y ⊞ X)).hom ≫ u.hom ≫ S₁.map β.inv := by
    rw [← cancel_epi (S₀.map α.hom), ← S₀.map_comp_assoc, α.hom_inv_id, S₀.map_id, id_comp,
      reassoc_of% hαβ, ← S₁.map_comp, β.hom_inv_id, S₁.map_id, comp_id]
  have ha : S₀.map (R₀.map a) ≫ (P.iso (Y ⊞ X)).hom = (P.iso Y).hom ≫ S₁.map (R₁.map a) :=
    P.natural a
  obtain ⟨i, hi₀, hi₁⟩ := P.lift (X := Y) (Y := E) (R₀.map a ≫ α.inv) (R₁.map a ≫ β.inv) (by
    rw [S₀.map_comp, assoc, hαβ', reassoc_of% ha, S₁.map_comp]
    change (P.iso Y).hom ≫ S₁.map (R₁.map a) ≫ (𝟙 _ + n) ≫ S₁.map β.inv = _
    rw [Preadditive.add_comp, Preadditive.comp_add, reassoc_of% han, zero_comp, add_zero, id_comp])
  obtain ⟨Q, q, δ, hT⟩ := distinguished_cocone_triangle i
  -- the cone is `X`: it is so on both parts
  obtain ⟨(γ₀ : R₀.obj Q ⟶ R₀.obj X), ⟨(t₀ : R₀.obj Q ⟶ R₀.obj E), ht₀⟩, hγ₀, hγ₀'⟩ :=
    exists_third_of_map_eq R₀ _ hT α hi₀
  obtain ⟨(γ₁ : R₁.obj Q ⟶ R₁.obj X), -, hγ₁, hγ₁'⟩ := exists_third_of_map_eq R₁ _ hT β hi₁
  replace hγ₀ : R₀.map q ≫ γ₀ = α.hom ≫ R₀.map p := hγ₀
  replace hγ₁ : R₁.map q ≫ γ₁ = β.hom ≫ R₁.map p := hγ₁
  obtain ⟨γ, rfl, rfl⟩ := P.lift (X := Q) (Y := X) γ₀ γ₁ (by
    have : IsSplitEpi (S₀.map (R₀.map q)) :=
      ⟨⟨⟨S₀.map t₀, (S₀.map_comp _ _).symm.trans ((congrArg S₀.map ht₀).trans (S₀.map_id _))⟩⟩⟩
    have hq : S₀.map (R₀.map q) ≫ (P.iso Q).hom = (P.iso E).hom ≫ S₁.map (R₁.map q) :=
      P.natural q
    have hp : S₀.map (R₀.map p) ≫ (P.iso X).hom =
        (P.iso (Y ⊞ X)).hom ≫ S₁.map (R₁.map p) := P.natural p
    rw [← cancel_epi (S₀.map (R₀.map q)), ← Functor.map_comp_assoc S₀, hγ₀, reassoc_of% hq,
      ← S₁.map_comp,
      hγ₁, S₀.map_comp, assoc, hp, S₁.map_comp, ← reassoc_of% hαβ]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    change _ = (𝟙 _ + n) ≫ _
    rw [Preadditive.add_comp, hnp, id_comp, add_zero])
  have := P.detect γ hγ₀' hγ₁'
  have hδ : δ = 0 := by rw [← cancel_epi (inv γ), comp_zero]; exact hX _
  obtain ⟨(r : E ⟶ Y), hr⟩ :=
    Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (𝟙 Y) ((congrArg (· ≫ _)
      (Triangle.mor₁_eq_zero_of_mono₂ _ (inv_rot_of_distTriang _ hT)
        (Triangle.mono₁ _ hT hδ))).trans zero_comp)
  change 𝟙 Y = i ≫ r at hr
  refine ⟨(R₀.map c ≫ α.inv ≫ R₀.map r, R₁.map c ≫ β.inv ≫ R₁.map r), ?_⟩
  have hc : S₀.map (R₀.map c) ≫ (P.iso (Y ⊞ X)).hom = (P.iso X).hom ≫ S₁.map (R₁.map c) :=
    P.natural c
  have hr₀ : S₀.map (R₀.map r) ≫ (P.iso Y).hom = (P.iso E).hom ≫ S₁.map (R₁.map r) :=
    P.natural r
  have hra : S₁.map (R₁.map a) ≫ S₁.map β.inv ≫ S₁.map (R₁.map r) = 𝟙 _ := by
    rw [← S₁.map_comp, ← S₁.map_comp, ← assoc (R₁.map a), ← hi₁, ← R₁.map_comp, ← hr, R₁.map_id,
      S₁.map_id]
  have hcp : S₁.map (R₁.map c) ≫ S₁.map (R₁.map p) = 𝟙 _ := by
    rw [← S₁.map_comp, ← R₁.map_comp, biprod.inr_snd, R₁.map_id, S₁.map_id]
  rw [difference_apply, S₀.map_comp, S₀.map_comp, assoc, assoc, hr₀, reassoc_of% hαβ',
    reassoc_of% hc, S₁.map_comp, S₁.map_comp, ← Preadditive.comp_sub, ← Preadditive.comp_sub]
  change (P.iso X).hom ≫ S₁.map (R₁.map c) ≫ ((𝟙 _ + n) ≫ S₁.map β.inv ≫ S₁.map (R₁.map r) -
    S₁.map β.inv ≫ S₁.map (R₁.map r)) = h
  rw [Preadditive.add_comp, id_comp, add_sub_cancel_left]
  simp only [n, assoc, hra, comp_id, reassoc_of% hcp]
  exact (P.iso X).hom_inv_id_assoc h

end GluedPair

end CategoryTheory.Triangulated
