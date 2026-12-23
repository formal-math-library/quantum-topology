import Canon.CategoryTheory.Monoidal.Rigid.RightDual
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact


universe w v u

namespace CategoryTheory.MonoidalCategory.GroupGrading

open _root_.CategoryTheory.Limits

section Preadditive

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
  (gr : GroupGrading G C)

omit [Group G] [MonoidalCategory C] [MonoidalPreadditive C] in
theorem isZero_of_ι_comp_eq_zero {X : C} {s : Finset G} {Y : s → C} (e : X ≅ ⨁ Y) (i : s)
    (h : biproduct.ι Y i ≫ e.inv = 0) : IsZero (Y i) := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y i) = (biproduct.ι Y i ≫ e.inv) ≫ e.hom ≫ biproduct.π Y i := by simp
    _ = 0 := by rw [h, zero_comp]

omit [Group G] [MonoidalCategory C] [MonoidalPreadditive C] in
theorem isZero_of_comp_π_eq_zero {X : C} {s : Finset G} {Y : s → C} (e : X ≅ ⨁ Y) (i : s)
    (h : e.hom ≫ biproduct.π Y i = 0) : IsZero (Y i) := by
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y i) = (biproduct.ι Y i ≫ e.inv) ≫ e.hom ≫ biproduct.π Y i := by simp
    _ = 0 := by rw [h, comp_zero]

theorem prop_of_decomposition {g : G} {X : C} {s : Finset G} {Y : s → C}
    (hY : ∀ i : s, gr.component i (Y i)) (e : X ≅ ⨁ Y)
    (hz : ∀ i : s, (i : G) ≠ g → IsZero (Y i)) : gr.component g X := by
  have := gr.isClosedUnderIsomorphisms g
  have := gr.containsZero g
  have htotY : ∑ j, biproduct.π Y j ≫ biproduct.ι Y j = 𝟙 (⨁ Y) :=
    IsBilimit.total (biproduct.isBilimit Y)
  have hterm : ∀ j : s, (j : G) ≠ g → biproduct.π Y j ≫ biproduct.ι Y j = 0 := fun j hj => by
    rw [(hz j hj).eq_zero_of_src (biproduct.ι Y j), comp_zero]
  by_cases hg : g ∈ s
  · let i : s := ⟨g, hg⟩
    refine (gr.component g).prop_of_iso ?_ (hY i)
    refine ⟨biproduct.ι Y i ≫ e.inv, e.hom ≫ biproduct.π Y i, by simp, ?_⟩
    rw [← cancel_epi e.inv, ← cancel_mono e.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [← htotY, Finset.sum_eq_single i]
    · intro k _ hk
      exact hterm k (fun h => hk (Subtype.ext h))
    · simp
  · refine ObjectProperty.prop_of_isZero _ (IsZero.of_iso ?_ e)
    rw [IsZero.iff_id_eq_zero, ← htotY]
    exact Finset.sum_eq_zero fun k _ => hterm k (fun h => hg (h ▸ k.2))

theorem prop_biproduct {g : G} {J : Type*} [Finite J] {f : J → C}
    (hf : ∀ j, gr.component g (f j)) : gr.component g (⨁ f) := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct (⨁ f)
  refine gr.prop_of_decomposition hY e fun i hi => isZero_of_comp_π_eq_zero e i ?_
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [comp_zero]
  exact gr.hom_eq_zero hi.symm (hf j) (hY i) _

theorem prop_of_mono {g : G} {A X : C} (m : A ⟶ X) [Mono m] (hX : gr.component g X) :
    gr.component g A := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct A
  refine gr.prop_of_decomposition hY e fun i hi => isZero_of_ι_comp_eq_zero e i ?_
  rw [← cancel_mono m, zero_comp, Category.assoc]
  exact gr.hom_eq_zero hi (hY i) hX _

theorem prop_of_epi {g : G} {X B : C} (p : X ⟶ B) [Epi p] (hX : gr.component g X) :
    gr.component g B := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct B
  refine gr.prop_of_decomposition hY e fun i hi => isZero_of_comp_π_eq_zero e i ?_
  rw [← cancel_epi p, comp_zero]
  exact gr.hom_eq_zero hi.symm hX (hY i) _

theorem isZero_unitSummand_tensor {s : Finset G} {Y : s → C}
    (hY : ∀ i : s, gr.component i (Y i)) (e : 𝟙_ C ≅ ⨁ Y) (h : s) (hh : (h : G) ≠ 1)
    {g : G} {X : C} (hX : gr.component g X) : IsZero (Y h ⊗ X) := by
  have hι : (biproduct.ι Y h ≫ e.inv) ≫ (e.hom ≫ biproduct.π Y h) = 𝟙 (Y h) := by simp
  have hz : ((biproduct.ι Y h ≫ e.inv) ▷ X ≫ (λ_ X).hom) = 0 :=
    gr.hom_eq_zero (g := (h : G) * g) (h := g) (by simpa using hh)
      (gr.tensor_mem (hY h) hX) hX _
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y h ⊗ X) = ((biproduct.ι Y h ≫ e.inv) ▷ X ≫ (λ_ X).hom) ≫
        ((λ_ X).inv ≫ (e.hom ≫ biproduct.π Y h) ▷ X) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hι,
            id_whiskerRight]
    _ = 0 := by rw [hz, zero_comp]

theorem unit_mem : gr.component 1 (𝟙_ C) := by
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct (𝟙_ C)
  refine gr.prop_of_decomposition hY e fun h hh => ?_
  have htotY : ∑ j, biproduct.π Y j ≫ biproduct.ι Y j = 𝟙 (⨁ Y) :=
    IsBilimit.total (biproduct.isBilimit Y)
  have htot : 𝟙 (𝟙_ C) = ∑ k, (e.hom ≫ biproduct.π Y k) ≫ (biproduct.ι Y k ≫ e.inv) := by
    calc 𝟙 (𝟙_ C) = e.hom ≫ 𝟙 (⨁ Y) ≫ e.inv := by simp
      _ = _ := by
        rw [← htotY, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
  have hw : Y h ◁ 𝟙 (𝟙_ C) = 0 := by
    rw [htot, _root_.CategoryTheory.whiskerLeft_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [whiskerLeft_comp, ← Category.id_comp (Y h ◁ (biproduct.ι Y k ≫ e.inv)),
      (gr.isZero_unitSummand_tensor hY e h hh (hY k)).eq_zero_of_src (𝟙 _), zero_comp,
      comp_zero]
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y h) = (ρ_ (Y h)).inv ≫ Y h ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (Y h)).hom := by simp
    _ = 0 := by rw [hw, zero_comp, comp_zero]

theorem tensor_mem_one {X Y : C} (hX : gr.component 1 X) (hY : gr.component 1 Y) :
    gr.component 1 (X ⊗ Y) := by
  simpa using gr.tensor_mem hX hY

end Preadditive

section Abelian

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C]

attribute [local instance] Abelian.hasFiniteBiproducts

structure IsPrintedGrading (component : G → ObjectProperty C) : Prop where
  isClosedUnderIsomorphisms (g : G) : (component g).IsClosedUnderIsomorphisms
  containsZero (g : G) : (component g).ContainsZero
  isClosedUnderFiniteProducts (g : G) : (component g).IsClosedUnderFiniteProducts
  isClosedUnderKernels (g : G) : (component g).IsClosedUnderKernels
  isClosedUnderCokernels (g : G) : (component g).IsClosedUnderCokernels
  hom_eq_zero {g h : G} (hgh : g ≠ h) {X Y : C} (hX : component g X) (hY : component h Y)
    (f : X ⟶ Y) : f = 0
  exists_iso_biproduct (X : C) :
    ∃ (s : Finset G) (Y : s → C), (∀ i : s, component i (Y i)) ∧ Nonempty (X ≅ ⨁ Y)
  tensor_mem {g h : G} {X Y : C} : component g X → component h Y → component (g * h) (X ⊗ Y)
  unit_mem : component 1 (𝟙_ C)
  tensor_mem_one {X Y : C} : component 1 X → component 1 Y → component 1 (X ⊗ Y)

variable (gr : GroupGrading G C)

theorem prop_X₂_of_shortExact {g : G} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : gr.component g S.X₁) (h₃ : gr.component g S.X₃) : gr.component g S.X₂ := by
  have := hS.mono_f
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := gr.exists_iso_biproduct S.X₂
  refine gr.prop_of_decomposition hY e fun i hi => isZero_of_ι_comp_eq_zero e i ?_
  have hk : (biproduct.ι Y i ≫ e.inv) ≫ S.g = 0 := gr.hom_eq_zero hi (hY i) h₃ _
  rw [← hS.exact.lift_f _ hk, gr.hom_eq_zero hi (hY i) h₁ (hS.exact.lift _ hk), zero_comp]

theorem isSerreClass (g : G) : (gr.component g).IsSerreClass where
  toContainsZero := gr.containsZero g
  prop_of_mono f _ hY := gr.prop_of_mono f hY
  prop_of_epi f _ hX := gr.prop_of_epi f hX
  prop_X₂_of_shortExact hS h₁ h₃ := gr.prop_X₂_of_shortExact hS h₁ h₃

theorem isClosedUnderKernels (g : G) : (gr.component g).IsClosedUnderKernels := by
  have := gr.isSerreClass g
  infer_instance

theorem isClosedUnderCokernels (g : G) : (gr.component g).IsClosedUnderCokernels := by
  have := gr.isSerreClass g
  infer_instance

theorem isClosedUnderFiniteProducts (g : G) : (gr.component g).IsClosedUnderFiniteProducts := by
  have := gr.isSerreClass g
  have : (gr.component g).IsClosedUnderBinaryProducts :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        refine (gr.component g).prop_of_iso ?_ ((gr.component g).prop_biprod
          (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
        exact biprod.isoProd _ _ ≪≫ IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
          ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit) }
  exact .mk'

noncomputable abbrev abelianComponent (g : G) : Abelian (gr.component g).FullSubcategory := by
  have := gr.isSerreClass g
  have := gr.isClosedUnderFiniteProducts g
  infer_instance

theorem exact_ι (g : G) :
    PreservesFiniteLimits (gr.component g).ι ∧ PreservesFiniteColimits (gr.component g).ι := by
  have := gr.isSerreClass g
  have := gr.isClosedUnderFiniteProducts g
  have : HasBinaryBiproducts (gr.component g).FullSubcategory :=
    HasBinaryBiproducts.of_hasBinaryProducts
  have : HasEqualizers (gr.component g).FullSubcategory := Preadditive.hasEqualizers_of_hasKernels
  have : HasCoequalizers (gr.component g).FullSubcategory :=
    Preadditive.hasCoequalizers_of_hasCokernels
  have : ∀ {X Y : (gr.component g).FullSubcategory} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (gr.component g).ι :=
    fun f => (gr.component g).preservesKernels_ι f
  have : ∀ {X Y : (gr.component g).FullSubcategory} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (gr.component g).ι :=
    fun f => (gr.component g).preservesCokernels_ι f
  exact ⟨Functor.preservesFiniteLimits_of_preservesKernels _,
    Functor.preservesFiniteColimits_of_preservesCokernels _⟩

theorem isPrintedGrading : IsPrintedGrading gr.component where
  isClosedUnderIsomorphisms := gr.isClosedUnderIsomorphisms
  containsZero := gr.containsZero
  isClosedUnderFiniteProducts := gr.isClosedUnderFiniteProducts
  isClosedUnderKernels := gr.isClosedUnderKernels
  isClosedUnderCokernels := gr.isClosedUnderCokernels
  hom_eq_zero := gr.hom_eq_zero
  exists_iso_biproduct := gr.exists_iso_biproduct
  tensor_mem := gr.tensor_mem
  unit_mem := gr.unit_mem
  tensor_mem_one := gr.tensor_mem_one

theorem isPrintedGrading_iff (component : G → ObjectProperty C) :
    IsPrintedGrading component ↔ ∃ gr : GroupGrading G C, gr.component = component := by
  constructor
  · intro h
    exact ⟨{ component := component
             isClosedUnderIsomorphisms := h.isClosedUnderIsomorphisms
             containsZero := h.containsZero
             hom_eq_zero := h.hom_eq_zero
             exists_iso_biproduct := h.exists_iso_biproduct
             tensor_mem := h.tensor_mem }, rfl⟩
  · rintro ⟨gr, rfl⟩
    exact gr.isPrintedGrading

end Abelian

end CategoryTheory.MonoidalCategory.GroupGrading
