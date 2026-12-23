import Canon.CategoryTheory.Monoidal.Fusion.Integral


universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

namespace MonoidalCategory.Extension

theorem fusion_and_nonempty_iff_printed (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    (G : Type*) [Group G] [Finite G]
    (D : Type u₂) [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] :
    (IsFusionCategory k D ∧ IsFusionCategory k C ∧ Nonempty (Extension k C G D)) ↔
      (IsFusionCategory k D ∧ IsFusionCategory k C ∧
        ∃ (γ : Grading C G) (_ : (γ.component 1).IsMonoidal)
          (e : D ≌ (γ.component 1).FullSubcategory),
          Nonempty e.functor.Monoidal ∧ ∃ _ : e.functor.Additive, e.functor.Linear k) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨E⟩
    have := E.monoidal
    have := E.additive
    have := E.linear
    have := E.isClosedUnderIsomorphisms 1
    have := E.fullyFaithful.full
    have := E.fullyFaithful.faithful
    have hP : ∀ X : D, E.component 1 (E.functor.obj X) := fun X => by
      rw [← E.essImage_eq]
      exact E.functor.obj_mem_essImage X
    have hmon : (E.component 1).IsMonoidal :=
      { prop_unit := (E.component 1).prop_of_iso (Functor.Monoidal.εIso E.functor).symm (hP _)
        prop_tensor := fun X Y hX hY => by simpa only [mul_one] using E.tensor_mem hX hY }
    let L : D ⥤ (E.component 1).FullSubcategory := (E.component 1).lift E.functor hP
    have : L.EssSurj := ⟨fun Y => by
      have hY : E.functor.essImage Y.obj := by
        rw [E.essImage_eq]
        exact Y.property
      obtain ⟨X, ⟨i⟩⟩ := hY
      exact ⟨X, ⟨(E.component 1).isoMk i⟩⟩⟩
    have : L.IsEquivalence := { }
    let core : L.CoreMonoidal :=
      { εIso := (E.component 1).isoMk (Functor.Monoidal.εIso E.functor)
        μIso := fun X Y => (E.component 1).isoMk (Functor.Monoidal.μIso E.functor X Y)
        μIso_hom_natural_left := fun f X' => by
          ext
          simp only [ObjectProperty.tensorObj_obj, ObjectProperty.lift_obj_obj,
            ObjectProperty.lift_map, ObjectProperty.whiskerRight_def, ObjectProperty.homMk_hom,
            ObjectProperty.isoMk_hom, Functor.Monoidal.μIso_hom,
            ObjectProperty.FullSubcategory.comp_hom, Functor.LaxMonoidal.μ_natural_left, L]
        μIso_hom_natural_right := fun X' f => by
          ext
          simp only [ObjectProperty.tensorObj_obj, ObjectProperty.lift_obj_obj,
            ObjectProperty.lift_map, ObjectProperty.whiskerLeft_def, ObjectProperty.homMk_hom,
            ObjectProperty.isoMk_hom, Functor.Monoidal.μIso_hom,
            ObjectProperty.FullSubcategory.comp_hom, Functor.LaxMonoidal.μ_natural_right, L]
        associativity := fun X Y Z => by
          ext
          simp only [ObjectProperty.tensorObj_obj, ObjectProperty.lift_obj_obj,
            ObjectProperty.isoMk_hom, Functor.Monoidal.μIso_hom, ObjectProperty.whiskerRight_def,
            ObjectProperty.homMk_hom, ObjectProperty.lift_map,
            ObjectProperty.FullSubcategory.comp_hom, Functor.LaxMonoidal.associativity,
            ObjectProperty.associator_def, ObjectProperty.whiskerLeft_def, L]
        left_unitality := fun X => by
          ext
          simp only [ObjectProperty.tensorObj_obj, ObjectProperty.tensorUnit_obj,
            ObjectProperty.lift_obj_obj, ObjectProperty.leftUnitor_def, ObjectProperty.isoMk_hom,
            Functor.LaxMonoidal.left_unitality, ObjectProperty.homMk_hom,
            Functor.Monoidal.εIso_hom, ObjectProperty.whiskerRight_def, Functor.Monoidal.μIso_hom,
            ObjectProperty.lift_map, ObjectProperty.FullSubcategory.comp_hom, L]
        right_unitality := fun X => by
          ext
          simp only [ObjectProperty.tensorObj_obj, ObjectProperty.lift_obj_obj,
            ObjectProperty.tensorUnit_obj, ObjectProperty.rightUnitor_def, ObjectProperty.isoMk_hom,
            Functor.LaxMonoidal.right_unitality, ObjectProperty.homMk_hom,
            Functor.Monoidal.εIso_hom, ObjectProperty.whiskerLeft_def, Functor.Monoidal.μIso_hom,
            ObjectProperty.lift_map, ObjectProperty.FullSubcategory.comp_hom, L] }
    have hlin : L.Linear k := ⟨fun f r => by
      ext
      exact E.functor.map_smul r f⟩
    exact ⟨E.toGrading, hmon, L.asEquivalence, ⟨core.toMonoidal⟩, inferInstanceAs L.Additive, hlin⟩
  · rintro ⟨γ, hP, e, ⟨hmon⟩, hadd, hlin⟩
    have := γ.isClosedUnderIsomorphisms 1
    exact ⟨{ toGrading := γ
             functor := e.functor ⋙ (γ.component 1).ι
             fullyFaithful := e.fullyFaithfulFunctor.comp (γ.component 1).fullyFaithfulι
             essImage_eq := by
               ext Y
               constructor
               · rintro ⟨X, ⟨i⟩⟩
                 exact (γ.component 1).prop_of_iso i (e.functor.obj X).property
               · intro hY
                 exact ⟨e.inverse.obj ⟨Y, hY⟩,
                   ⟨(γ.component 1).ι.mapIso (e.counitIso.app ⟨Y, hY⟩)⟩⟩ }⟩

end MonoidalCategory.Extension

namespace IsNilpotentFusionCategory

theorem isFusionCategory {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (h : IsNilpotentFusionCategory k C) : IsFusionCategory k C := by
  cases h with
  | vec _ hC _ => exact hC
  | extension _ _ _ hC _ _ => exact hC

theorem iff_vec_or_fusion_extension (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] :
    IsNilpotentFusionCategory k C ↔
      (IsFusionCategory k C ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) ∨
        ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Abelian D) (_ : Linear k D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
          (_ : RigidCategory D) (G : Type) (_ : Group G) (_ : Finite G),
          IsFusionCategory k C ∧ IsFusionCategory k D ∧ Nonempty (Extension k C G D) ∧
            IsNilpotentFusionCategory k D := by
  constructor
  · intro h
    cases h with
    | vec _ hC h => exact Or.inl ⟨hC, h⟩
    | extension _ D G hC e hD =>
      exact Or.inr ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, G, inferInstance, inferInstance, hC, hD.isFusionCategory, e,
        hD⟩
  · rintro (⟨hC, h⟩ | ⟨D, _, _, _, _, _, _, _, G, _, _, hC, -, e, hD⟩)
    · exact .vec C hC h
    · exact .extension C D G hC e hD

end IsNilpotentFusionCategory

namespace IsCyclicallyNilpotentFusionCategory

theorem isFusionCategory {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (h : IsCyclicallyNilpotentFusionCategory k C) : IsFusionCategory k C := by
  cases h with
  | vec _ hC _ => exact hC
  | extension _ _ _ hC _ _ => exact hC

theorem iff_vec_or_fusion_extension (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] :
    IsCyclicallyNilpotentFusionCategory k C ↔
      (IsFusionCategory k C ∧ ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) ∨
        ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Abelian D) (_ : Linear k D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D)
          (_ : RigidCategory D) (G : Type) (_ : Group G) (_ : Finite G),
          IsCyclic G ∧ IsFusionCategory k C ∧ IsFusionCategory k D ∧
            Nonempty (Extension k C G D) ∧ IsCyclicallyNilpotentFusionCategory k D := by
  constructor
  · intro h
    cases h with
    | vec _ hC h => exact Or.inl ⟨hC, h⟩
    | extension _ D G hC e hD =>
      exact Or.inr ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, G, inferInstance, inferInstance, ‹IsCyclic G›, hC,
        hD.isFusionCategory, e, hD⟩
  · rintro (⟨hC, h⟩ | ⟨D, _, _, _, _, _, _, _, G, _, _, _, hC, -, e, hD⟩)
    · exact .vec C hC h
    · exact .extension C D G hC e hD

end IsCyclicallyNilpotentFusionCategory

namespace MonoidalCategory.Grading

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C]
  {G : Type*} [Group G] [Finite G] (γ : Grading C G)

theorem component_of_iso_biproduct_of_isZero {g : G} {X : C} {Y : G → C}
    (hY : ∀ h, γ.component h (Y h)) (i : X ≅ ⨁ Y) (hz : ∀ h, h ≠ g → IsZero (Y h)) :
    γ.component g X := by
  classical
  have := γ.isClosedUnderIsomorphisms g
  let j : ⨁ Y ≅ Y g :=
    { hom := biproduct.π Y g
      inv := biproduct.ι Y g
      hom_inv_id := by
        apply biproduct.hom_ext'
        intro h
        by_cases hh : h = g
        · subst hh
          rw [biproduct.ι_π_assoc, dif_pos rfl, eqToHom_refl, Category.id_comp,
            Category.comp_id]
        · exact (hz h hh).eq_of_src _ _
      inv_hom_id := biproduct.ι_π_self Y g }
  exact (γ.component g).prop_of_iso (i ≪≫ j).symm (hY g)

theorem component_of_forall_hom_to_eq_zero {g : G} {X : C}
    (H : ∀ h, h ≠ g → ∀ {Z : C}, γ.component h Z → ∀ f : Z ⟶ X, f = 0) :
    γ.component g X := by
  obtain ⟨Y, hY, ⟨i⟩⟩ := γ.exists_iso_biproduct X
  refine γ.component_of_iso_biproduct_of_isZero hY i fun h hh => ?_
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y h) = (biproduct.ι Y h ≫ i.inv) ≫ i.hom ≫ biproduct.π Y h := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
    _ = 0 := by rw [H h hh (hY h) (biproduct.ι Y h ≫ i.inv), zero_comp]

theorem component_of_forall_hom_from_eq_zero {g : G} {X : C}
    (H : ∀ h, h ≠ g → ∀ {Z : C}, γ.component h Z → ∀ f : X ⟶ Z, f = 0) :
    γ.component g X := by
  obtain ⟨Y, hY, ⟨i⟩⟩ := γ.exists_iso_biproduct X
  refine γ.component_of_iso_biproduct_of_isZero hY i fun h hh => ?_
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 (Y h) = (biproduct.ι Y h ≫ i.inv) ≫ i.hom ≫ biproduct.π Y h := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
    _ = 0 := by rw [H h hh (hY h) (i.hom ≫ biproduct.π Y h), comp_zero]

theorem component_of_isZero (g : G) {Z : C} (hZ : IsZero Z) : γ.component g Z :=
  γ.component_of_forall_hom_to_eq_zero fun _ _ _ _ _ => hZ.eq_of_tgt _ _

theorem containsZero (g : G) : (γ.component g).ContainsZero :=
  let ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  ⟨⟨Z, hZ, γ.component_of_isZero g hZ⟩⟩

theorem component_biproduct (g : G) {J : Type*} [Finite J] (f : J → C)
    (hf : ∀ j, γ.component g (f j)) : γ.component g (⨁ f) :=
  γ.component_of_forall_hom_to_eq_zero fun _ hh _ hZ _ =>
    biproduct.hom_ext _ _ fun j => by rw [zero_comp]; exact γ.hom_eq_zero hh hZ (hf j) _

theorem component_of_mono (g : G) {S X : C} (m : S ⟶ X) [Mono m] (hX : γ.component g X) :
    γ.component g S :=
  γ.component_of_forall_hom_to_eq_zero fun _ hh _ hZ _ =>
    zero_of_comp_mono m (γ.hom_eq_zero hh hZ hX _)

theorem component_of_epi (g : G) {X Q : C} (e : X ⟶ Q) [Epi e] (hX : γ.component g X) :
    γ.component g Q :=
  γ.component_of_forall_hom_from_eq_zero fun _ hh _ hZ _ =>
    zero_of_epi_comp e (γ.hom_eq_zero (Ne.symm hh) hX hZ _)

theorem component_of_isLimit (g : G) {J : Type*} [Category J] {F : J ⥤ C} {c : Cone F}
    (hc : IsLimit c) (hF : ∀ j, γ.component g (F.obj j)) : γ.component g c.pt :=
  γ.component_of_forall_hom_to_eq_zero fun _ hh _ hZ _ =>
    hc.hom_ext fun j => by rw [zero_comp]; exact γ.hom_eq_zero hh hZ (hF j) _

theorem component_of_isColimit (g : G) {J : Type*} [Category J] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit c) (hF : ∀ j, γ.component g (F.obj j)) : γ.component g c.pt :=
  γ.component_of_forall_hom_from_eq_zero fun _ hh _ hZ _ =>
    hc.hom_ext fun j => by rw [comp_zero]; exact γ.hom_eq_zero (Ne.symm hh) (hF j) hZ _

theorem exists_abelian (g : G) :
    ∃ A : Abelian (γ.component g).FullSubcategory,
      A.toPreadditive = (inferInstance : Preadditive (γ.component g).FullSubcategory) := by
  have hl : ∀ (J : Type) [SmallCategory J], (γ.component g).IsClosedUnderLimitsOfShape J :=
    fun _ _ => ⟨fun _ ⟨p⟩ => γ.component_of_isLimit g p.isLimit p.prop_diag_obj⟩
  have hc : ∀ (J : Type) [SmallCategory J], (γ.component g).IsClosedUnderColimitsOfShape J :=
    fun _ _ => ⟨fun _ ⟨p⟩ => γ.component_of_isColimit g p.isColimit p.prop_diag_obj⟩
  have := hl WalkingParallelPair
  have := hc WalkingParallelPair
  have : HasFiniteProducts (γ.component g).FullSubcategory :=
    ⟨fun n => by have := hl (Discrete (Fin n)); infer_instance⟩
  have : ∀ {X Y : (γ.component g).FullSubcategory} (f : X ⟶ Y),
      IsIso (Abelian.coimageImageComparison f) := fun f => by
    have e := Abelian.PreservesCoimageImageComparison.iso (γ.component g).ι f
    have : IsIso ((γ.component g).ι.map (Abelian.coimageImageComparison f)) :=
      (Arrow.isIso_iff_isIso_of_isIso e.hom).mpr inferInstance
    exact isIso_of_reflects_iso _ (γ.component g).ι
  exact ⟨Abelian.ofCoimageImageComparisonIsIso, rfl⟩

theorem unit_mem : γ.component 1 (𝟙_ C) := by
  obtain ⟨Y, hY, ⟨i⟩⟩ := γ.exists_iso_biproduct (𝟙_ C)
  refine γ.component_of_iso_biproduct_of_isZero hY i fun g hg => ?_
  obtain ⟨s, r, hsr⟩ : ∃ (s : Y g ⟶ 𝟙_ C) (r : 𝟙_ C ⟶ Y g), s ≫ r = 𝟙 _ :=
    ⟨biproduct.ι Y g ≫ i.inv, i.hom ≫ biproduct.π Y g, by
      rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]⟩
  have hsr' : ∀ {Z : C} (f : Y g ⟶ Z), s ≫ r ≫ f = f := fun f => by
    rw [← Category.assoc, hsr, Category.id_comp]
  have he : (λ_ (𝟙_ C)).inv ≫ ((r ≫ s) ⊗ₘ (r ≫ s)) ≫ (λ_ (𝟙_ C)).hom = r ≫ s := by
    rw [tensorHom_def]
    simp only [Category.assoc]
    rw [leftUnitor_naturality, unitors_inv_equal, ← rightUnitor_inv_naturality_assoc,
      ← unitors_inv_equal, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, hsr']
  have hab : (s ≫ (λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ r)) ≫ ((s ⊗ₘ s) ≫ (λ_ (𝟙_ C)).hom ≫ r) = 𝟙 _ := by
    calc _ = s ≫ ((λ_ (𝟙_ C)).inv ≫ ((r ≫ s) ⊗ₘ (r ≫ s)) ≫ (λ_ (𝟙_ C)).hom) ≫ r := by
          simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
      _ = 𝟙 _ := by rw [he]; simp only [Category.assoc, hsr', hsr]
  have hne : g ≠ g * g := fun h => hg (mul_left_cancel (h.symm.trans (mul_one g).symm))
  rw [IsZero.iff_id_eq_zero, ← hab,
    γ.hom_eq_zero hne (hY g) (γ.tensor_mem (hY g) (hY g)) (s ≫ (λ_ (𝟙_ C)).inv ≫ (r ⊗ₘ r)),
    zero_comp]

theorem unit_mem_of_simple [Simple (𝟙_ C)] : γ.component 1 (𝟙_ C) :=
  γ.unit_mem

theorem exists_equivalence_pi :
    ∃ F : (∀ g : G, (γ.component g).FullSubcategory) ⥤ C, F.IsEquivalence ∧
      ∀ Y, F.obj Y = ⨁ fun g => (Y g).obj := by
  classical
  let F : (∀ g : G, (γ.component g).FullSubcategory) ⥤ C :=
    { obj := fun Y => ⨁ fun g => (Y g).obj
      map := fun f => biproduct.map fun g => (f g).hom
      map_id := fun Y => biproduct.hom_ext _ _ fun j => by
        rw [biproduct.map_π, Category.id_comp]
        exact Category.comp_id _
      map_comp := fun f f' => biproduct.hom_ext _ _ fun j => by
        rw [biproduct.map_π, Category.assoc, biproduct.map_π, biproduct.map_π_assoc]
        rfl }
  have : F.Faithful := ⟨fun {Y Y'} f f' hff' => by
    funext g
    ext
    have := congrArg (fun φ => biproduct.ι (fun g => (Y g).obj) g ≫ φ ≫
      biproduct.π (fun g => (Y' g).obj) g) hff'
    simpa only [F, biproduct.map_π, biproduct.ι_π_self_assoc] using this⟩
  have : F.Full := ⟨fun {Y Y'} φ => ⟨fun h => ObjectProperty.homMk
      (biproduct.ι (fun g => (Y g).obj) h ≫ φ ≫ biproduct.π (fun g => (Y' g).obj) h), by
    apply biproduct.hom_ext'
    intro a
    apply biproduct.hom_ext
    intro b
    by_cases hab : a = b
    · subst hab
      simp only [F, Category.assoc, biproduct.map_π, ObjectProperty.homMk_hom,
        biproduct.ι_π_self_assoc]
    · simp only [F, Category.assoc, biproduct.map_π, ObjectProperty.homMk_hom,
        biproduct.ι_π_ne_assoc _ hab, zero_comp]
      exact (γ.hom_eq_zero hab (Y a).property (Y' b).property _).symm⟩⟩
  have : F.EssSurj := ⟨fun X => by
    obtain ⟨Y, hY, ⟨i⟩⟩ := γ.exists_iso_biproduct X
    exact ⟨fun g => ⟨Y g, hY g⟩, ⟨i.symm⟩⟩⟩
  exact ⟨F, { }, fun _ => rfl⟩

end MonoidalCategory.Grading

namespace HasIntegralSimpleDims

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

theorem frobeniusPerronDim_nonneg (X : C) : 0 ≤ frobeniusPerronDim k X :=
  Real.sSup_nonneg fun _ hr => hr.1

theorem exists_int_iff_exists_nat (X : C) :
    (∃ z : ℤ, frobeniusPerronDim k X = z) ↔ ∃ n : ℕ, frobeniusPerronDim k X = n := by
  constructor
  · rintro ⟨z, hz⟩
    have h0 : 0 ≤ z := by
      have := frobeniusPerronDim_nonneg k X
      rw [hz] at this
      exact_mod_cast this
    exact ⟨z.toNat, by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg h0).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; exact_mod_cast rfl⟩

theorem exists_nat_iff_exists_int (X : C) :
    (∃ n : ℕ, frobeniusPerronDim k X = n) ↔ ∃ z : ℤ, frobeniusPerronDim k X = z :=
  (exists_int_iff_exists_nat k X).symm

theorem iff_forall_exists_int :
    HasIntegralSimpleDims k C ↔ ∀ X : C, Simple X → ∃ z : ℤ, frobeniusPerronDim k X = z :=
  forall_congr' fun X => imp_congr_right fun _ => (exists_int_iff_exists_nat k X).symm

end HasIntegralSimpleDims

end CategoryTheory
