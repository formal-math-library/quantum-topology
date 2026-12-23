import Canon.AlgebraicTopology.CofibrationCategory.Stable
import Canon.AlgebraicTopology.CofibrationCategory.Stable.Sanity
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Shift.Localization

open CategoryTheory Limits HomotopicalAlgebra ZeroObject CochainComplex

namespace HT.Witnesses.AlgebraicTopology.CofibrationCategory.Stable

/-- Instance: the addition `fst + snd : ℤ × ℤ ⟶ ℤ` of abelian groups is a fold-map extension. -/
noncomputable def foldExtensionInt : FoldExtension (AddCommGrpCat.of ℤ) where
  mul := prod.fst + prod.snd
  wedge_comp_mul := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, add_zero]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc, Preadditive.comp_add, prod.lift_fst,
        prod.lift_snd, zero_add]

/-- Cochain complexes of abelian groups, `ℤ`-graded, unbounded. -/
abbrev Cx : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The weak equivalences of `Cx`: the quasi-isomorphisms. -/
instance weakEquivalencesQuasiIso : CategoryWithWeakEquivalences Cx :=
  ⟨HomologicalComplex.quasiIso _ _⟩

/-- The cofibrations of `Cx`: the monomorphisms (degreewise injections). -/
instance cofibrationsMono : CategoryWithCofibrations Cx :=
  ⟨MorphismProperty.monomorphisms _⟩

/-- In a short exact sequence of complexes with acyclic third term, the first map is a
quasi-isomorphism. -/
theorem quasiIso_f_of_acyclic {S : ShortComplex Cx} (hS : S.ShortExact) (h : S.X₃.Acyclic) :
    QuasiIso S.f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₁ (n - 1) n (by simp)).mono_g
      (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h (n - 1))).eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f
      (((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (h n)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cone inclusion `inr : K ⟶ mappingCone (𝟙 K)` is a monomorphism. -/
theorem mono_inr_id (K : Cx) : Mono (mappingCone.inr (𝟙 K)) :=
  HomologicalComplex.mono_of_mono_f _ fun p ↦
    mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) p)

/-- The projection `mappingCone (𝟙 K) ⊞ L ⟶ L` is a homotopy equivalence. -/
noncomputable def biprodSndHomotopyEquiv (K L : Cx) :
    HomotopyEquiv (mappingCone (𝟙 K) ⊞ L) L where
  hom := biprod.snd
  inv := biprod.inr
  homotopyHomInvId :=
    let h₁ := ((mappingCone.homotopyToZeroOfId K).compRight
      (biprod.inl : _ ⟶ mappingCone (𝟙 K) ⊞ L)).compLeft
        (biprod.fst : mappingCone (𝟙 K) ⊞ L ⟶ _)
    let h₂ := Homotopy.add h₁ (Homotopy.refl (biprod.snd ≫ biprod.inr))
    (Homotopy.ofEq (by simp)).trans (h₂.symm.trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := Homotopy.ofEq (by simp)

/-- Every complex is cofibrant: maps out of the zero complex are monomorphisms. -/
instance isCofibrantCx (X : Cx) : IsCofibrant X :=
  ⟨show Mono (initial.to X) from
    ⟨fun g h _ ↦ (initialIsInitial (C := Cx)).isZero.eq_of_tgt g h⟩⟩

/-- Complexes of abelian groups, with quasi-isomorphisms and monomorphisms, form a cofibration
category. -/
instance cofibrationCategoryCx : CofibrationCategory Cx where
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) _).IsMultiplicative
  twoOutOfThree :=
    inferInstanceAs (HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) _).HasTwoOutOfThreeProperty
  isMultiplicative_cofibrations :=
    inferInstanceAs (MorphismProperty.monomorphisms Cx).IsMultiplicative
  hasPushout _ _ _ _ _ _ := inferInstance
  cofibrations_inr {y x y' p i v u i'} sq _ _ _ hi := by
    have : Mono i := hi
    exact Abelian.mono_inr_of_isColimit _ _ sq.isColimit
  weakEquivalences_inr {y x y' p i v u i'} sq _ _ _ hi := by
    have : Mono i := hi.1
    have hq : QuasiIso i := hi.2
    have hm : Mono i' := Abelian.mono_inr_of_isColimit _ _ sq.isColimit
    have hS : (ShortComplex.mk _ _ (cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel i }
    have hA : (cokernel i).Acyclic := hS.acyclic_X₃ hq
    let q : p ⟶ cokernel i := sq.desc (cokernel.π i) 0 (by simp)
    have hq₁ : u ≫ q = cokernel.π i := sq.inl_desc _ _ _
    have hq₂ : i' ≫ q = 0 := sq.inr_desc _ _ _
    have hc : IsColimit (CokernelCofork.ofπ q hq₂) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun t ht ↦ cokernel.desc i (u ≫ t) (by rw [← Category.assoc, sq.w, Category.assoc,
          ht, comp_zero]))
        (fun t ht ↦ sq.hom_ext (by simp [reassoc_of% hq₁]) (by simp [reassoc_of% hq₂, ht]))
        (fun t ht m hm ↦ by
          apply coequalizer.hom_ext
          change cokernel.π i ≫ m = cokernel.π i ≫ _
          rw [cokernel.π_desc, ← hm, ← hq₁, Category.assoc])
    have hE : Epi q := epi_of_epi_fac hq₁
    have hS' : (ShortComplex.mk _ _ hq₂).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hc }
    exact quasiIso_f_of_acyclic hS' hA
  factorization {x y} f _ := by
    have := mono_inr_id x
    refine ⟨mappingCone (𝟙 x) ⊞ y, biprod.lift (mappingCone.inr (𝟙 x)) f, biprod.snd, ?_,
      (biprodSndHomotopyEquiv x y).quasiIso_hom, biprod.lift_snd _ _⟩
    exact mono_of_mono_fac (biprod.lift_fst _ _)

/-- The cone functor `K ↦ mappingCone (𝟙 K)` on cochain complexes. -/
noncomputable abbrev coneFunctor : Cx ⥤ Cx where
  obj K := mappingCone (𝟙 K)
  map {K L} f := mappingCone.map (𝟙 K) (𝟙 L) f f (by simp)
  map_id K := mappingCone.map_id _
  map_comp f g := mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- The cone inclusion `i_K = inr : K ⟶ mappingCone (𝟙 K)`. -/
noncomputable def coneInclusion : 𝟭 Cx ⟶ coneFunctor where
  app K := mappingCone.inr (𝟙 K)
  naturality {K L} f := by
    dsimp [coneFunctor, mappingCone.map]
    rw [mappingCone.inr_desc]

/-- The mapping cone of an identity is homotopy equivalent to the zero complex. -/
noncomputable def coneHomotopyEquivZero (K : Cx) :
    HomotopyEquiv (mappingCone (𝟙 K)) 0 where
  hom := 0
  inv := 0
  homotopyHomInvId :=
    (Homotopy.ofEq (by simp)).trans (mappingCone.homotopyToZeroOfId K).symm
  homotopyInvHomId := Homotopy.ofEq (Subsingleton.elim _ _)

/-- The cone functor on `Cx`: `Cone(K) = mappingCone (𝟙 K)`, `i_K` the inclusion of `K`. -/
noncomputable abbrev mappingConeId : ConeFunctor Cx where
  cone := coneFunctor
  ι := coneInclusion
  cofibrations_ι K := mono_inr_id K
  isWeaklyContractible_cone K := by
    change QuasiIso (0 : mappingCone (𝟙 K) ⟶ 0)
    rw [show (0 : mappingCone (𝟙 K) ⟶ 0) = (coneHomotopyEquivZero K).hom from
      Subsingleton.elim _ _]
    infer_instance

/-- The projection `δ : Cone(K) ⟶ K[1]` of the standard triangle. -/
noncomputable def coneδ (K : Cx) : mappingCone (𝟙 K) ⟶ K⟦(1 : ℤ)⟧ :=
  (mappingCone.triangle (𝟙 K)).mor₃

@[reassoc]
theorem inl_coneδ (K : Cx) (n : ℤ) :
    (mappingCone.inl (𝟙 K)).v (n + 1) n (by lia) ≫ (coneδ K).f n =
      -(K.shiftFunctorObjXIso 1 n (n + 1) rfl).inv :=
  mappingCone.inl_v_triangle_mor₃_f _ _ _ _

@[reassoc]
theorem inr_coneδ_f (K : Cx) (n : ℤ) : (mappingCone.inr (𝟙 K)).f n ≫ (coneδ K).f n = 0 :=
  mappingCone.inr_f_triangle_mor₃_f _ _

theorem inr_coneδ (K : Cx) : mappingCone.inr (𝟙 K) ≫ coneδ K = 0 :=
  mappingCone.inr_triangleδ _

/-- The section `K[1]ⁿ = Kⁿ⁺¹ ⟶ Cone(K)ⁿ` of the degree-`n` projection. -/
noncomputable def coneSec (K : Cx) (n : ℤ) :
    ((CategoryTheory.shiftFunctor Cx (1 : ℤ)).obj K).X n ⟶ (mappingCone (𝟙 K)).X n :=
  -((K.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ (mappingCone.inl (𝟙 K)).v (n + 1) n (by lia))

theorem coneSec_comp (K : Cx) (n : ℤ) : coneSec K n ≫ (coneδ K).f n = 𝟙 _ := by
  rw [coneSec, Preadditive.neg_comp, Category.assoc, inl_coneδ, Preadditive.comp_neg, neg_neg,
    Iso.hom_inv_id]

theorem cone_id_X (K : Cx) (n : ℤ) :
    (mappingCone.snd (𝟙 K)).v n n (add_zero n) ≫ (mappingCone.inr (𝟙 K)).f n +
      (coneδ K).f n ≫ coneSec K n = 𝟙 _ := by
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · rw [coneSec, Preadditive.comp_add, reassoc_of% inl_coneδ, Preadditive.neg_comp,
      Preadditive.comp_neg, neg_neg, Iso.inv_hom_id_assoc, mappingCone.inl_v_snd_v_assoc,
      zero_comp, zero_add, Category.comp_id]
  · rw [coneSec, Preadditive.comp_add, reassoc_of% inr_coneδ_f, zero_comp, add_zero,
      mappingCone.inr_f_snd_v_assoc, Category.comp_id]

/-- The sequence `K → Cone(K) → K[1]`. -/
noncomputable abbrev coneSES (K : Cx) : ShortComplex Cx :=
  ShortComplex.mk (mappingCone.inr (𝟙 K)) (coneδ K) (inr_coneδ K)

/-- In each degree, `K → Cone(K) → K[1]` is split. -/
noncomputable def coneSplitting (K : Cx) (n : ℤ) :
    ((coneSES K).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := (mappingCone.snd (𝟙 K)).v n n (add_zero n)
  s := coneSec K n
  f_r := mappingCone.inr_f_snd_v _ _
  s_g := coneSec_comp K n
  id := cone_id_X K n

/-- The sequence `K → Cone(K) → K[1]` is short exact. -/
theorem shortExact_cone (K : Cx) : (coneSES K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    fun n ↦ (coneSplitting K n).shortExact

/-- The map `Cone(K) ⟶ K[1]` is an epimorphism. -/
instance epi_coneδ (K : Cx) : Epi (coneδ K) :=
  (shortExact_cone K).epi_g

/-- `δ` is a cokernel of the cone inclusion. -/
noncomputable def coneδIsCokernel (K : Cx) :
    IsColimit (CokernelCofork.ofπ (coneδ K) (inr_coneδ K)) :=
  (shortExact_cone K).exact.gIsCokernel

theorem susp_hom_ext (K : Cx) {W : Cx} {a b : mappingConeId.suspension.obj K ⟶ W}
    (h : mappingConeId.toSuspension K ≫ a = mappingConeId.toSuspension K ≫ b) : a = b :=
  pushout.hom_ext h ((isZero_zero _).eq_of_src _ _)

theorem toSuspension_map {K L : Cx} (f : K ⟶ L) :
    mappingConeId.toSuspension K ≫ mappingConeId.suspension.map f =
      coneFunctor.map f ≫ mappingConeId.toSuspension L :=
  pushout.inl_desc _ _ _

/-- The comparison `Σ K = Cone(K)/K ⟶ K[1]`. -/
noncomputable def suspToShift (K : Cx) : mappingConeId.suspension.obj K ⟶ K⟦(1 : ℤ)⟧ :=
  pushout.desc (coneδ K) 0 (by
    change mappingCone.inr (𝟙 K) ≫ _ = _
    rw [inr_coneδ, zero_comp])

theorem toSuspension_suspToShift (K : Cx) :
    mappingConeId.toSuspension K ≫ suspToShift K = coneδ K :=
  pushout.inl_desc _ _ _

/-- The inverse comparison `K[1] ⟶ Σ K`. -/
noncomputable def shiftToSusp (K : Cx) : K⟦(1 : ℤ)⟧ ⟶ mappingConeId.suspension.obj K :=
  (coneδIsCokernel K).desc (CokernelCofork.ofπ (mappingConeId.toSuspension K)
    (pushout.condition.trans (zero_comp (X := K) (Y := 0))))

theorem coneδ_shiftToSusp (K : Cx) :
    coneδ K ≫ shiftToSusp K = mappingConeId.toSuspension K :=
  (coneδIsCokernel K).fac _ WalkingParallelPair.one

/-- `Σ K ≅ K[1]`. -/
noncomputable def suspIsoShiftObj (K : Cx) : mappingConeId.suspension.obj K ≅ K⟦(1 : ℤ)⟧ where
  hom := suspToShift K
  inv := shiftToSusp K
  hom_inv_id := susp_hom_ext K (by
    rw [Category.comp_id, ← Category.assoc, toSuspension_suspToShift, coneδ_shiftToSusp])
  inv_hom_id := by
    rw [← cancel_epi (coneδ K), Category.comp_id, ← Category.assoc, coneδ_shiftToSusp,
      toSuspension_suspToShift]

/-- The suspension functor of `mappingConeId` is isomorphic to the shift `[1]`. -/
noncomputable def suspIsoShift :
    mappingConeId.suspension ≅ CategoryTheory.shiftFunctor Cx (1 : ℤ) :=
  NatIso.ofComponents suspIsoShiftObj fun {K L} f ↦ susp_hom_ext K (by
    change _ ≫ _ ≫ suspToShift L = _ ≫ suspToShift K ≫ _
    rw [reassoc_of% toSuspension_map, toSuspension_suspToShift,
      reassoc_of% toSuspension_suspToShift]
    exact ((mappingCone.triangleMap (𝟙 K) (𝟙 L) f f (by simp)).comm₃).symm)

/-- `Σ` preserves quasi-isomorphisms. -/
theorem suspension_map_quasiIso ⦃X Y : Cx⦄ (f : X ⟶ Y) :
    weakEquivalences Cx f → weakEquivalences Cx (mappingConeId.suspension.map f) := by
  intro hf
  have : QuasiIso f := hf
  change QuasiIso _
  exact quasiIso_of_arrow_mk_iso (f⟦(1 : ℤ)⟧') _
    (Arrow.isoOfNatIso suspIsoShift (Arrow.mk f)).symm

instance : (weakEquivalences Cx).IsCompatibleWithShift ℤ :=
  inferInstanceAs ((HomologicalComplex.quasiIso (ModuleCat.{0} ℤ)
    (ComplexShape.up ℤ)).IsCompatibleWithShift ℤ)

/-- On `Ho(C) = D(ℤ)`, the suspension is the localized shift `[1]`. -/
noncomputable def hoSuspensionIsoShift :
    mappingConeId.hoSuspension suspension_map_quasiIso ≅
    CategoryTheory.shiftFunctor (HoCat Cx) (1 : ℤ) :=
  (Localization.whiskeringLeftFunctor' (weakEquivalences Cx).Q (weakEquivalences Cx)
      (HoCat Cx)).preimageIso
    (eqToIso (Localization.Construction.fac _ _) ≪≫
      Functor.isoWhiskerRight suspIsoShift (weakEquivalences Cx).Q ≪≫
      (weakEquivalences Cx).Q.commShiftIso (1 : ℤ))

/-- Instance: cochain complexes of abelian groups (quasi-isomorphisms, monomorphisms) with the
mapping cone of the identity are stable: `Σ` is the shift of the derived category `D(ℤ)`. -/
theorem isStable_mappingConeId : mappingConeId.IsStable where
  map_weakEquivalences := suspension_map_quasiIso
  isEquivalence_hoSuspension := Functor.isEquivalence_of_iso hoSuspensionIsoShift.symm

end HT.Witnesses.AlgebraicTopology.CofibrationCategory.Stable

