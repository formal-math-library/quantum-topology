/-
The non-semisimple TQFT needs the normalised modified trace.
-/
import Canon.Lemmas.DGGPR.AdmissibleDimension
import Canon.Lemmas.DGGPR.UnitColours
import Canon.Lemmas.DGGPR.VectSetting
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.Lyubashenko.Proofs.MappingClass.LegAlgebra

/-!
# No TQFT for a modified trace that is not normalised

The renormalised invariant scales with the modified trace, and a functor on cobordisms sends the
product of a surface with the circle to the dimension of a space.  So the non-semisimple TQFT
exists for the normalised trace and not for every nonzero one: vector spaces have none for half the
trace of linear maps.

## Main results

* `DGGPR.not_forall_exists_admissibleTQFT`
-/

open BordismB CategoryTheory MonoidalCategory CategoryTheory.VectCoend ModifiedTrace

noncomputable section

namespace DGGPR

/-- The identity of the unit is a two-sided integral of the unit. -/
theorem isTwoSidedIntegral_unit {C : Type*} [Category* C] [MonoidalCategory C] :
    TensorCat.IsTwoSidedIntegral (λ_ (𝟙_ C)).hom (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) := by
  constructor
  · simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  · simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, unitors_equal, Iso.inv_hom_id]

attribute [local instance] VectCoend.rigidV VectCoend.dualUnit

/-- The multiplication of the coend of vector spaces is that of the unit. -/
theorem isDualCoendMul_vect :
    TensorCat.IsDualCoendMul (𝟭 V) Lyubashenko.isDualCoend_vect (λ_ (𝟙_ V)).hom :=
  (TensorCat.isDualCoendMul_iff_LM _).2 fun L M =>
    (TensorCat.dualCoendBraidLM_comp_evaluation L M).symm.trans (Category.id_comp _).symm

/-- The multiples of the trace of linear maps are modified traces. -/
theorem isRightTrace_smul_vect (c : ℂ) : IsRightTrace (Iso.refl (𝟭 V)) (isProjective V)
    fun P : (isProjective V).FullSubcategory => c • fgModuleCatTrace ℂ P.obj :=
  ⟨fgModuleCat_isRibbon_refl ℂ, isIdeal_isProjective, fun _ _ f g =>
    congrArg (c * ·) (fgModuleCatTrace_comp_comm ℂ f g), fun _ _ _ f =>
      congrArg (c * ·) (fgModuleCat_trace_rightPartialTrace ℂ f).symm⟩

/-- **The theorem fails for an arbitrary nonzero modified trace.**  With any nonzero modified trace
in place of the normalised one `DGGPR.exists_admissibleTQFT` is false.  Take vector spaces, with
`Λ = 1` and `D = 1`, and half the trace of linear maps: the product of the sphere with the circle,
with three circles coloured by the unit, has the invariant `1/2`, but every functor sends it to the
dimension of the space of a sphere. -/
theorem not_forall_exists_admissibleTQFT :
    ¬ ∀ {k : Type} [Field k] [IsAlgClosed k] {C : Type 1} [Category.{0} C] [Preadditive C]
      [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [BraidedCategory C] [RigidCategory C] (_ : TensorCat.IsFiniteTensorCategory k C)
      (_ : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (_ : TensorCat.IsRibbon θ)
      (_ : TensorCat.IsDistinguishedInvertible (𝟙_ C))
      {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
      {w : F ⊗ F ⟶ 𝟙_ C} (_ : TensorCat.IsLeftCoendPairing F i w)
      (_ : TensorCat.IsNondegeneratePairing w) {m : F ⊗ F ⟶ F}
      (_ : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
      (_ : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
      (_ : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
      {Λ : 𝟙_ C ⟶ F} (_ : Λ ≠ 0) (_ : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
      (_ : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (_ : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
      (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (_ : t ≠ 0)
      (_ : ModifiedTrace.IsRightTrace θ (isProjective C) t) (D : k) (_ : D ^ 2 = dp * dm),
      ∃ (obj : DecoratedSurface C → FGModuleCat.{0} k)
        (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
          M.IsAdmissible → (obj S ⟶ obj T))
        (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
        (u : 𝟙_ (FGModuleCat.{0} k) ≅ obj DecoratedSurface.empty),
        IsAdmissibleTQFT obj map μ u ∧
        ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
            DecoratedSurface.empty) (hX : X.IsAdmissible),
          ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation,
            X.HasClosedGraph T ∧
            (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z : k,
              Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
            ∀ (V : C) (z : k),
              Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
                u.hom ≫ map X hX ≫ u.inv =
                  ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{0} k)) := by
  intro H
  have hP : Projective (𝟙_ V) := FGModuleCat.projective ℂ _
  have hF := Lyubashenko.isDualCoend_vect
  have h1 : 𝟙 (𝟙_ V) ≠ 0 := fun h =>
    Lyubashenko.not_isZero_unit_vect ((Limits.IsZero.iff_id_eq_zero _).2 h)
  have ht : (1 / 2 : ℂ) * fgModuleCatTrace ℂ (𝟙_ V) (𝟙 _) = 1 / 2 := by
    rw [fgModuleCatTrace_id, show Module.finrank ℂ (𝟙_ V) = 1 from Module.finrank_self ℂ,
      Nat.cast_one, mul_one]
  obtain ⟨obj, map, μ, u, hZ, hval⟩ := H isFiniteTensorCategory_vect simple_unit_vect
    (fgModuleCat_isRibbon_refl ℂ) isDistinguishedInvertible_vect hF isLeftCoendPairing_vect
    isNondegeneratePairing_vect isDualCoendMul_vect (ε := 𝟙 _) ⟨hF, fun _ => rfl⟩
    (θF := Iso.refl _) (fun X => (Category.comp_id _).trans
      ((congrArg (· ≫ ε_ (ᘁX : V) X) (id_whiskerRight X (ᘁX : V))).trans (Category.id_comp _)).symm)
    h1 isTwoSidedIntegral_unit (dp := 1) (dm := 1) (by simp) (by simp)
    (fun P => (1 / 2 : ℂ) • fgModuleCatTrace ℂ P.obj)
    (fun h => (by norm_num : (1 / 2 : ℂ) ≠ 0) (ht.symm.trans (congrArg (fun f => f (𝟙 _))
      (congrFun h ⟨𝟙_ V, hP⟩)))) (isRightTrace_smul_vect (1 / 2)) 1 (by norm_num)
  obtain ⟨X, hX, d, hconn, hw, hcol, hcoup, hd⟩ := hZ.exists_number_eq (𝟙_ V)
  obtain ⟨T, hT, hex, hall⟩ := hval X hX hconn
  obtain ⟨e, he, -, -⟩ := X.isAdmissible_iff.1 hX (Classical.arbitrary _)
    (Set.disjoint_right.2 fun _ ⟨y, _⟩ => isEmptyElim y)
  have hs : ∀ e ∈ T.strands, e.2.2.2 = 𝟙_ V := fun e he => hcol e ((congrArg Prod.fst hT).le he)
  have he' : e ∈ T.strands := (congrArg Prod.fst hT).ge he
  obtain ⟨z, hz⟩ := hex e he' (hs e he' ▸ hP)
  have hv := (hall _ z hz).symm.trans hd
  rw [div_one] at hz
  obtain ⟨hP', rfl⟩ :=
    Lyubashenko.eq_of_isRenormalizedValueAt_unit ((congrArg Prod.snd hT).trans hcoup) hs hz
  have h2 : (1 / 1 : ℂ) ^ X.weight * (1 / 2 * fgModuleCatTrace ℂ (𝟙_ V) (𝟙 _)) = d :=
    TensorCat.fgModuleCat_smul_id_unit_injective ℂ hv
  rw [ht, div_one, one_zpow, one_mul, div_eq_iff two_ne_zero] at h2
  have h3 : 1 = d * 2 := by exact_mod_cast h2
  omega

end DGGPR

end
