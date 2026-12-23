import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.ClassicalLanglands.Coherent.Chow.Existence
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# The inclusion of the affine disc for a curve

A proper map to an integral scheme whose local rings are valuation rings, from an integral scheme,
which is an isomorphism over a non-empty open, is an isomorphism. So by Chow's lemma a smooth
proper connected curve over an algebraically closed field has projective chart data, and the
affine disc around a tuple of its points maps to the curve times the test scheme.

## Main results

* `AlgebraicGeometry.isIso_of_isProper_of_valuationRing`
* `AlgebraicGeometry.IsSmoothProjectiveCurve.nonempty_projectiveChartData`
* `ClassicalLanglands.exists_isDiscInclusion_of_curve`
-/

universe u v

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

/-- A proper map to an integral scheme whose local rings are valuation rings, from an integral
scheme, which is an isomorphism over a non-empty open, is an isomorphism. -/
theorem isIso_of_isProper_of_valuationRing {Z Z' : Scheme.{u}} [IsIntegral Z] [IsIntegral Z']
    (hZ : ∀ z : Z, ValuationRing (Z.presheaf.stalk z)) (π : Z' ⟶ Z) [IsProper π] (U : Z.Opens)
    [Nonempty U.toScheme] [IsIso (π ∣_ U)] : IsIso π := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U.toScheme)
  have hUne : (U : Set Z).Nonempty := ⟨_, u₀.2⟩
  have hη : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).2 (by simpa using hUne)
  let g : U.toScheme ⟶ Z' := inv (π ∣_ U) ≫ (π ⁻¹ᵁ U).ι
  have hg : g ≫ π = U.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let i₁ : Spec (Z.presheaf.stalk (genericPoint Z)) ⟶ Z' := U.fromSpecStalkOfMem _ hη ≫ g
  -- a section near every point
  have hloc : ∀ z : Z, ∃ (W : Z.Opens), z ∈ W ∧ ∃ σ : W.toScheme ⟶ Z', σ ≫ π = W.ι := by
    intro z
    have := hZ z
    have w : CommSq i₁ (Spec.map (CommRingCat.ofHom
        (algebraMap (Z.presheaf.stalk z) Z.functionField))) π (Z.fromSpecStalk z) := ⟨by
      rw [Category.assoc, hg, Scheme.Opens.fromSpecStalkOfMem_ι]
      exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes z)).symm⟩
    have hval : ValuativeCriterion π := by
      have h : IsProper π := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1
    let sq : ValuativeCommSq π :=
      { R := Z.presheaf.stalk z
        commRing := inferInstance
        domain := (inferInstance : IsDomain (Z.presheaf.stalk z))
        valuationRing := hZ z
        K := Z.functionField
        i₁ := i₁
        i₂ := Z.fromSpecStalk z
        commSq := w }
    obtain ⟨⟨hlift⟩⟩ := hval.existence sq
    obtain ⟨W, hzW, σ, -, hσ⟩ := spread_out_of_isGermInjective' (𝟙 Z) π
      (show Spec (Z.presheaf.stalk z) ⟶ Z' from hlift.l)
      (hlift.fac_right.trans (Category.comp_id _).symm)
    exact ⟨W, hzW, σ, hσ.trans (Category.comp_id _)⟩
  choose W hzW σ hσ using hloc
  have hW : ⨆ z, W z = ⊤ := eq_top_iff.2 fun z _ => Opens.mem_iSup.2 ⟨z, hzW z⟩
  -- two sections on a dense open agree
  have hsec : ∀ {V : Scheme.{u}} [IsReduced V] (ι : V ⟶ Z) [IsOpenImmersion ι] (a b : V ⟶ Z'),
      a ≫ π = ι → b ≫ π = ι → a = b := by
    intro V _ ι _ a b ha hb
    have hdom : IsDominant (ι ⁻¹ᵁ U).ι := by
      refine ⟨?_⟩
      rw [DenseRange, Scheme.Opens.range_ι]
      exact (U.isOpen.dense hUne).preimage ι.isOpenEmbedding.isOpenMap
    refine ext_of_isDominant_of_isSeparated π (ha.trans hb.symm) (ι ⁻¹ᵁ U).ι ?_
    have key : ∀ c : V ⟶ Z', c ≫ π = ι → (ι ⁻¹ᵁ U).ι ≫ c = (ι ∣_ U) ≫ g := by
      intro c hc
      have hle : (ι ⁻¹ᵁ U) ≤ c ⁻¹ᵁ (π ⁻¹ᵁ U) := by
        intro x hx
        show π (c x) ∈ U
        rw [← Scheme.Hom.comp_apply, hc]
        exact hx
      have e : c.resLE (π ⁻¹ᵁ U) (ι ⁻¹ᵁ U) hle ≫ (π ∣_ U) = ι ∣_ U := by
        rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
          Scheme.Hom.resLE_comp_ι_assoc, hc]
      rw [← e, Category.assoc, IsIso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
    rw [key a ha, key b hb]
  let 𝒰 := Z.openCoverOfIsOpenCover W hW
  have : ∀ z, IsReduced (W z).toScheme := fun z => isReduced_of_isOpenImmersion (W z).ι
  let s : Z ⟶ Z' := 𝒰.glueMorphisms σ fun a b => by
    have : IsReduced (pullback (W a).ι (W b).ι) :=
      isReduced_of_isOpenImmersion (pullback.fst (W a).ι (W b).ι ≫ (W a).ι)
    refine hsec (pullback.fst (W a).ι (W b).ι ≫ (W a).ι) _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hσ a))
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hσ b))).trans
        pullback.condition.symm
  have hs : s ≫ π = 𝟙 Z := 𝒰.hom_ext _ _ fun z => by
    rw [Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ π) (𝒰.ι_glueMorphisms σ _ z)).trans (hσ z))
  refine ⟨s, ?_, hs⟩
  have hdense : IsDominant (π ⁻¹ᵁ U).ι := by
    refine ⟨?_⟩
    rw [DenseRange, Scheme.Opens.range_ι]
    refine (π ⁻¹ᵁ U).isOpen.dense ⟨(π ⁻¹ᵁ U).ι ((inv (π ∣_ U)) u₀), ?_⟩
    exact ((inv (π ∣_ U)) u₀).2
  refine ext_of_isDominant_of_isSeparated π ?_ (π ⁻¹ᵁ U).ι ?_
  · rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  · rw [Category.comp_id, ← morphismRestrict_ι_assoc]
    have : U.ι ≫ s = g := hsec U.ι _ _ (by rw [Category.assoc, hs, Category.comp_id]) hg
    rw [this, IsIso.hom_inv_id_assoc]

/-- A smooth proper connected curve over an algebraically closed field has projective chart
data. -/
theorem IsSmoothProjectiveCurve.nonempty_projectiveChartData {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] :
    Nonempty (ProjectiveChartData f) := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := f)
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connected f
  obtain ⟨Q, t, Z', π, h, U, ⟨D⟩, -, hU, hZ', hπ, -, hiso, hcomp, -, -, hclosed⟩ :=
    exists_chow f (fun Q t => Nonempty (ProjectiveChartData t))
      (fun n => ⟨projectiveSpaceChartData n k⟩) fun Q R q r ⟨D⟩ ⟨E⟩ => ⟨D.prod E⟩
  have := hclosed inferInstance
  have : IsIso π := by
    refine isIso_of_isProper_of_valuationRing (fun z => ?_) π U
    rcases ClassicalLanglands.CurveBridge.eq_genericPoint_or_isClosed f z with rfl | hz
    · exact inferInstanceAs (ValuationRing X.functionField)
    · have := ClassicalLanglands.CurveBridge.isDomain_stalk f z
      have := ClassicalLanglands.CurveBridge.isDiscreteValuationRing_stalk f hz
      infer_instance
  have : IsClosedImmersion (inv π ≫ h) := inferInstance
  exact ⟨(show (inv π ≫ h) ≫ t = f by rw [Category.assoc, ← hcomp, IsIso.inv_hom_id_assoc]) ▸
    D.ofIsClosedImmersion (inv π ≫ h)⟩

end AlgebraicGeometry

open AlgebraicGeometry

namespace ClassicalLanglands

/-- For a curve the inclusion of the affine disc exists over every affine test scheme. -/
theorem exists_isDiscInclusion_of_curve {k : Type u} [Field k] [IsAlgClosed k]
    {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [IsAffine S.left]
    {ι : Type v} [Fintype ι] (x : ι → (S ⟶ X)) : ∃ i, IsDiscInclusion x i := by
  obtain ⟨D⟩ := IsSmoothProjectiveCurve.nonempty_projectiveChartData X.hom
  exact exists_isDiscInclusion (D.baseChange S.hom) x

end ClassicalLanglands
