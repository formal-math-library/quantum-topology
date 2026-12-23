import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Wall.Proofs.Collar.Cover
import Canon.CobordismSingularities.Proofs.Excision.ConfigPush
import Canon.CobordismSingularities.Proofs.Excision.UniformCollar
import Canon.CobordismSingularities.Proofs.Excision.BandClass
import Canon.CobordismSingularities.Proofs.Excision.BandPush

/-!
# Pushing the top radial of configurations with one collar width

For a configuration whose top collar has one width `c` over the box the push of scale `1 / c`
takes everything from half the width on to `1` or further and keeps a top collar of one width.

## Main definitions

* `CobordismSingularities.Excision.widthPush τ c`: the push by an amount, fitted to a width.

## Main results

* `CobordismSingularities.Excision.hasUniformBand_pushField`: one width is kept.
* `CobordismSingularities.Excision.isExcisionClass_uniformCollarSub`: configurations with one
  width form a class for excision.
* `CobordismSingularities.Excision.isWeakEquivalence_forget_bandUniformSub`: forgetting the band
  is a weak equivalence, given natural bands of fully pushed configurations.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)
open CobordismLow.DimensionOne (pullField)
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow MonoidalCategory
open CartesianMonoidalCategory (fst snd)

variable {P : Type} [TopologicalSpace P] (τ : C(P, unitInterval)) {c : ℝ} (hc : 0 < c)

/-- The push by an amount, fitted to a width: what is below a quarter of the width stays, what is
beyond half of it goes to `1` or further at the full amount. -/
def widthPush : Push P where
  amount := ⟨fun s ↦ (τ s : ℝ), continuous_subtype_val.comp τ.continuous⟩
  scale := ContinuousMap.const _ c⁻¹
  amount_mem s := (τ s).2
  scale_nonneg _ := (inv_pos.2 hc).le

/-- Below a quarter of the width nothing moves. -/
theorem shift_widthPush {r : ℝ} (hr : |r| ≤ c / 4) (s : P) :
    (widthPush τ hc).radial.shift (r, s) = 0 := by
  show (τ s : ℝ) * pushProfile (c⁻¹ * r) = 0
  rw [pushProfile_eq_zero, mul_zero]
  rw [abs_mul, abs_inv, abs_of_pos hc, ← div_eq_inv_mul, div_le_iff₀ hc]
  linarith

/-- Without an amount nothing moves. -/
theorem shift_widthPush_eq_zero (hτ : ∀ s, τ s = 0) (q : ℝ × P) :
    (widthPush τ hc).radial.shift q = 0 := by
  show (τ q.2 : ℝ) * _ = 0
  simp [hτ]

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **One width is kept.** A move of the top radial fixing a neighbourhood of zero of one width
keeps the top collar with one width. -/
theorem hasUniformBand_pushField {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hσ : IsConfig σ) (hband : HasUniformBand (collarBand (Fin.last k)) σ)
    {h : RadialMove (Canon.TopologicalSimplex a.len)} {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ (r : ℝ) s, |r| ≤ δ → h.shift (r, s) = 0) :
    HasUniformBand (collarBand (Fin.last k)) (pushField σ h) := by
  obtain ⟨c, hc, hcσ⟩ := hband
  refine ⟨min c δ, lt_min hc hδ, fun q hq β w hw hwc ↦ ?_⟩
  rw [mem_strata_atParam, mem_coneSet_atParam]
  refine hσ.collar_pushField β (c := c) hδ (z := (((w.1, q.1), q.2), w.2))
    (fun r hr ↦ hfix r _ hr)
    (fun z' ht hi hz ↦ ?_) hw ?_
  · have h' := hcσ q hq β (z'.1.1.1, z'.2) hi (by simpa [radialCoord] using hz)
    rw [mem_strata_atParam, mem_coneSet_atParam] at h'
    have e : z' = (((z'.1.1.1, q.1), q.2), z'.2) :=
      Prod.ext (Prod.ext (Prod.ext rfl (congrArg Prod.fst ht :)) (congrArg Prod.snd ht :)) rfl
    rw [e]
    exact h'
  · simpa [radialCoord] using hwc

/-- **The configurations with one collar width form a class for excision.** Over finitely many
closed parts of the parameters the least width is one. -/
theorem isExcisionClass_uniformCollarSub : IsExcisionClass (uniformCollarSub X) where
  pull u _ h := ⟨(isExcisionClass_configSub X).pull u h.1,
    let ⟨c, hc, hcσ⟩ := h.2
    ⟨c, hc, fun q hq ↦ hcσ (q.1, u q.2) hq⟩⟩
  trim := isTrimClosed_uniformCollarSub X
  insert h hσ := ⟨(isExcisionClass_configSub X).insert h hσ.1,
    hσ.2.restrict (fun h t w ↦ collarBand_restrict h _ t w) (isPartRestriction_insertFam h)⟩
  local_parameter {d l} x h := by
    refine ⟨isLocalInParameter_configSub X x fun s ↦
      let ⟨O, hO, hs, hu⟩ := h s; ⟨O, hO, hs, fun u hr ↦ (hu u hr).1⟩, ?_⟩
    choose O hO hs hu using h
    choose ε h₀ h₁ hsub using fun s ↦ Local.exists_shrinkTo_subset s ((hO s).mem_nhds (hs s))
    have hwidth := fun s ↦ (hu s (Local.shrinkTo s (ε s) (h₀ s).le (h₁ s)) (hsub s)).2
    choose c hc hband using hwidth
    obtain ⟨T, hT⟩ := (isCompact_univ (X := Canon.TopologicalSimplex l)).elim_nhds_subcover
      (fun s ↦ range (Local.shrinkTo s (ε s) (h₀ s).le (h₁ s)))
      (fun s _ ↦ (CobordismProgram.Collar.range_shrinkTo_mem_nhds s (h₀ s) (h₁ s)).1)
    refine ⟨T.inf' ?_ c, (Finset.lt_inf'_iff _).2 fun s _ ↦ hc s, fun q hq ↦ ?_⟩
    · obtain ⟨s, hs, -⟩ := mem_iUnion₂.1 (hT.2 (mem_univ (stdSimplex.vertex 0)))
      exact ⟨s, hs⟩
    obtain ⟨s, hs, w, hw⟩ := mem_iUnion₂.1 (hT.2 (mem_univ q.2))
    rw [← hw]
    refine collarBand_mono _ _ _ _ _ (Finset.inf'_le c hs) (hband s (q.1, w) ?_)
    exact (hw ▸ hq : (q.1, Local.shrinkTo s (ε s) (h₀ s).le (h₁ s) w) ∈
      (StructuredFamily.family
        (x : StructuredFamily (fieldStructure (configType X)) _ _ _)).intervals.box)
  horn {d l} ρ x h := by
    classical
    refine ⟨(isExcisionClass_configSub X).horn ρ x fun s ↦
      let ⟨j, hj, ht⟩ := h s; ⟨j, hj.1, ht⟩, ?_⟩
    have hex : ∀ j : Fin (l + 2), ∃ c, 0 < c ∧
        ((uniformCollarSub X).Mem
            (((fieldBord (configType X)).obj d).map (SimplexCategory.δ j).op x) →
          ∀ q : (Fin n → ℝ) × Canon.TopologicalSimplex l,
            (q.1, Canon.TopologicalSimplex.map (SimplexCategory.δ j) q.2) ∈
              (StructuredFamily.family
                (x : StructuredFamily (fieldStructure (configType X)) _ _ _)).intervals.box →
            collarBand (Fin.last k)
              (atParam (x : StructuredFamily (fieldStructure (configType X)) _ _ _)
                (Canon.TopologicalSimplex.map (SimplexCategory.δ j) q.2)) q.1 c) := fun j ↦ by
      by_cases hj : (uniformCollarSub X).Mem
          (((fieldBord (configType X)).obj d).map (SimplexCategory.δ j).op x)
      · rw [← (Stage.fieldPullbacks (configType X)).pull_map] at hj
        obtain ⟨c, hc, hb⟩ := hj.2
        exact ⟨c, hc, fun _ q hq ↦ hb q hq⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hj⟩
    choose c hc hband using hex
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c, (Finset.lt_inf'_iff _).2 fun j _ ↦ hc j,
      fun q hq ↦ ?_⟩
    obtain ⟨j, hj, t, ht⟩ := h q.2
    show collarBand _ (atParam (x : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l + 1⦌)
      (ρ q.2)) _ _
    rw [ht]
    refine collarBand_mono _ _ _ _ _ (Finset.inf'_le c (Finset.mem_univ j)) (hband j hj (q.1, t) ?_)
    show ((q.1, _) : (Fin n → ℝ) × Canon.TopologicalSimplex (l + 1)) ∈ _
    rw [← ht]
    exact hq

/-- The configurations with the band and one collar width. -/
def bandUniformSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (memberSub (isMemberInvariant_isBand X))
    (anyWeight (BandWeight X) (uniformCollarSub X))

/-- Forgetting the band keeps one width. -/
theorem mapsInto_forget_bandUniformSub :
    Local.Sub.MapsInto (forgetWeight (configType X) (BandWeight X)) (bandUniformSub (X := X))
      (uniformCollarSub X) :=
  fun _ h ↦ h.2

/-- A simplex fitted to a width and pushed to an amount. -/
abbrev pushSimplex {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((fieldBord (configType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    ((fieldBord (configType X)).obj d).obj L :=
  pushField (z : StructuredFamily (fieldStructure (configType X)) _ _ _) (widthPush τ hc).radial

/-- Fitted pushes commute with the maps of parameters. -/
theorem pushSimplex_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : ((fieldBord (configType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    pushSimplex (((fieldBord (configType X)).obj d).map f z)
        (τ.comp (Canon.TopologicalSimplex.map f.unop)) hc =
      ((fieldBord (configType X)).obj d).map f (pushSimplex z τ hc) := by
  have e : ∀ σ : ((fieldBord (configType X)).obj d).obj L,
      ((fieldBord (configType X)).obj d).map f σ = pullField
        (a := L'.unop) (b := L.unop) (Canon.TopologicalSimplex.map f.unop) σ :=
    fun σ ↦ ((Stage.fieldPullbacks (configType X)).pull_map f.unop σ).symm
  rw [e z, e (pushSimplex z τ hc)]
  exact (pullField_pushField (z : StructuredFamily (fieldStructure (configType X)) _ _ _)
    (widthPush τ hc).radial (Canon.TopologicalSimplex.map f.unop)).symm

/-- Fitted pushes keep one width. -/
theorem mem_pushSimplex (hk : k + 1 ≤ n) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (configType X)).obj d).obj L} (hz : (uniformCollarSub X).Mem z)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    (uniformCollarSub X).Mem (pushSimplex z τ hc) :=
  ⟨IsConfig.pushField hk hz.1 _, hasUniformBand_pushField hz.1 hz.2 (δ := c / 4) (by positivity)
    fun (_ : ℝ) s hr ↦ shift_widthPush τ hc hr s⟩

/-- A banded simplex pushed to an amount fitted to a width. -/
abbrev pushBandSimplex {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (bandType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    ((fieldBord (bandType X)).obj d).obj L :=
  pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) (widthPush τ hc).radial

/-- Fitted pushes of banded simplices commute with the maps of parameters. -/
theorem pushBandSimplex_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : ((fieldBord (bandType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    pushBandSimplex (((fieldBord (bandType X)).obj d).map f x)
        (τ.comp (Canon.TopologicalSimplex.map f.unop)) hc =
      ((fieldBord (bandType X)).obj d).map f (pushBandSimplex x τ hc) := by
  have e : ∀ σ : ((fieldBord (bandType X)).obj d).obj L,
      ((fieldBord (bandType X)).obj d).map f σ = pullField
        (a := L'.unop) (b := L.unop) (Canon.TopologicalSimplex.map f.unop) σ :=
    fun σ ↦ ((Stage.fieldPullbacks (bandType X)).pull_map f.unop σ).symm
  rw [e x, e (pushBandSimplex x τ hc)]
  exact (pullField_pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _)
    (widthPush τ hc).radial (Canon.TopologicalSimplex.map f.unop)).symm

/-- Fitted pushes keep band and width. -/
theorem mem_pushBandSimplex (hk : k + 1 ≤ n) {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x : ((fieldBord (bandType X)).obj d).obj L} (hx : (bandUniformSub (X := X)).Mem x)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    (bandUniformSub (X := X)).Mem (pushBandSimplex x τ hc) := by
  refine ⟨mem_memberSub.2 fun s ↦ ?_, mem_pushSimplex hk hx.2 τ hc⟩
  have e := pullField_pushBand (b := ⦋0⦌)
    (x : StructuredFamily (fieldStructure (bandType X)) _ _ _)
    (widthPush τ hc).radial (ContinuousMap.const _ s)
  refine (congrArg IsBand e).mpr (IsBand.pushBand (mem_memberSub.1 hx.1 s) fun t r hr ↦ ?_)
  exact (widthPush τ hc).le_toFun s hr

/-- Without a shift a family whose members have the fixed band is unchanged. -/
theorem pushBand_eq_self_of_isBand {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {x : StructuredFamily (fieldStructure (bandType X)) m K a} (hx : ∀ s, IsBand (atParam x s))
    {h : RadialMove (Canon.TopologicalSimplex a.len)} (h₀ : ∀ q, h.shift q = 0) :
    pushBand x h = x :=
  CobordismProgram.Collar.eq_of_atParam_eq fun s ↦
    (pullField_pushBand x h _).trans ((hx s).pushBand_eq_self fun q ↦ h₀ (q.1, s))

/-- **Forgetting the band on configurations with one width.** It is a weak equivalence at every
level when a configuration fully pushed by its width has a band which the pushed banded faces
have too. -/
theorem isWeakEquivalence_forget_bandUniformSub (hk : k + 1 ≤ n) (d : Local.Index n)
    (hlift : ∀ {l : ℕ} (z : ((fieldBord (configType X)).obj d) _⦋l⦌),
      (uniformCollarSub X).Mem z → ∃ c, ∃ hc : 0 < c, ∃ x, (bandUniformSub (X := X)).Mem x ∧
        ((forgetWeight (configType X) (BandWeight X)).app d).app (op ⦋l⦌) x =
          pushSimplex z (ContinuousMap.const _ 1) hc ∧
        ∀ {L : SimplexCategoryᵒᵖ} (f : op ⦋l⦌ ⟶ L) (y : ((fieldBord (bandType X)).obj d).obj L),
          (bandUniformSub (X := X)).Mem y →
          ((forgetWeight (configType X) (BandWeight X)).app d).app L y =
            ((fieldBord (configType X)).obj d).map f z →
          pushBandSimplex y (ContinuousMap.const _ 1) hc =
            ((fieldBord (bandType X)).obj d).map f x) :
    Canon.IsWeakEquivalence ((Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      _ _ (mapsInto_forget_bandUniformSub (X := X))).app d) := by
  have : SSet.KanComplex ((bandUniformSub (X := X)).toDiagram.obj d) :=
    (isExcisionClass_bandInter X isExcisionClass_uniformCollarSub).kanComplex d
  have : SSet.KanComplex ((uniformCollarSub X).toDiagram.obj d) :=
    (isExcisionClass_uniformCollarSub (X := X)).kanComplex d
  let F := ((Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      _ _ (mapsInto_forget_bandUniformSub (X := X))).app d :
    ((bandUniformSub (X := X)).set d : SSet.{0}) ⟶ ((uniformCollarSub X).set d : SSet.{0}))
  refine Canon.isWeakEquivalence_of_deformed_lifts F (fst _ _) (fst _ _) rfl rfl rfl
    fun l σ τ hστ ↦ ?_
  let z₀ := SSet.yonedaEquiv τ
  obtain ⟨c, hc, x, hx, hxz, huniq⟩ := hlift z₀.1 z₀.2
  have hτ : ∀ {M : SimplexCategoryᵒᵖ} (g : (Δ[l] : SSet.{0}).obj M),
      (τ.app M g).1 =
        ((fieldBord (configType X)).obj d).map (SSet.stdSimplex.objEquiv g).op z₀.1 := fun g ↦ by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have hσ : ∀ {M : SimplexCategoryᵒᵖ} (g : (∂Δ[l] : SSet.{0}).obj M),
      ((forgetWeight (configType X) (BandWeight X)).app d).app M (σ.app M g).1 =
        (τ.app M g.1).1 := fun {M} g ↦
    congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hστ M) g :)
  let L : Δ[l] ⟶ ((bandUniformSub (X := X)).set d : SSet.{0}) := SSet.yonedaEquiv.symm ⟨x, hx⟩
  let G : Δ[l] ⊗ Δ[1] ⟶ ((uniformCollarSub X).set d : SSet.{0}) :=
    { app := fun M ↦ ↾fun w ↦ ⟨pushSimplex (τ.app M w.1).1 (edgeParam w.2) hc,
        mem_pushSimplex hk (τ.app M w.1).2 _ hc⟩
      naturality := fun M M' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext <| by
        show pushSimplex (τ.app M' ((Δ[l] : SSet.{0}).map f w.1)).1
          (edgeParam ((Δ[1] : SSet.{0}).map f w.2)) hc = _
        rw [edgeParam_map, congrArg Subtype.val (NatTrans.naturality_apply τ f w.1)]
        exact pushSimplex_map f _ _ hc }
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ((bandUniformSub (X := X)).set d : SSet.{0}) :=
    { app := fun M ↦ ↾fun w ↦ ⟨pushBandSimplex (σ.app M w.1).1 (edgeParam w.2) hc,
        mem_pushBandSimplex hk (σ.app M w.1).2 _ hc⟩
      naturality := fun M M' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext <| by
        show pushBandSimplex (σ.app M' ((∂Δ[l] : SSet.{0}).map f w.1)).1
          (edgeParam ((Δ[1] : SSet.{0}).map f w.2)) hc = _
        rw [edgeParam_map, congrArg Subtype.val (NatTrans.naturality_apply σ f w.1)]
        exact pushBandSimplex_map f _ _ hc }
  have hone : ∀ {Y : SSet.{0}} {M : SimplexCategoryᵒᵖ} (g : Y.obj M),
      edgeParam ((SSet.ι₁ : Y ⟶ _).app M g).2 = ContinuousMap.const _ 1 := fun g ↦
    ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁ g s)
  have hL : ∀ {M : SimplexCategoryᵒᵖ} (g : (Δ[l] : SSet.{0}).obj M),
      ((forgetWeight (configType X) (BandWeight X)).app d).app M (L.app M g).1 =
        pushSimplex (τ.app M g).1 (ContinuousMap.const _ 1) hc := fun {M} g ↦ by
    rw [hτ g]
    refine Eq.trans ?_ (pushSimplex_map (SSet.stdSimplex.objEquiv g).op z₀.1
      (ContinuousMap.const _ 1) hc).symm
    exact (NatTrans.naturality_apply ((forgetWeight (configType X) (BandWeight X)).app d)
      (SSet.stdSimplex.objEquiv g).op x).trans (congrArg _ hxz)
  refine ⟨L, G, S, ?_, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    exact pushBand_eq_self_of_isBand (mem_memberSub.1 (σ.app M g).2.1)
      (fun q ↦ shift_widthPush_eq_zero _ hc (fun s ↦ Subtype.ext (edgeParam_ι₀ g s)) q)
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    show pushBandSimplex (σ.app M g).1
      (edgeParam ((SSet.ι₁ : (∂Δ[l] : SSet.{0}) ⟶ _).app M g).2) hc = (L.app M g.1).1
    rw [hone g]
    exact huniq (SSet.stdSimplex.objEquiv g.1).op _ (σ.app M g).2 ((hσ g).trans (hτ g.1))
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    exact pushField_eq_self _ _ fun q ↦
      shift_widthPush_eq_zero _ hc (fun s ↦ Subtype.ext (edgeParam_ι₀ g s)) q
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    show pushSimplex (τ.app M g).1
      (edgeParam ((SSet.ι₁ : (Δ[l] : SSet.{0}) ⟶ _).app M g).2) hc = _
    rw [hone g]
    exact (hL g).symm
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext ?_
    show pushSimplex (τ.app M w.1.1).1 (edgeParam w.2) hc = _
    rw [← hσ w.1]
    rfl

end CobordismSingularities.Excision
