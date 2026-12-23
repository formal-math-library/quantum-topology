import Canon.CobordismSingularities.Proofs.Excision.BandPushDeformation
import Canon.CobordismSingularities.Structured.Proofs.Excision.UniformCollar

/-!
# Pushing structured configurations with one collar width out of the band

For a configuration whose top collar has one width `c` over the box the push fitted to the width
takes everything beyond half the width out of the band.  Done fully it gives a band; a band is
deformed to this one by sliding its classes down the collar while it is pushed.  So forgetting
the band is a weak equivalence on configurations with one width.

## Main definitions

* `CobordismSingularities.Structured.Excision.bandUniformSub X`: bands with one collar width.

## Main results

* `CobordismSingularities.Structured.Excision.isExcisionClass_bandUniformSub`: a class.
* `CobordismSingularities.Structured.Excision.isWeakEquivalence_forget_uniform`: forgetting the
  band with one width is a weak equivalence at every level.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord)
open CobordismLow.DimensionOne (pullField)
open CobordismSingularities.Excision (IsExcisionClass IsRestrictionClosed forgetWeight anyWeight
  widthPush shift_widthPush shift_widthPush_eq_zero pushProfile pushProfile_eq_one)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow MonoidalCategory
open CartesianMonoidalCategory (fst snd)

variable {n k : ℕ} {X : ConfigShape n (k + 1)}

/-- **One width is kept.** A move of the top radial fixing a neighbourhood of zero of one width
keeps the top collar with one width. -/
theorem HasCollarWidth.pushField {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ) {c : ℝ}
    (hc : HasCollarWidth σ c) {h : CobordismSingularities.Excision.RadialMove
      (Canon.TopologicalSimplex a.len)} {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ (r : ℝ) s, |r| ≤ δ → h.shift (r, s) = 0) :
    HasCollarWidth (Excision.pushField σ h) (min c δ) := fun β _ hz hzi hzc ↦
  hσ.collar_pushField β (c := c) hδ (fun r hr ↦ hfix r _ hr)
    (fun z' ht hi hz' ↦ hc β z' (ht ▸ hz) hi hz') hzi hzc

/-- A full amount fitted to a width is a full push. -/
theorem isFullPush_widthPush {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} {c : ℝ} (hc : 0 < c)
    (hσ : HasCollarWidth σ c) {τ : C(Canon.TopologicalSimplex a.len, unitInterval)}
    (hτ : ∀ s, τ s = 1) : IsFullPush σ (widthPush τ hc).radial c where
  pos := hc
  width := hσ
  lt_toFun s r hr := by
    have h := pushProfile_eq_one (u := c⁻¹ * r) (by
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith)
    show 1 < r + (τ s : ℝ) * pushProfile (c⁻¹ * r)
    rw [h, hτ]
    simp
    linarith
  le_toFun s r hr := (widthPush _ hc).le_toFun s hr

variable (X) in
/-- The configurations with the band and one collar width. -/
def bandUniformSub : Local.Sub (fieldBord (bandType X)) :=
  Local.Sub.inter (bandedSub X) (anyWeight (ℝ × TopDatum X) (uniformCollarSub X))

variable (X) in
/-- Forgetting the band keeps one width. -/
theorem mapsInto_forget_bandUniformSub :
    Local.Sub.MapsInto (forgetWeight (configType X) (ℝ × TopDatum X)) (bandUniformSub X)
      (uniformCollarSub X) :=
  fun _ h ↦ h.2

variable (X) in
/-- **The bands with one width form a class for excision.** -/
theorem isExcisionClass_bandUniformSub (hW : HasGluedSmoothWalls X) (hX : HasGluedCollarWalls X) :
    IsExcisionClass (bandUniformSub X) :=
  IsExcisionClass.of_glued
    (IsGlued.inter (isGlued_bandedSub X hX) (isGlued_anyWeight _
      (IsGlued.inter (isGlued_configSub X hW) (isGlued_collarWidthSub X))))
    (IsRestrictionClosed.inter (isRestrictionClosed_bandedSub X) (isRestrictionClosed_anyWeight _
      (IsRestrictionClosed.inter (isRestrictionClosed_configSub X)
        (isRestrictionClosed_collarWidthSub X))))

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
  let ⟨c₀, hc₀, h⟩ := hz.2
  ⟨IsConfig.pushField hk hz.1 _, min c₀ (c / 4), lt_min hc₀ (by positivity),
    HasCollarWidth.pushField hz.1 h (by positivity)
      fun (_ : ℝ) s hr ↦ shift_widthPush τ hc hr s⟩

/-- A banded simplex slid to an amount and pushed as much, fitted to a width. -/
abbrev slidePushSimplex {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (bandType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    ((fieldBord (bandType X)).obj d).obj L :=
  pushBand (slideBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) τ c)
    (widthPush τ hc).radial

/-- Slid and pushed banded simplices commute with the maps of parameters. -/
theorem slidePushSimplex_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : ((fieldBord (bandType X)).obj d).obj L)
    (τ : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) {c : ℝ} (hc : 0 < c) :
    slidePushSimplex (((fieldBord (bandType X)).obj d).map f x)
        (τ.comp (Canon.TopologicalSimplex.map f.unop)) hc =
      ((fieldBord (bandType X)).obj d).map f (slidePushSimplex x τ hc) := by
  have e : ∀ σ : ((fieldBord (bandType X)).obj d).obj L,
      ((fieldBord (bandType X)).obj d).map f σ = pullField
        (a := L'.unop) (b := L.unop) (Canon.TopologicalSimplex.map f.unop) σ :=
    fun σ ↦ ((Stage.fieldPullbacks (bandType X)).pull_map f.unop σ).symm
  rw [e x, e (slidePushSimplex x τ hc)]
  refine ((pullField_pushBand (slideBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _)
    τ c) (widthPush τ hc).radial (Canon.TopologicalSimplex.map f.unop)).trans ?_).symm
  exact (congrArg (fun y : StructuredFamily (fieldStructure (bandType X)) _ _ _ ↦
    pushBand y ((widthPush τ hc).radial.pull (Canon.TopologicalSimplex.map f.unop)))
    (pullField_slideBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) τ c
      (Canon.TopologicalSimplex.map f.unop))).trans rfl

/-- **Forgetting the band on configurations with one width.** It is a weak equivalence at every
level. -/
theorem isWeakEquivalence_forget_uniform (hk : k + 1 ≤ n) (hW : HasGluedSmoothWalls X)
    (hX : HasGluedCollarWalls X) (d : Local.Index n) :
    Canon.IsWeakEquivalence ((Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      _ _ (mapsInto_forget_bandUniformSub X)).app d) := by
  have : SSet.KanComplex ((bandUniformSub X).toDiagram.obj d) :=
    (isExcisionClass_bandUniformSub X hW hX).kanComplex d
  have : SSet.KanComplex ((uniformCollarSub X).toDiagram.obj d) :=
    (isExcisionClass_uniformCollarSub X hW).kanComplex d
  let F := ((Local.Sub.restrictMap (forgetWeight (configType X) (ℝ × TopDatum X))
      _ _ (mapsInto_forget_bandUniformSub X)).app d :
    ((bandUniformSub X).set d : SSet.{0}) ⟶ ((uniformCollarSub X).set d : SSet.{0}))
  refine Canon.isWeakEquivalence_of_deformed_lifts F (fst _ _) (fst _ _) rfl rfl rfl
    fun l σ τ hστ ↦ ?_
  let z₀ := SSet.yonedaEquiv τ
  obtain ⟨hz, c₀, hc₀, hw₀⟩ := z₀.2
  let c := min c₀ 1
  have hc : 0 < c := lt_min hc₀ one_pos
  let z : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l⦌ := z₀.1
  have hw : HasCollarWidth z c := hw₀.mono (min_le_left _ _)
  let one : C(Canon.TopologicalSimplex l, unitInterval) := ContinuousMap.const _ 1
  let x : ((fieldBord (bandType X)).obj d) _⦋l⦌ := pushLift z (widthPush one hc).radial c
  have hx : (bandUniformSub X).Mem x :=
    ⟨(isFullPush_widthPush hc hw fun _ ↦ rfl).isBand_pushLift hz hk,
      mem_pushSimplex hk z₀.2 one hc⟩
  have hτ : ∀ {M : SimplexCategoryᵒᵖ} (g : (Δ[l] : SSet.{0}).obj M),
      (τ.app M g).1 =
        ((fieldBord (configType X)).obj d).map (SSet.stdSimplex.objEquiv g).op z₀.1 := fun g ↦ by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  have hσ : ∀ {M : SimplexCategoryᵒᵖ} (g : (∂Δ[l] : SSet.{0}).obj M),
      ((forgetWeight (configType X) (ℝ × TopDatum X)).app d).app M (σ.app M g).1 =
        (τ.app M g.1).1 := fun {M} g ↦
    congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hστ M) g :)
  -- the faces have the width
  have hface : ∀ {M : SimplexCategoryᵒᵖ} (g : (∂Δ[l] : SSet.{0}).obj M),
      forgetBand ((σ.app M g).1 : StructuredFamily (fieldStructure (bandType X)) _ _ M.unop) =
        pullField (a := M.unop) (b := ⦋l⦌)
          (Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv g.1)) z := fun {M} g ↦
    ((hσ g).trans (hτ g.1)).trans
      ((Stage.fieldPullbacks (configType X)).pull_map (SSet.stdSimplex.objEquiv g.1) z₀.1).symm
  have hwidth : ∀ {M : SimplexCategoryᵒᵖ} (g : (∂Δ[l] : SSet.{0}).obj M),
      HasCollarWidth (forgetBand
        ((σ.app M g).1 : StructuredFamily (fieldStructure (bandType X)) _ _ M.unop)) c :=
    fun g ↦ (hface g).symm ▸
      hw.of_restriction (CobordismSingularities.Excision.isPartRestriction_pullField z _)
  let L : Δ[l] ⟶ ((bandUniformSub X).set d : SSet.{0}) := SSet.yonedaEquiv.symm ⟨x, hx⟩
  let G : Δ[l] ⊗ Δ[1] ⟶ ((uniformCollarSub X).set d : SSet.{0}) :=
    { app := fun M ↦ ↾fun w ↦ ⟨pushSimplex (τ.app M w.1).1 (edgeParam w.2) hc,
        mem_pushSimplex hk (τ.app M w.1).2 _ hc⟩
      naturality := fun M M' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext <| by
        show pushSimplex (τ.app M' ((Δ[l] : SSet.{0}).map f w.1)).1
          (edgeParam ((Δ[1] : SSet.{0}).map f w.2)) hc = _
        rw [edgeParam_map, congrArg Subtype.val (NatTrans.naturality_apply τ f w.1)]
        exact pushSimplex_map f _ _ hc }
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ((bandUniformSub X).set d : SSet.{0}) :=
    { app := fun M ↦ ↾fun w ↦ ⟨slidePushSimplex (σ.app M w.1).1 (edgeParam w.2) hc,
        ((σ.app M w.1).2.1.slideBand (σ.app M w.1).2.2.1 hk (hwidth w.1) hc (min_le_right _ _)
          (edgeParam w.2).continuous).pushBand fun s _ hr ↦ (widthPush _ hc).le_toFun s hr,
        mem_pushSimplex hk (σ.app M w.1).2.2 _ hc⟩
      naturality := fun M M' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext <| by
        show slidePushSimplex (σ.app M' ((∂Δ[l] : SSet.{0}).map f w.1)).1
          (edgeParam ((Δ[1] : SSet.{0}).map f w.2)) hc = _
        rw [edgeParam_map, congrArg Subtype.val (NatTrans.naturality_apply σ f w.1)]
        exact slidePushSimplex_map f _ _ hc }
  have hone : ∀ {Y : SSet.{0}} {M : SimplexCategoryᵒᵖ} (g : Y.obj M),
      edgeParam ((SSet.ι₁ : Y ⟶ _).app M g).2 = ContinuousMap.const _ 1 := fun g ↦
    ContinuousMap.ext fun s ↦ Subtype.ext (edgeParam_ι₁ g s)
  have hL : ∀ {M : SimplexCategoryᵒᵖ} (g : (Δ[l] : SSet.{0}).obj M),
      ((forgetWeight (configType X) (ℝ × TopDatum X)).app d).app M (L.app M g).1 =
        pushSimplex (τ.app M g).1 (ContinuousMap.const _ 1) hc := fun {M} g ↦ by
    rw [hτ g]
    refine Eq.trans ?_ (pushSimplex_map (SSet.stdSimplex.objEquiv g).op z₀.1
      (ContinuousMap.const _ 1) hc).symm
    exact (NatTrans.naturality_apply ((forgetWeight (configType X) (ℝ × TopDatum X)).app d)
      (SSet.stdSimplex.objEquiv g).op x).trans (congrArg _ rfl)
  refine ⟨L, G, S, ?_, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    show slidePushSimplex (σ.app M g).1 _ hc = (σ.app M g).1
    have h₀ : ∀ s, edgeParam ((SSet.ι₀ : (∂Δ[l] : SSet.{0}) ⟶ _).app M g).2 s = 0 :=
      fun s ↦ Subtype.ext (edgeParam_ι₀ g s)
    exact (congrArg (fun y : StructuredFamily (fieldStructure (bandType X)) _ _ M.unop ↦
      pushBand y (widthPush _ hc).radial) (IsBand.slideBand_eq_self (σ.app M g).2.1 h₀)).trans
      (IsBand.pushBand_eq_self (σ.app M g).2.1 fun q ↦ shift_widthPush_eq_zero _ hc h₀ q)
  · refine SSet.hom_ext fun M ↦ ConcreteCategory.hom_ext _ _ fun g ↦ Subtype.ext ?_
    show slidePushSimplex (σ.app M g).1
      (edgeParam ((SSet.ι₁ : (∂Δ[l] : SSet.{0}) ⟶ _).app M g).2) hc = (L.app M g.1).1
    rw [hone g]
    refine (IsBand.pushBand_slideBand (σ.app M g).2.1 (σ.app M g).2.2.1 hk
      (isFullPush_widthPush hc (hwidth g) fun _ ↦ rfl) fun _ ↦ rfl).trans ?_
    rw [hface g]
    exact ((pullField_pushLift z (widthPush one hc).radial c _).symm.trans
      ((Stage.fieldPullbacks (bandType X)).pull_map (SSet.stdSimplex.objEquiv g.1) x) :)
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

end CobordismSingularities.Structured.Excision
