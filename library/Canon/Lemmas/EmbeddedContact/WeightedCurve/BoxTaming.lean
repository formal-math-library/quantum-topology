/-
The two-forms of a contact form in holomorphic coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TamingForm
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence

/-!
# Taming forms in coordinates

Let `α` be a one-form on a three-manifold `M` and `g`, `f` functions on `ℝ × M`. The two-form
`g ds ∧ α + f dα` has coordinates in a box, which depend continuously on the point; for a convergent
sequence of structures they converge locally uniformly. The integral of the two-form over the pieces
of a current is an integral over the part of the current in the box, if `g` and `f` vanish outside.

## Main definitions

* `EmbeddedContact.boxTaming`: the two-form in coordinates.

## Main results

* `EmbeddedContact.IsBox.tendstoLocallyUniformlyOn_boxTaming`: convergence of the two-forms.
* `EmbeddedContact.IsTiledCurrent.pieceIntegral_tamingDensity_eq`: integrals over the pieces.
-/

open scoped Manifold ContDiff Topology
open Complex Filter Metric Set FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

/-- Two-forms converge if their values do. -/
theorem tendsto_twoForm {ι : Type*} {l : Filter ι} {f : ι → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ u v, Tendsto (fun i => f i ![u, v]) l (𝓝 (T ![u, v]))) : Tendsto f l (𝓝 T) := by
  let e := Module.finBasis ℝ (ℂ × ℂ)
  let L : ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (Fin _ × Fin _ → ℝ) :=
    { toFun := fun T k => T ![e k.1, e k.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun T hT => ?_
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      (Module.Basis.ext_alternating e fun v _ => ?_)
    refine (congrArg T ?_).trans (congrFun hT (v 0, v 1))
    ext i : 1
    fin_cases i <;> rfl
  have : FiniteDimensional ℝ ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) := .of_injective L hL
  exact (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hL)).isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun k => h _ _)

/-- The two-form `a ds ∧ β + b γ` on the images of vectors of `ℂ × ℂ`. -/
def lineForm (a b : ℝ) (β : Space [⋀^Fin 1]→L[ℝ] ℝ) (γ : Space [⋀^Fin 2]→L[ℝ] ℝ)
    (D : ℂ × ℂ →L[ℝ] ℝ × Space) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  a • Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (ℂ × ℂ) ℝ (0 : Fin 1) (.fst ℝ ℝ Space ∘L D))
    (β.compContinuousLinearMap (.snd ℝ ℝ Space ∘L D)) +
  b • γ.compContinuousLinearMap (.snd ℝ ℝ Space ∘L D)

theorem lineForm_apply (a b : ℝ) (β : Space [⋀^Fin 1]→L[ℝ] ℝ) (γ : Space [⋀^Fin 2]→L[ℝ] ℝ)
    (D : ℂ × ℂ →L[ℝ] ℝ × Space) (u v : ℂ × ℂ) : lineForm a b β γ D ![u, v] =
      a * ((D u).1 * β (fun _ => (D v).2) - (D v).1 * β fun _ => (D u).2) +
        b * γ ![(D u).2, (D v).2] := by
  refine congrArg₂ (a * · + b * ·) ((ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one
    (ContinuousLinearMap.mul ℝ ℝ) _ _ u v).trans ?_) (congrArg γ ?_)
  · refine congrArg₂ (· - ·) (congrArg ((D u).1 * β ·) ?_) (congrArg ((D v).1 * β ·) ?_) <;>
    · ext i : 1
      fin_cases i
      rfl
  · ext i : 1
    fin_cases i <;> rfl

theorem continuous_lineForm : Continuous fun x : ℝ × ℝ × (Space [⋀^Fin 1]→L[ℝ] ℝ) ×
    (Space [⋀^Fin 2]→L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℝ × Space) =>
      lineForm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_twoForm fun u v => ?_
  simp only [lineForm_apply]
  exact Continuous.tendsto (by fun_prop) x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {W : Set (ℂ × ℂ)} {p : ℂ × ℂ}

private theorem formInChart_extChartAt {k : ℕ} {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Space) :
    Manifold.formInChartB (𝓡 3) x₀ η (extChartAt (𝓡 3) x₀ x) v =
      η x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i) := by
  have h1 (y : M) (h : y = x) : η y (fun i => tangentCoordChange (𝓡 3) x₀ y y (v i)) =
      η x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i) := by
    subst h
    rfl
  exact h1 _ ((extChartAt (𝓡 3) x₀).left_inv hx)

/-- The forms in a chart. -/
theorem IsBox.eventually_lineForm_eq (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W) :
    ∀ᶠ q in 𝓝 p, ∀ (a b : ℝ) (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ),
      lineForm a b (η (Φ q).2) (θ (Φ q).2) (boxDeriv Φ q) =
        lineForm a b (Manifold.formInChartB (𝓡 3) (Φ p).2 η (extChartAt (𝓡 3) (Φ p).2 (Φ q).2))
          (Manifold.formInChartB (𝓡 3) (Φ p).2 θ (extChartAt (𝓡 3) (Φ p).2 (Φ q).2))
          (fderiv ℝ (fun q => ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)) q) := by
  filter_upwards [hW.mem_nhds hp, (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).snd.continuousAt
    (extChartAt_source_mem_nhds (I := 𝓡 3) (Φ p).2)] with q hq hqs a b η θ
  have h5 := fderiv_extChartAt_eq ((h.contMDiffOn.contMDiffAt
    (hW.mem_nhds hq)).mdifferentiableAt (by simp)) hqs
  have h6 (v : ℂ × ℂ) : lineChange (Φ p).2 (Φ q).2 (Φ q).2
      (fderiv ℝ (fun q => ((Φ q).1, extChartAt (𝓡 3) (Φ p).2 (Φ q).2)) q v) = boxDeriv Φ q v := by
    rw [h5]
    exact DFunLike.congr_fun (lineChange_comp (mem_extChartAt_source _) hqs) _
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [hv]
  refine (lineForm_apply ..).trans (Eq.trans ?_ (lineForm_apply ..).symm)
  rw [← h6, ← h6]
  refine congrArg₂ (· + ·) (congrArg (a * ·) (congrArg₂ (· - ·) (congrArg (_ * ·) ?_)
    (congrArg (_ * ·) ?_))) ?_
  · exact (formInChart_extChartAt hqs η _).symm
  · exact (formInChart_extChartAt hqs η _).symm
  · refine congrArg (b * ·) ((formInChart_extChartAt hqs θ _).trans (congrArg (θ (Φ q).2) ?_)).symm
    funext i
    fin_cases i <;> rfl

/-- Convergence in coordinates from convergence in charts. -/
theorem IsBox.tendsto_lineForm (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W) {ι : Type*}
    {l : Filter ι} {q : ι → ℂ × ℂ} (hq : Tendsto q l (𝓝 p)) {a b : ι → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    {η : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {θ : ι → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    {η₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {θ₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : Tendsto (fun i => Manifold.formInChartB (𝓡 3) (Φ p).2 (η i)
      (extChartAt (𝓡 3) (Φ p).2 (Φ (q i)).2)) l
        (𝓝 (Manifold.formInChartB (𝓡 3) (Φ p).2 η₀ (extChartAt (𝓡 3) (Φ p).2 (Φ p).2))))
    (hθ : Tendsto (fun i => Manifold.formInChartB (𝓡 3) (Φ p).2 (θ i)
      (extChartAt (𝓡 3) (Φ p).2 (Φ (q i)).2)) l
        (𝓝 (Manifold.formInChartB (𝓡 3) (Φ p).2 θ₀ (extChartAt (𝓡 3) (Φ p).2 (Φ p).2)))) :
    Tendsto (fun i => lineForm (a i) (b i) (η i (Φ (q i)).2) (θ i (Φ (q i)).2) (boxDeriv Φ (q i))) l
      (𝓝 (lineForm a₀ b₀ (η₀ (Φ p).2) (θ₀ (Φ p).2) (boxDeriv Φ p))) := by
  have h1 := h.eventually_lineForm_eq hW hp
  obtain ⟨h2, -⟩ := contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))
  have h3 := (h2.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp hq
  have h4 := (continuous_lineForm.tendsto _).comp
    (ha.prodMk_nhds (hb.prodMk_nhds (hη.prodMk_nhds (hθ.prodMk_nhds h3))))
  refine (h4.congr' ?_).trans_eq (congrArg 𝓝 (h1.self_of_nhds a₀ b₀ η₀ θ₀).symm)
  filter_upwards [hq.eventually h1] with i hi
  exact (hi _ _ _ _).symm

/-- The two-form `g ds ∧ α + f dα` in the coordinates `Φ`. -/
def boxTaming (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (g f : ℝ × M → ℝ)
    (Φ : ℂ × ℂ → ℝ × M) (q : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  lineForm (g (Φ q)) (f (Φ q)) (α (Φ q).2) (Manifold.extDeriv (𝓡 3) α (Φ q).2) (boxDeriv Φ q)

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g f : ℝ × M → ℝ}

theorem boxTaming_apply (q u v : ℂ × ℂ) : boxTaming α g f Φ q ![u, v] =
    tamingForm α (g (Φ q)) (f (Φ q)) (Φ q).2 (boxDeriv Φ q u) (boxDeriv Φ q v) :=
  lineForm_apply ..

theorem IsBox.tendsto_extChartAt (h : IsBox X W Φ J) (hW : IsOpen W) (hp : p ∈ W) :
    Tendsto (fun q => extChartAt (𝓡 3) (Φ p).2 (Φ q).2) (𝓝 p)
      (𝓝 (extChartAt (𝓡 3) (Φ p).2 (Φ p).2)) :=
  (contDiffAt_chart (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp))).1.continuousAt.snd

theorem IsBox.continuousOn_boxTaming (h : IsBox X W Φ J) (hW : IsOpen W)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hg : Continuous g) (hf : Continuous f) :
    ContinuousOn (boxTaming α g f Φ) W := by
  intro p hp
  have h1 := (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).continuousAt
  have h2 := (isOpen_extChartAt_target (I := 𝓡 3) (Φ p).2).mem_nhds (mem_extChartAt_target _)
  exact (h.tendsto_lineForm hW hp tendsto_id (hg.continuousAt.comp h1) (hf.continuousAt.comp h1)
    (η := fun _ => α) (θ := fun _ => Manifold.extDeriv (𝓡 3) α)
    (((hα _).continuousOn.continuousAt h2).tendsto.comp (h.tendsto_extChartAt hW hp))
    (((hα.extDeriv _).continuousOn.continuousAt h2).tendsto.comp
      (h.tendsto_extChartAt hW hp))).mono_left nhdsWithin_le_nhds

/-- **The forms in coordinates** converge for a convergent sequence of structures. -/
theorem IsBox.tendstoLocallyUniformlyOn_boxTaming (h : IsBox X W Φ J) (hW : IsOpen W)
    (hα : Manifold.IsSmoothForm (𝓡 3) α) (hg : Continuous g) (hf : Continuous f)
    {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} (hlim : TendstoStructure α X α' X') :
    TendstoLocallyUniformlyOn (fun n => boxTaming (α' n) g f Φ) (boxTaming α g f Φ) atTop W := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun p hp => ?_
  rw [hW.nhdsWithin_eq hp]
  have h1 := (h.contMDiffOn.contMDiffAt (hW.mem_nhds hp)).continuousAt
  have h2 := (isOpen_extChartAt_target (I := 𝓡 3) (Φ p).2).mem_nhds (mem_extChartAt_target _)
  have h3 {E : Type} [NormedAddCommGroup E] {F : ℕ → Space → E} {F₀ : Space → E}
      (hF : TendstoLocallyUniformlyOn F F₀ atTop (extChartAt (𝓡 3) (Φ p).2).target)
      (hf : ContinuousOn F₀ (extChartAt (𝓡 3) (Φ p).2).target) :
      Tendsto (fun i : ℕ × ℂ × ℂ => F i.1 (extChartAt (𝓡 3) (Φ p).2 (Φ i.2).2)) (atTop ×ˢ 𝓝 p)
        (𝓝 (F₀ (extChartAt (𝓡 3) (Φ p).2 (Φ p).2))) := by
    have h4 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hF _ (mem_extChartAt_target _)
    rw [(isOpen_extChartAt_target _).nhdsWithin_eq (mem_extChartAt_target _)] at h4
    exact (((hf.continuousAt h2).tendsto.comp (h.tendsto_extChartAt hW hp)).comp
      tendsto_snd).congr_uniformity (h4.comp (tendsto_id.prodMap (h.tendsto_extChartAt hW hp)))
  have h4 : Tendsto (fun i : ℕ × ℂ × ℂ => boxTaming (α' i.1) g f Φ i.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (boxTaming α g f Φ p)) :=
    h.tendsto_lineForm hW hp tendsto_snd ((hg.continuousAt.comp h1).tendsto.comp tendsto_snd)
      ((hf.continuousAt.comp h1).tendsto.comp tendsto_snd) (η := fun i => α' i.1)
      (θ := fun i => Manifold.extDeriv (𝓡 3) (α' i.1))
      (h3 (hlim.tendsto_form _) (hα _).continuousOn)
      (h3 (hlim.tendsto_extDeriv _) (hα.extDeriv _).continuousOn)
  have h5 := ((h.continuousOn_boxTaming hW hα hg hf).continuousAt (hW.mem_nhds hp)).tendsto.comp
    (tendsto_snd (f := atTop (α := ℕ)))
  exact (h5.prodMk_nhds h4).mono_right (nhds_le_uniformity _)

section Pieces

open MeasureTheory

variable {m₁ m₂ : Set M →₀ ℕ} {S : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ}
  {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M} {K : ℝ}

/-- Densities with compact support on the pieces of a current are measurable. -/
theorem IsTiledCurrent.aestronglyMeasurable_tamingDensity
    (ht : IsTiledCurrent d A φ α X m₁ m₂ S c) (hg : Continuous g) (hf : Continuous f)
    (hgs : HasCompactSupport g) (j : Fin N) : AEStronglyMeasurable (tamingDensity α g f (φ j))
      (MeasureTheory.volume.restrict (A j)) := by
  obtain ⟨R, hR⟩ := hgs.isCompact.exists_bound_of_continuousOn (f := Prod.fst)
    continuous_fst.continuousOn
  obtain ⟨f₁, a, b, κ, hf₁, ha, hb, hκ, -, hf₁R⟩ := exists_weight one_pos R
  obtain ⟨U, -, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
  have hc {k : ℝ × M → ℝ} (hk : Continuous k) :
      AEMeasurable (fun ζ => k (φ j ζ)) (MeasureTheory.volume.restrict (A j)) :=
    (hk.comp_continuousOn (hφ.1.continuousOn.mono hAU)).aemeasurable (ht.measurableSet j)
  have h1 := ((ht.pieceIntegral_eq f₁ a b hf₁ ha hb).1 j).aestronglyMeasurable.aemeasurable
  have h2 := ((ht.pieceIntegral_eq 1 1 1 contDiff_const (.of_forall fun _ => rfl)
    (.of_forall fun _ => rfl)).1 j).aestronglyMeasurable.aemeasurable
  have h3 := hc ((hf₁.continuous_deriv (by simp)).comp continuous_fst)
  have h4 := (((hc hg).div h3).mul (h1.sub ((hc (hf₁.continuous.comp continuous_fst)).mul h2))).add
    ((hc hf).mul h2)
  refine (h4.congr (.of_forall fun ζ => ?_)).aestronglyMeasurable
  have h5 : deriv (1 : ℝ → ℝ) (φ j ζ).1 = 0 := by simp
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, Function.comp_apply,
    tamingDensity, tamingForm, h5, Pi.one_apply]
  obtain h0 | h0 := eq_or_ne (g (φ j ζ)) 0
  · rw [h0]
    ring
  · have h6 := hκ.trans_le (hf₁R _ (hR _ (subset_tsupport g h0)))
    field_simp
    ring

/-- **Integrals over the pieces** of a current in coordinates. -/
theorem IsTiledCurrent.pieceIntegral_tamingDensity_eq (ht : IsTiledCurrent d A φ α X m₁ m₂ S c)
    (h : IsBox X W Φ J) (hW : IsOpen W) (hJ : IsNearlyStandard J K W)
    (hc : IsHolomorphicCycle J W (boxMeasure d A φ Φ W) (inBox φ Φ W) (boxVector φ Φ W))
    (hg : Continuous g) (hf : Continuous f) (hgs : HasCompactSupport g)
    (hgW : ∀ x ∉ Φ '' W, g x = 0) (hfW : ∀ x ∉ Φ '' W, f x = 0) {C : ℝ}
    (hC : ∀ q ∈ W, ‖boxTaming α g f Φ q‖ ≤ C) :
    Integrable (fun t => boxTaming α g f Φ (inBox φ Φ W t) ![boxVector φ Φ W t,
      J (inBox φ Φ W t) (boxVector φ Φ W t)]) (boxMeasure d A φ Φ W) ∧
    pieceIntegral d A φ (tamingDensity α g f) = ∫ t, boxTaming α g f Φ (inBox φ Φ W t)
      ![boxVector φ Φ W t, J (inBox φ Φ W t) (boxVector φ Φ W t)] ∂boxMeasure d A φ Φ W := by
  have hP := ht.measurableSet_boxPart h hW
  have hPA (j : Fin N) : boxPart A φ Φ W j ⊆ A j := fun ζ hζ => hζ.1
  have h1 (j : Fin N) (ζ : ℂ) (hζ : ζ ∈ boxPart A φ Φ W j) : tamingDensity α g f (φ j) ζ =
      boxTaming α g f Φ (inBox φ Φ W (j, ζ)) ![boxVector φ Φ W (j, ζ),
        J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))] := by
    obtain ⟨U, hU, hAU, -, hφ⟩ := ht.exists_isHolomorphicMap j
    obtain ⟨-, h1, h2⟩ := h.contDiffAt_invFunOn hW hU hφ (hAU hζ.1) hζ.2
    have h3 : Φ (inBox φ Φ W (j, ζ)) = φ j ζ := Function.invFunOn_eq hζ.2
    have h4 : curveDeriv (planeMap ∅ (φ j)) ζ 1 = boxDeriv Φ (inBox φ Φ W (j, ζ))
        (boxVector φ Φ W (j, ζ)) := DFunLike.congr_fun h1 1
    have h5 : curveDeriv (planeMap ∅ (φ j)) ζ I = boxDeriv Φ (inBox φ Φ W (j, ζ))
        (J (inBox φ Φ W (j, ζ)) (boxVector φ Φ W (j, ζ))) :=
      (DFunLike.congr_fun h1 I).trans (congrArg (boxDeriv Φ _) h2)
    rw [boxTaming_apply, tamingDensity, h4, h5, h3]
  have h2 : Integrable (fun t => boxTaming α g f Φ (inBox φ Φ W t) ![boxVector φ Φ W t,
      J (inBox φ Φ W t) (boxVector φ Φ W t)]) (boxMeasure d A φ Φ W) := by
    refine (hc.integrable.const_mul (C * (9 / 8))).mono' ?_ ?_
    · refine (aemeasurable_boxMeasure ht.measurableSet fun j => ?_).aestronglyMeasurable
      exact ((ht.aestronglyMeasurable_tamingDensity hg hf hgs j).mono_measure
        (Measure.restrict_mono (hPA j) le_rfl)).aemeasurable.congr
          (ae_restrict_of_forall_mem (hP j) (h1 j))
    · filter_upwards [hc.ae_mem] with t ht
      refine ((boxTaming α g f Φ (inBox φ Φ W t)).le_opNorm _).trans ?_
      rw [Fin.prod_univ_two]
      have h2 := hJ.norm_apply_le ht (boxVector φ Φ W t)
      have h3 := (norm_nonneg _).trans (hC _ ht)
      calc _ ≤ C * (‖boxVector φ Φ W t‖ * (9 / 8 * ‖boxVector φ Φ W t‖)) := by
            gcongr
            exacts [hC _ ht, le_rfl, h2]
        _ = _ := by ring
  refine ⟨h2, ?_⟩
  rw [integral_boxMeasure ht.measurableSet h2, pieceIntegral]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  rw [← setIntegral_congr_fun (hP j) (h1 j)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (ht.measurableSet j) (hPA j)
    fun ζ hζ => ?_
  have h3 : φ j ζ ∉ Φ '' W := fun h3 => hζ.2 ⟨hζ.1, h3⟩
  simp [tamingDensity, tamingForm, hgW _ h3, hfW _ h3]

end Pieces

end EmbeddedContact
