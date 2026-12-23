/-
The complex surfaces near a holomorphic curve as solutions of an equation.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes

/-!
# Complex surfaces near a holomorphic curve

For an almost complex structure `X` on `ℝ × M` the surfaces near an immersed holomorphic curve `v`
with complex tangent planes are the solutions of the equation `df(Y) + i df(iY) = R (z, f, df)` with
the term `R` of `graphTerm`.

## Main results

* `EmbeddedContact.curveDeriv_moved`: the derivative of the curve moved along a normal field.
* `EmbeddedContact.exists_hasComplexPlanes_iff`: **the equation**.
-/

universe u

open Complex FarFloer.Taubes Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The derivative of a map along the graph of a function. -/
theorem mfderiv_graph {F H N S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace S] [ChartedSpace ℂ S] {G : S × ℂ → N} {f : S → ℂ} {z : S}
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I G (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (a : ℂ) :
    (show ℂ →L[ℝ] F from mfderiv 𝓘(ℝ, ℂ) I (fun z => G (z, f z)) z) a =
      (show ℂ →L[ℝ] F from mfderiv 𝓘(ℝ, ℂ) I (fun z' => G (z', f z)) z) a +
        (show ℂ →L[ℝ] F from mfderiv 𝓘(ℝ, ℂ) I (fun w => G (z, w)) (f z))
          ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) a) := by
  have h1 := hG.hasMFDerivAt.comp (f := fun z => (z, f z)) z
    ((hasMFDerivAt_id z).prodMk hf.hasMFDerivAt)
  exact (DFunLike.congr_fun h1.mfderiv a).trans (mfderiv_prod_eq_add_apply hG)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {z : v.Domain}

/-- The points of the curve and its normal discs depend smoothly on both parameters. -/
theorem contMDiffAt_constantMove [T1Space v.Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (he : IsSmoothAlong v e v.interior) (hz : z ∈ v.interior) {w : ℂ}
    (hE : ContMDiffAt (𝓡 3).tangent (𝓡 3) ∞ E
      ⟨(v.map z).2, (frameSection α J v e (fun _ => w) () z).2⟩) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, w) := by
  have hz' := isOpen_punctured.mem_nhds hz
  have he' := he.complexStructure hα hJ isOpen_punctured
  have h1 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fun q : v.Domain × ℂ => q.2.re) (z, w) :=
    reCLM.contMDiff.contMDiffAt.comp (z, w) contMDiffAt_snd
  have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fun q : v.Domain × ℂ => q.2.im) (z, w) :=
    imCLM.contMDiff.contMDiffAt.comp (z, w) contMDiffAt_snd
  have h3 {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fun q : v.Domain × ℂ => (η q.1).1) (z, w) ∧
        ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓡 3).tangent ∞ (fun q : v.Domain × ℂ =>
          (⟨(v.map q.1).2, (η q.1).2⟩ : TangentBundle (𝓡 3) M)) (z, w) :=
    ⟨ContMDiffAt.comp (g := fun z => (η z).1) (z, w) (hη.1.contMDiffAt hz') contMDiffAt_fst,
      ContMDiffAt.comp (g := fun z => (⟨(v.map z).2, (η z).2⟩ : TangentBundle (𝓡 3) M)) (z, w)
        (hη.2.contMDiffAt hz') contMDiffAt_fst⟩
  have h4 := contMDiffAt_add_along (contMDiffAt_smul_along h1 (h3 he).2)
    (contMDiffAt_smul_along h2 (h3 he').2)
  have h5 := (h1.smul (h3 he).1).add (h2.smul (h3 he').1)
  have h6 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fun q : v.Domain × ℂ => (v.map q.1).1)
      (z, w) :=
    ContMDiffAt.comp (g := fun z => (v.map z).1) (z, w)
      (contMDiffAt_fst.comp z (hv.contMDiffAt hz')) contMDiffAt_fst
  exact (h6.add h5).prodMk (hE.comp (z, w) h4)

/-- The derivative of the curve moved along the normal field `f e`. -/
theorem curveDeriv_moved {f : v.Domain → ℂ}
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (c : ℂ) :
    curveDeriv (moved E v (frameSection α J v e f ())) z (Y z * c) =
      normalDeriv α J E v e Y z (f z)
        (c, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (Y z * c)) :=
  Prod.ext (mfderiv_graph hG.fst hf _) (mfderiv_graph hG.snd hf _)

/-- The derivative along the curve and its normal discs is invertible in the boxes. -/
theorem IsNormalBox.isInvertible_normalDeriv {r : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ}
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) {ζ w : ℂ} (hζ : ζ ∈ Ω) (hw : ‖w‖ < r) :
    (normalDeriv α J E v e Y (κ ζ) w).IsInvertible := by
  have hx := h.mem_source hζ hw
  have h1 := (isInvertible_lineChange hx (mem_extChartAt_source _)).comp
    (h.isBoundedMap.mapsTo (x := (ζ, w)) ⟨hζ, mem_ball_zero_iff.2 hw⟩).2
  refine (congrArg ContinuousLinearMap.IsInvertible (ContinuousLinearMap.ext fun a => ?_)).mp h1
  exact lineChange_lineChange (mem_extChartAt_source _) hx _

/-- **The equation at a point of the surface.** -/
theorem forall_exists_eq_curveDeriv_iff {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ∀ x w, X x (X x w) = -w) {f : v.Domain → ℂ}
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hz : z ∈ v.interior) (hY : Y z ≠ 0)
    (hD : (normalDeriv α J E v e Y z (f z)).IsInvertible) :
    let u := moved E v (frameSection α J v e f ())
    let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
    (∀ h, ∃ h', X (u.map z).2 (curveDeriv u z h) = curveDeriv u z h') ↔
      surfaceOperator v Y 0 f z =
        graphTerm α J X E v e Y z (f z, df (Y z), df (I * Y z)) := by
  intro u df
  set D := normalDeriv α J E v e Y z (f z)
  set S := normalStructure α J X E v e Y z (f z) with hS
  have h1 (w : ℂ × ℂ) : D (S w) = X (u.map z).2 (D w) := hD.self_apply_inverse _
  have h2 (w : ℂ × ℂ) : S (S w) = -w := by
    refine hD.injective ?_
    rw [h1, h1, hX, map_neg]
  let L : ℂ →L[ℝ] ℂ := df.comp (Y z • ContinuousLinearMap.id ℝ ℂ)
  have h3 (c : ℂ) : curveDeriv u z (Y z * c) = D (c, L c) := curveDeriv_moved hG hf c
  obtain ⟨L', hL', h4⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := f) hz
  have h5 := eq_planeTerm_iff h2 L
  have h6 : L 1 = df (Y z) := congrArg df (mul_one _)
  have h7 : L I = df (I * Y z) := congrArg df (mul_comm _ _)
  have h8 : surfaceOperator v Y 0 f z = L 1 + I * L I := by
    rw [h4, h6, h7, hL']
    exact add_zero _
  change _ ↔ surfaceOperator v Y 0 f z = planeTerm S (df (Y z), df (I * Y z))
  rw [h8, ← h6, ← h7, h5]
  refine ⟨fun h c => ?_, fun h a => ?_⟩
  · obtain ⟨a, ha⟩ := h (Y z * c)
    rw [← mul_div_cancel₀ a hY, h3, h3, ← h1] at ha
    exact ⟨a / Y z, hD.injective ha⟩
  · obtain ⟨c, hc⟩ := h (a / Y z)
    refine ⟨Y z * c, ?_⟩
    rw [← mul_div_cancel₀ a hY, h3, h3, ← h1, hc]

variable {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **The equation of the complex surfaces near a holomorphic curve.** -/
theorem exists_hasComplexPlanes_iff [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) :
    ∃ r > 0, ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, (∀ x w, X x (X x w) = -w) →
      ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior →
        (∀ z ∈ v.interior, ‖f z‖ < r) →
        (HasComplexPlanes X (moved E v (frameSection α J v e f ())) ↔ ∀ z ∈ v.interior,
          let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
          surfaceOperator v Y 0 f z =
            graphTerm α J X E v e Y z (f z, df (Y z), df (I * Y z))) := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨-, hT2, -, -, hvs, -⟩ := hv.isCurve
  refine ⟨r, hr, fun X hX f hf hfr => forall₂_congr fun z hz => ?_⟩
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  exact forall_exists_eq_curveDeriv_iff hX ((contMDiffAt_constantMove hα hJ hvs
    hframe.isSmoothAlong hz ((hbox j).contMDiffAt hζ (hfr _ hz))).mdifferentiableAt (by simp))
    ((hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) hz
    (hv.isSurfaceField.ne_zero _ hz) ((hbox j).isInvertible_normalDeriv hζ (hfr _ hz))

end EmbeddedContact
