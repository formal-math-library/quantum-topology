/-
Small members of a smooth family of maps that starts at the identity are diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Maps near the identity

Consider a smooth family of self-maps of a compact connected manifold, over a neighbourhood of the
origin of a normed space, which is the identity at the origin.  The maps for small parameters are
diffeomorphisms.

## Main results

* `FloerAnalysis.GenericCurves.eventually_exists_diffeomorph`: the diffeomorphisms.
-/

open Filter Function Set Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Differences of values of a smooth family of self-maps of a vector space which starts at the
identity are close to differences of arguments. -/
theorem eventually_norm_sub_sub_le {g : P × E → E} {y₀ : E} (hg : ContDiffAt ℝ 1 g (0, y₀))
    (h0 : ∀ᶠ y in 𝓝 y₀, g (0, y) = y) :
    ∀ᶠ q : P × E × E in 𝓝 (0, y₀, y₀),
      ‖g (q.1, q.2.1) - g (q.1, q.2.2) - (q.2.1 - q.2.2)‖ ≤ 1 / 2 * ‖q.2.1 - q.2.2‖ := by
  have hD := hg.hasStrictFDerivAt one_ne_zero
  set D := fderiv ℝ g (0, y₀)
  have hid : ∀ v : E, D (0, v) = v := fun v => by
    have h1 : HasFDerivAt (fun y => g (0, y)) (D.comp (.inr ℝ P E)) y₀ :=
      HasFDerivAt.comp y₀ hD.hasFDerivAt (hasFDerivAt_prodMk_right 0 y₀)
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id y₀).congr_of_eventuallyEq h0)) v
  have hlim : Tendsto (fun q : P × E × E => ((q.1, q.2.1), (q.1, q.2.2))) (𝓝 (0, y₀, y₀))
      (𝓝 ((0, y₀), (0, y₀))) := Continuous.tendsto (by fun_prop) _
  filter_upwards [hlim.eventually (hD.isLittleO.def one_half_pos)] with q hq
  simpa [hid, Prod.norm_def] using hq

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : P → X → X} {x₀ : X}

/-- Near a point, small members of a smooth family of self-maps which starts at the identity are
injective with injective differentials. -/
theorem eventually_eq_of_eq_and_injective_mfderiv
    (hF : ∀ᶠ a in 𝓝 (0, x₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun a : P × X => F a.1 a.2) a) (h0 : ∀ x, F 0 x = x) :
    (∀ᶠ z : P × X × X in 𝓝 (0, x₀, x₀), F z.1 z.2.1 = F z.1 z.2.2 → z.2.1 = z.2.2) ∧
      ∀ᶠ z : P × X in 𝓝 (0, x₀), Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F z.1) z.2) := by
  set φ := chartAt E x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source E x₀
  let g : P × E → E := fun a => φ (F a.1 (φ.symm a.2))
  have hg : ContDiffAt ℝ 1 g (0, φ x₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
        (fun a : P × E => (a.1, φ.symm a.2)) (0, φ x₀) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (g := φ.symm) (0, φ x₀)
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
          (φ.map_source hx₀)) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun a : P × E => F a.1 (φ.symm a.2)) (0, φ x₀) := by
      refine ContMDiffAt.comp (g := fun a : P × X => F a.1 a.2) (0, φ x₀) ?_ h1
      simpa only [φ.left_inv hx₀] using hF.self_of_nhds
    have h3 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ g (0, φ x₀) :=
      ContMDiffAt.comp (g := φ) (0, φ x₀) (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x₀) (by simpa only [h0, φ.left_inv hx₀] using hx₀)) h2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
    exact h3.contDiffAt.of_le (by simp)
  have hest := eventually_norm_sub_sub_le hg <| by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hx₀)] with y hy
    simp only [g, h0, φ.right_inv hy]
  have hsource : ∀ᶠ a : P × X in 𝓝 (0, x₀), a.2 ∈ φ.source ∧ F a.1 a.2 ∈ φ.source := by
    refine .and (continuousAt_snd.eventually (φ.open_source.mem_nhds hx₀))
      (hF.self_of_nhds.continuousAt.eventually (φ.open_source.mem_nhds ?_))
    simpa only [h0] using hx₀
  constructor
  · have hlim : Tendsto (fun z : P × X × X => (z.1, φ z.2.1, φ z.2.2)) (𝓝 (0, x₀, x₀))
        (𝓝 (0, φ x₀, φ x₀)) := by
      refine ContinuousAt.tendsto (f := fun z : P × X × X => (z.1, φ z.2.1, φ z.2.2)) ?_
      exact continuousAt_fst.prodMk (((φ.continuousAt hx₀).comp_of_eq (by fun_prop) rfl).prodMk
        ((φ.continuousAt hx₀).comp_of_eq (by fun_prop) rfl))
    have h1 : Tendsto (fun z : P × X × X => (z.1, z.2.1)) (𝓝 (0, x₀, x₀)) (𝓝 (0, x₀)) :=
      Continuous.tendsto (by fun_prop) _
    have h2 : Tendsto (fun z : P × X × X => (z.1, z.2.2)) (𝓝 (0, x₀, x₀)) (𝓝 (0, x₀)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [hlim.eventually hest, h1.eventually hsource, h2.eventually hsource]
      with z hz hz1 hz2 heq
    simp only [g, φ.left_inv hz1.1, φ.left_inv hz2.1, heq, sub_self, zero_sub, norm_neg] at hz
    refine φ.injOn hz1.1 hz2.1 (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    linarith
  · have hφ : ContinuousAt (fun z : P × X => φ z.2) (0, x₀) :=
      (φ.continuousAt hx₀).comp_of_eq continuousAt_snd rfl
    have hlim : Tendsto (fun z : P × X => (z.1, φ z.2, φ z.2)) (𝓝 (0, x₀)) (𝓝 (0, φ x₀, φ x₀)) :=
      (continuousAt_fst.prodMk (hφ.prodMk hφ)).tendsto
    have hlim' : Tendsto (fun z : P × X => (z.1, φ z.2)) (𝓝 (0, x₀)) (𝓝 (0, φ x₀)) :=
      (continuousAt_fst.prodMk hφ).tendsto
    filter_upwards [hlim.eventually (eventually_eventually_nhds.2 hest), hsource, hF,
      hlim'.eventually (hg.eventually (by simp))] with z hz hzs hzF hzg
    have hφ : φ.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      mdifferentiable_of_mem_atlas (chart_mem_atlas E x₀)
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F z.1) z.2 :=
      (hzF.comp (I := 𝓘(ℝ, E)) z.2 (f := fun x => (z.1, x))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have hh : HasFDerivAt (fun y => g (z.1, y)) ((fderiv ℝ g (z.1, φ z.2)).comp (.inr ℝ P E))
        (φ z.2) :=
      HasFDerivAt.comp (φ z.2) (hzg.differentiableAt one_ne_zero).hasFDerivAt
        (hasFDerivAt_prodMk_right z.1 (φ z.2))
    set L := (fderiv ℝ g (z.1, φ z.2)).comp (.inr ℝ P E)
    have hL : ‖L - .id ℝ E‖ ≤ 1 / 2 := by
      refine (hh.sub (hasFDerivAt_id (φ z.2))).le_of_lip' (by norm_num) ?_
      have hlim : Tendsto (fun y : E => (z.1, y, φ z.2)) (𝓝 (φ z.2)) (𝓝 (z.1, φ z.2, φ z.2)) :=
        Continuous.tendsto (by fun_prop) _
      filter_upwards [hlim.eventually hz] with y hy
      simpa only [Pi.sub_apply, id_eq, sub_sub_sub_comm] using hy
    have heq : φ ∘ F z.1 =ᶠ[𝓝 z.2] (fun y => g (z.1, y)) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hzs.1] with x hx
      simp only [g, comp_apply, φ.left_inv hx]
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ z.2
    let B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (F z.1 z.2)
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F z.1) z.2
    have hA : Injective A := hφ.mfderiv_injective hzs.1
    have hchain : B.comp D = L.comp A := hasMFDerivAt_unique
      ((hφ.mdifferentiableAt hzs.2).hasMFDerivAt.comp z.2 hd.hasMFDerivAt)
      ((hh.hasMFDerivAt.comp z.2 (hφ.mdifferentiableAt hzs.1).hasMFDerivAt).congr_of_eventuallyEq
        heq)
    show Injective D
    refine (injective_iff_map_eq_zero D).2 fun (v : E) (hv : D v = 0) => hA ?_
    have hLw : L (A v) = 0 := by
      rw [← L.comp_apply, ← hchain, B.comp_apply, hv, map_zero]
    have h1 := ContinuousLinearMap.le_of_opNorm_le _ hL (A v)
    rw [sub_apply, hLw, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h1
    rw [map_zero, ← norm_le_zero_iff]
    linarith

variable [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- A smooth family of self-maps of a compact connected manifold, over a neighbourhood of the
origin of a normed space, which is the identity at the origin, consists of diffeomorphisms near
the origin. -/
theorem eventually_exists_diffeomorph {U : Set P} (hU : U ∈ 𝓝 0)
    (hF : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun a : P × X => F a.1 a.2) (U ×ˢ univ))
    (h0 : ∀ x, F 0 x = x) :
    ∀ᶠ c in 𝓝 0, ∃ Θ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X, ⇑Θ = F c := by
  have hat : ∀ᶠ c in 𝓝 (0 : P), ∀ x, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun a : P × X => F a.1 a.2) (c, x) := by
    filter_upwards [eventually_eventually_nhds.2 hU] with c hc x
    exact hF.contMDiffAt (prod_mem_nhds hc univ_mem)
  have hloc := fun x₀ : X => eventually_eq_of_eq_and_injective_mfderiv (F := F) (x₀ := x₀)
    ((continuousAt_fst.eventually hat).mono fun a ha => ha a.2) h0
  have hinj : ∀ᶠ c in 𝓝 (0 : P), ∀ q ∈ (univ : Set (X × X)), F c q.1 = F c q.2 → q.1 = q.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun ⟨x, y⟩ _ => ?_
    by_cases hxy : x = y
    · exact hxy ▸ (hloc x).1
    · have hF0 := fun x => (hat.self_of_nhds x).continuousAt
      have hx : ContinuousAt (fun z : P × X × X => F z.1 z.2.1) (0, x, y) :=
        (hF0 x).comp_of_eq (f := fun z : P × X × X => (z.1, z.2.1)) (by fun_prop) rfl
      have hy : ContinuousAt (fun z : P × X × X => F z.1 z.2.2) (0, x, y) :=
        (hF0 y).comp_of_eq (f := fun z : P × X × X => (z.1, z.2.2)) (by fun_prop) rfl
      filter_upwards [(hx.prodMk hy).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (by simpa [h0] using hxy))] with z hz heq
      exact absurd heq hz
  have hder : ∀ᶠ c in 𝓝 (0 : P), ∀ x ∈ (univ : Set X),
      Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F c) x) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => (hloc x).2
  filter_upwards [hat, hinj, hder] with c hc hci hcd
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F c) := fun x =>
    (hc x).comp (I := 𝓘(ℝ, E)) x (f := fun x => (c, x)) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F c) x) := fun x =>
    Manifold.bijective_mfderiv_of_injective (hcd x trivial)
  have hrange : IsClopen (range (F c)) := ⟨(isCompact_range hsmooth.continuous).isClosed,
    (Manifold.isOpenMap_of_bijective_mfderiv (hsmooth.of_le (by simp)) hbij).isOpen_range⟩
  exact Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hsmooth
    ⟨fun x y => hci (x, y) trivial, range_eq_univ.1 (hrange.eq_univ (range_nonempty _))⟩ hbij

end FloerAnalysis.GenericCurves
