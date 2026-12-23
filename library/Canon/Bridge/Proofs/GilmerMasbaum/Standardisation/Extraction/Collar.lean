/-
A closed disc in an open cell that reaches collars on the boundary of the cell.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Shear
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.LoopDisc
import Canon.Lemmas.Analysis.Sard
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A disc through collars

An open cell of the plane, given by an embedding of the plane, and finitely many disjoint collars
of short arcs on its boundary are given.  A large round disc of the cell meets the axis of each
collar transversally at a last point; a push with support in the collar carries it to the arc.

## Main results

* `Standardisation.Extraction.exists_disc_through_collars`: the disc.
-/

noncomputable section

open Set Filter Function Metric Complex MeasureTheory
open scoped Topology ContDiff Manifold

namespace Standardisation.Extraction

/-- The open box of half widths `δ` and `r`. -/
def box (δ r : ℝ) : Set ℂ := Ioo (-δ) δ ×ℂ Ioo (-r) r

/-- A box is open. -/
theorem isOpen_box (δ r : ℝ) : IsOpen (box δ r) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- A map supported in a set keeps it. -/
theorem _root_.Standardisation.IsSupported.mapsTo {h : ℂ ≃ₘ[ℝ] ℂ} {N : Set ℂ}
    (hh : IsSupported h N) : MapsTo h N N := by
  obtain ⟨K, -, hKN, hid⟩ := hh
  intro z hz
  by_cases hzK : h z ∈ K
  · exact hKN hzK
  · rwa [show h z = z from h.injective (hid _ hzK)]

/-- Motions with supports in disjoint sets are combined. -/
theorem exists_diffeomorph_combine {ι : Type*} [Finite ι] {N : ι → Set ℂ}
    (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (h : ι → ℂ ≃ₘ[ℝ] ℂ)
    (hh : ∀ i, IsSupported (h i) (N i)) :
    ∃ h' : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ h' z).det) ∧ (∀ i, ∀ z ∈ N i, h' z = h i z) ∧
      ∀ z, (∀ i, z ∉ N i) → h' z = z := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ h' : ℂ ≃ₘ[ℝ] ℂ, (∃ C, IsCompact C ∧ ∀ z ∉ C, h' z = z) ∧
      (∀ i ∈ s, ∀ z ∈ N i, h' z = h i z) ∧ ∀ z, (∀ i ∈ s, z ∉ N i) → h' z = z := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞, ⟨∅, isCompact_empty, fun _ _ => rfl⟩,
        by simp, fun _ _ => rfl⟩
    | insert a s ha ih =>
      obtain ⟨g, ⟨C, hC, hCid⟩, hgN, hgid⟩ := ih
      obtain ⟨K, hK, hKN, hKid⟩ := hh a
      refine ⟨g.trans (h a), ⟨C ∪ K, hC.union hK, fun z hz => ?_⟩, fun i hi z hz => ?_,
        fun z hz => ?_⟩
      · show h a (g z) = z
        rw [hCid z fun h' => hz (Or.inl h'), hKid z fun h' => hz (Or.inr h')]
      · show h a (g z) = h i z
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · rw [hgid z fun j hj hzj => disjoint_left.1
            (hd j i fun e => ha (e ▸ hj)) hzj hz]
        · rw [hgN i hi' z hz, hKid _ fun hK' => disjoint_left.1
            (hd i a fun e => ha (e ▸ hi')) ((hh i).mapsTo hz) (hKN hK')]
      · show h a (g z) = z
        rw [hgid z fun j hj => hz j (Finset.mem_insert_of_mem hj),
          hKid z fun h' => hz a (Finset.mem_insert_self a s) (hKN h')]
  obtain ⟨h', ⟨C, hC, hCid⟩, hN, hid⟩ := key Finset.univ
  refine ⟨h', fun z => ?_, fun i => hN i (Finset.mem_univ i), fun z hz => hid z fun i _ => hz i⟩
  obtain ⟨x, hx⟩ := Jordan.nonempty_compl_closedBall 0 (hC.isBounded.subset_closedBall 0).choose
  have hev : (h' : ℂ → ℂ) =ᶠ[𝓝 x] id := eventually_of_mem
    (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy =>
      hCid y fun hyC => hy ((hC.isBounded.subset_closedBall 0).choose_spec hyC)
  refine det_fderiv_pos_of_exists h' (z₀ := x) ?_ z
  rw [hev.fderiv_eq, fderiv_id]
  simp [ContinuousLinearMap.det]

/-- The functions on the axes of the collars have a common regular value above any bound. -/
theorem exists_regular_value {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (a : ℝ) :
    ∃ c > a, ∀ i, ∀ x ∈ U, f i x = c → deriv (f i) x ≠ 0 := by
  have hnull : volume (⋃ i, f i '' {x | x ∈ U ∧ fderiv ℝ (f i) x = 0}) = 0 :=
    measure_iUnion_null fun i => Sard.volume_image_setOf_fderiv_eq_zero hU (hf i)
  have hnot : ¬ Ioi a ⊆ ⋃ i, f i '' {x | x ∈ U ∧ fderiv ℝ (f i) x = 0} := fun hsub => by
    simpa using measure_mono_null hsub hnull
  obtain ⟨c, hc, hcn⟩ := not_subset.1 hnot
  exact ⟨c, hc, fun i x hx hfx hd => hcn (mem_iUnion.2
    ⟨i, x, ⟨hx, by rw [← toSpanSingleton_deriv, hd]; simp⟩, hfx⟩)⟩

/-- **The graph.**  Near a point of the axis where a function increases, what lies below its
level is left of the graph of the level. -/
theorem exists_level_graph {F : ℂ → ℝ} {U : Set ℂ} {τ c : ℝ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (hτU : (τ : ℂ) ∈ U) (hc : F τ = c)
    (hd : 0 < fderiv ℝ F τ 1) :
    ∃ (μ r : ℝ) (φ : ℝ → ℝ), 0 < μ ∧ 0 < r ∧ ContDiffOn ℝ ∞ φ (Ioo (-r) r) ∧ φ 0 = τ ∧
      (∀ y, |y| < r → |φ y - τ| < μ ∧ (⟨φ y, y⟩ : ℂ) ∈ U ∧ F ⟨φ y, y⟩ = c) ∧
      ∀ z : ℂ, |z.im| < r → |z.re - τ| < μ → F z ≤ c → z.re ≤ φ z.im := by
  have hFd : ∀ {z}, z ∈ U → HasFDerivAt F (fderiv ℝ F z) z := fun hz =>
    ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  set Θ : ℂ → ℂ := fun z => ((F z : ℝ) : ℂ) + (z.im : ℂ) * I with hΘ
  have hΘc : ContDiffOn ℝ ∞ Θ U := (ofRealCLM.contDiff.comp_contDiffOn hF).add
    ((ofRealCLM.contDiff.comp imCLM.contDiff).mul contDiff_const).contDiffOn
  set L := ofRealCLM.comp (fderiv ℝ F τ) + (ofRealCLM.comp imCLM).smulRight I
  have hL : HasFDerivAt Θ L τ := by
    have h1 : HasFDerivAt (fun z : ℂ => ((z.im : ℝ) : ℂ) • I) ((ofRealCLM.comp imCLM).smulRight I)
        (τ : ℂ) := (ofRealCLM.comp imCLM).hasFDerivAt.smul_const I
    exact (ofRealCLM.hasFDerivAt.comp _ (hFd hτU)).add h1
  have hLi : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hre := congrArg Complex.re hv
    have him := congrArg Complex.im hv
    simp [L] at hre him
    have hv' : v = (v.re : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hre
    exact Complex.ext (by simpa using hre.resolve_right hd.ne') him
  let L' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ)
    ⟨hLi, LinearMap.surjective_of_injective hLi⟩).toContinuousLinearEquiv
  have hat : ContDiffAt ℝ ∞ Θ τ := hΘc.contDiffAt (hU.mem_nhds hτU)
  have hL' : HasFDerivAt Θ (L' : ℂ →L[ℝ] ℂ) τ := hL
  set G := hat.toOpenPartialHomeomorph Θ hL' (by simp)
  have hτG : (τ : ℂ) ∈ G.source := hat.mem_toOpenPartialHomeomorph_source hL' (by simp)
  have hGs : ContDiffAt ℝ ∞ G.symm (Θ τ) := hat.to_localInverse hL' (by simp)
  -- where the function increases along the axis
  have hV : IsOpen (U ∩ (fun z => fderiv ℝ F z 1) ⁻¹' Ioi 0) :=
    ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 (hV.inter G.open_source) (τ : ℂ) ⟨⟨hτU, hd⟩, hτG⟩
  have hbox : ∀ z : ℂ, |z.im| < ρ / 2 → |z.re - τ| < ρ / 2 →
      (z ∈ U ∧ 0 < fderiv ℝ F z 1) ∧ z ∈ G.source := fun z h1 h2 => hρV (by
    rw [mem_ball, Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    linarith)
  -- the level
  set p : ℝ → ℂ := fun y => ((c : ℝ) : ℂ) + (y : ℂ) * I
  have hp : ContDiff ℝ ∞ p := contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  have hp0 : p 0 = Θ τ := by simp [p, hΘ, hc]
  have hsm : ContDiffAt ℝ ∞ (fun y => (G.symm (p y)).re) 0 :=
    reCLM.contDiff.contDiffAt.comp (0 : ℝ)
      ((hp0 ▸ hGs : ContDiffAt ℝ ∞ G.symm (p 0)).comp (0 : ℝ) hp.contDiffAt)
  have hτ' : G.symm (p 0) = τ := by rw [hp0]; exact G.left_inv hτG
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), p y ∈ G.target ∧ |(G.symm (p y)).re - τ| < ρ / 2 ∧
      ContDiffAt ℝ ∞ (fun y => (G.symm (p y)).re) y := by
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), p y ∈ G.target := hp.continuous.continuousAt.eventually
      (G.open_target.mem_nhds (hp0 ▸ G.map_source hτG))
    have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), |(G.symm (p y)).re - τ| < ρ / 2 :=
      ((hsm.continuousAt.sub continuousAt_const).abs).eventually (Iio_mem_nhds (by
        simpa [hτ'] using half_pos hρ))
    have h3 : ∀ᶠ w in 𝓝 (p 0), ContDiffAt ℝ ∞ G.symm w ∧ w ∈ G.target := by
      have hopen : ∀ᶠ z in 𝓝 (τ : ℂ), z ∈ U ∧ 0 < fderiv ℝ F z 1 := hV.mem_nhds ⟨hτU, hd⟩
      filter_upwards [G.open_target.mem_nhds (hp0 ▸ G.map_source hτG),
        (G.continuousAt_symm (hp0 ▸ G.map_source hτG)).eventually (hτ'.symm ▸ hopen)] with w hw hw'
      refine ⟨?_, hw⟩
      have hz : HasFDerivAt Θ (ofRealCLM.comp (fderiv ℝ F (G.symm w)) +
          (ofRealCLM.comp imCLM).smulRight I) (G.symm w) :=
        (ofRealCLM.hasFDerivAt.comp _ (hFd hw'.1)).add
          ((ofRealCLM.comp imCLM).hasFDerivAt.smul_const I)
      set M := ofRealCLM.comp (fderiv ℝ F (G.symm w)) + (ofRealCLM.comp imCLM).smulRight I
      have hMi : Injective M := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hre := congrArg Complex.re hv
        have him := congrArg Complex.im hv
        simp [M] at hre him
        have hv' : v = (v.re : ℝ) • (1 : ℂ) := by
          apply Complex.ext <;> simp [him]
        rw [hv', map_smul, smul_eq_mul, mul_eq_zero] at hre
        exact Complex.ext (by simpa using hre.resolve_right hw'.2.ne') him
      exact G.contDiffAt_symm hw (f₀' := (LinearEquiv.ofBijective (M : ℂ →ₗ[ℝ] ℂ)
        ⟨hMi, LinearMap.surjective_of_injective hMi⟩).toContinuousLinearEquiv) hz
        (hΘc.contDiffAt (hU.mem_nhds hw'.1))
    filter_upwards [h1, h2, hp.continuous.continuousAt.eventually h3] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, reCLM.contDiff.contDiffAt.comp y (hy3.1.comp y hp.contDiffAt)⟩
  obtain ⟨r₀, hr₀, hr₀e⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hrd⟩ : ∃ r, r = min r₀ (ρ / 2) := ⟨_, rfl⟩
  have hr : r ≤ r₀ ∧ r ≤ ρ / 2 := hrd ▸ ⟨min_le_left _ _, min_le_right _ _⟩
  have hval : ∀ y, |y| < r → |(G.symm (p y)).re - τ| < ρ / 2 ∧
      (⟨(G.symm (p y)).re, y⟩ : ℂ) = G.symm (p y) ∧ F (G.symm (p y)) = c := fun y hy => by
    obtain ⟨h1, h2, -⟩ := hr₀e (show dist y 0 < r₀ by simpa using hy.trans_le hr.1)
    have h3 : Θ (G.symm (p y)) = p y := G.right_inv h1
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp [hΘ, p] at h4 h5
    exact ⟨h2, Complex.ext rfl h5.symm, h4⟩
  refine ⟨ρ / 2, r, fun y => (G.symm (p y)).re, half_pos hρ,
    hrd ▸ lt_min hr₀ (half_pos hρ), fun y hy => ?_, by simp [hτ'], fun y hy => ?_,
    fun z hz1 hz2 hzF => ?_⟩
  · refine (hr₀e (show dist y 0 < r₀ from ?_)).2.2.contDiffWithinAt
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_lt.2 hy).trans_le hr.1
  · obtain ⟨h2, h3, h4⟩ := hval y hy
    have hb := (hbox ⟨(G.symm (p y)).re, y⟩ (hy.trans_le hr.2) h2).1
    exact ⟨h2, hb.1, (congrArg F h3).trans h4⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h2, h3, h4⟩ := hval z.im hz1
    set x₀ := (G.symm (p z.im)).re with hx₀
    set q : ℝ → ℂ := fun x => (x : ℂ) + ((z.im : ℝ) : ℂ) * I
    have hq : ∀ x, HasDerivAt q 1 x := fun x => by
      simpa [q] using ((hasDerivAt_id x).ofReal_comp).add_const (((z.im : ℝ) : ℂ) * I)
    have hqm : ∀ x ∈ Icc x₀ z.re, q x ∈ U ∧ 0 < fderiv ℝ F (q x) 1 := fun x hx =>
      (hbox (q x) (by simpa [q] using hz1.trans_le hr.2) (by
        simp only [q, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
        rw [abs_lt] at h2 hz2 ⊢
        constructor <;> linarith [hx.1, hx.2])).1
    have hmono : StrictMonoOn (fun x => F (q x)) (Icc x₀ z.re) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx =>
        ((hFd (hqm x hx).1).continuousAt.comp (hq x).continuousAt).continuousWithinAt)
        fun x hx => by
          have hx' := interior_subset hx
          rw [show (fun x => F (q x)) = F ∘ q from rfl,
            ((hFd (hqm x hx').1).comp_hasDerivAt x (hq x)).deriv]
          exact (hqm x hx').2
    have h5 := hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    have e1 : q x₀ = G.symm (p z.im) := by
      rw [← h3]
      apply Complex.ext <;> simp [q, hx₀]
    have e2 : q z.re = z := Complex.re_add_im z
    simp only [e1, e2, h4] at h5
    linarith

/-- **A disc through collars.**  An open cell `κ` of the plane and finitely many collars of arcs
in its boundary are given, disjoint, with the cell on their left.  A closed disc in the cell with
parts of the arcs has the middle parts of all the arcs on its circle. -/
theorem exists_disc_through_collars {κ K : Set ℂ} {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφi : Injective φ) (hφd : ∀ z, 0 < (fderiv ℝ φ z).det) (hφr : range φ = κ) (hκK : κ ⊆ K)
    {ι : Type*} [Finite ι] {H : ι → ℂ → ℂ} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hH : ∀ i, ContDiffOn ℝ ∞ (H i) (box δ r)) (hHi : ∀ i, InjOn (H i) (box δ r))
    (hHd : ∀ i, ∀ z ∈ box δ r, (fderiv ℝ (H i) z).det ≠ 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (H i '' box δ r) (H j '' box δ r))
    (hside : ∀ i, ∀ z ∈ box δ r, H i z ∈ κ ↔ z.re < 0)
    (hseg : ∀ i, ∀ z ∈ box δ r, z.re = 0 → H i z ∈ K) :
    ∃ (P : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ η ≤ r ∧ (∀ z, 0 < (fderiv ℝ P z).det) ∧
      P '' closedBall 0 1 ⊆ K ∧ ∀ i y, |y| ≤ η → H i ⟨0, y⟩ ∈ P '' sphere 0 1 := by
  obtain ⟨Ψ, hΨs, hΨf, hΨ⟩ := Schoenflies.exists_openPartialHomeomorph_of_contDiffOn isOpen_univ
    hφ.contDiffOn hφi.injOn fun z _ => (hφd z).ne'
  have hΨt : Ψ.target = κ := by rw [← Ψ.image_source_eq_target, hΨf, hΨs, image_univ, hφr]
  have hκ : IsOpen κ := hΨt ▸ Ψ.open_target
  have hψc : ContDiffOn ℝ ∞ Ψ.symm κ := fun y hy => (hΨ.2 y (hΨt ▸ hy)).contDiffWithinAt
  have hψφ : ∀ z, Ψ.symm (φ z) = z := fun z => hΨf ▸ Ψ.left_inv (hΨs ▸ mem_univ z)
  have hφψ : ∀ w ∈ κ, φ (Ψ.symm w) = w := fun w hw => hΨf ▸ Ψ.right_inv (hΨt ▸ hw)
  set B := box δ r with hB
  set U : ι → Set ℂ := fun i => B ∩ H i ⁻¹' κ
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (hH i).continuousOn.isOpen_inter_preimage (isOpen_box δ r) hκ
  set F : ι → ℂ → ℝ := fun i z => ‖Ψ.symm (H i z)‖ ^ 2
  have hF : ∀ i, ContDiffOn ℝ ∞ (F i) (U i) := fun i =>
    (contDiff_norm_sq ℝ).comp_contDiffOn
      (hψc.comp ((hH i).mono inter_subset_left) fun z hz => hz.2)
  have hax : ∀ i, ∀ x ∈ Ioo (-δ) 0, ((x : ℝ) : ℂ) ∈ U i := fun i x hx => by
    have hb : ((x : ℝ) : ℂ) ∈ B := ⟨⟨by simpa using hx.1, by simpa using hx.2.trans hδ⟩,
      by simp [hr]⟩
    exact ⟨hb, (hside i _ hb).2 (by simpa using hx.2)⟩
  set f : ι → ℝ → ℝ := fun i x => F i x
  have hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioo (-δ) 0) := fun i =>
    (hF i).comp ofRealCLM.contDiff.contDiffOn fun x hx => hax i x hx
  obtain ⟨A, hA⟩ := (finite_range fun i => f i (-(δ / 2))).bddAbove
  obtain ⟨c, hc, hreg⟩ := exists_regular_value isOpen_Ioo hf (max A 0)
  have hc0 : 0 < c := (le_max_right A 0).trans_lt hc
  set R := Real.sqrt c
  have hR : 0 < R := Real.sqrt_pos.2 hc0
  set Δ := φ '' closedBall 0 R with hΔ
  have hΔc : IsCompact Δ := (isCompact_closedBall 0 R).image hφ.continuous
  have hΔκ : Δ ⊆ κ := hφr ▸ image_subset_range _ _
  have hmemΔ : ∀ w ∈ κ, w ∈ Δ ↔ ‖Ψ.symm w‖ ^ 2 ≤ c := fun w hw => by
    rw [← Real.le_sqrt (norm_nonneg _) hc0.le]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hψφ]
      exact mem_closedBall_zero_iff.1 hv
    · exact fun h => ⟨Ψ.symm w, mem_closedBall_zero_iff.2 h, hφψ w hw⟩
  -- the last point of each axis in the disc, and the push there
  have hpush : ∀ i, ∃ (h : ℂ ≃ₘ[ℝ] ℂ) (η : ℝ), 0 < η ∧ η ≤ r ∧ IsSupported h B ∧
      (∀ z ∈ B, H i z ∈ Δ → (h z).re ≤ 0) ∧
      ∀ y, |y| ≤ η → ∃ v ∈ sphere (0 : ℂ) R, ∃ z ∈ B, h z = ⟨0, y⟩ ∧ H i z = φ v := by
    intro i
    have hcont : ContinuousOn (fun x : ℝ => H i x) (Icc (-(δ / 2)) 0) :=
      (hH i).continuousOn.comp continuous_ofReal.continuousOn fun x hx =>
        ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩, by simp [hr]⟩
    set T := Icc (-(δ / 2)) 0 ∩ (fun x : ℝ => H i x) ⁻¹' Δ
    have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc hΔc.isClosed) inter_subset_left
    have hleft : f i (-(δ / 2)) < c :=
      (hA ⟨i, rfl⟩).trans_lt ((le_max_left A 0).trans_lt hc)
    have hl0 : -(δ / 2) ∈ T := ⟨⟨le_rfl, by linarith⟩,
      (hmemΔ _ (hax i _ ⟨by linarith, by linarith⟩).2).2 hleft.le⟩
    obtain ⟨τ, hτT, hτmax⟩ := hT.exists_isGreatest ⟨_, hl0⟩
    have hτ0 : τ < 0 := lt_of_le_of_ne hτT.1.2 fun h0 => by
      have hb : ((τ : ℝ) : ℂ) ∈ B :=
        ⟨⟨by simp; linarith [hτT.1.1], by simp [h0, hδ]⟩, by simp [hr]⟩
      have := (hside i _ hb).1 (hΔκ hτT.2)
      simp [h0] at this
    have hτI : τ ∈ Ioo (-δ) 0 := ⟨by linarith [hτT.1.1], hτ0⟩
    have hafter : ∀ x ∈ Ioo τ 0, c < f i x := fun x hx => by
      by_contra hle
      have hx' : x ∈ T := ⟨⟨by linarith [hx.1, hτT.1.1], hx.2.le⟩,
        (hmemΔ _ (hax i x ⟨by linarith [hx.1, hτT.1.1], hx.2⟩).2).2 (not_lt.1 hle)⟩
      linarith [hτmax hx', hx.1]
    have hfc : ContinuousAt (f i) τ := (hf i).continuousOn.continuousAt (Ioo_mem_nhds hτI.1 hτ0)
    have hτc : f i τ = c := by
      refine le_antisymm ((hmemΔ _ (hax i τ hτI).2).1 hτT.2) ?_
      refine ge_of_tendsto (hfc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (f i) (𝓝[>] τ) _) ?_
      filter_upwards [Ioo_mem_nhdsGT hτ0] with x hx using (hafter x hx).le
    have hdf : HasDerivAt (f i) (fderiv ℝ (F i) τ 1) τ :=
      (((hF i).contDiffAt ((hU i).mem_nhds (hax i τ hτI))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ
        (by simpa using (hasDerivAt_id τ).ofReal_comp)
    have hdpos : 0 < fderiv ℝ (F i) τ 1 := by
      refine lt_of_le_of_ne ?_ (Ne.symm (hdf.deriv ▸ hreg i τ hτI hτc))
      refine ge_of_tendsto (hdf.tendsto_slope.mono_left
        (nhdsWithin_mono τ fun x hx => ne_of_gt hx) :
        Tendsto (slope (f i) τ) (𝓝[>] τ) (𝓝 (fderiv ℝ (F i) τ 1))) ?_
      filter_upwards [Ioo_mem_nhdsGT hτ0] with x hx
      rw [slope_def_field, hτc]
      exact (div_pos (sub_pos.2 (hafter x hx)) (sub_pos.2 hx.1)).le
    obtain ⟨μ, r₁, g, hμ, hr₁, hg, hg0, hgraph, hbelow⟩ :=
      exists_level_graph (hU i) (hF i) (hax i τ hτI) hτc hdpos
    -- the segment beyond the last point misses the disc
    obtain ⟨a, had⟩ : ∃ a, a = τ + min (μ / 2) (-τ / 2) := ⟨_, rfl⟩
    have ha : τ < a ∧ a < 0 ∧ a ≤ τ + μ / 2 := by
      refine ⟨?_, ?_, ?_⟩
      · linarith [lt_min (half_pos hμ) (show 0 < -τ / 2 by linarith)]
      · linarith [min_le_right (μ / 2) (-τ / 2)]
      · linarith [min_le_left (μ / 2) (-τ / 2)]
    set V := B ∩ (H i ⁻¹' Δᶜ)
    have hV : IsOpen V :=
      (hH i).continuousOn.isOpen_inter_preimage (isOpen_box δ r) hΔc.isClosed.isOpen_compl
    obtain ⟨ν, hν, hνV⟩ := ((isCompact_Icc (a := a) (b := 0)).image
      continuous_ofReal).exists_thickening_subset_open hV (by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨⟨⟨by simp; linarith [hx.1, hτI.1], by simp; linarith [hx.2]⟩, by simp [hr]⟩,
          fun hm => ?_⟩
        have hx' : x ∈ T := ⟨⟨by linarith [hx.1, hτT.1.1, ha.1], hx.2⟩, hm⟩
        linarith [hτmax hx', hx.1, ha.1])
    obtain ⟨r', hr'd⟩ : ∃ r', r' = min (min r r₁) ν := ⟨_, rfl⟩
    have hr' : r' ≤ r ∧ r' ≤ r₁ ∧ r' ≤ ν := hr'd ▸ ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
    have hr'0 : 0 < r' := hr'd ▸ lt_min (lt_min hr hr₁) hν
    obtain ⟨h, η, hη, hηr, hsupp, hline, hle⟩ := exists_push hr'0 hτI
      (hg.mono (Ioo_subset_Ioo (by linarith) hr'.2.1)) hg0
    refine ⟨h, min η (r' / 2), lt_min hη (half_pos hr'0),
      (min_le_right _ _).trans (by linarith [hr'.1]), hsupp.mono fun z hz =>
        ⟨hz.1, ⟨by linarith [hz.2.1, hr'.1], by linarith [hz.2.2, hr'.1]⟩⟩,
      fun z hz hzΔ => ?_, fun y hy => ?_⟩
    · have hre : z.re < 0 := (hside i z hz).1 (hΔκ hzΔ)
      refine hle z hre.le fun him => ?_
      obtain ⟨hgμ, -, -⟩ := hgraph z.im (him.trans_le hr'.2.1)
      rw [abs_lt] at hgμ
      rcases lt_or_ge z.re a with h1 | h1
      · rcases lt_or_ge (τ - μ) z.re with h2 | h2
        · exact hbelow z (him.trans_le hr'.2.1)
            (by rw [abs_lt]; constructor <;> linarith [ha.2.2])
            ((hmemΔ _ (hΔκ hzΔ)).1 hzΔ)
        · linarith
      · refine absurd hzΔ (hνV (mem_thickening_iff.2 ⟨(z.re : ℂ), ⟨z.re, ⟨h1, hre.le⟩, rfl⟩, ?_⟩)).2
        rw [Complex.dist_eq]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
        simpa using him.trans_le hr'.2.2
    · have hyη : |y| ≤ η := hy.trans (min_le_left _ _)
      have hy' : |y| < r₁ := by linarith [hy.trans (min_le_right η (r' / 2)), hr'.2.1]
      obtain ⟨-, hgU, hgF⟩ := hgraph y hy'
      refine ⟨Ψ.symm (H i ⟨g y, y⟩), ?_, _, hgU.1, hline y hyη, (hφψ _ hgU.2).symm⟩
      rw [mem_sphere_zero_iff_norm, ← Real.sqrt_sq (norm_nonneg _)]
      exact congrArg Real.sqrt hgF
  choose h η hη hηr hsupp hle hline using hpush
  choose h' hsupp' hconj using fun i =>
    exists_diffeomorph_conj (isOpen_box δ r) (hH i) (hHi i) (hHd i) (h i) (hsupp i)
  obtain ⟨Φ, hΦd, hΦN, hΦid⟩ := exists_diffeomorph_combine hdisj h' hsupp'
  -- the round disc as the image of the unit disc
  obtain ⟨P₀, O, hO, hsubO, hP₀⟩ := (isSqueezable_ball (N := univ) (c := 0)
    (ρ := 2 * R) (by positivity) (subset_univ _)).exists_diffeomorph_eventuallyEq isOpen_univ
    (subset_univ _) hφ.contDiffOn hφi.injOn fun z _ => (hφd z).ne'
  have hP₀φ : ∀ v ∈ closedBall (0 : ℂ) R, P₀ v = φ v := fun v hv => hP₀ (hsubO (by
    rw [mem_ball_zero_iff]
    linarith [mem_closedBall_zero_iff.1 hv]))
  let S : ℂ ≃ₘ[ℝ] ℂ := ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (R : ℂ)
    (ofReal_ne_zero.2 hR.ne'))).restrictScalars ℝ).toDiffeomorph
  have hS : ∀ v, S v = v * R := fun v => rfl
  obtain ⟨ηm, hηm, hηle, hηmr⟩ : ∃ ηm, 0 < ηm ∧ (∀ i, ηm ≤ η i) ∧ ηm ≤ r := by
    have := Fintype.ofFinite ι
    classical
    refine ⟨(insert r (Finset.univ.image η)).min' (Finset.insert_nonempty _ _), ?_,
      fun i => Finset.min'_le _ _ (by simp), Finset.min'_le _ _ (by simp)⟩
    simp only [Finset.lt_min'_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact hr
    · exact hη i
  have hball : ∀ v : ℂ, ‖v * (R : ℂ)‖ = ‖v‖ * R := fun v => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
  refine ⟨(S.trans P₀).trans Φ, ηm, hηm, hηmr,
    fun z => det_fderiv_pos_of_exists _ (z₀ := 0) ?_ z, ?_, fun i y hy => ?_⟩
  · have hz : (0 : ℂ) ∈ O := hsubO (mem_ball_self (by positivity))
    have h1 : (((S.trans P₀).trans Φ : ℂ ≃ₘ[ℝ] ℂ) : ℂ → ℂ) =ᶠ[𝓝 0] fun v => Φ (φ (v * R)) := by
      have hc : Continuous fun v : ℂ => v * (R : ℂ) := continuous_id.mul continuous_const
      filter_upwards [(hO.preimage hc).mem_nhds (by simpa using hz)] with v hv
      show Φ (P₀ (S v)) = _
      rw [hS, hP₀ hv]
    rw [h1.fderiv_eq]
    have hm : HasFDerivAt (fun v : ℂ => v * (R : ℂ)) ((R : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
      refine ((R : ℝ) • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun v => ?_)
      simp [mul_comm]
    have hcomp := ((Φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp (0 : ℂ)
      (((hφ.differentiable (by simp)) _).hasFDerivAt.comp (0 : ℂ) hm))
    rw [show (fun v : ℂ => Φ (φ (v * R))) = Φ ∘ φ ∘ fun v : ℂ => v * (R : ℂ) from rfl,
      hcomp.fderiv, Canon.det_clm_comp, Canon.det_clm_comp]
    refine mul_pos (hΦd _) (mul_pos (hφd _) ?_)
    simp [ContinuousLinearMap.det, LinearMap.det_smul, Complex.finrank_real_complex]
    positivity
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : v * (R : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, hball]
      exact mul_le_of_le_one_left hR.le (mem_closedBall_zero_iff.1 hv)
    show Φ (P₀ (S v)) ∈ K
    rw [hS, hP₀φ _ hv']
    set w := φ (v * (R : ℂ))
    have hwΔ : w ∈ Δ := ⟨_, hv', rfl⟩
    by_cases hw : ∀ i, w ∉ H i '' box δ r
    · rw [hΦid w hw]
      exact hκK (hΔκ hwΔ)
    · obtain ⟨i, hi⟩ := not_forall.1 hw
      obtain ⟨z, hz, hzw⟩ := not_not.1 hi
      rw [← hzw, hΦN i _ ⟨z, hz, rfl⟩, hconj i z hz]
      have hB' : h i z ∈ B := (hsupp i).mapsTo hz
      rcases (hle i z hz (hzw ▸ hwΔ)).lt_or_eq with h0 | h0
      · exact hκK ((hside i _ hB').2 h0)
      · exact hseg i _ hB' h0
  · obtain ⟨v, hv, z, hz, hhz, hHz⟩ := hline i y (hy.trans (hηle i))
    refine ⟨v / R, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
    · rw [norm_div, mem_sphere_zero_iff_norm.1 hv, Complex.norm_real, Real.norm_of_nonneg hR.le,
        div_self hR.ne']
    · show Φ (P₀ (S _)) = _
      rw [hS, div_mul_cancel₀ _ (ofReal_ne_zero.2 hR.ne'),
        hP₀φ v (sphere_subset_closedBall hv), ← hHz, hΦN i _ ⟨z, hz, rfl⟩, hconj i z hz, hhz]

end Standardisation.Extraction
