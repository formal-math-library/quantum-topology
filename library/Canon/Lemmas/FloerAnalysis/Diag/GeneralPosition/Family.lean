/-
General position is open in families of Riemann surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# General position is open

Let Riemann surfaces `S l` be identified with one compact space by homeomorphisms, with local
coordinates that depend continuously on the parameter.  If the divisors over a parameter failed
to be in general position arbitrarily near `l₀`, functions with simple poles there, normalised to
supremum one away from the poles, would converge to such a function at `l₀` with a residue.

## Main definitions

* `FloerAnalysis.Diag.IsFamilyChart h E`: coordinates of the family.
* `FloerAnalysis.Diag.HasFamilyCharts h`: there are such coordinates everywhere.

## Main results

* `FloerAnalysis.Diag.eventually_isInGeneralPosition`: openness.
-/

open Set Function Filter Topology Metric Module RiemannSurface StableMappingClass.Moduli Asymptotics

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {Λ : Type*} [TopologicalSpace Λ] {X : Type*} [TopologicalSpace X] {S : Λ → Type*}
  [∀ l, TopologicalSpace (S l)] [∀ l, ChartedSpace ℂ (S l)] [∀ l, RiemannSurface (S l)]

/-- A chart of `Λ × X` over `Λ` whose slices are holomorphic coordinates of the surfaces `S l`,
read through the homeomorphisms `h l`. -/
structure IsFamilyChart (h : ∀ l, X ≃ₜ S l) (E : OpenPartialHomeomorph (Λ × X) (Λ × ℂ)) :
    Prop where
  /-- The chart preserves the parameter. -/
  fst_eq : ∀ q ∈ E.source, (E q).1 = q.1
  /-- The slices are holomorphic. -/
  holomorphic : ∀ l x, (l, x) ∈ E.source →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => (E (l, (h l).symm y)).2) (h l x)
  /-- The inverses of the slices are holomorphic. -/
  holomorphic_symm : ∀ l z, (l, z) ∈ E.target →
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => h l (E.symm (l, w)).2) z

/-- The surfaces form a continuous family: there are coordinates of the family at every point. -/
def HasFamilyCharts (h : ∀ l, X ≃ₜ S l) : Prop :=
  ∀ l x, ∃ E, IsFamilyChart h E ∧ (l, x) ∈ E.source

namespace IsFamilyChart

variable {h : ∀ l, X ≃ₜ S l} {E : OpenPartialHomeomorph (Λ × X) (Λ × ℂ)}
  (hE : IsFamilyChart h E)
include hE

omit [∀ l, RiemannSurface (S l)] in
/-- The inverse preserves the parameter too. -/
theorem apply_symm {l : Λ} {z : ℂ} (hz : (l, z) ∈ E.target) :
    E.symm (l, z) = (l, (E.symm (l, z)).2) := by
  refine Prod.ext ?_ rfl
  show (E.symm (l, z)).1 = l
  rw [← hE.fst_eq _ (E.map_target hz), E.right_inv hz]

omit [∀ l, RiemannSurface (S l)] in
/-- The value of the chart in its two components. -/
theorem apply_eq {l : Λ} {x : X} (hx : (l, x) ∈ E.source) : E (l, x) = (l, (E (l, x)).2) :=
  Prod.ext (hE.fst_eq _ hx) rfl

/-- The slice of a chart of the family at a parameter. -/
def slice (l : Λ) : OpenPartialHomeomorph (S l) ℂ where
  toFun y := (E (l, (h l).symm y)).2
  invFun z := h l (E.symm (l, z)).2
  source := {y | (l, (h l).symm y) ∈ E.source}
  target := {z | (l, z) ∈ E.target}
  map_source' y hy := by
    show (l, _) ∈ E.target
    rw [← hE.apply_eq hy]
    exact E.map_source hy
  map_target' z hz := by
    show (l, (h l).symm (h l _)) ∈ E.source
    rw [(h l).symm_apply_apply, ← hE.apply_symm hz]
    exact E.map_target hz
  left_inv' y hy := by
    show h l (E.symm (l, (E (l, (h l).symm y)).2)).2 = y
    rw [← hE.apply_eq hy, E.left_inv hy, (h l).apply_symm_apply]
  right_inv' z hz := by
    show (E (l, (h l).symm (h l (E.symm (l, z)).2))).2 = z
    rw [(h l).symm_apply_apply, ← hE.apply_symm hz, E.right_inv hz]
  open_source := E.open_source.preimage (by fun_prop)
  open_target := E.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (E.continuousOn.comp (by fun_prop) fun _ hy => hy)
  continuousOn_invFun := (h l).continuous.comp_continuousOn (continuous_snd.comp_continuousOn
    (E.continuousOn_symm.comp (by fun_prop) fun _ hz => hz))

/-- The slices are charts of the surfaces. -/
theorem slice_mem_maximalAtlas (l : Λ) :
    hE.slice l ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (S l) := by
  refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨?_, ?_⟩
  · refine contMDiffOn_omega_of_mdifferentiableOn (hE.slice l).open_source fun y hy => ?_
    have := hE.holomorphic l _ hy
    rw [(h l).apply_symm_apply] at this
    exact this.mdifferentiableWithinAt
  · exact contMDiffOn_omega_of_mdifferentiableOn (hE.slice l).open_target fun z hz =>
      (hE.holomorphic_symm l z hz).mdifferentiableWithinAt

omit [∀ l, ChartedSpace ℂ (S l)] [∀ l, RiemannSurface (S l)] hE in
/-- The point with a given coordinate, jointly continuous. -/
theorem continuousAt_point {l : Λ} {z : ℂ} (hz : (l, z) ∈ E.target) :
    ContinuousAt (fun q : Λ × ℂ => (E.symm q).2) (l, z) :=
  continuousAt_snd.comp (E.continuousAt_symm hz)

omit [∀ l, ChartedSpace ℂ (S l)] [∀ l, RiemannSurface (S l)] hE in
/-- The coordinate of a point, jointly continuous. -/
theorem continuousAt_coord {l : Λ} {x : X} (hx : (l, x) ∈ E.source) :
    ContinuousAt (fun q : Λ × X => (E q).2) (l, x) :=
  continuousAt_snd.comp (E.continuousAt hx)

/-- A function with simple poles, shifted by a constant and bounded on a circle about a pole,
grows at most like the inverse of the coordinate inside. -/
theorem norm_sub_mul_le {ι : Type*} [Finite ι] {l : Λ} {p : ι → S l} {F : S l → ℂ}
    (hF : F ∈ polarFunctions (κ := Empty) Empty.elim p) {k : ι} {a : X} (hak : h l a = p k)
    (haE : (l, a) ∈ E.source) {c v : ℂ} {r M : ℝ} (hr : 0 < r)
    (htarget : ∀ w ∈ closedBall c (3 * r), (l, w) ∈ E.target)
    (hcentre : ‖(E (l, a)).2 - c‖ < r)
    (honly : ∀ w ∈ closedBall c (2 * r), w ≠ (E (l, a)).2 →
      h l (E.symm (l, w)).2 ∉ range p)
    (hcircle : ∀ w ∈ sphere c (2 * r), ‖F (h l (E.symm (l, w)).2) - v‖ ≤ M)
    {w : ℂ} (hw : w ∈ closedBall c (2 * r)) (hne : w ≠ (E (l, a)).2) :
    ‖F (h l (E.symm (l, w)).2) - v‖ * ‖w - (E (l, a)).2‖ ≤ 3 * r * M := by
  have : IsManifold 𝓘(ℂ) ω (S l) := inferInstance
  set φ := hE.slice l
  have hpk : φ (p k) = (E (l, a)).2 := by
    show (E (l, (h l).symm (p k))).2 = _
    rw [← hak, (h l).symm_apply_apply]
  have hsrc : p k ∈ φ.source := by
    show (l, (h l).symm (p k)) ∈ E.source
    rwa [← hak, (h l).symm_apply_apply]
  have hball : closedBall c (2 * r) ⊆ closedBall c (3 * r) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (by norm_num) hr.le)
  have hpole : (E (l, a)).2 ∈ ball c (2 * r) := by
    rw [mem_ball, dist_eq_norm]
    exact (lt_add_of_lt_of_nonneg hcentre hr.le).trans_eq (two_mul _).symm
  -- a slightly larger disc without further poles
  have hfin : (φ '' (φ.source ∩ range p) \ {(E (l, a)).2}).Finite :=
    (((finite_range p).inter_of_right φ.source).image φ).sdiff
  set U : Set ℂ := ball c (3 * r) \ (φ '' (φ.source ∩ range p) \ {(E (l, a)).2})
  have hUo : IsOpen U := isOpen_ball.sdiff hfin.isClosed
  have hUc : φ (p k) ∈ U := hpk ▸
    ⟨ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num) hr.le) hpole, fun hmem => hmem.2
        rfl⟩
  have hsub : closedBall c (2 * r) ⊆ U := fun z hz => by
    refine ⟨closedBall_subset_ball (mul_lt_mul_of_pos_right (by norm_num) hr) hz, ?_⟩
    rintro ⟨⟨y, ⟨hys, hy⟩, rfl⟩, hne'⟩
    exact honly _ hz hne' ((φ.left_inv hys).symm ▸ hy :)
  obtain ⟨H, hH, hHeq⟩ := polarFunctions.exists_eq_div hF (hE.slice_mem_maximalAtlas l) hsrc hUo
    hUc (fun z hz => htarget z (ball_subset_closedBall hz.1)) fun z hz hzne hmem => hz.2
      ⟨⟨φ.symm z, ⟨φ.map_target (htarget z (ball_subset_closedBall hz.1)), hmem⟩,
        φ.right_inv (htarget z (ball_subset_closedBall hz.1))⟩, hpk ▸ hzne⟩
  have hform : ∀ z ∈ closedBall c (2 * r), z ≠ (E (l, a)).2 →
      H z - v * (z - (E (l, a)).2) = (F (h l (E.symm (l, z)).2) - v) * (z - (E (l, a)).2) :=
    fun z hz hzne => by
      have := hHeq z (hsub hz) (hpk.symm ▸ hzne)
      rw [hpk] at this
      rw [show F (h l (E.symm (l, z)).2) = H z / (z - (E (l, a)).2) from this, sub_mul,
        div_mul_cancel₀ _ (sub_ne_zero.2 hzne)]
  rw [← norm_mul, ← hform w hw hne]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => H z - v * (z - (E (l, a)).2))
    (isBounded_ball (x := c) (r := 2 * r))
    ((((hH.mono hsub).sub ((differentiableOn_id.sub_const _).const_mul v))).diffContOnCl_ball
      subset_rfl) (fun z hz => ?_) (by rwa [closure_ball c (ne_of_gt (mul_pos zero_lt_two hr))])
  rw [frontier_ball c ((mul_pos zero_lt_two hr).ne')] at hz
  have hzne : z ≠ (E (l, a)).2 := fun he => by
    rw [he, mem_sphere, dist_eq_norm] at hz
    exact hcentre.not_ge ((le_mul_of_one_le_left hr.le one_le_two).trans_eq hz.symm)
  rw [hform z (sphere_subset_closedBall hz) hzne, norm_mul, mul_comm]
  refine mul_le_mul ?_ (hcircle z hz) (norm_nonneg _) (mul_nonneg (by norm_num) hr.le)
  rw [mem_sphere, dist_eq_norm] at hz
  calc ‖z - (E (l, a)).2‖ = ‖(z - c) - ((E (l, a)).2 - c)‖ := by ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end IsFamilyChart

variable [CompactSpace X] [T2Space X] [ConnectedSpace X] [∀ l, CompactSpace (S l)]
  {h : ∀ l, X ≃ₜ S l} {d : ℕ}

/-- **General position is open in a family.** -/
theorem eventually_isInGeneralPosition (hh : HasFamilyCharts h)
    (hd : ∀ l, finrank ℂ (holomorphicOneForms (S l)) = d) {a : Λ → Fin d → X} {l₀ : Λ}
    (ha : ContinuousAt a l₀) (hinj : Injective (a l₀))
    (hgp : IsInGeneralPosition fun k => h l₀ (a l₀ k)) :
    ∀ᶠ l in 𝓝 l₀, IsInGeneralPosition fun k => h l (a l k) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · refine Eventually.of_forall fun l => ?_
    have : Subsingleton (holomorphicOneForms (S l)) := finrank_zero_iff.1 (hd l)
    exact injective_of_subsingleton _
  by_contra hbad
  have : (𝓝 l₀ ⊓ 𝓟 {l | ¬IsInGeneralPosition fun k => h l (a l k)}).NeBot :=
    frequently_mem_iff_neBot.1 (not_eventually.1 hbad)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (𝓝 l₀ ⊓ 𝓟 {l | ¬IsInGeneralPosition fun k => h l (a l k)})
  have hu₀ : (u : Filter Λ) ≤ 𝓝 l₀ := hu.trans inf_le_left
  have hubad : ∀ᶠ l in (u : Filter Λ), ¬IsInGeneralPosition fun k => h l (a l k) :=
    le_principal_iff.1 (hu.trans inf_le_right)
  -- coordinates at the points, small discs and their complement
  choose E hE haE using fun k => hh l₀ (a l₀ k)
  set c : Fin d → ℂ := fun k => (E k (l₀, a l₀ k)).2
  have hct : ∀ k, (l₀, c k) ∈ (E k).target := fun k => by
    rw [← (hE k).apply_eq (haE k)]
    exact (E k).map_source (haE k)
  have hcpt : ∀ k, ((E k).symm (l₀, c k)).2 = a l₀ k := fun k => by
    rw [← (hE k).apply_eq (haE k), (E k).left_inv (haE k)]
  obtain ⟨U, hU, hUd⟩ := (finite_range (a l₀)).t2_separation
  obtain ⟨r, hr, hr3⟩ : ∃ r > 0, ∀ k, ∀ w ∈ closedBall (c k) (3 * r),
      (l₀, w) ∈ (E k).target ∧ ((E k).symm (l₀, w)).2 ∈ U (a l₀ k) := by
    have hev : ∀ k, ∀ᶠ w in 𝓝 (c k),
        (l₀, w) ∈ (E k).target ∧ ((E k).symm (l₀, w)).2 ∈ U (a l₀ k) := fun k => by
      refine (((E k).open_target.preimage
        (by fun_prop : Continuous fun w : ℂ => (l₀, w))).eventually_mem (hct k)).and ?_
      refine ((IsFamilyChart.continuousAt_point (E := E k) (hct k)).comp
        (f := fun w : ℂ => (l₀, w)) (by fun_prop)).eventually ((hU _).2.mem_nhds ?_)
      exact (hcpt k).symm ▸ (hU _).1
    choose ρ hρ hball using fun k => Metric.eventually_nhds_iff_ball.1 (hev k)
    obtain ⟨ρ₀, hρ₀, hmin⟩ : ∃ ρ₀ > 0, ∀ k, ρ₀ ≤ ρ k := by
      refine ⟨Finset.univ.inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ ρ, ?_, fun k =>
        Finset.inf'_le _ (Finset.mem_univ k)⟩
      exact (Finset.lt_inf'_iff _).2 fun k _ => hρ k
    exact ⟨ρ₀ / 4, by linarith, fun k w hw => hball k w
      (closedBall_subset_ball (by linarith [hmin k]) hw)⟩
  set N : Fin d → Set X := fun k => {x | (l₀, x) ∈ (E k).source ∧
    (E k (l₀, x)).2 ∈ ball (c k) r}
  set A : Fin d → Set X := fun k => (fun w => ((E k).symm (l₀, w)).2) '' closedBall (c k) r
  have hN : ∀ k, IsOpen (N k) := fun k => by
    exact ((continuous_snd.comp_continuousOn ((E k).continuousOn.comp
      (f := fun x : X => (l₀, x)) (by fun_prop) fun _ hx => hx)).isOpen_inter_preimage
        ((E k).open_source.preimage (by fun_prop)) isOpen_ball)
  have hA : ∀ k, IsCompact (A k) := fun k => (isCompact_closedBall _ _).image_of_continuousOn
    fun w hw => ((IsFamilyChart.continuousAt_point (E := E k) (hr3 k w
      (closedBall_subset_closedBall (by linarith) hw)).1).comp
        (f := fun w : ℂ => (l₀, w)) (by fun_prop)).continuousWithinAt
  have hNA : ∀ k, N k ⊆ A k := fun k x hx => ⟨(E k (l₀, x)).2, ball_subset_closedBall hx.2, by
    show ((E k).symm (l₀, (E k (l₀, x)).2)).2 = x
    rw [← (hE k).apply_eq hx.1, (E k).left_inv hx.1]⟩
  set K : Set X := (⋃ k, N k)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hN).isClosed_compl.isCompact
  set K' : Set X := (⋃ k, A k)ᶜ
  have hK'K : K' ⊆ K := compl_subset_compl.2 (iUnion_mono hNA)
  have hK' : IsOpen K' := (isClosed_iUnion_of_finite fun k => (hA k).isClosed).isOpen_compl
  have hcirc₀ : ∀ k, ∀ w ∈ sphere (c k) (2 * r), ((E k).symm (l₀, w)).2 ∈ K' := by
    intro k w hw
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨j, v, hv, hvw⟩
    have hwb : w ∈ closedBall (c k) (3 * r) := mem_closedBall.2 (by rw [mem_sphere.1 hw]; linarith)
    have hvb : v ∈ closedBall (c j) (3 * r) := closedBall_subset_closedBall (by linarith) hv
    obtain rfl : j = k := by
      by_contra hne
      exact Disjoint.ne_of_mem (hUd (mem_range_self j) (mem_range_self k)
        fun he => hne (hinj he)) (hr3 j v hvb).2 (hr3 k w hwb).2 hvw
    have hs : (E j).symm (l₀, v) = (E j).symm (l₀, w) := by
      rw [(hE j).apply_symm (hr3 j v hvb).1, (hE j).apply_symm (hr3 j w hwb).1]
      exact Prod.ext rfl hvw
    obtain rfl : v = w := congrArg Prod.snd
      ((E j).symm.injOn (hr3 j v hvb).1 (hr3 j w hwb).1 hs)
    rw [mem_sphere] at hw
    linarith [mem_closedBall.1 hv]
  set k₀ : Fin d := ⟨0, hd0⟩
  obtain ⟨w₀, hw₀⟩ := (NormedSpace.sphere_nonempty (x := c k₀) (r := 2 * r)).2 (by linarith)
  set b : X := ((E k₀).symm (l₀, w₀)).2
  have hb : b ∈ K' := hcirc₀ k₀ w₀ hw₀
  -- what holds near `l₀`
  have hak : ∀ k, Tendsto (fun l => a l k) (𝓝 l₀) (𝓝 (a l₀ k)) := fun k =>
    (continuousAt_apply k _).tendsto.comp ha
  have hev : ∀ᶠ l in 𝓝 l₀, ∀ k,
      ((l, a l k) ∈ (E k).source ∧ (E k (l, a l k)).2 ∈ ball (c k) r) ∧
      a l k ∈ N k ∧ a l k ∈ U (a l₀ k) ∧
      (∀ w ∈ closedBall (c k) (3 * r),
        (l, w) ∈ (E k).target ∧ ((E k).symm (l, w)).2 ∈ U (a l₀ k)) ∧
      (∀ w ∈ sphere (c k) (2 * r), ((E k).symm (l, w)).2 ∈ K') ∧
      ∀ x ∈ A k, (l, x) ∈ (E k).source ∧ (E k (l, x)).2 ∈ ball (c k) (2 * r) := by
    refine eventually_all.2 fun k => ?_
    have hpair : Tendsto (fun l => (l, a l k)) (𝓝 l₀) (𝓝 (l₀, a l₀ k)) :=
      tendsto_id.prodMk_nhds (hak k)
    refine Eventually.and ?_ (Eventually.and ((hak k).eventually ((hN k).mem_nhds
      ⟨haE k, mem_ball_self hr⟩)) (Eventually.and ((hak k).eventually
        ((hU _).2.mem_nhds (hU _).1)) (Eventually.and ?_ (Eventually.and ?_ ?_))))
    · exact (hpair.eventually ((E k).open_source.mem_nhds (haE k))).and
        (hpair.eventually ((IsFamilyChart.continuousAt_coord (E := E k) (haE k)).eventually
          (isOpen_ball.mem_nhds (mem_ball_self hr))))
    · refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw => ?_
      exact ((E k).open_target.eventually_mem (hr3 k w hw).1).and
        ((IsFamilyChart.continuousAt_point (E := E k) (hr3 k w hw).1).eventually ((hU _).2.mem_nhds (hr3 k w hw).2))
    · refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw => ?_
      exact ((IsFamilyChart.continuousAt_point (E := E k) (hr3 k w (mem_closedBall.2
        (by rw [mem_sphere.1 hw]; linarith))).1)).eventually (hK'.mem_nhds (hcirc₀ k w hw))
    · refine (hA k).eventually_forall_of_forall_eventually fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := hx
      have hwt := (hr3 k w (closedBall_subset_closedBall (by linarith) hw)).1
      have hs : (l₀, ((E k).symm (l₀, w)).2) ∈ (E k).source :=
        (hE k).apply_symm hwt ▸ (E k).map_target hwt
      refine ((E k).open_source.eventually_mem hs).and
        ((IsFamilyChart.continuousAt_coord (E := E k) hs).eventually (isOpen_ball.mem_nhds ?_))
      rw [← (hE k).apply_symm hwt]
      show (E k ((E k).symm (l₀, w))).2 ∈ _
      rw [(E k).right_inv hwt]
      exact closedBall_subset_ball (by linarith) hw
  -- normalised functions with poles near `l₀`
  have hG : ∀ᶠ l in (u : Filter Λ), ∃ G : X → ℂ, G b = 0 ∧ (∀ x ∈ K, ‖G x‖ ≤ 1) ∧
      (∃ x ∈ K, ‖G x‖ = 1) ∧
      (∀ x ∉ range (a l), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => G ((h l).symm y)) (h l x)) ∧
      ∀ k, ∀ w ∈ closedBall (c k) (2 * r), w ≠ (E k (l, a l k)).2 →
        ‖G ((E k).symm (l, w)).2‖ * ‖w - (E k (l, a l k)).2‖ ≤ 3 * r := by
    filter_upwards [hu₀ hev, hubad] with l hl hl'
    set p : Fin d → S l := fun k => h l (a l k)
    have hpinj : Injective p := fun i j hij => hinj (by
      by_contra hne
      exact Disjoint.ne_of_mem (hUd (mem_range_self i) (mem_range_self j) hne)
        (hl i).2.2.1 (hl j).2.2.1 ((h l).injective hij))
    have : ConnectedSpace (S l) := (h l).surjective.connectedSpace (h l).continuous
    obtain ⟨F, hF⟩ := (not_isInGeneralPosition_iff (hd l) hpinj).1 hl'
    have hKp : ∀ x ∈ K, x ∉ range (a l) := by
      rintro _ hx ⟨k, rfl⟩
      exact hx (mem_iUnion.2 ⟨k, (hl k).2.1⟩)
    have hFc : ∀ x ∉ range (a l), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F : S l → ℂ) (h l x) := by
      intro x hx
      have hmem : h l x ∈ (range p)ᶜ := fun ⟨k, hk⟩ => hx ⟨k, (h l).injective hk⟩
      exact (F.2.1 _ hmem).mdifferentiableAt
        ((finite_range p).isClosed.isOpen_compl.mem_nhds hmem)
    set v : ℂ := (F : S l → ℂ) (h l b)
    have hcont : ContinuousOn (fun x => ‖(F : S l → ℂ) (h l x) - v‖) K := fun x hx =>
      (((hFc x (hKp x hx)).continuousAt.comp (h l).continuous.continuousAt).sub
        continuousAt_const).norm.continuousWithinAt
    obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn ⟨b, hK'K hb⟩ hcont
    set M := ‖(F : S l → ℂ) (h l x₁) - v‖
    have hbound : ∀ k, ∀ w ∈ closedBall (c k) (2 * r), w ≠ (E k (l, a l k)).2 →
        ‖(F : S l → ℂ) (h l ((E k).symm (l, w)).2) - v‖ * ‖w - (E k (l, a l k)).2‖ ≤
          3 * r * M := by
      intro k w hw hne
      obtain ⟨⟨hsrc, hcen⟩, -, -, hdisc, hcircle, -⟩ := hl k
      refine (hE k).norm_sub_mul_le F.2 (k := k) rfl hsrc hr
        (fun z hz => (hdisc z hz).1) (by rwa [← mem_ball_iff_norm]) ?_
        (fun z hz => hmax (hK'K (hcircle z hz))) hw hne
      rintro z hz hzne ⟨j, hj⟩
      have hzU := (hdisc z (closedBall_subset_closedBall (by linarith) hz)).2
      have hjz : a l j = ((E k).symm (l, z)).2 := (h l).injective hj
      obtain rfl : j = k := by
        by_contra hjk
        exact Disjoint.ne_of_mem (hUd (mem_range_self j) (mem_range_self k)
          fun he => hjk (hinj he)) (hl j).2.2.1 hzU hjz
      refine hzne ?_
      rw [hjz, ← (hE j).apply_symm (hdisc z (closedBall_subset_closedBall (by linarith) hz)).1,
        (E j).right_inv (hdisc z (closedBall_subset_closedBall (by linarith) hz)).1]
    have hM : 0 < M := by
      refine (norm_nonneg _).lt_of_ne fun hM0 => hF (funext fun k => ?_)
      -- a function constant outside the discs is constant off the poles
      have hconst : ∀ x ∉ range (a l), (F : S l → ℂ) (h l x) = v := by
        intro x hx
        by_cases hxK : x ∈ K
        · exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hmax hxK).trans_eq hM0.symm))
        · rw [mem_compl_iff, not_not, mem_iUnion] at hxK
          obtain ⟨j, hj⟩ := hxK
          obtain ⟨hxs, hxb⟩ := (hl j).2.2.2.2.2 x (hNA j hj)
          have hne : (E j (l, x)).2 ≠ (E j (l, a l j)).2 := fun he => hx ⟨j, (congrArg Prod.snd
            ((E j).injOn hxs (hl j).1.1 (by
              rw [(hE j).apply_eq hxs, (hE j).apply_eq (hl j).1.1, he]))).symm⟩
          have := hbound j _ (ball_subset_closedBall hxb) hne
          rw [show M = 0 from hM0.symm, mul_zero, ← (hE j).apply_eq hxs, (E j).left_inv hxs] at this
          exact sub_eq_zero.1 (norm_le_zero_iff.1
            (nonpos_of_mul_nonpos_left this (norm_pos_iff.2 (sub_ne_zero.2 hne))))
      refine Tendsto.limUnder_eq ((tendsto_mul_of_principalPart (G := (F : S l → ℂ) ∘
        (chartAt ℂ (p k)).symm) (g := fun _ => v) (a := 0) continuousAt_const ?_))
      filter_upwards [(tendsto_chartAt_symm_punctured (p k)).eventually
        (eventually_notMem_range k)] with w hw
      rw [zero_div, zero_add, comp_apply, ← (h l).apply_symm_apply ((chartAt ℂ (p k)).symm w)]
      exact hconst _ fun ⟨j, hj⟩ => hw ⟨j, by
        show h l (a l j) = _
        rw [hj, (h l).apply_symm_apply]⟩
    refine ⟨fun x => ((F : S l → ℂ) (h l x) - v) / (M : ℂ), by simp [v], fun x hx => ?_,
      ⟨x₁, hx₁, by simp [M, hM.ne']⟩, fun x hx => ?_, fun k w hw hne => ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
      exact hmax hx
    · simp only [(h l).apply_symm_apply]
      simp only [div_eq_mul_inv]
      exact ((hFc x hx).sub mdifferentiableAt_const).mul mdifferentiableAt_const
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_mul_eq_mul_div,
        div_le_iff₀ hM]
      exact hbound k w hw hne
  choose! G hGb hGK hG1 hGd hGp using fun l => @id
    (∃ G : X → ℂ, G b = 0 ∧ (∀ x ∈ K, ‖G x‖ ≤ 1) ∧ (∃ x ∈ K, ‖G x‖ = 1) ∧
      (∀ x ∉ range (a l), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => G ((h l).symm y)) (h l x)) ∧
      ∀ k, ∀ w ∈ closedBall (c k) (2 * r), w ≠ (E k (l, a l k)).2 →
        ‖G ((E k).symm (l, w)).2‖ * ‖w - (E k (l, a l k)).2‖ ≤ 3 * r)
  -- the limit near a point off the poles
  have hlim : ∀ x ∉ range (a l₀), ∃ (e : OpenPartialHomeomorph (Λ × X) (Λ × ℂ)) (R : ℝ)
      (H : ℂ → ℂ), IsFamilyChart h e ∧ (l₀, x) ∈ e.source ∧ 0 < R ∧
      DifferentiableOn ℂ H (ball (e (l₀, x)).2 R) ∧
      (∀ᶠ y in 𝓝 x, y ∉ range (a l₀) ∧ (l₀, y) ∈ e.source ∧
        Tendsto (fun l => G l y) u (𝓝 (H (e (l₀, y)).2))) ∧
      ∀ y : Λ → X, Tendsto y u (𝓝 x) → Tendsto (fun l => G l (y l)) u (𝓝 (H (e (l₀, x)).2)) := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := hh l₀ x
    set z := (e (l₀, x)).2
    have hzt : (l₀, z) ∈ e.target := by
      rw [← he.apply_eq hxe]
      exact e.map_source hxe
    have hzx : (e.symm (l₀, z)).2 = x := by rw [← he.apply_eq hxe, e.left_inv hxe]
    obtain ⟨R, hR, hRb⟩ : ∃ R > 0, ∀ w ∈ closedBall z R,
        (l₀, w) ∈ e.target ∧ (e.symm (l₀, w)).2 ∉ range (a l₀) := by
      have : ∀ᶠ w in 𝓝 z, (l₀, w) ∈ e.target ∧ (e.symm (l₀, w)).2 ∉ range (a l₀) := by
        refine ((e.open_target.preimage
          (by fun_prop : Continuous fun w : ℂ => (l₀, w))).eventually_mem hzt).and ?_
        exact ((IsFamilyChart.continuousAt_point (E := e) hzt).comp (f := fun w : ℂ => (l₀, w))
          (by fun_prop)).eventually (((finite_range (a l₀)).isClosed.isOpen_compl).mem_nhds
            (show (e.symm (l₀, z)).2 ∉ range (a l₀) by rwa [hzx]))
      obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 this
      exact ⟨ε / 2, half_pos hε, fun w hw => hεb w (closedBall_subset_ball (half_lt_self hε) hw)⟩
    -- a bound on the disc
    set Y : Set X := (fun w => (e.symm (l₀, w)).2) '' closedBall z R
    have hYc : IsCompact Y := (isCompact_closedBall _ _).image_of_continuousOn fun w hw =>
      ((IsFamilyChart.continuousAt_point (E := e) (hRb w hw).1).comp (f := fun w : ℂ => (l₀, w))
        (by fun_prop)).continuousWithinAt
    obtain ⟨δ, hδ, hδb⟩ : ∃ δ > 0, ∀ k, ∀ y ∈ Y ∩ A k, δ < ‖(E k (l₀, y)).2 - c k‖ := by
      have hk : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ Y ∩ A k, δ < ‖(E k (l₀, y)).2 - c k‖ := by
        intro k
        refine (hYc.inter_right (hA k).isClosed).eventually_forall_of_forall_eventually
          (x₀ := (0 : ℝ)) (P := fun δ y => δ < ‖(E k (l₀, y)).2 - c k‖) (fun y hy => ?_) |>.filter_mono
            nhdsWithin_le_nhds
        have hys := (hev.self_of_nhds k).2.2.2.2.2 y hy.2
        have hpos : (0 : ℝ) < ‖(E k (l₀, y)).2 - c k‖ := by
          refine norm_pos_iff.2 (sub_ne_zero.2 fun he' => ?_)
          obtain ⟨w, hw, rfl⟩ := hy.1
          refine (hRb w hw).2 ⟨k, ?_⟩
          rw [← hcpt k, ← he', ← (hE k).apply_eq hys.1, (E k).left_inv hys.1]
        exact continuousAt_fst.eventually_lt ((((IsFamilyChart.continuousAt_coord (E := E k) hys.1).comp
          (f := fun q : ℝ × X => (l₀, q.2)) (x := (0, y)) (by fun_prop)).sub continuousAt_const).norm) hpos
      obtain ⟨δ, hδ, hδ'⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 hk)).exists
      exact ⟨δ, hδ, hδ'⟩
    have hbdd : ∀ᶠ l in (u : Filter Λ), DifferentiableOn ℂ
        (fun w => G l (e.symm (l, w)).2) (ball z R) ∧
        ∀ w ∈ ball z R, ‖G l (e.symm (l, w)).2‖ ≤ max 1 (3 * r / δ) := by
      have h1 : ∀ᶠ l in 𝓝 l₀, ∀ w ∈ closedBall z R, (l, w) ∈ e.target ∧
          (∀ k, a l k ≠ (e.symm (l, w)).2) ∧ ∀ k, (e.symm (l, w)).2 ∈ N k →
            δ < ‖(E k (l, (e.symm (l, w)).2)).2 - (E k (l, a l k)).2‖ := by
        refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw => ?_
        have hpt := IsFamilyChart.continuousAt_point (E := e) (hRb w hw).1
        refine Eventually.and (e.open_target.eventually_mem (hRb w hw).1) (Eventually.and ?_ ?_)
        · refine eventually_all.2 fun k => ?_
          have hlimk : Tendsto (fun q : Λ × ℂ => a q.1 k) (𝓝 (l₀, w)) (𝓝 (a l₀ k)) :=
            (hak k).comp continuousAt_fst
          exact (hlimk.prodMk_nhds hpt).eventually
            (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds
              fun he' => (hRb w hw).2 ⟨k, he'⟩)
        · refine eventually_all.2 fun k => ?_
          by_cases hk : (e.symm (l₀, w)).2 ∈ A k
          · have hs := (hev.self_of_nhds k).2.2.2.2.2 _ hk
            have hc1 : ContinuousAt (fun q : Λ × ℂ => (E k (q.1, (e.symm q).2)).2) (l₀, w) :=
              ContinuousAt.comp (g := fun q : Λ × X => (E k q).2) (f := fun q : Λ × ℂ => (q.1, (e.symm q).2))
                (IsFamilyChart.continuousAt_coord (E := E k) hs.1) (continuousAt_fst.prodMk hpt)
            have hc2 : ContinuousAt (fun q : Λ × ℂ => (E k (q.1, a q.1 k)).2) (l₀, w) :=
              ContinuousAt.comp (g := fun q : Λ × X => (E k q).2) (f := fun q : Λ × ℂ => (q.1, a q.1 k)) (x := (l₀, w))
                (IsFamilyChart.continuousAt_coord (E := E k) (haE k))
                (continuousAt_fst.prodMk ((hak k).comp (continuousAt_fst (p := (l₀, w)))))
            exact ((continuousAt_const.eventually_lt (hc1.sub hc2).norm
              (hδb k _ ⟨⟨w, hw, rfl⟩, hk⟩))).mono fun q hq _ => hq
          · exact (hpt.eventually ((hA k).isClosed.isOpen_compl.mem_nhds hk)).mono
              fun q hq hN' => absurd (hNA k hN') hq
      filter_upwards [hu₀ h1, hu₀ hev, hG] with l hl hl' hGl
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · obtain ⟨hwt, hwa, -⟩ := hl w (ball_subset_closedBall hw)
        have := (hGd l hGl _ fun ⟨k, hk⟩ => hwa k hk).comp w (he.holomorphic_symm l w hwt)
        simp only [comp_def, (h l).symm_apply_apply] at this
        exact (mdifferentiableAt_iff_differentiableAt.1 this).differentiableWithinAt
      · obtain ⟨-, hwa, hwδ⟩ := hl w (ball_subset_closedBall hw)
        by_cases hyK : (e.symm (l, w)).2 ∈ K
        · exact (hGK l hGl _ hyK).trans (le_max_left _ _)
        · rw [mem_compl_iff, not_not, mem_iUnion] at hyK
          obtain ⟨k, hk⟩ := hyK
          obtain ⟨hys, hyb⟩ := (hl' k).2.2.2.2.2 _ (hNA k hk)
          have hpos := hδ.trans (hwδ k hk)
          have := hGp l hGl k _ (ball_subset_closedBall hyb)
            (sub_ne_zero.1 (norm_pos_iff.1 hpos))
          rw [← (hE k).apply_eq hys, (E k).left_inv hys] at this
          refine (le_max_right _ _).trans' ((le_div_iff₀ hδ).2 ?_)
          exact (mul_le_mul_of_nonneg_left (hwδ k hk).le (norm_nonneg _)).trans this
    obtain ⟨H, hHd, hHu⟩ := exists_limit_of_bounded u hbdd
    have hseq : ∀ y : Λ → X, ∀ x', (l₀, x') ∈ e.source → (e (l₀, x')).2 ∈ ball z R →
        Tendsto y u (𝓝 x') → Tendsto (fun l => G l (y l)) u (𝓝 (H (e (l₀, x')).2)) := by
      intro y x' hx' hx'R hy
      have hpair : Tendsto (fun l => (l, y l)) u (𝓝 (l₀, x')) :=
        (tendsto_id.mono_left hu₀ : Tendsto id (u : Filter Λ) (𝓝 l₀)).prodMk_nhds hy
      have hw : Tendsto (fun l => (e (l, y l)).2) u (𝓝 (e (l₀, x')).2) :=
        (IsFamilyChart.continuousAt_coord (E := e) hx').tendsto.comp hpair
      obtain ⟨ρ, hρ1, hρR⟩ := exists_between (mem_ball.1 hx'R)
      have hunif := hHu ρ hρR (fun _ => id)
        fun v hv => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hv
      refine (hunif.tendsto_comp ((hHd.continuousOn.mono (closedBall_subset_ball hρR))
        _ (mem_closedBall.2 hρ1.le))
          (tendsto_nhdsWithin_iff.2 ⟨hw, (hw.eventually (isOpen_ball.mem_nhds
            (mem_ball.2 hρ1))).mono fun l hl => ball_subset_closedBall hl⟩)).congr' ?_
      filter_upwards [hpair.eventually (e.open_source.mem_nhds hx')] with l hl
      rw [id, ← he.apply_eq hl, e.left_inv hl]
    refine ⟨e, R, H, he, hxe, hR, hHd, ?_, fun y hy => hseq y x hxe (mem_ball_self hR) hy⟩
    have hcx : ContinuousAt (fun y : X => (e (l₀, y)).2) x :=
      (IsFamilyChart.continuousAt_coord (E := e) hxe).comp (f := fun y : X => (l₀, y)) (by fun_prop)
    filter_upwards [(finite_range (a l₀)).isClosed.isOpen_compl.mem_nhds hx,
      (e.open_source.preimage (by fun_prop)).mem_nhds hxe,
      hcx.eventually (isOpen_ball.mem_nhds (mem_ball_self hR))] with y hy hys hyR
    exact ⟨hy, hys, hseq _ y hys hyR tendsto_const_nhds⟩
  choose e R H he hxe hR hHd hHev hHy using hlim
  -- the limit function
  set g : X → ℂ := fun x => if hx : x ∈ range (a l₀) then 0 else
    H x hx (e x hx (l₀, x)).2
  have hg : ∀ x (hx : x ∉ range (a l₀)), g x = H x hx (e x hx (l₀, x)).2 := fun x hx => dif_neg hx
  have hgt : ∀ x, x ∉ range (a l₀) → ∀ y : Λ → X, Tendsto y u (𝓝 x) →
      Tendsto (fun l => G l (y l)) u (𝓝 (g x)) := fun x hx y hy => hg x hx ▸ hHy x hx y hy
  set p₀ : Fin d → S l₀ := fun k => h l₀ (a l₀ k)
  have hoff : ∀ s ∉ range p₀, (h l₀).symm s ∉ range (a l₀) := by
    rintro s hs ⟨k, hk⟩
    exact hs ⟨k, show h l₀ (a l₀ k) = s by rw [hk, (h l₀).apply_symm_apply]⟩
  have hmem : (fun s => g ((h l₀).symm s)) ∈ polarFunctions (κ := Empty) Empty.elim p₀ := by
    refine ⟨fun s hs => (MDifferentiableAt.mdifferentiableWithinAt ?_), fun k => ?_, fun k => ?_,
      fun k => k.elim⟩
    · set x := (h l₀).symm s
      have hx := hoff s hs
      have hhol := (he x hx).holomorphic l₀ x (hxe x hx)
      rw [(h l₀).apply_symm_apply] at hhol
      refine ((mdifferentiableAt_iff_differentiableAt.2 ((hHd x hx).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self (hR x hx))))).comp s hhol).congr_of_eventuallyEq ?_
      filter_upwards [(h l₀).symm.continuous.continuousAt.eventually (hHev x hx)] with t ⟨ht, _, htl⟩
      exact tendsto_nhds_unique (hgt _ ht _ tendsto_const_nhds) htl
    · exact dif_pos ⟨k, ((h l₀).symm_apply_apply _).symm⟩
    · have hmem := (hE k).slice_mem_maximalAtlas l₀
      have hsrc : p₀ k ∈ ((hE k).slice l₀).source := by
        show (l₀, (h l₀).symm (h l₀ (a l₀ k))) ∈ (E k).source
        rw [(h l₀).symm_apply_apply]
        exact haE k
      refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas _) hmem
        (mem_chart_source ℂ _) hsrc (Asymptotics.IsBigO.of_bound (3 * r) ?_)
      have hval : (hE k).slice l₀ (p₀ k) = c k := by
        show (E k (l₀, (h l₀).symm (h l₀ (a l₀ k)))).2 = _
        rw [(h l₀).symm_apply_apply]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((hE k).slice l₀).open_source.mem_nhds hsrc),
        mem_nhdsWithin_of_mem_nhds ((((hE k).slice l₀).continuousAt hsrc).eventually
          (isOpen_ball.mem_nhds (show (hE k).slice l₀ (p₀ k) ∈ ball (c k) r from
            hval ▸ mem_ball_self hr))), self_mem_nhdsWithin,
        eventually_notMem_range (p := p₀) k] with s hs hsb hne hsr
      rw [norm_one, mul_one, norm_mul, mul_comm, hval]
      set y := (h l₀).symm s
      have hne0 : (E k (l₀, y)).2 ≠ c k := fun he' => hne (((hE k).slice l₀).injOn hs hsrc
        (hval.symm ▸ he' : (hE k).slice l₀ s = (hE k).slice l₀ (p₀ k)))
      have hw : Tendsto (fun l => (E k (l, y)).2) u (𝓝 (E k (l₀, y)).2) :=
        (IsFamilyChart.continuousAt_coord (E := E k) hs).tendsto.comp
          ((tendsto_id.mono_left hu₀ : Tendsto id (u : Filter Λ) (𝓝 l₀)).prodMk_nhds
            tendsto_const_nhds)
      have hp : Tendsto (fun l => (E k (l, a l k)).2) u (𝓝 (c k)) :=
        (IsFamilyChart.continuousAt_coord (E := E k) (haE k)).tendsto.comp
          ((tendsto_id.mono_left hu₀ : Tendsto id (u : Filter Λ) (𝓝 l₀)).prodMk_nhds
            ((hak k).mono_left hu₀))
      refine le_of_tendsto ((hgt y (hoff s hsr) _ tendsto_const_nhds).norm.mul (hw.sub hp).norm) ?_
      filter_upwards [hu₀ hev, hG, (hw.sub hp).eventually_ne (sub_ne_zero.2 hne0)] with l hl hGl hnel
      obtain ⟨hys, hyb⟩ := (hl k).2.2.2.2.2 y (hNA k ⟨hs, hsb⟩)
      have := hGp l hGl k _ (ball_subset_closedBall hyb) (sub_ne_zero.1 hnel)
      rwa [← (hE k).apply_eq hys, (E k).left_inv hys] at this
  have : ConnectedSpace (S l₀) := (h l₀).surjective.connectedSpace (h l₀).continuous
  have hres : residueMap (κ := Empty) Empty.elim p₀ ⟨_, hmem⟩ = 0 := by
    by_contra hne
    exact (not_isInGeneralPosition_iff (hd l₀) (a := p₀) ((h l₀).injective.comp hinj)).2
      ⟨_, hne⟩ hgp
  -- without residue the limit is constant
  have hker : (⟨_, hmem⟩ : polarFunctions (κ := Empty) Empty.elim p₀) ∈
      LinearMap.range (componentFunctions p₀) := by
    rw [range_componentFunctions]
    exact hres
  obtain ⟨q, hq⟩ := hker
  have hgconst : ∀ x, x ∉ range (a l₀) → g x = g b := by
    have hval : ∀ x, x ∉ range (a l₀) → g x = q (ConnectedComponents.mk (h l₀ x)) := fun x hx => by
      have := congrFun (congrArg Subtype.val hq) (h l₀ x)
      simp only [(h l₀).symm_apply_apply] at this
      rw [← this]
      show (range p₀)ᶜ.indicator (fun s : S l₀ => q (ConnectedComponents.mk s)) (h l₀ x) = _
      exact indicator_of_mem (s := (range p₀)ᶜ) (fun ⟨k, hk⟩ => hx ⟨k, (h l₀).injective hk⟩) _
    intro x hx
    rw [hval x hx, hval b fun ⟨k, hk⟩ => hb (mem_iUnion.2
      ⟨k, hNA k (hk ▸ (hev.self_of_nhds k).2.1)⟩)]
    exact congrArg q (ConnectedComponents.coe_eq_coe'.2
      (PreconnectedSpace.connectedComponent_eq_univ (h l₀ b) ▸ mem_univ _))
  -- but it has modulus one somewhere on `K`
  have hKoff : ∀ x ∈ K, x ∉ range (a l₀) := by
    rintro _ hx ⟨k, rfl⟩
    exact hx (mem_iUnion.2 ⟨k, (hev.self_of_nhds k).2.1⟩)
  have hgb : g b = 0 := tendsto_nhds_unique (hgt b (hKoff b (hK'K hb)) _ tendsto_const_nhds)
    (tendsto_const_nhds.congr' (hG.mono fun l hl => (hGb l hl).symm))
  choose! y hyK hy1 using hG1
  obtain ⟨x, hxK, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (u.map y)
    (le_principal_iff.2 (hG.mono fun l hl => hyK l hl))
  have h1 : ‖g x‖ = 1 := tendsto_nhds_unique (hgt x (hKoff x hxK) y hx).norm
    (tendsto_const_nhds.congr' (hG.mono fun l hl => (hy1 l hl).symm))
  rw [hgconst x (hKoff x hxK), hgb, norm_zero] at h1
  exact zero_ne_one h1

end FloerAnalysis.Diag

end
