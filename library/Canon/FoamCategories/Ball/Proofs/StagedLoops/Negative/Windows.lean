/-
Windows about a crossing of the rest at the level of a swept arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.DiscRuns
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Strand
import Canon.FoamCategories.Ball.Proofs.StagedLoops.SweptRegular

/-!
# Windows about a crossing

At the level of a crossing of the rest the arc passes over or under it once.  A small disc about
its shadow meets the position of this level in three runs, along two of which the level rises and
along the third the place falls.

## Main definitions and results

* `FloerLinks.Sweep.IsCrossingWindows`: the windows, the disc and the strands over the level.
* `FloerLinks.Sweep.IsSweepRest.exists_crossingWindows`: **windows exist.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open FloerLinks.MoveStep (OnArcs InArcs)
open Diagram (vertProj planeDet SameParam)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L M : Link (𝓡 3) Space n} {i j k : Fin n} {a b : ℝ} {ρ : ℝ → ℝ}
  {c θ₁ θ₂ σ θ κ : ℝ}

/-- Windows of half width `w` about the parameters of an upper and a lower strand at a crossing
of the rest and about that of the arc at its place, the disc of radius `R` with its runs, the
strands over the level and a gap with the sign of the level that extends their difference. -/
structure IsCrossingWindows (M : Link (𝓡 3) Space n) (i : Fin n) (a b : ℝ) (ρ : ℝ → ℝ) (c σ : ℝ)
    (j k : Fin n) (θ κ u₀ : ℝ) (γ γ' : ℝ → Space) (E : ℝ → ℝ) (w R : ℝ) (lo hi : Fin 3 → ℝ) :
    Prop where
  /-- The crossing is strictly between the ends of the arc. -/
  inside : |M j θ 0| < 1
  /-- The strands have one level there. -/
  same_level : level M c σ k κ = level M c σ j θ
  /-- The lower strand is below. -/
  below : M k κ 2 < M j θ 2
  /-- The width is small. -/
  width : 0 < w ∧ w ≤ 1
  /-- The radius is positive. -/
  radius : 0 < R
  /-- The runs lie in the windows, about their middles. -/
  runs : ∀ q, ![θ, κ, u₀] q - w < lo q ∧ lo q < ![θ, κ, u₀] q ∧ ![θ, κ, u₀] q < hi q ∧
    hi q < ![θ, κ, u₀] q + w
  /-- The runs are what lies over the closed disc at the level. -/
  closed_iff : ∀ l x, dist (vertProj (sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l x))
    (vertProj (M j θ)) ≤ R ↔ OnArcs ![j, k, i] lo hi l x
  /-- Their insides are what lies over the open disc. -/
  open_iff : ∀ l x, dist (vertProj (sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l x))
    (vertProj (M j θ)) < R ↔ InArcs ![j, k, i] lo hi l x
  /-- The upper strand is smooth. -/
  smooth_upper : ContDiff ℝ ∞ γ
  /-- It passes the crossing. -/
  upper_zero : γ 0 = M j θ
  /-- The lower strand is smooth. -/
  smooth_lower : ContDiff ℝ ∞ γ'
  /-- It passes below the crossing. -/
  lower_zero : γ' 0 = M k κ
  /-- The gap is smooth. -/
  smooth_gap : ContDiff ℝ ∞ E
  /-- It is negative below the level. -/
  gap_neg : ∀ u < 0, E u < 0
  /-- It is positive above it. -/
  gap_pos : ∀ u, 0 < u → 0 < E u
  /-- It rises at it. -/
  gap_rise : 0 < deriv E 0
  /-- The upper window. -/
  upper : ∀ x ∈ Ioo (θ - w) (θ + w), OffArc i a b j x ∧ (M j θ 2 + M k κ 2) / 2 < M j x 2 ∧
    0 < deriv (level M c σ j) x ∧ γ (level M c σ j x - level M c σ j θ) = M j x ∧
    E (level M c σ j x - level M c σ j θ) =
      σ * (M j x 0 - γ' (level M c σ j x - level M c σ j θ) 0)
  /-- The lower window. -/
  lower : ∀ x ∈ Ioo (κ - w) (κ + w), OffArc i a b k x ∧ M k x 2 < (M j θ 2 + M k κ 2) / 2 ∧
    0 < deriv (level M c σ k) x ∧ γ' (level M c σ k x - level M c σ j θ) = M k x
  /-- The middle of the window of the arc. -/
  place : M i u₀ 0 = M j θ 0
  /-- The window of the arc. -/
  moving : ∀ x ∈ Ioo (u₀ - w) (u₀ + w), x ∈ Ioo a b ∧ |M i x 0| < 1 ∧
    deriv (fun u => M i u 0) x < 0

namespace IsSweepRest

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- A crossing of the rest is strictly between the ends of the arc. -/
theorem abs_place_lt (hj : OffArc i a b j θ) (hk : OffArc i a b k κ)
    (hp : planeProj (M j θ) = planeProj (M k κ)) (hlt : M k κ 2 < M j θ 2) : |M j θ 0| < 1 := by
  refine lt_of_le_of_ne (h.abs_le_one hj).1 fun he => ?_
  have e₀ : M j θ 0 = M k κ 0 := congrArg Prod.fst hp
  have key : ∀ {l : Fin n} {x : ℝ}, OffArc i a b l x → |M l x 0| = 1 → M l x 2 = 0 := by
    intro l x hl hx
    have hn := h.turned.inside l x hl
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_eq_sum_three] at hn
    have e : M l x 0 = L l x 2 ∧ M l x 2 = L l x 1 := by
      rw [h.cycled, cycleMap_apply]
      simp
    rw [e.2]
    rw [e.1] at hx
    nlinarith [sq_abs (L l x 2), sq_nonneg (L l x 0), sq_nonneg (L l x 1)]
  rw [key hj he, key hk (e₀ ▸ he)] at hlt
  exact lt_irrefl _ hlt

/-- Between the turns the place falls. -/
theorem deriv_place_neg {x : ℝ} (hx : x ∈ Ioo θ₁ θ₂) : deriv (fun u => M i u 0) x < 0 := by
  obtain ⟨ha, -, hb⟩ := h.turn_mem
  have hX : ContDiff ℝ ∞ fun u => M i u 0 := (contDiff_euclidean.1 (M.contDiff i)) 0
  have hne : ∀ y ∈ Ioo θ₁ θ₂, deriv (fun u => M i u 0) y ≠ 0 := fun y hy e =>
    (h.turn_only y ⟨(ha.trans hy.1).le, (hy.2.trans hb).le⟩ e).elim hy.1.ne' hy.2.ne
  have hc := (hX.continuous_deriv (by simp)).continuousOn (s := Ioo θ₁ θ₂)
  by_contra! hpos
  have hall : ∀ y ∈ Ioo θ₁ θ₂, 0 < deriv (fun u => M i u 0) y := fun y hy => by
    by_contra! hy0
    obtain ⟨z, hz, hz0⟩ := (convex_Ioo θ₁ θ₂).isPreconnected.intermediate_value hy hx hc
      ⟨hy0, hpos⟩
    exact hne z hz hz0
  have := strictMonoOn_of_deriv_pos (convex_Icc θ₁ θ₂) hX.continuous.continuousOn
    (fun y hy => hall y (by rwa [interior_Icc] at hy)) (left_mem_Icc.2 h.turn_mem.2.1.le)
    (right_mem_Icc.2 h.turn_mem.2.1.le) h.turn_mem.2.1
  linarith [h.turn_far.1, h.turn_far.2]

/-- A place strictly between the ends is passed once, between the turns. -/
theorem exists_middle {z : ℝ} (hz : |z| < 1) :
    ∃ u ∈ Ioo θ₁ θ₂, M i u 0 = z ∧ ∀ v ∈ Icc a b, M i v 0 = z → v = u := by
  obtain ⟨ha, h₁₂, hb⟩ := h.turn_mem
  obtain ⟨hf₁, hf₂⟩ := h.turn_far
  have hX : Continuous fun u => M i u 0 :=
    ((contDiff_euclidean.1 (M.contDiff i)) 0).continuous
  have hz' := abs_lt.1 hz
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo' h₁₂.le hX.continuousOn
    (show z ∈ Ioo (M i θ₂ 0) (M i θ₁ 0) from ⟨by linarith, by linarith⟩)
  refine ⟨u, hu, eu, fun v hv ev => ?_⟩
  have hv' : v ∈ Ioo θ₁ θ₂ := by
    constructor <;> by_contra! hle
    · have := h.place_mem_uIcc (Icc_subset_Icc le_rfl (h₁₂.trans hb).le)
        (fun y hy => ⟨hy.2.ne, (hy.2.trans h₁₂).ne⟩) ⟨hv.1, hle⟩
      rw [h.start, uIcc_of_le (by linarith), ev] at this
      linarith [this.1]
    · have := h.place_mem_uIcc (Icc_subset_Icc (ha.trans h₁₂).le le_rfl)
        (fun y hy => ⟨(h₁₂.trans hy.1).ne', hy.1.ne'⟩) ⟨hle, hv.2⟩
      rw [h.finish, uIcc_of_le (by linarith), ev] at this
      linarith [this.2]
  exact (strictAntiOn_of_deriv_neg (convex_Ioo θ₁ θ₂) hX.continuousOn fun y hy =>
    h.deriv_place_neg (by rwa [interior_Ioo] at hy)).injOn hv' hu (ev.trans eu.symm)

/-- Near a point of the rest between the ends all parameters are off the arc. -/
theorem eventually_offArc (hj : OffArc i a b j θ) (hin : |M j θ 0| < 1) :
    ∀ᶠ x in 𝓝 θ, OffArc i a b j x := by
  rcases eq_or_ne j i with rfl | hne
  · have hθ := hj.resolve_left (not_not.2 rfl)
    have h₁ : b < θ := hθ.1.lt_of_ne fun e => by simp [← e, h.finish] at hin
    have h₂ : θ < a + 2 * Real.pi := hθ.2.lt_of_ne fun e => by
      rw [e, M.periodic, h.start] at hin
      simp at hin
    filter_upwards [Icc_mem_nhds h₁ h₂] with x hx using Or.inr hx
  · exact .of_forall fun _ => Or.inl hne

/-- **Windows about a crossing of the rest**, for a disc as small as wanted. -/
theorem exists_crossingWindows (hσ : σ = 1 ∨ σ = -1) (hj : OffArc i a b j θ)
    (hk : OffArc i a b k κ) (hp : planeProj (M j θ) = planeProj (M k κ))
    (hlt : M k κ 2 < M j θ 2)
    (hneg : planeDet (vertProj (deriv (M j) θ)) (vertProj (deriv (M k) κ)) < 0) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ u₀ γ γ' E w R lo hi, R < R₀ ∧
      IsCrossingWindows M i a b ρ c σ j k θ κ u₀ γ γ' E w R lo hi := by
  have hc := h.pos.ne'
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hp₀, hp₁⟩ : M j θ 0 = M k κ 0 ∧ M j θ 1 = M k κ 1 := Prod.mk.inj hp
  have hne : M j θ ≠ M k κ := fun e => hlt.ne (by rw [e])
  set t₀ := level M c σ j θ with ht₀
  have ht₀' : level M c σ k κ = t₀ := by simp [ht₀, level, hp₀, hp₁]
  have hdj : IsDouble M (M j θ) :=
    ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, _, mem_iUnion.2 ⟨k, κ, rfl⟩, hne.symm, hp.symm⟩
  have hdk : IsDouble M (M k κ) :=
    ⟨mem_iUnion.2 ⟨k, κ, rfl⟩, _, mem_iUnion.2 ⟨j, θ, rfl⟩, hne, hp⟩
  have hlj := h.forward σ hσ j θ hj hdj
  have hlk := h.forward σ hσ k κ hk hdk
  have hin := h.abs_place_lt hj hk hp hlt
  obtain ⟨γ, wj, hγ, hwj, hγ₀, hγd, hγeq⟩ := exists_strand M hlj
  obtain ⟨γ', wk, hγ', hwk, hγ'₀, hγ'd, hγ'eq⟩ := exists_strand M hlk
  rw [ht₀'] at hγ'eq
  -- the gap
  have hlev : ∀ l x, deriv (level M c σ l) x = deriv (M l) x 0 - σ * c * deriv (M l) x 1 :=
    fun l x => by
      have hd : HasDerivAt (M l) (deriv (M l) x) x :=
        ((M.contDiff l).differentiable (by simp) x).hasDerivAt
      exact ((hasDerivAt_coord hd 0).sub ((hasDerivAt_coord hd 1).const_mul (σ * c))).deriv
  set F : ℝ → ℝ := fun u => σ * (γ u 0 - γ' u 0) with hF
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_const.mul (((contDiff_euclidean.1 hγ) 0).sub ((contDiff_euclidean.1 hγ') 0))
  have hFd : HasDerivAt F (σ * (deriv γ 0 0 - deriv γ' 0 0)) 0 :=
    ((hasDerivAt_coord ((hγ.differentiable (by simp) 0).hasDerivAt) 0).sub
      (hasDerivAt_coord ((hγ'.differentiable (by simp) 0).hasDerivAt) 0)).const_mul σ
  have hFpos : 0 < deriv F 0 := by
    have e₁ := congrArg (fun v : Space => v 0) hγd
    have e₂ := congrArg (fun v : Space => v 0) hγ'd
    simp only [PiLp.smul_apply, smul_eq_mul] at e₁ e₂
    have key : σ * (deriv γ 0 0 - deriv γ' 0 0) *
        (deriv (level M c σ j) θ * deriv (level M c σ k) κ) =
        -(c * planeDet (vertProj (deriv (M j) θ)) (vertProj (deriv (M k) κ))) := by
      rw [hlev j θ] at e₁ ⊢
      rw [hlev k κ] at e₂ ⊢
      simp only [planeDet, vertProj]
      simp
      linear_combination σ * (deriv (M k) κ 0 - σ * c * deriv (M k) κ 1) * e₁ -
        σ * (deriv (M j) θ 0 - σ * c * deriv (M j) θ 1) * e₂ +
        (c * deriv (M j) θ 1 * deriv (M k) κ 0 - c * deriv (M j) θ 0 * deriv (M k) κ 1) * hσ2
    rw [hFd.deriv]
    refine pos_of_mul_pos_left ?_ (mul_pos hlj hlk).le
    rw [key]
    nlinarith [mul_neg_of_pos_of_neg h.pos hneg]
  obtain ⟨E, u₂, hE, hu₂, hEF, hEn, hEp, hEd⟩ :=
    exists_signedExtension hFs (by simp [hF, hγ₀, hγ'₀, hp₀]) hFpos
  -- the middle of the arc
  obtain ⟨u₀, hu₀, hXu₀, huniq⟩ := h.exists_middle hin
  have hu₀' : u₀ ∈ Ioo a b :=
    ⟨h.turn_mem.1.trans hu₀.1, hu₀.2.trans h.turn_mem.2.2⟩
  -- the windows
  have hcoord : ∀ (l : Fin n) (m : Fin 3), Continuous fun x => M l x m := fun l m =>
    ((contDiff_euclidean.1 (M.contDiff l)) m).continuous
  have hup : ∀ᶠ x in 𝓝 θ, OffArc i a b j x ∧ (M j θ 2 + M k κ 2) / 2 < M j x 2 ∧
      |level M c σ j x - t₀| < u₂ := by
    refine (h.eventually_offArc hj hin).and ((((hcoord j 2).tendsto θ).eventually_const_lt
      (by linarith)).and (Tendsto.eventually_lt_const (v := 0) hu₂ ?_))
    simpa [ht₀] using (((contDiff_level M c σ j).continuous.sub continuous_const).abs.tendsto θ :
      Tendsto (fun x => |level M c σ j x - t₀|) (𝓝 θ) _)
  have hdown : ∀ᶠ x in 𝓝 κ, OffArc i a b k x ∧ M k x 2 < (M j θ 2 + M k κ 2) / 2 :=
    (h.eventually_offArc hk (hp₀ ▸ hin)).and
      (((hcoord k 2).tendsto κ).eventually_lt_const (by linarith))
  have hmid : ∀ᶠ x in 𝓝 u₀, x ∈ Ioo θ₁ θ₂ ∧ |M i x 0| < 1 :=
    Eventually.and (isOpen_Ioo.mem_nhds hu₀) (((hcoord i 0).abs.tendsto u₀).eventually_lt_const
      (by rw [hXu₀]; exact hin))
  obtain ⟨e₁, he₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hup
  obtain ⟨e₂, he₂, hb₂⟩ := Metric.eventually_nhds_iff.1 hdown
  obtain ⟨e₃, he₃, hb₃⟩ := Metric.eventually_nhds_iff.1 hmid
  set w := min (min (min wj wk) (min e₁ e₂)) (min e₃ 1)
  have hw : 0 < w := lt_min (lt_min (lt_min hwj hwk) (lt_min he₁ he₂)) (lt_min he₃ one_pos)
  have hdist : ∀ {x t e : ℝ}, x ∈ Ioo (t - w) (t + w) → w ≤ e → dist x t < e := fun hx he => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  -- the curves over the crossing
  obtain ⟨B, -, hB⟩ := h.exists_sweptFamily (V := ℝ) (r := fun _ => sideLine c σ t₀)
    (s := fun _ => σ) (by unfold sideLine; fun_prop) contDiff_const
    (fun _ z => one_le_norm_of_side hσ _)
  have hB0 := hB 0
  have hoff : ∀ {l x}, OffArc i a b l x → B 0 l x = M l x := fun hl => h.swept_off hB0 hl
  have harc : ∀ {x}, x ∈ Ioo a b → |M i x 0| ≤ 1 →
      B 0 i x 0 = M i x 0 ∧ B 0 i x 1 = σ * (M i x 0 - t₀) / c := fun {x} hx hx1 => by
    refine ⟨swept_apply_zero hB0 i x, ?_⟩
    rw [h.swept_apply_one hB0 (Ioo_subset_Icc_self hx), h.crest x hx hx1, sideLine]
    field_simp
  have hdf : ∀ l x, deriv (fun u => vertProj (B 0 l u)) x = vertProj (deriv (B 0 l) x) :=
    fun l x => Diagram.deriv_vertProj_comp (((B 0).contDiff l).differentiable (by simp) x)
  obtain ⟨P, hP⟩ := h.projection
  have himm : ∀ {l x}, (∀ᶠ y in 𝓝 x, OffArc i a b l y) →
      deriv (fun u => vertProj (B 0 l u)) x ≠ 0 := fun {l x} hl => by
    have e : (fun u => vertProj (B 0 l u)) =ᶠ[𝓝 x] P l :=
      hl.mono fun y hy => by rw [hP.1]; simp [hoff hy]
    rw [e.deriv_eq]
    exact P.deriv_ne_zero l x
  have hthree : ∀ q, vertProj (B 0 (![j, k, i] q) (![θ, κ, u₀] q)) = vertProj (M j θ) := by
    intro q
    fin_cases q
    · exact congrArg vertProj (hoff hj)
    · show vertProj (B 0 k κ) = _
      rw [hoff hk]
      ext m
      fin_cases m <;> simp [vertProj, hp₀, hp₁]
    · obtain ⟨b₀, b₁⟩ := harc hu₀' (hXu₀.symm ▸ hin.le)
      show vertProj (B 0 i u₀) = _
      ext m
      fin_cases m
      · simp [vertProj, b₀, hXu₀]
      · simp [vertProj, b₁, hXu₀, ht₀, level]
        field_simp
        linear_combination M j θ 1 * hσ2
  have hsame : ∀ {l m : Fin n} {x y : ℝ}, M l x = M m y → SameParam l m x y := fun e =>
    M.injective e
  obtain ⟨R₁, hR₁, hdisc⟩ := exists_discRuns (f := fun l x => vertProj (B 0 l x))
    (fun l => Diagram.vertProjL.contDiff.comp ((B 0).contDiff l))
    (fun l x => by simp only [(B 0).periodic l x]) hthree
    (fun q => by
      fin_cases q
      · exact himm (h.eventually_offArc hj hin)
      · exact himm (h.eventually_offArc hk (hp₀ ▸ hin))
      · intro h0
        have hv : deriv (B 0 i) u₀ 0 = deriv (fun u => M i u 0) u₀ :=
          (h.deriv_swept_arc hB0 (by unfold sideLine; fun_prop) hu₀').1
        have h0' : deriv (fun u => vertProj (B 0 i u)) u₀ = 0 := h0
        rw [hdf] at h0'
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0'
        simp [vertProj, hv] at this
        exact (h.deriv_place_neg hu₀).ne this)
    (fun l x e => by
      obtain ⟨z, hz⟩ := exists_reduced i a b l x
      rw [← ((B 0).periodic l).int_mul z x] at e
      have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
      simp [vertProj] at e₀ e₁
      rcases hz with ⟨rfl, hx⟩ | hx
      · rw [swept_apply_zero hB0] at e₀
        refine ⟨2, rfl, -z, ?_⟩
        have := huniq _ (Ioo_subset_Icc_self hx) e₀
        show x - u₀ = _
        push_cast
        linarith
      · rw [hoff hx] at e₀ e₁
        have exz : planeProj (M j θ) = planeProj (M l (x + z * (2 * Real.pi))) := by
          simp [planeProj, e₀, e₁]
        have hshift : M l x = M l (x + z * (2 * Real.pi)) := ((M.periodic l).int_mul z x).symm
        rcases eq_or_eq_of_double ⟨P, hP⟩ (mem_iUnion.2 ⟨j, θ, rfl⟩) (mem_iUnion.2 ⟨k, κ, rfl⟩)
          (mem_iUnion.2 ⟨l, _, rfl⟩) hne hp exz with g | g
        · exact ⟨0, hsame (hshift.trans g)⟩
        · exact ⟨1, hsame (hshift.trans g)⟩) hw
  set R := min R₀ R₁ / 2
  have hR : 0 < R := half_pos (lt_min hR₀ hR₁)
  obtain ⟨lo, hi, hruns, hiff⟩ := hdisc R hR ((half_lt_self (lt_min hR₀ hR₁)).trans_le
    (min_le_right _ _))
  refine ⟨u₀, γ, γ', E, w, R, lo, hi,
    (half_lt_self (lt_min hR₀ hR₁)).trans_le (min_le_left _ _),
    hin, ht₀', hlt, ⟨hw, (min_le_right _ _).trans (min_le_right _ _)⟩, hR, hruns, fun l x => ?_,
    fun l x => ?_, hγ, hγ₀, hγ', hγ'₀, hE, hEn, hEp, hEd, fun x hx => ?_, fun x hx => ?_, hXu₀,
    fun x hx => ?_⟩
  · rw [← hB0]
    exact (hiff l x).1
  · rw [← hB0]
    exact (hiff l x).2
  · obtain ⟨h₁, h₂, h₃⟩ := hb₁ (hdist hx
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)))
    have hwle : w ≤ wj := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    obtain ⟨h₄, h₅⟩ := hγeq x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨h₁, h₂, h₄, h₅, by rw [hEF _ h₃.le, hF, ← h₅]⟩
  · obtain ⟨h₁, h₂⟩ := hb₂ (hdist hx
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)))
    have hwle : w ≤ wk := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    obtain ⟨h₄, h₅⟩ := hγ'eq x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨h₁, h₂, h₄, h₅⟩
  · obtain ⟨h₁, h₂⟩ := hb₃ (hdist hx ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨⟨h.turn_mem.1.trans h₁.1, h₁.2.trans h.turn_mem.2.2⟩, h₂, h.deriv_place_neg h₁⟩

end IsSweepRest

end FloerLinks.Sweep

end
