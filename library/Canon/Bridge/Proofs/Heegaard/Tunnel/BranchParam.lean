/-
Coordinates of the two branches into a saddle outside a sublevel of a cut.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# The branches between a saddle and a cut

Where the two branches into a saddle above a cut cross the cut, the crossing is a graph over the
invariant product of the linear coordinates. A Möbius change of the coordinate along the branches
makes both crossings flat.

## Main definitions and results

* `Bridge.IsBranchParam H h q φ W`: coordinates near a segment of the branches in which the
  sublevel is `1 ≤ |z|` and the field is a positive multiple of `(u₁, u₂, -z)`;
* `Bridge.exists_isBranchParam`: they exist;
* `Bridge.IsBranchParam.exists_thin`: they can be made thin.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon Canon.IsFlowCut

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3}

/-- The segment of half length one of the last axis. -/
def axisSegment : Set E3 := {y | y 0 = 0 ∧ y 1 = 0 ∧ |y 2| ≤ 1}

/-- The field of the coordinates: away from the last axis and towards the plane. -/
def branchField (y : E3) : E3 := WithLp.toLp 2 ![y 0, y 1, -y 2]

/-- The segment is compact. -/
theorem isCompact_axisSegment : IsCompact axisSegment := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
    (f := fun z : ℝ => z • (EuclideanSpace.single 2 1 : E3)) (by fun_prop)).of_isClosed_subset
      (((isClosed_eq (f := fun y : E3 => y 0) (g := fun _ => 0) (by fun_prop) continuous_const).inter
        ((isClosed_eq (f := fun y : E3 => y 1) (g := fun _ => 0) (by fun_prop) continuous_const).inter
          (isClosed_le (f := fun y : E3 => |y 2|) (g := fun _ => 1) (by fun_prop)
            continuous_const)))) fun y hy => ⟨y 2, abs_le.1 hy.2.2, ?_⟩
  ext l
  fin_cases l <;> simp [hy.1, hy.2.1]

/-- The parametrisation is a local diffeomorphism of a neighbourhood of the segment, injective on
the segment, in which the sublevel of the cut is `1 ≤ |z|`, the field is a positive multiple of
`branchField`, and the segment runs to the saddle at the origin. -/
structure IsBranchParam (H : LinearZeroFlow M) (h : M.carrier → ℝ) (q : M.carrier)
    (φ : E3 → M.carrier) (W : Set E3) : Prop where
  isOpen : IsOpen W
  segment_subset : axisSegment ⊆ W
  isLocalDiffeomorphAt : ∀ y ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ y
  injOn : InjOn φ axisSegment
  map_zero : φ 0 = q
  tendsto_atTop : ∀ y ∈ axisSegment, Tendsto (fun t => H.flow t (φ y)) atTop (𝓝 q)
  sublevel_iff : ∀ y ∈ W, h (φ y) ≤ 0 ↔ 1 ≤ |y 2|
  exists_speed : ∀ y ∈ W, ∃ c : ℝ, 0 < c ∧
    differential (𝓡 3) (𝓡 3) φ y (c • branchField y) = H.field (φ y)

/-- The sign of a cut at a crossed point is that of the crossing time. -/
theorem le_zero_iff_crossTime {X : M.carrier → E3} {φ : ℝ → M.carrier → M.carrier}
    {h : M.carrier → ℝ} (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M.carrier}
    (hx : x ∈ crossed φ h) : h x ≤ 0 ↔ crossTime φ h x ≤ 0 := by
  have h0 := apply_crossTime hx
  constructor
  · intro hle
    by_contra! ht
    have := hh.pos_of_lt hφ (s := -crossTime φ h x) (t := 0) h0.ge (by linarith)
    rw [hφ.map_zero] at this
    linarith
  · intro ht
    by_contra! hpos
    rcases ht.lt_or_eq with ht | ht
    · have := hh.pos_of_lt hφ (s := 0) (t := -crossTime φ h x) (by rw [hφ.map_zero]; exact hpos.le)
        (by linarith)
      linarith
    · rw [ht, neg_zero, hφ.map_zero] at h0
      linarith

/-- A smooth function with a smooth left inverse near a point is a local diffeomorphism there. -/
theorem bijective_fderiv_of_leftInverse {f g : E3 → E3} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g (f y)) (h : ∀ᶠ z in 𝓝 y, g (f z) = z) :
    Bijective (fderiv ℝ f y) := by
  have e : (fderiv ℝ g (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ E3 := by
    rw [← fderiv_comp y hg hf, (show g ∘ f =ᶠ[𝓝 y] id from h).fderiv_eq, fderiv_id]
  have hi : Injective (fderiv ℝ f y) := fun a b hab => by
    have ha := DFunLike.congr_fun e a
    have hb := DFunLike.congr_fun e b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := (fderiv ℝ f y).toLinearMap)).1 hi⟩

open Classical in
/-- The two branches into a saddle of index one above a cut which they cross have coordinates. -/
theorem exists_isBranchParam {H : LinearZeroFlow M} {h : M.carrier → ℝ}
    (hh : IsFlowCut H.field h) {q : M.carrier} (hq : q ∈ H.zeros 1) (hhq : 0 < h q)
    (hcross : ∀ x, x ≠ q → Tendsto (fun t => H.flow t x) atTop (𝓝 q) → x ∈ crossed H.flow h) :
    ∃ φ W, IsBranchParam H h q φ W := by
  obtain ⟨P⟩ := nonempty_saddleParam H hq
  set D := saddleDomain P.radius
  have hD : IsOpen D := isOpen_saddleDomain _
  have hP : ∀ y ∈ D, ContMDiffAt (𝓡 3) (𝓡 3) ∞ P.map y := fun y hy =>
    (P.isLocalDiffeomorphAt y hy).contMDiffAt
  -- the points of the two branches with given invariant products
  set base : ℝ → ℝ × ℝ → E3 := fun σ p => WithLp.toLp 2 ![σ, σ * p.1, σ * p.2]
  have hbase : ∀ σ, ContDiff ℝ ∞ (base σ) := fun σ => by
    refine (contDiff_piLp 2).2 fun l => ?_
    fin_cases l
    · exact contDiff_const
    · exact contDiff_const.mul contDiff_fst
    · exact contDiff_const.mul contDiff_snd
  set Ω : Set (ℝ × ℝ) := {p | (base 1 p ∈ D ∧ P.map (base 1 p) ∈ crossed H.flow h) ∧
    base (-1) p ∈ D ∧ P.map (base (-1) p) ∈ crossed H.flow h}
  have hcr : IsOpen (crossed H.flow h) :=
    isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime H.isFlow hx).1
  have hΩo : IsOpen Ω := by
    have h1 : ∀ σ : ℝ, IsOpen {p | base σ p ∈ D ∧ P.map (base σ p) ∈ crossed H.flow h} := fun σ =>
      ((show ContinuousOn P.map D from fun y hy => (hP y hy).continuousAt.continuousWithinAt
        ).isOpen_inter_preimage hD hcr).preimage (hbase σ).continuous
    exact (h1 1).inter (h1 (-1))
  have hΩ0 : (0, 0) ∈ Ω := by
    have h1 : ∀ σ : ℝ, σ ≠ 0 →
        base σ (0, 0) ∈ D ∧ P.map (base σ (0, 0)) ∈ crossed H.flow h := fun σ hσ => by
      have h1 : base σ (0, 0) 1 = 0 := by simp [base]
      have h2 : base σ (0, 0) 2 = 0 := by simp [base]
      refine ⟨mem_saddleDomain_of_axis P.radius_pos h1 h2,
        hcross _ (fun e => hσ ?_) (P.tendsto_atTop h1 h2)⟩
      have := P.injOn_axis ⟨h1, h2⟩ (show (0 : E3) ∈ _ from ⟨rfl, rfl⟩) (e.trans P.map_zero.symm)
      simpa [base] using congrArg (fun z : E3 => z 0) this
    exact ⟨h1 1 one_ne_zero, h1 (-1) (by norm_num)⟩
  -- the heights of the crossings
  set C : ℝ → ℝ × ℝ → ℝ := fun σ p => exp (crossTime H.flow h (P.map (base σ p)))
  have hC : ∀ σ, σ = 1 ∨ σ = -1 → ∀ p ∈ Ω, ContDiffAt ℝ ∞ (C σ) p := fun σ hσ p hp => by
    obtain ⟨hD', hx⟩ : base σ p ∈ D ∧ P.map (base σ p) ∈ crossed H.flow h := by
      rcases hσ with rfl | rfl
      exacts [hp.1, hp.2]
    exact (((hh.contMDiffAt_crossTime H.isFlow hx).2.comp p
      ((hP _ hD').comp p (hbase σ).contMDiff.contMDiffAt)).contDiffAt).exp
  have hCpos : ∀ σ p, 0 < C σ p := fun σ p => exp_pos _
  -- the side of a crossing
  have hside : ∀ σ, σ = 1 ∨ σ = -1 → ∀ y ∈ D, (y 0 * y 1, y 0 * y 2) ∈ Ω → 0 < σ * y 0 →
      (h (P.map y) ≤ 0 ↔ C σ (y 0 * y 1, y 0 * y 2) ≤ σ * y 0) := by
    intro σ hσ y hy hp hpos
    obtain ⟨hD', hx⟩ : base σ (y 0 * y 1, y 0 * y 2) ∈ D ∧
        P.map (base σ (y 0 * y 1, y 0 * y 2)) ∈ crossed H.flow h := by
      rcases hσ with rfl | rfl
      exacts [hp.1, hp.2]
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set u := -log (σ * y 0)
    have he : exp (-u) = σ * y 0 := by rw [neg_neg, exp_log hpos]
    have heq : linFlow 1 u (base σ (y 0 * y 1, y 0 * y 2)) = y := by
      have he' : exp u = (σ * y 0)⁻¹ := by rw [exp_neg, exp_log hpos]
      have hne : y 0 ≠ 0 := fun h0 => by simp [h0] at hpos
      have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hpos
      ext l
      fin_cases l
      · simp only [Fin.zero_eta, (linFlow_one_apply _ _).1, he]
        show σ * y 0 * σ = y 0
        rw [mul_right_comm, hσσ, one_mul]
      · change linFlow 1 u _ 1 = y 1
        rw [(linFlow_one_apply _ _).2.1, he']
        show (σ * y 0)⁻¹ * (σ * (y 0 * y 1)) = y 1
        field_simp
      · change linFlow 1 u _ 2 = y 2
        rw [(linFlow_one_apply _ _).2.2, he']
        show (σ * y 0)⁻¹ * (σ * (y 0 * y 2)) = y 2
        field_simp
    have hfl := P.flow_map _ u hD' (by rwa [heq])
    rw [heq] at hfl
    rw [← hfl, le_zero_iff_crossTime hh H.isFlow (hh.crossTime_flow H.isFlow hx u).1,
      (hh.crossTime_flow H.isFlow hx u).2, ← he, ← le_neg_iff_add_nonpos_right]
    exact exp_le_exp.symm
  -- the Möbius change of coordinate
  set a : ℝ × ℝ → ℝ := fun p => 2 * C 1 p * C (-1) p / (C 1 p + C (-1) p)
  set b : ℝ × ℝ → ℝ := fun p => (C 1 p - C (-1) p) / (C 1 p + C (-1) p)
  have hsum : ∀ p, 0 < C 1 p + C (-1) p := fun p => add_pos (hCpos _ _) (hCpos _ _)
  have ha : ∀ p, 0 < a p := fun p =>
    div_pos (mul_pos (mul_pos two_pos (hCpos _ _)) (hCpos _ _)) (hsum p)
  have hb : ∀ p, |b p| < 1 := fun p => by
    rw [abs_div, abs_of_pos (hsum p), div_lt_one (hsum p), abs_lt]
    constructor <;> linarith [hCpos 1 p, hCpos (-1) p]
  have hab₁ : ∀ p, C 1 p * (1 - b p) = a p := fun p => by
    simp only [a, b]; field_simp [(hsum p).ne']; ring
  have hab₂ : ∀ p, C (-1) p * (1 + b p) = a p := fun p => by
    simp only [a, b]; field_simp [(hsum p).ne']; ring
  have hasm : ∀ p ∈ Ω, ContDiffAt ℝ ∞ a p := fun p hp =>
    ((contDiffAt_const.mul (hC 1 (.inl rfl) p hp)).mul (hC (-1) (.inr rfl) p hp)).div
      ((hC 1 (.inl rfl) p hp).add (hC (-1) (.inr rfl) p hp)) (hsum p).ne'
  have hbsm : ∀ p ∈ Ω, ContDiffAt ℝ ∞ b p := fun p hp =>
    ((hC 1 (.inl rfl) p hp).sub (hC (-1) (.inr rfl) p hp)).div
      ((hC 1 (.inl rfl) p hp).add (hC (-1) (.inr rfl) p hp)) (hsum p).ne'
  set pr : E3 → ℝ × ℝ := fun y => (y 2 * y 0, y 2 * y 1)
  have hpr : ContDiff ℝ ∞ pr :=
    (ContDiff.mul (f := fun y : E3 => y 2) (g := fun y : E3 => y 0) (by fun_prop)
      (by fun_prop)).prodMk
    (ContDiff.mul (f := fun y : E3 => y 2) (g := fun y : E3 => y 1) (by fun_prop) (by fun_prop))
  set den : E3 → ℝ := fun y => 1 - b (pr y) * y 2
  set θ : E3 → E3 := fun y => WithLp.toLp 2
    ![a (pr y) * y 2 / den y, y 0 * den y / a (pr y), y 1 * den y / a (pr y)]
  set V : Set E3 := {y | pr y ∈ Ω ∧ 0 < den y}
  have hbV : ContinuousOn den (pr ⁻¹' Ω) := fun y hy =>
    (continuousAt_const.sub (((hbsm _ hy).continuousAt.comp hpr.continuous.continuousAt).mul
      (by fun_prop : ContinuousAt (fun y : E3 => y 2) y))).continuousWithinAt
  have hV : IsOpen V := hbV.isOpen_inter_preimage (hΩo.preimage hpr.continuous) isOpen_Ioi
  have hθ : ∀ y ∈ V, ContDiffAt ℝ ∞ θ y := by
    rintro y ⟨hy, hd⟩
    have ha' : ContDiffAt ℝ ∞ (fun y => a (pr y)) y := (hasm _ hy).comp y hpr.contDiffAt
    have hd' : ContDiffAt ℝ ∞ den y := contDiffAt_const.sub (((hbsm _ hy).comp y hpr.contDiffAt
      ).mul (by fun_prop : ContDiffAt ℝ ∞ (fun y : E3 => y 2) y))
    refine (contDiffAt_piLp 2).2 fun l => ?_
    fin_cases l
    · exact (ha'.mul (by fun_prop : ContDiffAt ℝ ∞ (fun y : E3 => y 2) y)).div hd' hd.ne'
    · exact ((by fun_prop : ContDiffAt ℝ ∞ (fun y : E3 => y 0) y).mul hd').div ha' (ha _).ne'
    · exact ((by fun_prop : ContDiffAt ℝ ∞ (fun y : E3 => y 1) y).mul hd').div ha' (ha _).ne'
  have hθpr : ∀ y ∈ V, (θ y 0 * θ y 1, θ y 0 * θ y 2) = pr y := fun y hy => by
    have h1 := (ha (pr y)).ne'
    have h2 := hy.2.ne'
    refine Prod.ext ?_ ?_
    · show a (pr y) * y 2 / den y * (y 0 * den y / a (pr y)) = y 2 * y 0
      field_simp
    · show a (pr y) * y 2 / den y * (y 1 * den y / a (pr y)) = y 2 * y 1
      field_simp
  set W : Set E3 := V ∩ θ ⁻¹' D ∩ {y | y 2 ≠ 0 ∨ 0 < h (P.map (θ y))}
  have hθc : ContinuousOn θ V := fun y hy => (hθ y hy).continuousAt.continuousWithinAt
  have hW₁ : IsOpen (V ∩ θ ⁻¹' D) := hθc.isOpen_inter_preimage hV hD
  have hW : IsOpen W := by
    have hc : ContinuousOn (fun y => h (P.map (θ y))) (V ∩ θ ⁻¹' D) := fun y hy =>
      (hh.contMDiff.continuous.continuousAt.comp ((hP _ hy.2).continuousAt.comp
        (hθ y hy.1).continuousAt)).continuousWithinAt
    have := (hW₁.inter (isOpen_ne_fun (f := fun y : E3 => y 2) (g := fun _ => 0) (by fun_prop)
      continuous_const)).union (hc.isOpen_inter_preimage hW₁ (isOpen_Ioi (a := (0 : ℝ))))
    rw [← inter_union_distrib_left] at this
    exact this
  -- the points of the segment
  have hseg : ∀ y ∈ axisSegment, y ∈ W ∧ θ y 1 = 0 ∧ θ y 2 = 0 ∧
      θ y 0 = a (0, 0) * y 2 / (1 - b (0, 0) * y 2) := fun y hy => by
    obtain ⟨h0, h1, h2⟩ := hy
    have hp : pr y = (0, 0) := by simp [pr, h0, h1]
    have hd : 0 < den y := by
      simp only [den, hp]
      have : |b (0, 0) * y 2| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans_lt (hb _)
      linarith [(abs_lt.1 this).2]
    have e1 : θ y 1 = 0 := by simp [θ, h0]
    have e2 : θ y 2 = 0 := by simp [θ, h1]
    refine ⟨⟨⟨⟨hp ▸ hΩ0, hd⟩, mem_saddleDomain_of_axis P.radius_pos e1 e2⟩, ?_⟩, e1, e2,
      by simp [θ, den, hp]⟩
    by_cases hz : y 2 = 0
    · refine .inr ?_
      rw [show θ y = 0 by ext l; fin_cases l <;> simp [θ, hz, h0, h1], P.map_zero]
      exact hhq
    · exact .inl hz
  -- the change back
  set ι : E3 → E3 := fun y => WithLp.toLp 2
    ![y 1 * (a (y 0 * y 1, y 0 * y 2) + b (y 0 * y 1, y 0 * y 2) * y 0),
      y 2 * (a (y 0 * y 1, y 0 * y 2) + b (y 0 * y 1, y 0 * y 2) * y 0),
      y 0 / (a (y 0 * y 1, y 0 * y 2) + b (y 0 * y 1, y 0 * y 2) * y 0)]
  have hsub : ∀ y ∈ V, a (pr y) + b (pr y) * θ y 0 = a (pr y) / den y := fun y hy => by
    show a (pr y) + b (pr y) * (a (pr y) * y 2 / den y) = a (pr y) / den y
    have := hy.2.ne'
    field_simp
    simp only [den]; ring
  have hleft : ∀ y ∈ V, ι (θ y) = y := fun y hy => by
    have h1 := (ha (pr y)).ne'
    have h2 := hy.2.ne'
    ext l
    fin_cases l
    · show θ y 1 * (a _ + b _ * θ y 0) = y 0
      rw [hθpr y hy, hsub y hy]
      show y 0 * den y / a (pr y) * (a (pr y) / den y) = y 0
      field_simp
    · show θ y 2 * (a _ + b _ * θ y 0) = y 1
      rw [hθpr y hy, hsub y hy]
      show y 1 * den y / a (pr y) * (a (pr y) / den y) = y 1
      field_simp
    · show θ y 0 / (a _ + b _ * θ y 0) = y 2
      rw [hθpr y hy, hsub y hy]
      show a (pr y) * y 2 / den y / (a (pr y) / den y) = y 2
      field_simp
  have hbij : ∀ y ∈ V, Bijective (fderiv ℝ θ y) := fun y hy => by
    refine bijective_fderiv_of_leftInverse ((hθ y hy).differentiableAt (by simp)) ?_
      (eventually_of_mem (hV.mem_nhds hy) hleft)
    have hpθ : (θ y 0 * θ y 1, θ y 0 * θ y 2) ∈ Ω := by rw [hθpr y hy]; exact hy.1
    have hw : ContDiff ℝ ∞ fun z : E3 => (z 0 * z 1, z 0 * z 2) :=
      (ContDiff.mul (f := fun z : E3 => z 0) (g := fun z : E3 => z 1) (by fun_prop)
        (by fun_prop)).prodMk
      (ContDiff.mul (f := fun z : E3 => z 0) (g := fun z : E3 => z 2) (by fun_prop) (by fun_prop))
    have hs : ContDiffAt ℝ ∞
        (fun z : E3 => a (z 0 * z 1, z 0 * z 2) + b (z 0 * z 1, z 0 * z 2) * z 0) (θ y) :=
      (ContDiffAt.comp (g := a) (f := fun z : E3 => (z 0 * z 1, z 0 * z 2)) (θ y) (hasm _ hpθ)
          hw.contDiffAt).add
        ((ContDiffAt.comp (g := b) (f := fun z : E3 => (z 0 * z 1, z 0 * z 2)) (θ y) (hbsm _ hpθ)
          hw.contDiffAt).mul (by fun_prop : ContDiffAt ℝ ∞ (fun z : E3 => z 0) (θ y)))
    have hne : a (θ y 0 * θ y 1, θ y 0 * θ y 2) + b (θ y 0 * θ y 1, θ y 0 * θ y 2) * θ y 0 ≠ 0 := by
      rw [hθpr y hy, hsub y hy]
      exact (div_pos (ha _) hy.2).ne'
    refine (show ContDiffAt ℝ ∞ ι (θ y) from (contDiffAt_piLp 2).2 fun l => ?_).differentiableAt
      (by simp)
    fin_cases l
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : E3 => z 1) (θ y)).mul hs
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : E3 => z 2) (θ y)).mul hs
    · exact (by fun_prop : ContDiffAt ℝ ∞ (fun z : E3 => z 0) (θ y)).div hs hne
  refine ⟨P.map ∘ θ, W, ⟨hW, fun y hy => (hseg y hy).1, fun y hy => ?_, fun x hx y hy hxy => ?_,
    ?_, fun y hy => P.tendsto_atTop (hseg y hy).2.1 (hseg y hy).2.2.1, fun y hy => ?_,
    fun y hy => ⟨den y, hy.1.1.2, ?_⟩⟩⟩
  · exact (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hV.mem_nhds hy.1.1) fun z hz =>
        (hθ z hz).contMDiffAt) (by rw [mfderiv_eq_fderiv]; exact hbij y hy.1.1)).comp _ _
      (P.isLocalDiffeomorphAt _ hy.1.2)
  · have := P.injOn_axis ⟨(hseg x hx).2.1, (hseg x hx).2.2.1⟩
      ⟨(hseg y hy).2.1, (hseg y hy).2.2.1⟩ hxy
    rw [← hleft x (hseg x hx).1.1.1, this, hleft y (hseg y hy).1.1.1]
  · show P.map (θ 0) = q
    rw [show θ (0 : E3) = 0 by ext l; fin_cases l <;> simp [θ], P.map_zero]
  · obtain ⟨⟨⟨hy1, hd⟩, hyD⟩, hy3⟩ := hy
    have e := hθpr y ⟨hy1, hd⟩
    have hy0 : θ y 0 = a (pr y) * y 2 / den y := rfl
    have ha' := ha (pr y)
    have hb' := abs_lt.1 (hb (pr y))
    show h (P.map (θ y)) ≤ 0 ↔ _
    rcases lt_trichotomy (y 2) 0 with hz | hz | hz
    · have hpos : 0 < -1 * θ y 0 := by
        rw [hy0, neg_one_mul, neg_pos]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha' hz) hd
      rw [hside (-1) (.inr rfl) _ hyD (e ▸ hy1) hpos, e, abs_of_neg hz, hy0, neg_one_mul,
        ← neg_div, le_div_iff₀ hd, ← mul_le_mul_iff_left₀ (show 0 < 1 + b (pr y) by linarith)]
      rw [mul_right_comm, hab₂]
      simp only [den]
      constructor <;> intro hle <;> nlinarith
    · rw [hz, abs_zero]
      refine iff_of_false ?_ (by norm_num)
      exact not_le.2 (hy3.resolve_left fun hne => hne hz)
    · have hpos : 0 < 1 * θ y 0 := by
        rw [one_mul, hy0]
        exact div_pos (mul_pos ha' hz) hd
      rw [hside 1 (.inl rfl) _ hyD (e ▸ hy1) hpos, e, abs_of_pos hz, hy0, one_mul,
        le_div_iff₀ hd, ← mul_le_mul_iff_left₀ (show 0 < 1 - b (pr y) by linarith)]
      rw [mul_right_comm, hab₁]
      simp only [den]
      constructor <;> intro hle <;> nlinarith
  · rw [show differential (𝓡 3) (𝓡 3) (P.map ∘ θ) y (den y • branchField y) =
        differential (𝓡 3) (𝓡 3) P.map (θ y) (fderiv ℝ θ y (den y • branchField y)) from
      DFunLike.congr_fun (((hP _ hy.1.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hθ y hy.1.1).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv _]
    refine (congrArg _ ?_).trans (P.differential_rateMap hy.1.2)
    -- the velocity along the straight line with the given velocity
    set v := den y • branchField y
    have hv : v 0 = den y * y 0 ∧ v 1 = den y * y 1 ∧ v 2 = -(den y * y 2) := by
      simp [v, branchField]
    have hl : ∀ k : Fin 3, HasDerivAt (fun s : ℝ => y k + s * v k) (v k) 0 := fun k => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (y k)
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hp0 : HasDerivAt (fun s : ℝ => pr (y + s • v)) (0 : ℝ × ℝ) 0 := by
      have h1 := ((hl 2).mul (hl 0)).prodMk ((hl 2).mul (hl 1))
      simp only [zero_mul, add_zero, hv] at h1
      simp only [pr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv]
      refine h1.congr_deriv (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> ring
    have hy' : y + (0 : ℝ) • v = y := by simp
    have hconst : ∀ {f : ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ f (pr y) →
        HasDerivAt (fun s : ℝ => f (pr (y + s • v))) 0 0 := fun {f} hf => by
      have hf' : HasFDerivAt f (fderiv ℝ f (pr y)) (pr (y + (0 : ℝ) • v)) := by
        rw [hy']; exact (hf.differentiableAt (by simp)).hasFDerivAt
      exact (hf'.comp_hasDerivAt 0 hp0).congr_deriv (map_zero _)
    have hA := hconst (hasm _ hy.1.1.1)
    have hB : HasDerivAt (fun s : ℝ => den (y + s • v)) (-(b (pr y) * v 2)) 0 := by
      have h1 := ((hconst (hbsm _ hy.1.1.1)).mul (hl 2)).const_sub 1
      simp only [den, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simpa [hy'] using h1
    have hθv : HasDerivAt (fun s : ℝ => θ (y + s • v)) (fderiv ℝ θ y v) 0 := by
      have h1 : HasFDerivAt θ (fderiv ℝ θ y) (y + (0 : ℝ) • v) := by
        rw [hy']; exact ((hθ y hy.1.1).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hline
    have hcomp : ∀ l, HasDerivAt (fun s : ℝ => θ (y + s • v) l) (fderiv ℝ θ y v l) 0 := fun l =>
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hθv
    have hd0 : den (y + (0 : ℝ) • v) = den y := by rw [hy']
    have ha0 : a (pr (y + (0 : ℝ) • v)) = a (pr y) := by rw [hy']
    have h1 := (ha (pr y)).ne'
    have h2 := hy.1.1.2.ne'
    ext l
    refine (hcomp l).unique ?_
    fin_cases l
    · refine (((hA.mul (hl 2)).div hB (by rw [hd0]; exact h2)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [θ]
      · simp only [zero_mul, add_zero, hd0, ha0, hv, rateMap, morseSign]
        simp [θ]
        field_simp
        simp only [den]; ring
    · refine ((((hl 0).mul hB).div hA (by rw [ha0]; exact h1)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [θ]
      · simp only [zero_mul, add_zero, hd0, ha0, hv, rateMap, morseSign]
        simp [θ]
        field_simp
        simp only [den]; ring
    · refine ((((hl 1).mul hB).div hA (by rw [ha0]; exact h1)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [θ]
      · simp only [zero_mul, add_zero, hd0, ha0, hv, rateMap, morseSign]
        simp [θ]
        field_simp
        simp only [den]; ring

namespace IsBranchParam

variable {H : LinearZeroFlow M} {h : M.carrier → ℝ} {q : M.carrier} {φ : E3 → M.carrier}
  {W : Set E3}

/-- The coordinates can be scaled into a given open set about the segment, to be injective near
the cube of half side one. -/
theorem exists_thin (hφ : IsBranchParam H h q φ W) {O : Set M.carrier} (hO : IsOpen O)
    (hseg : φ '' axisSegment ⊆ O) :
    ∃ φ' W', IsBranchParam H h q φ' W' ∧ (∀ y : E3, (∀ k, |y k| ≤ 1) → y ∈ W') ∧
      InjOn φ' W' ∧ φ' '' W' ⊆ O := by
  have hc : ContinuousOn φ W := fun y hy =>
    (hφ.isLocalDiffeomorphAt y hy).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨W₁, hW₁, hKW₁, hinj⟩ := hφ.injOn.exists_isOpen_superset isCompact_axisSegment
    (fun y hy => hc.continuousAt (hφ.isOpen.mem_nhds (hφ.segment_subset hy)))
    fun y hy => by
      obtain ⟨Φ, hyΦ, hΦ⟩ := hφ.isLocalDiffeomorphAt y (hφ.segment_subset hy)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ, fun a ha b hb hab =>
        Φ.injOn ha hb (by rw [← hΦ ha, ← hΦ hb, hab])⟩
  set U := W ∩ W₁ ∩ (W ∩ φ ⁻¹' O)
  have hU : IsOpen U := (hφ.isOpen.inter hW₁).inter (hc.isOpen_inter_preimage hφ.isOpen hO)
  obtain ⟨δ, hδ, hthick⟩ := isCompact_axisSegment.exists_thickening_subset_open hU fun y hy =>
    ⟨⟨hφ.segment_subset hy, hKW₁ hy⟩, hφ.segment_subset hy, hseg (mem_image_of_mem φ hy)⟩
  set ε := δ / 4
  have hε : ε ≠ 0 := by positivity
  set S : E3 ≃L[ℝ] E3 := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => WithLp.toLp 2 ![ε * y 0, ε * y 1, y 2]
      map_add' := fun a b => by ext l; fin_cases l <;> simp [mul_add]
      map_smul' := fun c a => by ext l; fin_cases l <;> simp [mul_left_comm]
      invFun := fun y => WithLp.toLp 2 ![ε⁻¹ * y 0, ε⁻¹ * y 1, y 2]
      left_inv := fun a => by ext l; fin_cases l <;> simp [hε]
      right_inv := fun a => by ext l; fin_cases l <;> simp [hε] }
  have hS : ∀ y : E3, S y 0 = ε * y 0 ∧ S y 1 = ε * y 1 ∧ S y 2 = y 2 := fun y =>
    ⟨rfl, rfl, rfl⟩
  have hSseg : ∀ {y}, y ∈ axisSegment → S y = y := fun {y} hy => by
    ext l
    fin_cases l
    · simpa [hy.1] using (hS y).1
    · simpa [hy.2.1] using (hS y).2.1
    · exact (hS y).2.2
  refine ⟨φ ∘ S, S ⁻¹' U, ⟨hU.preimage S.continuous, fun y hy => ?_, fun y hy => ?_, ?_, ?_,
    fun y hy => by simpa [hSseg hy] using hφ.tendsto_atTop y hy, fun y hy => ?_, fun y hy => ?_⟩,
    fun y hy => hthick (Metric.mem_thickening_iff.2 ⟨(y 2) • EuclideanSpace.single 2 1,
      ⟨by simp, by simp, by simpa using hy 2⟩, ?_⟩), ?_, ?_⟩
  · show S y ∈ U
    rw [hSseg hy]
    exact ⟨⟨hφ.segment_subset hy, hKW₁ hy⟩, hφ.segment_subset hy, hseg (mem_image_of_mem φ hy)⟩
  · exact (S.toDiffeomorph.isLocalDiffeomorph y).comp _ _ (hφ.isLocalDiffeomorphAt _ hy.1.1)
  · intro a ha b hb hab
    rw [comp_apply, comp_apply, hSseg ha, hSseg hb] at hab
    exact hφ.injOn ha hb hab
  · simpa using hφ.map_zero
  · rw [comp_apply, hφ.sublevel_iff _ hy.1.1, (hS y).2.2]
  · obtain ⟨c, hc0, hc⟩ := hφ.exists_speed _ hy.1.1
    refine ⟨c, hc0, ?_⟩
    rw [show differential (𝓡 3) (𝓡 3) (φ ∘ S) y (c • branchField y) =
        differential (𝓡 3) (𝓡 3) φ (S y) (S (c • branchField y)) from
      DFunLike.congr_fun (((hφ.isLocalDiffeomorphAt _ hy.1.1).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp y (S : E3 →L[ℝ] E3).hasFDerivAt.hasMFDerivAt).mfderiv _]
    refine (congrArg _ ?_).trans hc
    ext l
    fin_cases l <;> simp [S, branchField]
  · rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three, (hS y).1, (hS y).2.1,
      (hS y).2.2]
    have h0 := hy 0
    have h1 := hy 1
    simp only [PiLp.smul_apply, PiLp.single_apply, Real.dist_eq, smul_eq_mul, sq_abs,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false, if_true, mul_zero,
      mul_one, sub_zero, sub_self]
    have e0 : y 0 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h0
    have e1 : y 1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h1
    simp only [ε, mul_pow]
    nlinarith [pow_pos hδ 2]
  · exact fun a ha b hb hab => S.injective (hinj ha.1.2 hb.1.2 hab)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2.2

end IsBranchParam

end Bridge

end
