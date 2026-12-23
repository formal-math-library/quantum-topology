/-
The frame of a negative crossing under a swept arc.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Pushed
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Scale

/-!
# The frame of a negative crossing

In coordinates scaled by a small `ε`, the level about a negative crossing of the rest and the
place about it, the strands are graphs over the level and the arc is a graph over the place.  The
positions of the arc lifted by bumps and the upper strand pushed along its level make families with
any bent gaps and moving graphs, all inside one disc.

## The proof

1. A small scale gives the frame (`IsCrossingWindows.exists_isScale`,
   `IsCrossingWindows.isBendFrame`).
2. The arc is lifted by the band and a bump (`scaledLift`); it stays away from the upper crossing
   point, near which there is only the upper run (`IsSweepRest.far_of_mem`,
   `IsSweepRest.upper_of_near`).
3. There the upper strand is pushed along its level by what the gap is bent (`scaledPush`).
4. A family with the three graphs over a disc, at rest outside it, is a bent family
   (`isBentFamily_of_graphs`).

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_bendFrame`: **the frame with its families.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter Metric
open FloerLinks.SphereLoops
open FloerLinks.MoveStep (OnArcs InArcs)
open Diagram (vertProj planeDet)
open Diagram.PlaneDiagram (OnArc)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A coordinate is no longer than the vector. -/
private theorem abs_apply_le (p : Space) (m : Fin 3) : |p m| ≤ ‖p‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le p m)

/-- A vector of the plane is no longer than its coordinates together. -/
private theorem norm_le_abs_add (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]

/-- The shadow does not lengthen. -/
private theorem dist_vertProj_le (p q : Space) : dist (vertProj p) (vertProj q) ≤ ‖p - q‖ := by
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp [vertProj]
  nlinarith [sq_nonneg (p 2 - q 2)]

/-- The linear coordinates scaled by `ε`: the level and the place. -/
private theorem exists_scaledMap {σ c ε : ℝ} (hσ : σ * σ = 1) (hc : c ≠ 0) (hε : ε ≠ 0) :
    ∃ T : Plane ≃L[ℝ] ℝ × ℝ, ∀ v, T v = ((v 0 - σ * c * v 1) / ε, σ * v 0 / (c * ε)) := by
  let T : Plane ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => ((v 0 - σ * c * v 1) / ε, σ * v 0 / (c * ε))
      invFun := fun p => !₂[c * ε * σ * p.2, σ * (c * ε * σ * p.2 - ε * p.1) / c]
      map_add' := fun v v' => by ext <;> simp <;> ring
      map_smul' := fun r v => by ext <;> simp <;> ring
      left_inv := fun v => by
        ext m
        fin_cases m <;> simp <;> field_simp
        · linear_combination v 0 * hσ
        · linear_combination (σ ^ 2 * 0 + v 0 * σ) * hσ + v 1 * c * hσ
      right_inv := fun p => by
        ext <;> simp <;> field_simp
        · linear_combination (-(c * σ * p.2) + p.1) * hσ
        · linear_combination p.2 * hσ }
  exact ⟨T.toContinuousLinearEquiv, fun v => rfl⟩

variable {n : ℕ} {L M K Q : Link (𝓡 3) Space n} {i j k : Fin n} {a b : ℝ} {ρ : ℝ → ℝ}
  {c θ₁ θ₂ σ θ κ u₀ w R r ε Y : ℝ} {γ γ' : ℝ → Space} {E : ℝ → ℝ} {lo hi : Fin 3 → ℝ}

/-- The lift of the line at the place `X` by the band `ψ₀` and the bump `ψ`, scaled back. -/
private def scaledLift (c σ X ε : ℝ) (ψ₀ ψ : ℝ → ℝ) (v : (Fin 5 → ℝ) × ℝ × ℝ) (z : ℝ) : ℝ :=
  -σ * ε / (4 * c) * (saturate v.2.1 * ψ₀ (σ * (z - X) / (c * ε)) +
    saturate v.2.2 * ψ (σ * (z - X) / (c * ε)))

/-- The lifts form a smooth family. -/
private theorem contDiff_scaledLift (X : ℝ) {ψ₀ ψ : ℝ → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀)
    (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => scaledLift c σ X ε ψ₀ ψ q.1 q.2 := by
  have h₁ : ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => saturate q.1.2.1 :=
    contDiff_saturate.comp (by fun_prop)
  have h₂ : ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => saturate q.1.2.2 :=
    contDiff_saturate.comp (by fun_prop)
  have hy : ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => σ * (q.2 - X) / (c * ε) := by
    fun_prop
  exact contDiff_const.mul ((h₁.mul (hψ₀.comp hy)).add (h₂.mul (hψ.comp hy)))

/-- Without parameters nothing is lifted. -/
private theorem scaledLift_zero (X : ℝ) (ψ₀ ψ : ℝ → ℝ) (z : ℝ) :
    scaledLift c σ X ε ψ₀ ψ 0 z = 0 := by
  simp [scaledLift, saturate]

/-- The lifts are as small as the scale. -/
private theorem abs_scaledLift_le (hσ : |σ| = 1) (hc : 0 < c) (hε : 0 < ε) (X : ℝ) {ψ₀ ψ : ℝ → ℝ}
    (hψ₀ : ∀ y, ψ₀ y ∈ Icc (0 : ℝ) 1) (hψ : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (v : (Fin 5 → ℝ) × ℝ × ℝ) (z : ℝ) : |scaledLift c σ X ε ψ₀ ψ v z| ≤ ε * (24 / c) / 4 := by
  rw [scaledLift]
  generalize σ * (z - X) / (c * ε) = y
  have h₁ : |saturate v.2.1 * ψ₀ y + saturate v.2.2 * ψ y| ≤ 24 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hψ₀ y).1, abs_of_nonneg (hψ y).1]
    nlinarith [abs_saturate_le v.2.1, abs_saturate_le v.2.2, abs_nonneg (saturate v.2.1),
      abs_nonneg (saturate v.2.2), (hψ₀ y).2, (hψ y).2, (hψ₀ y).1, (hψ y).1]
  rw [abs_mul, abs_div, abs_mul, abs_neg, hσ, one_mul, abs_of_pos hε,
    abs_of_pos (by positivity : 0 < 4 * c)]
  calc ε / (4 * c) * |saturate v.2.1 * ψ₀ y + saturate v.2.2 * ψ y|
      ≤ ε / (4 * c) * 24 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = ε * (24 / c) / 4 := by field_simp

/-- Only near the place something is lifted. -/
private theorem abs_sub_lt_of_scaledLift (hσ : |σ| = 1) (hc : 0 < c) (hε : 0 < ε) {X z : ℝ}
    {ψ₀ ψ : ℝ → ℝ} (hψ₀ : ∀ y, 2 * Y ≤ |y| → ψ₀ y = 0) (hψ : ∀ y, 2 * Y ≤ |y| → ψ y = 0)
    {v : (Fin 5 → ℝ) × ℝ × ℝ} (hz : scaledLift c σ X ε ψ₀ ψ v z ≠ 0) :
    |z - X| < ε * (2 * Y * c) := by
  by_contra! hle
  have hy : 2 * Y ≤ |σ * (z - X) / (c * ε)| := by
    rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos (mul_pos hc hε), le_div_iff₀ (mul_pos hc hε)]
    linarith
  exact hz (by simp [scaledLift, hψ₀ _ hy, hψ _ hy])

/-- The push of a strand at the level `t`: what the gap is bent there, scaled back. -/
private def scaledPush (E : ℝ → ℝ) (c ε t₀ : ℝ) (φ : ℝ → ℝ) (v : (Fin 5 → ℝ) × ℝ × ℝ) (t : ℝ) :
    ℝ :=
  ε * (bentGap (scaledGap E c ε) φ v.1 ((t - t₀) / ε + 5 / 2) -
    scaledGap E c ε ((t - t₀) / ε + 5 / 2))

/-- The pushes form a smooth family. -/
private theorem contDiff_scaledPush {t₀ : ℝ} {φ : ℝ → ℝ} (hE : ContDiff ℝ ∞ (scaledGap E c ε))
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => scaledPush E c ε t₀ φ q.1 q.2 := by
  have hs : ∀ m, ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => saturate (q.1.1 m) :=
    fun m => contDiff_saturate.comp (by fun_prop)
  have hx : ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ => (q.2 - t₀) / ε + 5 / 2 := by
    fun_prop
  have hd := hE.comp hx
  have hφ₁ := hφ.comp hx
  have hφ₂ := hφ.comp hx.neg
  have hb : ContDiff ℝ ∞ (foldBlend ∘ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ =>
    (q.2 - t₀) / ε + 5 / 2) := foldBlend.contDiff.comp hx
  simp only [scaledPush, bentGap, rawGap, Function.comp_def] at *
  fun_prop

/-- Beyond the folds nothing is pushed. -/
private theorem scaledPush_eq_zero {t₀ t : ℝ} {φ : ℝ → ℝ} {v : (Fin 5 → ℝ) × ℝ × ℝ}
    (ht : 7 ≤ |(t - t₀) / ε + 5 / 2|) : scaledPush E c ε t₀ φ v t = 0 := by
  rw [scaledPush, bentGap_eq_of_le _ φ v.1 ht, sub_self, mul_zero]

namespace IsSweepRest

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂) {f : ℝ → ℝ}
  (hQ : ∀ l x, Q l x = sweptCurve M i ρ σ f l x)

include h hQ

/-- A position of the arc keeps away from the points of the rest between its ends. -/
private theorem far_of_mem (hσ : |σ| = 1) (hj : OffArc i a b j θ) {x : ℝ} (hx : x ∈ Ioo a b) :
    min 3 (1 - |M j θ 0|) ≤ ‖Q i x - M j θ‖ := by
  rcases le_or_gt |M i x 0| 1 with h₁ | h₁
  · have hb := abs_apply_le (Q i x - M j θ) 2
    rw [PiLp.sub_apply, h.swept_apply_two hQ (Ioo_subset_Icc_self hx), h.crest x hx h₁] at hb
    refine (min_le_left _ _).trans (le_trans ?_ hb)
    have hz := h.abs_coord_le_one hj 2
    have h₂ := abs_sub_abs_le_abs_sub (4 * σ) (M j θ 2)
    rw [abs_mul, hσ] at h₂
    norm_num at h₂
    linarith
  · have hb := abs_apply_le (Q i x - M j θ) 0
    rw [PiLp.sub_apply, swept_apply_zero hQ] at hb
    refine (min_le_right _ _).trans (le_trans ?_ hb)
    linarith [abs_sub_abs_le_abs_sub (M i x 0) (M j θ 0)]

/-- **Near the upper crossing point there is only the upper run**, in every position. -/
private theorem upper_of_near (W : IsCrossingWindows M i a b ρ c σ j k θ κ u₀ γ γ' E w R lo hi)
    (hσ : |σ| = 1) (hj : OffArc i a b j θ)
    (hK : ∀ l x, K l x = sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l x)
    (h₁ : r ≤ min 3 (1 - |M j θ 0|)) (h₂ : r ≤ R) (h₃ : r ≤ (M j θ 2 - M k κ 2) / 2)
    {l : Fin n} {x : ℝ} (hx : Q l x ∈ ball (M j θ) r) :
    l = j ∧ ∃ z : ℤ, x + z * (2 * Real.pi) ∈ Icc (lo 0) (hi 0) := by
  obtain ⟨z, hz⟩ := exists_reduced i a b l x
  rw [mem_ball, dist_eq_norm, ← (Q.periodic l).int_mul z x] at hx
  rcases hz with ⟨rfl, hz⟩ | hz
  · exact absurd (h₁.trans (h.far_of_mem hQ hσ hj hz)) (not_le.2 hx)
  rw [h.swept_off hQ hz] at hx
  have hM : K l x = M l (x + z * (2 * Real.pi)) := by
    rw [← (K.periodic l).int_mul z x, h.swept_off hK hz]
  have hle : dist (vertProj (K l x)) (vertProj (M j θ)) ≤ R := by
    rw [hM]
    exact (dist_vertProj_le _ _).trans (hx.le.trans h₂)
  rw [hK] at hle
  obtain ⟨q, rfl, m, hm⟩ := (W.closed_iff l x).1 hle
  have hsame : Q (![j, k, i] q) (x + m * (2 * Real.pi)) =
      M (![j, k, i] q) (x + z * (2 * Real.pi)) := by
    rw [(Q.periodic _).int_mul m x, ← (Q.periodic _).int_mul z x, h.swept_off hQ hz]
  rw [← hsame] at hx
  fin_cases q
  · exact ⟨rfl, m, hm⟩
  · exfalso
    obtain ⟨ho, hlow, -⟩ := W.lower _ (W.mem_window (q := 1) hm)
    have hb := (abs_apply_le (Q k (x + m * (2 * Real.pi)) - M j θ) 2).trans_lt hx
    rw [PiLp.sub_apply, h.swept_off hQ ho] at hb
    linarith [(abs_lt.1 hb).1]
  · exact absurd (h₁.trans (h.far_of_mem hQ hσ hj (W.moving _ (W.mem_window (q := 2) hm)).1))
      (not_le.2 hx)

end IsSweepRest

/-- **A family with the graphs of a frame** over a disc, in three layers, which moves the position
`K` at rest only well inside the disc, is a bent family. -/
private theorem isBentFamily_of_graphs {I : Fin 3 → Fin n} {pos : Fin 3 → ℝ → ℝ}
    {β d ψ₀ φ ψ : ℝ → ℝ} (F : IsBendFrame I lo hi pos β d ψ₀ Y σ)
    {N : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) Space n} (hN : Link.IsLinkFamily N) {ctr o : Plane}
    {T : Plane ≃L[ℝ] ℝ × ℝ}
    (hT : ∀ p q : Plane, 0 < planeDet p q ↔ 0 < (T p).1 * (T q).2 - (T p).2 * (T q).1)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hR : 0 < R)
    (hshort : ∀ q, hi q < lo q + 2 * Real.pi)
    (hclosed : ∀ l x, dist (vertProj (K l x)) ctr ≤ R ↔ OnArcs I lo hi l x)
    (hopen : ∀ l x, dist (vertProj (K l x)) ctr < R ↔ InArcs I lo hi l x)
    (hrest : ∀ v l x, N v l x = K l x ∨
      dist (vertProj (K l x)) ctr ≤ R / 2 ∧ dist (vertProj (N v l x)) ctr < R)
    {U : Fin 3 → Set ℝ} (hU : ∀ q, IsOpen (U q)) (hUI : ∀ q, Icc (lo q) (hi q) ⊆ U q)
    (h₀ : ∀ v, ∀ x ∈ U 0, crossCoord T o (N v (I 0) x) =
      (pos 0 x, β (pos 0 x) + bentGap d φ v.1 (pos 0 x)))
    (h₁ : ∀ v, ∀ x ∈ U 1, crossCoord T o (N v (I 1) x) = (pos 1 x, β (pos 1 x)))
    (h₂ : ∀ v, ∀ x ∈ U 2, crossCoord T o (N v (I 2) x) =
      (movingGraph ψ₀ ψ v.2 (pos 2 x), pos 2 x))
    {m : ℝ} (hz₀ : ∀ v, ∀ x ∈ Icc (lo 0) (hi 0), m < N v (I 0) x 2 ∧ |N v (I 0) x 2| ≤ 1)
    (hz₁ : ∀ v, ∀ x ∈ Icc (lo 1) (hi 1), N v (I 1) x 2 < m ∧ |N v (I 1) x 2| ≤ 1)
    (hz₂ : ∀ v, ∀ x ∈ Icc (lo 2) (hi 2), N v (I 2) x 2 = 4 * σ)
    (hz : ∀ v v' q, ∀ x ∈ Icc (lo q) (hi q), N v (I q) x 2 = N v' (I q) x 2) :
    IsBentFamily N I lo hi pos ctr R T o β d ψ₀ φ ψ σ := by
  have hσ1 : |σ| = 1 := by rcases F.side with h | h <;> simp [h]
  have hσ2 : σ * σ = 1 := by rcases F.side with h | h <;> simp [h]
  have hx : ∀ v q, q ≠ 2 → ∀ x ∈ U q, (crossCoord T o (N v (I q) x)).1 = pos q x :=
    fun v q hq x hx => by
      fin_cases q
      exacts [congrArg Prod.fst (h₀ v x hx), congrArg Prod.fst (h₁ v x hx), absurd rfl hq]
  have hy : ∀ v, ∀ x ∈ U 2, (crossCoord T o (N v (I 2) x)).2 = pos 2 x :=
    fun v x hx => congrArg Prod.snd (h₂ v x hx)
  refine ⟨hN, ⟨F.lt, hshort, fun q q' l x hq hq' => ?_, hT, fun v l x => ?_, fun v l x => ?_,
    fun v v' l x hx => ?_, fun v => ?_, F.smooth_base, fun v => ?_, fun v q hq x hxI => ?_,
    fun v v' q hq x hxI => by rw [hx v q hq x (hUI q hxI), hx v' q hq x (hUI q hxI)],
    fun v x hxI => ?_, fun v x hxI => by rw [h₀ v x (hUI 0 hxI)],
    fun v x hxI => by rw [h₁ v x (hUI 1 hxI)], fun v x hxI => by rw [h₂ v x (hUI 2 hxI)],
    fun v x hx y hy => (hz₁ v y hy).1.trans (hz₀ v x hx).1, fun v q hq x hx y hy => ?_⟩,
    fun v q hq x hxI => hx v q hq x (hUI q hxI), fun v x hxI => hy v x (hUI 2 hxI), hz⟩
  · -- the heights tell the runs apart
    let tag : Space → Fin 3 := fun p => if 2 < |p 2| then 2 else if m < p 2 then 0 else 1
    have htag : ∀ q, ∀ y ∈ Icc (lo q) (hi q), tag (N 0 (I q) y) = q := fun q y hy => by
      fin_cases q
      · obtain ⟨hm, hb⟩ := hz₀ 0 y hy
        simp [tag, hm, show ¬2 < |N 0 (I 0) y 2| by linarith]
      · obtain ⟨hm, hb⟩ := hz₁ 0 y hy
        simp [tag, hm.le, show ¬2 < |N 0 (I 1) y 2| by linarith]
      · show tag (N 0 (I 2) y) = 2
        simp only [tag, hz₂ 0 y hy]
        rw [if_pos (by rw [abs_mul, hσ1]; norm_num)]
    obtain ⟨rfl, m, hm⟩ := hq
    obtain ⟨e', m', hm'⟩ := hq'
    have e₁ := htag q _ hm
    have e₂ := htag q' _ hm'
    rw [((N 0).periodic _).int_mul] at e₁ e₂
    exact e₁.symm.trans (e' ▸ e₂)
  · rw [← hclosed]
    rcases hrest v l x with e | ⟨h₁, h₂⟩
    · rw [e]
    · exact iff_of_true h₂.le (h₁.trans (by linarith))
  · rw [← hopen]
    rcases hrest v l x with e | ⟨h₁, h₂⟩
    · rw [e]
    · exact iff_of_true h₂ (h₁.trans_lt (by linarith))
  · have hge : R / 2 < dist (vertProj (K l x)) ctr :=
      lt_of_lt_of_le (by linarith) (not_lt.1 fun hlt => hx ((hopen l x).1 hlt))
    have hev : ∀ᶠ y in 𝓝 x, R / 2 < dist (vertProj (K l y)) ctr :=
      (((Diagram.vertProjL.continuous.comp (K.contDiff l).continuous).dist
        continuous_const).tendsto x).eventually_const_lt hge
    filter_upwards [hev] with y hy
    rw [(hrest v l y).resolve_right fun e => not_le.2 hy e.1,
      (hrest v' l y).resolve_right fun e => not_le.2 hy e.1]
  · have hd := F.smooth_gap
    have hb : ContDiff ℝ ∞ (fun x => foldBlend x) := foldBlend.contDiff
    unfold bentGap rawGap
    simp only [Function.comp_apply]
    fun_prop
  · have hb := F.smooth_band
    unfold movingGraph
    fun_prop
  · have hd := (IsCrossBox.hasDerivAt_box N I T o v q x).1
    have hev : (fun y => (crossCoord T o (N v (I q) y)).1) =ᶠ[𝓝 x] pos q :=
      eventually_of_mem ((hU q).mem_nhds (hUI q hxI)) (hx v q hq)
    rw [← hd.deriv, hev.deriv_eq]
    exact F.rise q hq x hxI
  · have hd := (IsCrossBox.hasDerivAt_box N I T o v 2 x).2
    have hev : (fun y => (crossCoord T o (N v (I 2) y)).2) =ᶠ[𝓝 x] pos 2 :=
      eventually_of_mem ((hU 2).mem_nhds (hUI 2 hxI)) (hy v)
    rw [← hd.deriv, hev.deriv_eq]
    exact F.fall x hxI
  · rw [hz₂ v y hy, mul_sub, ← mul_assoc, mul_comm σ 4, mul_assoc, hσ2]
    have hb : |N v (I q) x 2| ≤ 1 := by
      fin_cases q
      exacts [(hz₀ v x hx).2, (hz₁ v x hx).2, absurd rfl hq]
    have := (abs_le.1 (show |σ * N v (I q) x 2| ≤ 1 by rwa [abs_mul, hσ1, one_mul])).2
    linarith

namespace IsSweepRest

variable (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- A lifted position of the arc near the place of a crossing is near the crossing. -/
private theorem dist_lifted_le (hσ : σ = 1 ∨ σ = -1) {g : ℝ → ℝ}
    (hQ : ∀ l x, Q l x = sweptCurve M i ρ σ
      (fun z => sideLine c σ (level M c σ j θ) z + g z) l x) {x : ℝ} (hx : x ∈ Ioo a b)
    (h₁ : |M i x 0| ≤ 1) : dist (vertProj (Q i x)) (vertProj (M j θ)) ≤
      |M i x 0 - M j θ 0| * (1 + 1 / c) + 4 * |g (M i x 0)| := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc := h.pos
  have e : Q i x 1 - M j θ 1 = σ / c * (M i x 0 - M j θ 0) + 4 * g (M i x 0) := by
    rw [h.swept_apply_one hQ (Ioo_subset_Icc_self hx), h.crest x hx h₁, sideLine, level]
    field_simp
    rcases hσ with rfl | rfl <;> ring
  have e₀ : Q i x 0 = M i x 0 := swept_apply_zero hQ i x
  rw [dist_eq_norm]
  refine (norm_le_abs_add _).trans ?_
  simp only [vertProj, PiLp.sub_apply]
  simp [e, e₀]
  have h₂ := abs_add_le (σ / c * (M i x 0 - M j θ 0)) (4 * g (M i x 0))
  rw [abs_mul, abs_mul, abs_div, hσ1, abs_of_pos hc, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h₂
  rw [inv_eq_one_div]
  linarith

variable {C : ℝ} (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε)

include S

/-- **Lifts change the arc only well inside the disc.** -/
private theorem lifted_near (hσ : σ = 1 ∨ σ = -1) {ψ₀ ψ : ℝ → ℝ}
    (hψ₀ : ∀ y, ψ₀ y ∈ Icc (0 : ℝ) 1) (hψ : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (hψ₀' : ∀ y, 2 * Y ≤ |y| → ψ₀ y = 0) (hψ' : ∀ y, 2 * Y ≤ |y| → ψ y = 0)
    {v : (Fin 5 → ℝ) × ℝ × ℝ}
    (hK : ∀ l x, K l x = sweptCurve M i ρ σ (sideLine c σ (level M c σ j θ)) l x)
    (hQ : ∀ l x, Q l x = sweptCurve M i ρ σ (fun z => sideLine c σ (level M c σ j θ) z +
      scaledLift c σ (M j θ 0) ε ψ₀ ψ v z) l x) {x : ℝ} (hx : x ∈ Ioo a b) :
    Q i x = K i x ∨ dist (vertProj (K i x)) (vertProj (M j θ)) ≤ R / 2 ∧
      dist (vertProj (Q i x)) (vertProj (M j θ)) < R := by
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc := h.pos
  rcases eq_or_ne (scaledLift c σ (M j θ 0) ε ψ₀ ψ v (M i x 0)) 0 with h0 | h0
  · exact .inl (by simp [hQ, hK, sweptCurve, h0])
  have hnear := abs_sub_lt_of_scaledLift hσ1 hc S.pos hψ₀' hψ' h0
  have h₁ : |M i x 0| ≤ 1 := by linarith [abs_sub_abs_le_abs_sub (M i x 0) (M j θ 0), S.inside]
  have hX : |M i x 0 - M j θ 0| * (1 + 1 / c) ≤ R / 2 := by
    refine (mul_le_mul_of_nonneg_right hnear.le (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) S.short.le
    field_simp
  refine .inr ⟨(h.dist_lifted_le hσ (g := 0) (by simpa using hK) hx h₁).trans (by simpa using hX),
    (h.dist_lifted_le hσ hQ hx h₁).trans_lt ?_⟩
  linarith [abs_scaledLift_le hσ1 hc S.pos (M j θ 0) hψ₀ hψ v (M i x 0), S.lift]

end IsSweepRest

/-- Near the folds the upper strand is near the crossing. -/
private theorem norm_sub_lt_of_level {C : ℝ}
    (W : IsCrossingWindows M i a b ρ c σ j k θ κ u₀ γ γ' E w R lo hi)
    (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε) {x : ℝ} (hx : x ∈ Ioo (θ - w) (θ + w))
    (h₇ : |(level M c σ j x - level M c σ j θ) / ε + 5 / 2| < 7) : ‖M j x - M j θ‖ < r / 4 := by
  have hε := S.pos
  obtain ⟨hl, hr⟩ := abs_lt.1 h₇
  have h₁ := (lt_div_iff₀ hε).1
    (show -10 < (level M c σ j x - level M c σ j θ) / ε by linarith)
  have h₂ := (div_lt_iff₀ hε).1
    (show (level M c σ j x - level M c σ j θ) / ε < 10 by linarith)
  have hb := S.upper (level M c σ j x - level M c σ j θ) (abs_le.2 ⟨by linarith, by linarith⟩)
  rwa [(W.upper x hx).2.2.2.1] at hb

/-- The pushes are as short as the scale. -/
private theorem abs_scaledPush_mul_le {C t₀ : ℝ} (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε)
    {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (v : (Fin 5 → ℝ) × ℝ × ℝ) (t : ℝ) :
    |scaledPush E c ε t₀ φ v t| * ‖(!₂[σ * c, 1, 0] : Space)‖ ≤
      ε * (bendBound C * ‖(!₂[σ * c, 1, 0] : Space)‖) := by
  rw [scaledPush, abs_mul, abs_of_pos S.pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (abs_bentGap_sub_le S.nonneg (fun x => S.gap_le_seven) hφ v.1 _) (norm_nonneg _)) S.pos.le

/-- **The bent families of a small scale**: the arc is lifted, and near the upper crossing point the
upper strand is pushed along its level. -/
private theorem IsSweepRest.exists_bentFamily (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1) (hj : OffArc i a b j θ)
    (W : IsCrossingWindows M i a b ρ c σ j k θ κ u₀ γ γ' E w R lo hi) {C : ℝ}
    (S : IsScale M i j k c σ θ γ γ' E lo hi R r C Y ε) (hr : 0 < r)
    (hr₁ : r ≤ min 3 (1 - |M j θ 0|)) (hr₂ : r ≤ R) (hr₃ : r ≤ (M j θ 2 - M k κ 2) / 2)
    {band : ContDiffBump (0 : ℝ)} (hband₁ : band.rIn = Y) (hband₂ : band.rOut = 2 * Y)
    {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
    (hT : ∀ v, T v = ((v 0 - σ * c * v 1) / ε, σ * v 0 / (c * ε)))
    (hbox : ∀ p : Space, crossCoord T o p = ((p 0 - σ * c * p 1 - level M c σ j θ) / ε + 5 / 2,
      σ * (p 0 - M j θ 0) / (c * ε)))
    {φ ψ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ) (hψs : ContDiff ℝ ∞ ψ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hψ : ∀ y, ψ y ∈ Icc (0 : ℝ) 1)
    (hψ0 : ∀ y, Y ≤ |y| → ψ y = 0) :
    ∃ Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) Space n,
      IsBentFamily Q ![j, k, i] lo hi (scaledPos M i j k c σ θ ε) (vertProj (M j θ)) R T o
        (scaledBase γ' (M j θ 0) c σ ε) (scaledGap E c ε) band φ ψ σ ∧
      ∀ e l τ, Q (0, e) l τ = sweptCurve M i ρ σ (fun z => sideLine c σ (level M c σ j θ) z +
        scaledLift c σ (M j θ 0) ε band ψ (0, e) z) l τ := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : 0 < c := h.pos
  have hε := S.pos
  have hY := S.band_pos
  have F := W.isBendFrame S hσ hc hband₁
  set t₀ := level M c σ j θ with ht₀
  set ctr := M j θ with hctr
  set e : Space := !₂[σ * c, 1, 0] with he
  have he₀ : e 0 = σ * c ∧ e 1 = 1 ∧ e 2 = 0 := by simp [he]
  -- the lifted positions
  obtain ⟨B, hBfam, hB⟩ := h.exists_sweptFamily
    (r := fun v z => sideLine c σ t₀ z + scaledLift c σ (ctr 0) ε band ψ v z) (s := fun _ => σ)
    ((by simp only [sideLine]; fun_prop : ContDiff ℝ ∞ fun q : ((Fin 5 → ℝ) × ℝ × ℝ) × ℝ =>
      sideLine c σ t₀ q.2).add (contDiff_scaledLift (ctr 0) band.contDiff hψs))
    contDiff_const (fun _ _ => one_le_norm_of_side hσ _)
  have hB₀ : ∀ l x, B 0 l x = sweptCurve M i ρ σ (sideLine c σ t₀) l x := fun l x => by
    rw [hB]
    simp [scaledLift_zero]
  have hoff : ∀ v {l x}, OffArc i a b l x → B v l x = M l x := fun v _ _ hl =>
    h.swept_off (hB v) hl
  have hfar : ∀ v {x}, x ∈ Ioo a b → r ≤ ‖B v i x - ctr‖ := fun v x hx =>
    hr₁.trans (h.far_of_mem (hB v) hσ1 hj hx)
  have hnear : ∀ v l x, B v l x ∈ ball ctr r → l = j ∧
      ∃ z : ℤ, x + z * (2 * Real.pi) ∈ Icc (lo 0) (hi 0) := fun v l x hx =>
    h.upper_of_near (hB v) W hσ1 hj hB₀ hr₁ hr₂ hr₃ hx
  -- the push
  set u : Space →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 3) - (σ * c) • EuclideanSpace.proj (1 : Fin 3) with hu
  have hue : u e = 0 := by simp [hu, he]
  have hulev : ∀ l x, u (M l x) = level M c σ l x := fun l x => by simp [hu, level]
  have hud : ∀ l x, u (deriv (M l) x) = deriv (level M c σ l) x := fun l x => by
    have hd' : HasDerivAt (fun x => u (M l x)) (u (deriv (M l) x)) x :=
      u.hasFDerivAt.comp_hasDerivAt x ((M.contDiff l).differentiable (by simp) x).hasDerivAt
    rw [← hd'.deriv]
    exact congrArg (fun f => deriv f x) (funext (hulev l))
  have hopenOff : ∀ {x}, x ∈ Ioo (θ - w) (θ + w) → ∀ v, B v j =ᶠ[𝓝 x] M j := fun {x} hx v =>
    eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => hoff v (W.upper y hy).1
  let χ : ContDiffBump ctr := ⟨r / 4, r / 2, by linarith, by linarith⟩
  obtain ⟨Q, hQfam, hQ⟩ := exists_pushedFamily hBfam (i := j) (θ₀ := θ - w) (θ₁ := θ + w) hue
    (ctr := ctr) (ρ := r) (ρ' := r / 2) (K := ε * (bendBound C * ‖e‖))
    (fun v l x hx => by
      obtain ⟨rfl, z, hz⟩ := hnear v l x hx
      refine ⟨rfl, -z, ?_⟩
      rw [show x - ((-z : ℤ) : ℝ) * (2 * Real.pi) = x + z * (2 * Real.pi) by push_cast; ring]
      exact W.mem_window (q := 0) hz)
    (fun v x hx => by
      rw [(hopenOff hx v).deriv_eq, hud]
      exact (W.upper x hx).2.2.1)
    (D := fun q => scaledPush E c ε t₀ φ q.1 q.2) (contDiff_scaledPush F.smooth_gap hφs) (χ := χ)
    χ.contDiff (fun z => ⟨χ.nonneg, χ.le_one⟩) (fun z hz => χ.zero_of_le_dist (not_le.1 hz).le)
    (fun q => abs_scaledPush_mul_le S hφ q.1 q.2) (by linarith [S.push])
  have hχ0 : ∀ {z : Space}, r / 2 ≤ ‖z - ctr‖ → χ z = 0 := fun hz =>
    χ.zero_of_le_dist (by rwa [dist_eq_norm])
  -- on the three windows
  have hQ₂ : ∀ v {x}, x ∈ Ioo a b → Q v i x = B v i x := fun v x hx => by
    rw [hQ, hχ0 (le_trans (by linarith) (hfar v hx))]
    simp
  have hQ₁ : ∀ v {x}, x ∈ Ioo (κ - w) (κ + w) → Q v k x = M k x := fun v x hx => by
    obtain ⟨ho, hlow, -⟩ := W.lower x hx
    have hb := abs_apply_le (B v k x - ctr) 2
    rw [PiLp.sub_apply, hoff v ho, hctr, abs_sub_comm, abs_of_nonneg (by linarith)] at hb
    rw [hQ, hχ0 (by rw [hoff v ho, hctr]; linarith), hoff v ho]
    simp
  have hQ₀ : ∀ v {x}, x ∈ Ioo (θ - w) (θ + w) →
      Q v j x = M j x + scaledPush E c ε t₀ φ v (level M c σ j x) • e := fun v x hx => by
    rw [hQ, hoff v (W.upper x hx).1, hulev]
    rcases le_or_gt 7 |(level M c σ j x - t₀) / ε + 5 / 2| with h7 | h7
    · simp [scaledPush_eq_zero h7]
    · rw [χ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_lt_of_level W S hx h7).le), one_mul]
  -- what changes is deep in the disc
  have hrest : ∀ v l x, Q v l x = B 0 l x ∨ dist (vertProj (B 0 l x)) (vertProj ctr) ≤ R / 2 ∧
      dist (vertProj (Q v l x)) (vertProj ctr) < R := fun v l x => by
    obtain ⟨z, hz⟩ := exists_reduced i a b l x
    rw [← ((Q v).periodic l).int_mul z x, ← ((B 0).periodic l).int_mul z x]
    generalize x + z * (2 * Real.pi) = y at hz ⊢
    rcases hz with ⟨rfl, hz⟩ | hz
    · rw [hQ₂ v hz]
      exact h.lifted_near S hσ (fun y => ⟨band.nonneg, band.le_one⟩) hψ
        (fun y hy => band.zero_of_le_dist (by simpa [hband₂] using hy))
        (fun y hy => hψ0 y (by linarith)) hB₀ (hB v) hz
    rw [hQ, hoff v hz, hoff 0 hz, hulev]
    rcases eq_or_ne (χ (M l y) * scaledPush E c ε t₀ φ v (level M c σ l y)) 0 with h0 | h0
    · exact .inl (by simp [h0])
    obtain ⟨hχ, hDne⟩ := mul_ne_zero_iff.1 h0
    have hball : B v l y ∈ ball ctr r := by
      rw [hoff v hz, mem_ball, dist_eq_norm]
      by_contra! hle
      exact hχ (hχ0 (by linarith))
    obtain ⟨rfl, m, hm⟩ := hnear v l y hball
    have hMy : M l (y + m * (2 * Real.pi)) = M l y := (M.periodic l).int_mul m y
    have hd₁ : ‖M l y - ctr‖ < r / 4 := by
      rw [← hMy]
      refine norm_sub_lt_of_level W S (W.mem_window (q := 0) hm) ?_
      rw [show level M c σ l (y + m * (2 * Real.pi)) = level M c σ l y by simp [level, hMy]]
      by_contra! h7
      exact hDne (scaledPush_eq_zero h7)
    have hd₂ : ‖(χ (M l y) * scaledPush E c ε t₀ φ v (level M c σ l y)) • e‖ ≤
        ε * (bendBound C * ‖e‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) χ.le_one).trans
        (abs_scaledPush_mul_le S hφ v _)
    refine .inr ⟨(dist_vertProj_le _ _).trans (by linarith), (dist_vertProj_le _ _).trans_lt ?_⟩
    rw [add_sub_right_comm]
    linarith [norm_add_le (M l y - ctr)
      ((χ (M l y) * scaledPush E c ε t₀ φ v (level M c σ l y)) • e), S.push]
  refine ⟨Q, isBentFamily_of_graphs (K := B 0) F hQfam (fun p p' => ?_) hφs hψs W.radius
    (fun q => by linarith [(W.runs q).1, (W.runs q).2.2.2, Real.two_le_pi, W.width.2])
    (fun l x => by rw [hB₀]; exact W.closed_iff l x) (fun l x => by rw [hB₀]; exact W.open_iff l x)
    hrest (U := fun q => Ioo (![θ, κ, u₀] q - w) (![θ, κ, u₀] q + w)) (fun q => isOpen_Ioo)
    (fun q x hx => W.mem_window hx) (fun v x hx => ?_) (fun v x hx => ?_) (fun v x hx => ?_)
    (m := (M j θ 2 + M k κ 2) / 2) (fun v x hx => ?_) (fun v x hx => ?_) (fun v x hx => ?_)
    fun v v' q x hx => ?_, fun e' l τ => ?_⟩
  · rw [hT, hT]
    have e : (p 0 - σ * c * p 1) / ε * (σ * p' 0 / (c * ε)) -
        σ * p 0 / (c * ε) * ((p' 0 - σ * c * p' 1) / ε) = planeDet p p' / ε ^ 2 := by
      simp only [planeDet]
      field_simp
      linear_combination c * (p 0 * p' 1 - p 1 * p' 0) * hσ2
    rw [e, div_pos_iff_of_pos_right (by positivity)]
  · obtain ⟨-, -, -, -, hgap⟩ := W.upper x hx
    rw [← ht₀] at hgap
    have hpos : scaledPos M i j k c σ θ ε 0 x = (level M c σ j x - t₀) / ε + 5 / 2 := rfl
    have hu' : ε * ((level M c σ j x - t₀) / ε + 5 / 2 - 5 / 2) = level M c σ j x - t₀ := by
      field_simp
      ring
    have hsplit : bentGap (scaledGap E c ε) φ v.1 ((level M c σ j x - t₀) / ε + 5 / 2) =
        scaledGap E c ε ((level M c σ j x - t₀) / ε + 5 / 2) +
          scaledPush E c ε t₀ φ v (level M c σ j x) / ε := by
      rw [scaledPush, mul_div_cancel_left₀ _ hε.ne', add_sub_cancel]
    show crossCoord T o (Q v j x) = _
    rw [hbox, hQ₀ v hx, hpos, hsplit]
    generalize scaledPush E c ε t₀ φ v (level M c σ j x) = D
    refine Prod.ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀, level]
      field_simp
      ring
    · simp only [scaledBase, scaledGap, hu', hgap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        he₀.1]
      field_simp
      linear_combination c * D * hσ2
  · obtain ⟨-, -, -, hγ⟩ := W.lower x hx
    have hpos : scaledPos M i j k c σ θ ε 1 x = (level M c σ k x - t₀) / ε + 5 / 2 := rfl
    have hu' : ε * ((level M c σ k x - t₀) / ε + 5 / 2 - 5 / 2) = level M c σ k x - t₀ := by
      field_simp
      ring
    show crossCoord T o (Q v k x) = _
    rw [hbox, hQ₁ v hx, hpos, scaledBase, hu', hγ]
    rfl
  · obtain ⟨hab, h1, -⟩ := W.moving x hx
    show crossCoord T o (Q v i x) = (movingGraph band ψ v.2 (σ * (M i x 0 - ctr 0) / (c * ε)),
      σ * (M i x 0 - ctr 0) / (c * ε))
    have e₀ : B v i x 0 = M i x 0 := swept_apply_zero (hB v) i x
    rw [hbox, hQ₂ v hab, e₀, h.swept_apply_one (hB v) (Ioo_subset_Icc_self hab),
      h.crest x hab h1.le]
    refine Prod.ext ?_ rfl
    simp only [sideLine, scaledLift, movingGraph]
    field_simp
    linear_combination 2 * (-(M i x 0 - t₀) + (saturate v.2.1 * band (σ * (M i x 0 - ctr 0) /
      (c * ε)) + saturate v.2.2 * ψ (σ * (M i x 0 - ctr 0) / (c * ε))) * ε) * hσ2
  · obtain ⟨ho, hz, -⟩ := W.upper x (W.mem_window (q := 0) hx)
    show (M j θ 2 + M k κ 2) / 2 < Q v j x 2 ∧ |Q v j x 2| ≤ 1
    simp [hQ₀ v (W.mem_window (q := 0) hx), he₀, hz, h.abs_coord_le_one ho 2]
  · obtain ⟨ho, hz, -⟩ := W.lower x (W.mem_window (q := 1) hx)
    show Q v k x 2 < (M j θ 2 + M k κ 2) / 2 ∧ |Q v k x 2| ≤ 1
    rw [hQ₁ v (W.mem_window (q := 1) hx)]
    exact ⟨hz, h.abs_coord_le_one ho 2⟩
  · obtain ⟨hab, h1, -⟩ := W.moving x (W.mem_window (q := 2) hx)
    show Q v i x 2 = 4 * σ
    rw [hQ₂ v hab, h.swept_apply_two (hB v) (Ioo_subset_Icc_self hab), h.crest x hab h1.le]
  · fin_cases q
    · show Q v j x 2 = Q v' j x 2
      simp [hQ₀ _ (W.mem_window (q := 0) hx), he₀]
    · show Q v k x 2 = Q v' k x 2
      rw [hQ₁ v (W.mem_window (q := 1) hx), hQ₁ v' (W.mem_window (q := 1) hx)]
    · obtain ⟨hab, -⟩ := W.moving x (W.mem_window (q := 2) hx)
      show Q v i x 2 = Q v' i x 2
      rw [hQ₂ v hab, hQ₂ v' hab, h.swept_apply_two (hB v) (Ioo_subset_Icc_self hab),
        h.swept_apply_two (hB v') (Ioo_subset_Icc_self hab)]
  · have hz : ∀ t, scaledPush E c ε t₀ φ (0, e') t = 0 := fun t => by
      simp [scaledPush, bentGap_zero]
    rw [hQ, hz, mul_zero, zero_smul, add_zero, hB]

/-- **The frame of a negative crossing with its families.** In it every bump at a fold and every
one of the band give a family, which is the bumped position of the arc when nothing is bent. -/
theorem IsSweepRest.exists_bendFrame (h : IsSweepRest L M i a b ρ c θ₁ θ₂)
    (hσ : σ = 1 ∨ σ = -1) (hj : OffArc i a b j θ) (hk : OffArc i a b k κ)
    (hp : planeProj (M j θ) = planeProj (M k κ)) (hlt : M k κ 2 < M j θ 2)
    (hneg : planeDet (vertProj (deriv (M j) θ)) (vertProj (deriv (M k) κ)) < 0) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ) (β d ψ₀ : ℝ → ℝ) (Y R : ℝ)
      (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (β₀ : ℝ → ℝ),
      0 < R ∧ R < R₀ ∧ θ ∈ Ioo (lo 0) (hi 0) ∧ κ ∈ Ioo (lo 1) (hi 1) ∧ pos 0 θ = 5 / 2 ∧
      pos 1 κ = 5 / 2 ∧ IsBendFrame ![j, k, i] lo hi pos β d ψ₀ Y σ ∧ ContDiff ℝ ∞ β₀ ∧
      0 < β₀ (M j θ 0) ∧
      ∀ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) →
        (∀ y, ψ y ∈ Icc (0 : ℝ) 1) → (∀ y, Y ≤ |y| → ψ y = 0) →
        ∃ Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) Space n,
          IsBentFamily Q ![j, k, i] lo hi pos (vertProj (M j θ)) R T o β d ψ₀ φ ψ σ ∧
          ∀ η : ℝ, |η| ≤ 2 → ∀ l τ, Q (0, (-σ * η, 0)) l τ =
            sweptCurve M i ρ σ
              (fun z => sideLine c σ (level M c σ j θ) z + η * β₀ z) l τ := by
  obtain ⟨u₀, γ, γ', E, w, R, lo, hi, hRR₀, W⟩ :=
    h.exists_crossingWindows hσ hj hk hp hlt hneg hR₀
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : 0 < c := h.pos
  set r := min (min 3 (1 - |M j θ 0|)) (min R ((M j θ 2 - M k κ 2) / 2))
  have hr : 0 < r := lt_min (lt_min (by norm_num) (by linarith [W.inside]))
    (lt_min W.radius (by linarith))
  obtain ⟨C, Y, ε, S⟩ := W.exists_isScale (r := r) hσ hc (congrArg Prod.fst hp) hr
  have hε := S.pos
  have hY := S.band_pos
  obtain ⟨band, hband₁, hband₂⟩ : ∃ f : ContDiffBump (0 : ℝ), f.rIn = Y ∧ f.rOut = 2 * Y :=
    ⟨⟨Y, 2 * Y, hY, by linarith⟩, rfl, rfl⟩
  obtain ⟨T, hT⟩ := exists_scaledMap hσ2 hc.ne' hε.ne'
  set o : Plane := !₂[M j θ 0, M j θ 1 + σ * (5 / 2) * ε / c] with ho
  have hbox : ∀ p : Space, crossCoord T o p =
      ((p 0 - σ * c * p 1 - level M c σ j θ) / ε + 5 / 2, σ * (p 0 - M j θ 0) / (c * ε)) :=
    fun p => by
      rw [crossCoord, hT]
      simp [vertProj, ho, level]
      field_simp
      linear_combination (5 * ε) * hσ2
  refine ⟨lo, hi, scaledPos M i j k c σ θ ε, scaledBase γ' (M j θ 0) c σ ε, scaledGap E c ε, band,
    Y, R, T, o, fun z => ε / (4 * c) * band (σ * (z - M j θ 0) / (c * ε)), W.radius, hRR₀,
    W.mem_run 0, W.mem_run 1, ?_, ?_, W.isBendFrame S hσ hc hband₁,
    contDiff_const.mul (band.contDiff.comp (by fun_prop)), ?_, fun φ ψ hφs hψs hφ hψ hψ0 => ?_⟩
  · show (level M c σ j θ - level M c σ j θ) / ε + 5 / 2 = 5 / 2
    rw [sub_self, zero_div, zero_add]
  · show (level M c σ k κ - level M c σ j θ) / ε + 5 / 2 = 5 / 2
    rw [W.same_level, sub_self, zero_div, zero_add]
  · have h1 : band (σ * (M j θ 0 - M j θ 0) / (c * ε)) = 1 :=
      band.one_of_mem_closedBall (by simp [hband₁, hY.le])
    show 0 < ε / (4 * c) * band (σ * (M j θ 0 - M j θ 0) / (c * ε))
    rw [h1, mul_one]
    positivity
  obtain ⟨Q, hQ, hQ₀⟩ := h.exists_bentFamily hσ hj W S hr (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hband₁ hband₂ hT hbox hφs hψs hφ hψ hψ0
  refine ⟨Q, hQ, fun η hη l τ => ?_⟩
  have hη' : saturate (-σ * η) = -σ * η :=
    saturate_of_abs_le (by rw [abs_mul, abs_neg, hσ1, one_mul]; linarith)
  rw [hQ₀]
  congr 1
  funext z
  simp only [scaledLift, hη', saturate_of_abs_le (show |(0 : ℝ)| ≤ 11 by norm_num)]
  linear_combination (ε * η * band (σ * (z - M j θ 0) / (c * ε)) / (4 * c)) * hσ2

end FloerLinks.Sweep

end
