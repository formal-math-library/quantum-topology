/-
The angle on the circle of a triangle at a corner.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Cut
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.ArchWindow

/-!
# The angle on the circle of a triangle

At a corner the fibre of a triangle is two arcs, one in each half, with their ends in common; so
it is a circle with an angle of which the halves are the two closed half circles.

## Main results

* `Canon.ShadowRow.IsVertexCut.exists_halfAngle`: the angle.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open Canon.CraneYetter (sideSign)
open Real (arccos)

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E}
  {t : Finset E}

/-- The point of the circle over a real number, on the side of `b`. -/
def circleOver (b : Bool) (r : ℝ) : Circle := Circle.exp (sideSign b * arccos r)

theorem circleOver_re_im (b : Bool) {r : ℝ} (hr : r ∈ Icc (-1) 1) :
    (circleOver b r : ℂ).re = r ∧ (circleOver b r : ℂ).im = sideSign b * √(1 - r ^ 2) := by
  rw [circleOver, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  cases b <;> simp [sideSign, Real.cos_arccos hr.1 hr.2, Real.sin_arccos]

theorem circleOver_eq_of_ends {r : ℝ} (hr : r = -1 ∨ r = 1) (b : Bool) :
    circleOver b r = circleOver true r := by
  have hr' : r ∈ Icc (-1 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
  refine Subtype.ext (Complex.ext ?_ ?_)
  · rw [(circleOver_re_im b hr').1, (circleOver_re_im true hr').1]
  · rw [(circleOver_re_im b hr').2, (circleOver_re_im true hr').2]
    rcases hr with rfl | rfl <;> simp

/-- A point of the circle is over its real part on the side of the sign of its imaginary part. -/
theorem eq_circleOver_of_im {z : Circle} {b : Bool} (hb : 0 ≤ sideSign b * (z : ℂ).im) :
    (z : ℂ).re ∈ Icc (-1) 1 ∧ z = circleOver b (z : ℂ).re := by
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hre : (z : ℂ).re ∈ Icc (-1) 1 := by constructor <;> nlinarith [sq_nonneg (z : ℂ).im]
  refine ⟨hre, Subtype.ext (Complex.ext (circleOver_re_im b hre).1.symm ?_)⟩
  rw [(circleOver_re_im b hre).2, show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith,
    Real.sqrt_sq_eq_abs]
  cases b <;> simp [sideSign] at hb ⊢ <;> simp [abs_of_nonneg, abs_of_nonpos, hb]

omit [NormedSpace ℝ E] [DecidableEq E] [FiniteDimensional ℝ E] in
/-- Two arcs with their ends in common, each by itself in one half, make a circle. -/
theorem exists_circleAngle {F : Set E} {ψ : Bool → ℝ → E}
    (hc : ∀ b, ContinuousOn (ψ b) (Icc (-1) 1)) (hb : ∀ b, BijOn (ψ b) (Icc (-1) 1) (F ∩ A b))
    (hcov : F ⊆ A true ∪ A false)
    (hends : ∀ b, ∀ r ∈ Icc (-1 : ℝ) 1, ψ b r ∈ A (!b) ↔ r = -1 ∨ r = 1)
    (hagree : ∀ r : ℝ, r = -1 ∨ r = 1 → ψ false r = ψ true r) :
    ∃ θ : E → Circle, ContinuousOn θ F ∧ BijOn θ F univ ∧
      (∀ x ∈ F, ∀ b, x ∈ A b ↔ 0 ≤ sideSign b * (θ x : ℂ).im) ∧
      ∀ b, BijOn (fun x => (θ x : ℂ).re) (F ∩ A b) (Icc (-1) 1) := by
  classical
  let τ : Bool → E → ℝ := fun b => Function.invFunOn (ψ b) (Icc (-1) 1)
  have hτ : ∀ b, BijOn (τ b) (F ∩ A b) (Icc (-1) 1) := fun b =>
    (hb b).invOn_invFunOn.symm.bijOn (hb b).surjOn.mapsTo_invFunOn (hb b).mapsTo
  have hτc : ∀ b, ContinuousOn (τ b) (F ∩ A b) := fun b =>
    (Canon.continuousOn_invFunOn isCompact_Icc (hc b) (hb b).injOn).mono (hb b).image_eq.superset
  have hτψ : ∀ b, ∀ x ∈ F ∩ A b, ψ b (τ b x) = x := fun b =>
    (hb b).surjOn.rightInvOn_invFunOn
  have hclosed : ∀ b, IsClosed (F ∩ A b) := fun b =>
    (hb b).image_eq ▸ (isCompact_Icc.image_of_continuousOn (hc b)).isClosed
  have hmeet : ∀ b, ∀ x ∈ F ∩ A b, x ∈ A (!b) → τ b x = τ true x ∧ (τ b x = -1 ∨ τ b x = 1) := by
    intro b x hx hx'
    have he := (hends b _ ((hτ b).mapsTo hx)).1 (by rwa [hτψ b x hx])
    refine ⟨?_, he⟩
    cases b
    · refine ((hb true).injOn.leftInvOn_invFunOn ((hτ false).mapsTo hx)).symm.trans ?_
      exact congrArg (τ true) ((hagree _ he).symm.trans (hτψ false x hx))
    · rfl
  let θ : E → Circle := fun x =>
    if x ∈ A true then circleOver true (τ true x) else circleOver false (τ false x)
  have hθ : ∀ b, ∀ x ∈ F ∩ A b, θ x = circleOver b (τ b x) := fun b x hx => by
    cases b
    · by_cases hT : x ∈ A true
      · obtain ⟨e, he⟩ := hmeet false x hx hT
        simp only [θ, if_pos hT, ← e]
        exact (circleOver_eq_of_ends he false).symm
      · simp only [θ, if_neg hT]
    · simp only [θ, if_pos hx.2]
  have hre : ∀ b, ∀ x ∈ F ∩ A b, (θ x : ℂ).re = τ b x ∧
      (θ x : ℂ).im = sideSign b * √(1 - τ b x ^ 2) := fun b x hx => by
    rw [hθ b x hx]
    exact circleOver_re_im b ((hτ b).mapsTo hx)
  have hside : ∀ x ∈ F, ∃ b, x ∈ F ∩ A b := fun x hx =>
    (hcov hx).elim (fun h => ⟨true, hx, h⟩) fun h => ⟨false, hx, h⟩
  have hiff : ∀ x ∈ F, ∀ b, x ∈ A b ↔ 0 ≤ sideSign b * (θ x : ℂ).im := fun x hx b => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hre b x ⟨hx, h⟩).2, ← mul_assoc]
      cases b <;> simp [sideSign]
    · by_contra hn
      have h' : x ∈ F ∩ A (!b) := by
        obtain ⟨b', hb'⟩ := hside x hx
        cases b <;> cases b'
        exacts [absurd hb'.2 hn, hb', hb', absurd hb'.2 hn]
      obtain ⟨hr, hi⟩ := hre (!b) x h'
      have hm := (hτ (!b)).mapsTo h'
      have h0 : √(1 - τ (!b) x ^ 2) = 0 := by
        have := Real.sqrt_nonneg (1 - τ (!b) x ^ 2)
        refine le_antisymm ?_ this
        cases b <;> simp [sideSign, hi] at h ⊢ <;> linarith
      rw [Real.sqrt_eq_zero (by nlinarith [hm.1, hm.2])] at h0
      have he : τ (!b) x = -1 ∨ τ (!b) x = 1 := by
        rcases mul_eq_zero.1 (show (τ (!b) x - 1) * (τ (!b) x + 1) = 0 by linarith) with e | e
        exacts [.inr (by linarith), .inl (by linarith)]
      have := (hends (!b) _ hm).2 he
      rw [hτψ (!b) x h', Bool.not_not] at this
      exact hn this
  have hbre : ∀ b, BijOn (fun x => (θ x : ℂ).re) (F ∩ A b) (Icc (-1) 1) := fun b =>
    (hτ b).congr fun x hx => (hre b x hx).1.symm
  refine ⟨θ, ?_, ⟨mapsTo_univ _ _, fun x hx y hy e => ?_, fun z _ => ?_⟩, hiff, hbre⟩
  · have hF : F = (F ∩ A true) ∪ (F ∩ A false) := by
      rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hcov]
    rw [hF]
    exact ContinuousOn.union_of_isClosed
      (((show Continuous (circleOver true) by unfold circleOver; fun_prop).comp_continuousOn
        (hτc true)).congr (hθ true))
      (((show Continuous (circleOver false) by unfold circleOver; fun_prop).comp_continuousOn
        (hτc false)).congr (hθ false)) (hclosed true) (hclosed false)
  · obtain ⟨b, hxb⟩ := hside x hx
    have hyb : y ∈ A b := (hiff y hy b).2 (e ▸ (hiff x hx b).1 hxb.2)
    exact (hbre b).injOn hxb ⟨hy, hyb⟩ (congrArg (fun w : Circle => (w : ℂ).re) e)
  · obtain ⟨b, hzb⟩ : ∃ b, 0 ≤ sideSign b * (z : ℂ).im :=
      (le_total 0 (z : ℂ).im).elim (fun h => ⟨true, by simpa [sideSign] using h⟩)
        fun h => ⟨false, by simpa [sideSign] using h⟩
    obtain ⟨hzI, hzc⟩ := eq_circleOver_of_im hzb
    obtain ⟨x, hx, e⟩ := (hτ b).surjOn hzI
    exact ⟨x, hx.1, by rw [hθ b x hx, e, ← hzc]⟩

/-- **The angle at a corner.**  The fibre of a triangle is a circle with the halves at the corner
the two half circles. -/
theorem IsVertexCut.exists_halfAngle (h : IsVertexCut K X v A) (ht : t ∈ facesAt K X v 3) :
    ∃ θ : E → Circle, ContinuousOn θ (levelFibre K X t) ∧ BijOn θ (levelFibre K X t) univ ∧
      (∀ x ∈ levelFibre K X t, ∀ b, x ∈ A b ↔ 0 ≤ sideSign b * (θ x : ℂ).im) ∧
      ∀ b, BijOn (fun x => (θ x : ℂ).re) (levelFibre K X t ∩ A b) (Icc (-1) 1) := by
  have hother : ∀ y ∈ levelFibre K X t, ¬ ∃ t' ∈ (restrict K X).faces, t' ≠ t ∧
      y ∈ levelPiece K X t' := by
    rintro y hy ⟨t', ht', hne, hy'⟩
    have h1 := Finset.card_lt_card
      ((subset_of_mem_levelFibre ht.1 h.card_le ⟨hy, hy'⟩).ssubset_of_ne hne.symm)
    have h2 := h.card_le t' ht'
    rw [ht.2.2] at h1
    omega
  choose φ hφc hφb hφs using fun b : Bool =>
    exists_halfFibre_ball (b := b) h.toIsHalvedAt ht.1 ht.2.1 (n := 1) (by rw [ht.2.2])
  let ψ₀ : Bool → ℝ → E := fun b r => φ b fun _ => r
  have hn : ∀ r : ℝ, ‖(fun _ => r : Fin 1 → ℝ)‖ = |r| := fun r => by simp [pi_norm_const]
  have hm : ∀ {r : ℝ}, r ∈ Icc (-1) 1 → (fun _ => r : Fin 1 → ℝ) ∈ closedBall 0 1 :=
    fun {r} hr => mem_closedBall_zero_iff.2 (by rw [hn]; exact abs_le.2 hr)
  have hψc : ∀ b, ContinuousOn (ψ₀ b) (Icc (-1) 1) := fun b =>
    (hφc b).comp (by fun_prop) fun r hr => hm hr
  have hψb : ∀ b, BijOn (ψ₀ b) (Icc (-1) 1) (levelFibre K X t ∩ A b) := fun b =>
    ⟨fun r hr => (hφb b).mapsTo (hm hr),
      fun r hr r' hr' e => congrFun ((hφb b).injOn (hm hr) (hm hr') e) 0,
      fun x hx => by
        obtain ⟨y, hy, e⟩ := (hφb b).surjOn hx
        have hy' : y = fun _ => y 0 := funext fun i => congrArg y (Subsingleton.elim i 0)
        refine ⟨y 0, abs_le.1 ?_, ?_⟩
        · rw [← hn, ← hy']
          exact mem_closedBall_zero_iff.1 hy
        · show φ b (fun _ => y 0) = x
          rw [← hy', e]⟩
  have hψe : ∀ b, ∀ r ∈ Icc (-1 : ℝ) 1, ψ₀ b r ∈ A (!b) ↔ r = -1 ∨ r = 1 := fun b r hr => by
    rw [or_comm, ← abs_eq (zero_le_one (α := ℝ)), ← hn, ← mem_sphere_zero_iff_norm]
    refine ⟨fun hA => ?_, fun hu => ?_⟩
    · obtain ⟨z, hz, e⟩ := (hφs b).superset ⟨(hψb b).mapsTo hr, .inl hA⟩
      rwa [← (hφb b).injOn (sphere_subset_closedBall hz) (hm hr) e]
    · exact ((hφs b).subset (mem_image_of_mem (φ b) hu)).2.resolve_right
        (hother _ ((hψb b).mapsTo hr).1)
  -- the ends are the same points
  have hend : ∀ r : ℝ, r = -1 ∨ r = 1 → ψ₀ false r = ψ₀ true (-1) ∨ ψ₀ false r = ψ₀ true 1 := by
    intro r hr
    have hrI : r ∈ Icc (-1 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hA := (hψe false r hrI).2 hr
    obtain ⟨q, hq, e⟩ := (hψb true).surjOn ⟨((hψb false).mapsTo hrI).1, hA⟩
    exact ((hψe true q hq).1 (e ▸ ((hψb false).mapsTo hrI).2)).imp (fun h => by rw [← e, h])
      fun h => by rw [← e, h]
  have h1 : (-1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hne : ψ₀ false (-1) ≠ ψ₀ false 1 := (hψb false).injOn.ne h1 h2 (by norm_num)
  obtain ⟨σ, hσ, hagree⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
      ∀ r : ℝ, r = -1 ∨ r = 1 → ψ₀ false (σ * r) = ψ₀ true r := by
    rcases hend (-1) (.inl rfl) with ha | ha <;> rcases hend 1 (.inr rfl) with hc | hc
    · exact absurd (ha.trans hc.symm) hne
    · exact ⟨1, .inr rfl, by rintro r (rfl | rfl) <;> simp [ha, hc]⟩
    · exact ⟨-1, .inl rfl, by rintro r (rfl | rfl) <;> simp [ha, hc]⟩
    · exact absurd (ha.trans hc.symm) hne
  have hflip : BijOn (fun r : ℝ => σ * r) (Icc (-1) 1) (Icc (-1) 1) :=
    InvOn.bijOn (f' := fun r : ℝ => σ * r)
      ⟨fun r _ => by rcases hσ with rfl | rfl <;> simp,
        fun r _ => by rcases hσ with rfl | rfl <;> simp⟩
      (fun r hr => by obtain ⟨h, h'⟩ := hr; rcases hσ with rfl | rfl <;> constructor <;> linarith)
      (fun r hr => by obtain ⟨h, h'⟩ := hr; rcases hσ with rfl | rfl <;> constructor <;> linarith)
  refine exists_circleAngle (ψ := fun b => cond b (ψ₀ true) fun r => ψ₀ false (σ * r)) ?_ ?_ ?_
    ?_ ?_
  · rintro (_ | _)
    exacts [(hψc false).comp (by fun_prop) hflip.mapsTo, hψc true]
  · rintro (_ | _)
    exacts [(hψb false).comp hflip, hψb true]
  · intro x hx
    obtain ⟨b, hb⟩ := h.mem_side_or ht.2.1 hx.1
    cases b
    exacts [.inr hb, .inl hb]
  · rintro (_ | _) r hr
    · refine (hψe false _ (hflip.mapsTo hr)).trans ?_
      rcases hσ with rfl | rfl <;> simp [neg_eq_iff_eq_neg, or_comm]
    · exact hψe true r hr
  · exact hagree

end Canon.ShadowRow

end
