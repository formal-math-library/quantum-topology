import Canon.Bridge.Proofs.Knot.Movie.FlatGraph
import Canon.Bridge.Proofs.Knot.Movie.TangentProjection
import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Cobordisms with a saddle over a parallelogram

A cobordism has the shape of a saddle over the affine image of the square `[-1, 1]²` when it rests
outside that image and its level over it is, at a constant height, the curve `p² = γ q t` in the
coordinates of the square, which runs through the square on one side of a time `τ` and is cut on
the other. The function `γ` is arbitrary: the time may have degenerate or further critical points.

## Main definitions

* `Canon.profileSquare`, `Canon.squareCoords e p`, `Canon.squarePoint e h z t`;
* `Canon.LinkCobordism.IsSaddleShape`.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.continuousOn_profile`;
* `Canon.LinkCobordism.IsSaddleShape.profile_edge`: the sides `q = ± 1` rest;
* `Canon.LinkCobordism.IsSaddleShape.coords_mem_of_isCriticalPoint`;
* `Canon.LinkCobordism.IsSaddleShape.exists_squareGraph`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- The square `[-1, 1]²`, in whose coordinates the profile of a saddle is given. -/
def profileSquare : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem isCompact_profileSquare : IsCompact profileSquare := isCompact_Icc.prod isCompact_Icc

theorem interior_profileSquare : interior profileSquare = Ioo (-1) 1 ×ˢ Ioo (-1) 1 := by
  rw [profileSquare, interior_prod_eq, interior_Icc]

/-- The coordinates in the square of the place of a point of space-time. -/
def squareCoords (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (p : SpaceTime) : ℝ × ℝ := e.symm (shadowPoint p)

/-- The point at the height `h` and the time `t` with the coordinates `z` in the square. -/
def squarePoint (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h : ℝ) (z : ℝ × ℝ) (t : ℝ) : SpaceTime :=
  (flatPoint h (e z), t)

/-- The second coordinate of the square reversed. -/
def reverseSecond : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)).toContinuousAffineEquiv

theorem reverseSecond_apply (z : ℝ × ℝ) : reverseSecond z = (z.1, -z.2) := rfl

variable {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h : ℝ}

@[simp] theorem squareCoords_squarePoint (z : ℝ × ℝ) (t : ℝ) :
    squareCoords e (squarePoint e h z t) = z := by
  simp [squareCoords, squarePoint, shadowPoint]

@[simp] theorem squarePoint_snd (z : ℝ × ℝ) (t : ℝ) : (squarePoint e h z t).2 = t := rfl

@[simp] theorem squarePoint_height (z : ℝ × ℝ) (t : ℝ) : (squarePoint e h z t).1 2 = h := rfl

theorem eq_squarePoint {p : SpaceTime} (hp : p.1 2 = h) :
    p = squarePoint e h (squareCoords e p) p.2 := by
  refine Prod.ext ?_ rfl
  simpa [squarePoint, squareCoords, shadowPoint] using eq_flatPoint hp

theorem continuous_squareCoords (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) : Continuous (squareCoords e) :=
  e.symm.continuous.comp (by unfold shadowPoint; fun_prop)

theorem continuous_squarePoint (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h : ℝ) :
    Continuous fun x : (ℝ × ℝ) × ℝ => squarePoint e h x.1 x.2 :=
  ((contDiff_flatPoint h).continuous.comp (e.continuous.comp continuous_fst)).prodMk continuous_snd

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- Over the image of the square under `e` the level at the time `t` is at the height `h` the
curve `p² = γ q t`; it runs through the square on the side `-σ` of `τ` and is cut on the side `σ`;
outside, the surface rests. -/
structure IsSaddleShape (S : LinkCobordism L₀ L₁) (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h τ σ : ℝ)
    (γ : ℝ → ℝ → ℝ) : Prop where
  /-- The time of the change is inside the slab. -/
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  /-- The side is the later or the earlier one. -/
  sign : σ = 1 ∨ σ = -1
  /-- Outside the parallelogram the surface rests. -/
  outside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, e.symm (x 0, x 1) ∉ profileSquare →
    ((x, t) ∈ S.carrier ↔ x ∈ L₀.image)
  /-- Over it the level is the curve. -/
  inside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, e.symm (x 0, x 1) ∈ profileSquare →
    ((x, t) ∈ S.carrier ↔ x 2 = h ∧
      (e.symm (x 0, x 1)).1 ^ 2 = γ (e.symm (x 0, x 1)).2 t)
  /-- The curve misses the other two sides. -/
  lt_one : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, γ q t < 1
  /-- On one side it runs through. -/
  through : ∀ t ∈ Icc (0 : ℝ) 1, σ * (t - τ) < 0 → ∀ q ∈ Icc (-1 : ℝ) 1, 0 < γ q t
  /-- On the other side it is cut. -/
  cut : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ * (t - τ) → ∃ q₁ q₂, -1 < q₁ ∧ q₁ < q₂ ∧ q₂ < 1 ∧
    ∀ q ∈ Icc (-1 : ℝ) 1, (γ q t < 0 ↔ q₁ < q ∧ q < q₂) ∧ (γ q t = 0 ↔ q = q₁ ∨ q = q₂)

/-- The pairs of a coordinate and a time over which the profile has points. -/
def profileDomain (γ : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc (-1 : ℝ) 1 ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ γ x.1 x.2}

/-- Near the ends the upward vector is tangent to the surface. -/
def IsUprightNearEnds (S : LinkCobordism L₀ L₁) : Prop :=
  ∀ p ∈ S.carrier, p.2 ∉ Ioo (0 : ℝ) 1 →
    ∀ᶠ q in 𝓝[S.carrier] p, ((0, 1) : SpaceTime) ∈ tangentSpan S.carrier q

/-- Near `p` the surface is the graph of `f` over the coordinates in `U` inside the square. -/
structure IsSquareGraph (S : LinkCobordism L₀ L₁) (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h : ℝ)
    (p : SpaceTime) (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- It lies inside the square. -/
  subset : U ⊆ interior profileSquare
  /-- It holds the coordinates of the point. -/
  mem : squareCoords e p ∈ U
  /-- The function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ f U
  /-- It takes the time of the point there. -/
  apply_coords : f (squareCoords e p) = p.2
  /-- The point has the height `h`. -/
  height : p.1 2 = h
  /-- Its graph lies in the surface. -/
  mem_carrier : ∀ z ∈ U, squarePoint e h z (f z) ∈ S.carrier
  /-- The surface near the point lies on the graph. -/
  eventually_mem : ∀ᶠ q in 𝓝[S.carrier] p,
    squareCoords e q ∈ U ∧ q = squarePoint e h (squareCoords e q) (f (squareCoords e q))
  /-- A stationary point of `t + δ B` on the graph is stationary in the coordinates. -/
  stationary : ∀ B : SpaceTime → ℝ, Differentiable ℝ B → ∀ δ : ℝ, ∀ z ∈ U,
    S.IsShearCritical B δ (squarePoint e h z (f z)) → ∀ v,
      fderiv ℝ f z v + δ * fderiv ℝ B (squarePoint e h z (f z))
        (flatPoint 0 (e.toContinuousAffineMap.contLinear v), fderiv ℝ f z v) = 0

namespace IsSaddleShape

variable {S : LinkCobordism L₀ L₁} {τ σ : ℝ} {γ : ℝ → ℝ → ℝ} {p : SpaceTime}

theorem height_and_sq (hS : S.IsSaddleShape e h τ σ γ) (hp : p ∈ S.carrier)
    (hc : squareCoords e p ∈ profileSquare) :
    p.1 2 = h ∧ (squareCoords e p).1 ^ 2 = γ (squareCoords e p).2 p.2 :=
  (hS.inside p.2 (S.mem_slab p hp) p.1 hc).1 hp

theorem squarePoint_mem_iff (hS : S.IsSaddleShape e h τ σ γ) {z : ℝ × ℝ} {t : ℝ}
    (hz : z ∈ profileSquare) (ht : t ∈ Icc (0 : ℝ) 1) :
    squarePoint e h z t ∈ S.carrier ↔ z.1 ^ 2 = γ z.2 t := by
  have hz' : e.symm (flatPoint h (e z) 0, flatPoint h (e z) 1) = z := by simp
  rw [show squarePoint e h z t = (flatPoint h (e z), t) from rfl,
    hS.inside t ht _ (by rw [hz']; exact hz), hz']
  simp

theorem mem_profileDomain (hS : S.IsSaddleShape e h τ σ γ) (hp : p ∈ S.carrier)
    (hc : squareCoords e p ∈ profileSquare) :
    ((squareCoords e p).2, p.2) ∈ profileDomain γ :=
  ⟨hc.2, S.mem_slab p hp, (hS.height_and_sq hp hc).2 ▸ sq_nonneg _⟩

/-- The points of the curve over a coordinate and a time. -/
theorem squarePoint_sqrt_mem (hS : S.IsSaddleShape e h τ σ γ) {q t : ℝ}
    (hx : (q, t) ∈ profileDomain γ) :
    (Real.sqrt (γ q t), q) ∈ profileSquare ∧
      squarePoint e h (Real.sqrt (γ q t), q) t ∈ S.carrier := by
  obtain ⟨hq, ht, hnn⟩ := hx
  have h1 : Real.sqrt (γ q t) ≤ 1 := Real.sqrt_le_one.2 (hS.lt_one t ht q hq).le
  have hm : (Real.sqrt (γ q t), q) ∈ profileSquare :=
    ⟨⟨by linarith [Real.sqrt_nonneg (γ q t)], h1⟩, hq⟩
  exact ⟨hm, (hS.squarePoint_mem_iff hm ht).2 (Real.sq_sqrt hnn)⟩

/-- The places with points form a closed set, on which the profile is continuous. -/
theorem continuousOn_profile (hS : S.IsSaddleShape e h τ σ γ) :
    IsClosed (profileDomain γ) ∧ ContinuousOn (fun x => γ x.1 x.2) (profileDomain γ) := by
  have hP : IsCompact (S.carrier ∩ squareCoords e ⁻¹' profileSquare) :=
    S.isCompact.inter_right (isCompact_profileSquare.isClosed.preimage (continuous_squareCoords e))
  set Φ : SpaceTime → (ℝ × ℝ) × ℝ := fun p => (((squareCoords e p).2, p.2),
    (squareCoords e p).1 ^ 2)
  have hΦ : Continuous Φ :=
    (((continuous_squareCoords e).snd).prodMk continuous_snd).prodMk
      ((continuous_squareCoords e).fst.pow 2)
  set G := Φ '' (S.carrier ∩ squareCoords e ⁻¹' profileSquare)
  have hG : IsCompact G := hP.image hΦ
  have hmem : ∀ x y, (x, y) ∈ G ↔ x ∈ profileDomain γ ∧ y = γ x.1 x.2 := fun x y => by
    constructor
    · rintro ⟨p, ⟨hp, hc⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨hS.mem_profileDomain hp hc, (hS.height_and_sq hp hc).2⟩
    · rintro ⟨hx, rfl⟩
      obtain ⟨hm, hmS⟩ := hS.squarePoint_sqrt_mem (q := x.1) (t := x.2) hx
      refine ⟨_, ⟨hmS, by simpa using hm⟩, ?_⟩
      simp [Φ, Real.sq_sqrt hx.2.2]
  have hD : ∀ s : Set ℝ, IsClosed s →
      IsClosed (profileDomain γ ∩ (fun x => γ x.1 x.2) ⁻¹' s) := fun s hs => by
    have : profileDomain γ ∩ (fun x => γ x.1 x.2) ⁻¹' s = Prod.fst '' (G ∩ univ ×ˢ s) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_image, mem_prod, mem_univ, true_and]
      exact ⟨fun ⟨hx, hxs⟩ => ⟨(x, γ x.1 x.2), ⟨(hmem _ _).2 ⟨hx, rfl⟩, hxs⟩, rfl⟩,
        fun ⟨⟨x', y⟩, ⟨hg, hys⟩, (he : x' = x)⟩ => by
          subst he
          obtain ⟨hx, rfl⟩ := (hmem _ _).1 hg
          exact ⟨hx, hys⟩⟩
    rw [this]
    exact ((hG.inter_right (isClosed_univ.prod hs)).image continuous_fst).isClosed
  have hdom := by simpa using hD univ isClosed_univ
  exact ⟨hdom, (continuousOn_iff_isClosed).2 fun s hs => ⟨_, hD s hs, by
    rw [inter_assoc, inter_comm ((fun x : ℝ × ℝ => γ x.1 x.2) ⁻¹' s), ← inter_assoc, inter_self,
      inter_comm]⟩⟩

/-- The same shape with the second coordinate reversed. -/
theorem reverse (hS : S.IsSaddleShape e h τ σ γ) :
    S.IsSaddleShape (reverseSecond.trans e) h τ σ fun q t => γ (-q) t := by
  have hsq : ∀ z : ℝ × ℝ, (z.1, -z.2) ∈ profileSquare ↔ z ∈ profileSquare := fun z => by
    simp only [profileSquare, mem_prod, mem_Icc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hc : ∀ w, (reverseSecond.trans e).symm w = ((e.symm w).1, -(e.symm w).2) := fun w => rfl
  have hIcc : ∀ q : ℝ, q ∈ Icc (-1 : ℝ) 1 → -q ∈ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨neg_le_neg hq.2, neg_le.2 hq.1⟩
  refine ⟨hS.time_mem, hS.sign, fun t ht x hx => hS.outside t ht x ?_, fun t ht x hx => ?_,
    fun t ht q hq => hS.lt_one t ht _ (hIcc q hq), fun t ht hs q hq => hS.through t ht hs _ (hIcc q
        hq),
    fun t ht hs => ?_⟩
  · rwa [hc, hsq] at hx
  · rw [hc, hsq] at hx
    rw [hS.inside t ht x hx, hc]
    simp
  · obtain ⟨q₁, q₂, h₁, h₁₂, h₂, hq⟩ := hS.cut t ht hs
    refine ⟨-q₂, -q₁, neg_lt_neg h₂, neg_lt_neg h₁₂, neg_lt.2 h₁, fun q hqI => ?_⟩
    obtain ⟨hneg, hzero⟩ := hq _ (hIcc q hqI)
    rw [hneg, hzero]
    constructor
    · constructor <;> rintro ⟨u, v⟩ <;> constructor <;> linarith
    · constructor <;> rintro (u | u) <;> first | (left; linarith) | (right; linarith)

/-- The profile is positive on the sides `q = ± 1` at the time nought. -/
theorem profile_edge_zero_pos (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q = 1 ∨ q = -1) :
    0 < γ q 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hqI : q ∈ Icc (-1 : ℝ) 1 := by rcases hq with rfl | rfl <;> norm_num
  rcases hS.sign with hσ | hσ
  · exact hS.through 0 h0 (by rw [hσ]; linarith [hS.time_mem.1]) q hqI
  · obtain ⟨q₁, q₂, h₁, h₁₂, h₂, hiff⟩ := hS.cut 0 h0 (by rw [hσ]; linarith [hS.time_mem.1])
    obtain ⟨hneg, hzero⟩ := hiff q hqI
    rcases lt_trichotomy (γ q 0) 0 with e | e | e
    · have := hneg.1 e
      rcases hq with rfl | rfl <;> linarith
    · rcases hzero.1 e with u | u <;> rcases hq with rfl | rfl <;> linarith
    · exact e

/-- Near a point of the first link on the side `q = 1` there are points of it outside. -/
theorem frequently_outside_of_edge (hS : S.IsSaddleShape e h τ σ γ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L₀.image)
    (hsq : e.symm (x 0, x 1) ∈ profileSquare) (hq : (e.symm (x 0, x 1)).2 = 1) :
    ∃ᶠ y in 𝓝 x, y ∈ L₀.image ∧ e.symm (y 0, y 1) ∉ profileSquare := by
  obtain ⟨i, s₀, rfl⟩ := mem_iUnion.1 hx
  set c : ℝ → ℝ × ℝ := fun s => squareCoords e (L₀.curve i s, 0)
  have hc : Continuous c :=
    (continuous_squareCoords e).comp ((L₀.smooth i).continuous.prodMk continuous_const)
  have hmem : ∀ s, c s ∈ profileSquare →
      L₀.curve i s 2 = h ∧ (c s).1 ^ 2 = γ (c s).2 0 := fun s hs =>
    hS.height_and_sq (p := (L₀.curve i s, 0))
      (S.slice_zero.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩)) hs
  have hq' : (c s₀).2 = 1 := hq
  have hp₀ : (c s₀).1 ≠ 0 := fun h0 => by
    have := hS.profile_edge_zero_pos (.inl rfl : (1 : ℝ) = 1 ∨ _)
    have h2 := (hmem s₀ hsq).2
    rw [h0, hq'] at h2
    linarith
  by_contra hnot
  rw [not_frequently] at hnot
  have hev : ∀ᶠ s in 𝓝 s₀, c s ∈ profileSquare ∧ 0 < (c s).1 * (c s₀).1 ∧ |s - s₀| < 1 / 2 :=
    (((L₀.smooth i).continuous.tendsto s₀).eventually hnot |>.mono fun s hs =>
      not_not.1 fun hout => hs ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hout⟩).and
      (((hc.fst.mul continuous_const).continuousAt.eventually_const_lt (mul_self_pos.2 hp₀)).and
        ((continuous_abs.comp (continuous_sub_right s₀)).continuousAt.eventually_lt
            continuousAt_const
          (by simp)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hI : ∀ s ∈ Icc (s₀ - η / 2) (s₀ + η / 2), s ∈ Metric.ball s₀ η := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hinj : InjOn (fun s => (c s).2) (Icc (s₀ - η / 2) (s₀ + η / 2)) := by
    intro s hs u hu (he : (c s).2 = (c u).2)
    obtain ⟨hs1, hs2, hs3⟩ := hball s (hI s hs)
    obtain ⟨hu1, hu2, hu3⟩ := hball u (hI u hu)
    obtain ⟨hsh, hsp⟩ := hmem s hs1
    obtain ⟨huh, hup⟩ := hmem u hu1
    have hp : (c s).1 = (c u).1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsp.trans (by rw [he, hup])) with e' | e'
      · exact e'
      · rw [e'] at hs2; linarith
    have hcurve : L₀.curve i s = L₀.curve i u :=
      congrArg Prod.fst ((eq_squarePoint (e := e) (p := ((L₀.curve i s, (0 : ℝ)) : SpaceTime))
          hsh).trans
        ((congrArg (fun z => squarePoint e h z 0) (Prod.ext hp he : c s = c u)).trans
          (eq_squarePoint (e := e) (p := ((L₀.curve i u, (0 : ℝ)) : SpaceTime)) huh).symm))
    obtain ⟨k, hk⟩ := (L₀.eq_imp _ _ _ _ hcurve).2
    rw [abs_lt] at hs3 hu3
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hk0 : k = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
    rw [hk0] at hk
    simpa using hk.symm
  have hmid : s₀ ∈ Icc (s₀ - η / 2) (s₀ + η / 2) :=
      ⟨sub_le_self _ (div_nonneg hη.le zero_le_two), le_add_of_nonneg_right
      (div_nonneg hη.le zero_le_two)⟩
  have hmax : ∀ s ∈ Icc (s₀ - η / 2) (s₀ + η / 2), (c s).2 ≤ (c s₀).2 := fun s hs =>
    hq' ▸ (hball s (hI s hs)).1.2.2
  have hr : s₀ + η / 2 ∈ Icc (s₀ - η / 2) (s₀ + η / 2) := ⟨by linarith, le_rfl⟩
  have hl : s₀ - η / 2 ∈ Icc (s₀ - η / 2) (s₀ + η / 2) := ⟨le_rfl, by linarith⟩
  rcases hc.snd.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
  · exact absurd (hmax _ hr) (not_le.2 (hm hmid hr
      (lt_add_of_pos_right _ (div_pos hη zero_lt_two))))
  · exact absurd (hmax _ hl) (not_le.2 (hm hl hmid (sub_lt_self _ (div_pos hη zero_lt_two))))

/-- On the sides `q = ± 1` the profile does not change with the time. -/
theorem profile_edge (hS : S.IsSaddleShape e h τ σ γ) {q : ℝ} (hq : q = 1 ∨ q = -1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : γ q t = γ q 0 := by
  suffices key : ∀ {e' : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {γ' : ℝ → ℝ → ℝ},
      S.IsSaddleShape e' h τ σ γ' → γ' 1 t = γ' 1 0 by
    rcases hq with rfl | rfl
    · exact key hS
    · simpa using key hS.reverse
  intro e γ hS
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hm, hmS⟩ := hS.squarePoint_sqrt_mem (q := 1) (t := 0)
    ⟨by norm_num, h0, (hS.profile_edge_zero_pos (.inl rfl)).le⟩
  set z : ℝ × ℝ := (Real.sqrt (γ 1 0), 1)
  set x : EuclideanSpace ℝ (Fin 3) := flatPoint h (e z)
  have hxz : e.symm (x 0, x 1) = z := by simp [x]
  have hx : x ∈ L₀.image := S.slice_zero.1.subset hmS
  have hcl : (x, t) ∈ S.carrier := by
    rw [← S.isCompact.isClosed.closure_eq, mem_closure_iff_frequently]
    have hfr := hS.frequently_outside_of_edge hx (by rw [hxz]; exact hm) (by rw [hxz])
    refine ((continuous_id.prodMk continuous_const).tendsto' x (x, t) rfl).frequently ?_
    exact hfr.mono fun y hy => (hS.outside t ht y hy.2).2 hy.1
  have h2 := (hS.squarePoint_mem_iff hm ht).1 hcl
  rw [Real.sq_sqrt (hS.profile_edge_zero_pos (.inl rfl)).le] at h2
  exact h2.symm

/-- A point that is not over the open square rests. -/
theorem rests (hS : S.IsSaddleShape e h τ σ γ) (hp : p ∈ S.carrier)
    (hc : squareCoords e p ∉ interior profileSquare) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.1, t) ∈ S.carrier := by
  have hp2 := S.mem_slab p hp
  by_cases hsq : squareCoords e p ∈ profileSquare
  swap
  · exact (hS.outside t ht p.1 hsq).2 ((hS.outside p.2 hp2 p.1 hsq).1 hp)
  obtain ⟨hh, hpp⟩ := hS.height_and_sq hp hsq
  have hlt := hS.lt_one p.2 hp2 _ hsq.2
  have h1 : (squareCoords e p).1 ∈ Ioo (-1 : ℝ) 1 := by
    rw [← hpp] at hlt
    constructor <;> nlinarith
  have hq : (squareCoords e p).2 = 1 ∨ (squareCoords e p).2 = -1 := by
    by_contra hne
    push Not at hne
    exact hc (interior_profileSquare ▸ ⟨h1, hsq.2.1.lt_of_ne (Ne.symm hne.2), hsq.2.2.lt_of_ne
        hne.1⟩)
  exact (hS.inside t ht p.1 hsq).2
    ⟨hh, hpp.trans ((hS.profile_edge hq hp2).trans (hS.profile_edge hq ht).symm)⟩

/-- Where the surface rests the upward vector is tangent to it. -/
theorem upward_of_rests (hS : S.IsSaddleShape e h τ σ γ) (hp : p ∈ S.carrier)
    (hc : squareCoords e p ∉ interior profileSquare) (hint : p.2 ∈ Ioo (0 : ℝ) 1) :
    ((0, 1) : SpaceTime) ∈ tangentSpan S.carrier p := by
  have hd : HasDerivAt (fun s : ℝ => ((p.1, s) : SpaceTime)) (0, 1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  simpa [tangentSpan] using mem_tangentSpan_of_eventually (S := S.carrier) hd
    ((Ioo_mem_nhds hint.1 hint.2 : Ioo (0 : ℝ) 1 ∈ 𝓝 p.2) |> fun h' =>
      Filter.mem_of_superset h' fun s hs => hS.rests hp hc (Ioo_subset_Icc_self hs))

/-- The critical points lie over the open square and inside the slab. -/
theorem coords_mem_of_isCriticalPoint (hS : S.IsSaddleShape e h τ σ γ)
    (hup : S.IsUprightNearEnds) (hp : S.IsCriticalPoint p) :
    squareCoords e p ∈ interior profileSquare ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  have hint : p.2 ∈ Ioo (0 : ℝ) 1 := by_contra fun hn =>
    one_ne_zero (hp.2 _ ((hup p hp.1 hn).self_of_nhdsWithin hp.1))
  exact ⟨by_contra fun hc => one_ne_zero (hp.2 _ (hS.upward_of_rests hp.1 hc hint)), hint⟩

/-- Over the open square the surface is flat. -/
theorem eventually_flat (hS : S.IsSaddleShape e h τ σ γ)
    (hc : squareCoords e p ∈ interior profileSquare) :
    ∀ᶠ q in 𝓝[S.carrier] p, squareCoords e q ∈ interior profileSquare ∧ q.1 2 = h ∧
      (squareCoords e q).1 ^ 2 = γ (squareCoords e q).2 q.2 := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    ((continuous_squareCoords e).continuousAt.eventually (isOpen_interior.mem_nhds hc)),
    self_mem_nhdsWithin] with q hq hqS
  exact ⟨hq, hS.height_and_sq hqS (interior_subset hq)⟩

/-- Near a critical point the surface is a graph over the coordinates of the square. -/
theorem exists_squareGraph (hS : S.IsSaddleShape e h τ σ γ) (hp : S.IsCriticalPoint p)
    (hc : squareCoords e p ∈ interior profileSquare) (hint : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ U f, S.IsSquareGraph e h p U f ∧ fderiv ℝ f (squareCoords e p) = 0 ∧
      ∀ z ∈ U, z ∈ profileSquare ∧ f z ∈ Icc (0 : ℝ) 1 ∧ z.1 ^ 2 = γ z.2 (f z) := by
  obtain ⟨U₀, f₀, hG⟩ := hp.exists_flatGraph (h := h) hint
    ((hS.eventually_flat hc).mono fun q hq => hq.2.1)
  have he : ContDiff ℝ ∞ e := by
    have h0 : (e : ℝ × ℝ → ℝ × ℝ) = fun z => e.toContinuousAffineMap.contLinear z + e 0 := funext
        fun z =>
      congrFun e.toContinuousAffineMap.decomp z
    rw [h0]; fun_prop
  have hd : ∀ z, HasFDerivAt e e.toContinuousAffineMap.contLinear z := fun z =>
    e.toContinuousAffineMap.hasFDerivAt
  set U : Set (ℝ × ℝ) := e ⁻¹' U₀ ∩ interior profileSquare
  have hmem : squareCoords e p ∈ U := ⟨by simpa [squareCoords] using hG.mem, hc⟩
  have hev : ∀ᶠ q in 𝓝[S.carrier] p, squareCoords e q ∈ U ∧
      q = squarePoint e h (squareCoords e q) ((f₀ ∘ e) (squareCoords e q)) := by
    filter_upwards [hG.eventually_mem, hS.eventually_flat hc] with q ⟨hqU, hq2, hqh⟩ hqi
    refine ⟨⟨by simpa [squareCoords] using hqU, hqi.1⟩, ?_⟩
    rw [show (f₀ ∘ e) (squareCoords e q) = q.2 by simp [squareCoords, hq2]]
    exact eq_squarePoint hqh
  refine ⟨U, f₀ ∘ e, ⟨(hG.isOpen.preimage e.continuous).inter isOpen_interior, inter_subset_right,
    hmem, hG.contDiffOn.comp he.contDiffOn fun z hz => hz.1,
    by simp [squareCoords, hG.apply_shadowPoint], hG.height,
    fun z hz => hG.mem_carrier _ hz.1, hev, fun B _ δ z hz hcrit v => ?_⟩, ?_, fun z hz => ?_⟩
  · rw [((hG.differentiableAt hz.1).hasFDerivAt.comp z (hd z)).fderiv]
    exact hG.fderiv_add_eq_zero hz.1 hcrit _
  · rw [((hG.differentiableAt (z := e (squareCoords e p)) hmem.1).hasFDerivAt.comp _ (hd _)).fderiv,
      show e (squareCoords e p) = shadowPoint p by simp [squareCoords], hG.fderiv_eq_zero hp]
    simp
  · have hm : squarePoint e h z (f₀ (e z)) ∈ S.carrier := hG.mem_carrier _ hz.1
    have hsl : f₀ (e z) ∈ Icc (0 : ℝ) 1 := S.mem_slab _ hm
    exact ⟨interior_subset hz.2, hsl,
      (hS.squarePoint_mem_iff (interior_subset hz.2) hsl).1 hm⟩

end IsSaddleShape

end LinkCobordism

end Canon
