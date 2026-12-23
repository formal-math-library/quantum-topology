import Canon.Lemmas.DefectTQFT.AGS.PlaneLoop
import Canon.Lemmas.DefectTQFT.AGS.StandardModelEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An embedded plane about the cilium

In the standard closed surface the strip above the height `1/4`, continued over the rim into the
disc left out by the surface of the standard pattern, is an embedded plane in which the cilium
and the radius to the centre form one vertical segment.  Based at the vertex, the loop around
the rim runs once around the centre in this plane.

## Main results

* `DefectTQFT.AGS.exists_ciliumPlane`
-/

open Set Function Metric Topology FactorizationHomology FundamentalGroup
open scoped unitInterval

noncomputable section

namespace DefectTQFT.AGS

open Surface.BandModel BandCoordinates

variable {g : ℕ}

/-- The last arc of the boundary chain of the model. -/
theorem exists_chain_last (hg : 0 < g) :
    (chain g).length = 8 * g ∧ ∃ h : 8 * g - 1 < (chain g).length, ∀ t : I,
      (chain g)[8 * g - 1] t = ((Circle.exp (step g * (8 * g - 1 + (t : ℝ))) : ℂ), (0 : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hlen : (chain (n + 1)).length = 8 * (n + 1) := by
    simp [chain, handleChain, List.length_flatMap]
    ring
  have hne : chain (n + 1) ≠ [] := fun h => by simp [h] at hlen
  have hlast : (chain (n + 1)).getLast hne = arc (n + 1) (Fin.last n) 7 := by
    simp [chain, List.finRange_succ_last, List.flatMap_append, handleChain]
  refine ⟨hlen, by omega, fun t => ?_⟩
  have hget : (chain (n + 1))[8 * (n + 1) - 1]'(by omega) = (chain (n + 1)).getLast hne := by
    rw [List.getLast_eq_getElem]
    congr 1
    omega
  rw [hget, hlast]
  refine Prod.ext ?_ rfl
  show (Circle.exp ((1 - (t : ℝ)) * _ + t * _) : ℂ) = _
  simp only [Fin.val_last]
  push_cast
  congr 2
  ring

/-- The upper edge of the strip goes to a short piece of the last arc. -/
theorem exists_discPoint_top (hg : 0 < g) (x : ℝ) :
    ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 4),
      discPoint g !₂[x, 1] = (Circle.exp (step g * (8 * g - 1 + s)) : ℂ) := by
  have hs := step_pos hg
  have hL0 := halfArc_pos hg
  have hL := halfArc_lt_pi hg
  set φ := edgeAngle g x
  have hφ : |φ| < halfArc g := abs_edgeAngle_lt hg x
  set Q := StripDisc.point (halfArc g) φ 1 with hQ
  have hcp : ‖StripDisc.chordPoint (halfArc g) φ 1‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, StripDisc.chordPoint]
    linear_combination StripDisc.sq_re_add_sq_im hL0 hL φ
  have hQn : ‖Q‖ = 1 :=
    (PuncturedDisc.norm_moebius_eq_one_iff (StripDisc.norm_centre_lt hL0 hL) hcp.le).2 hcp
  have hexp : (Circle.exp Q.arg : ℂ) = Q := by
    rw [Circle.coe_exp]
    have := Complex.norm_mul_exp_arg_mul_I Q
    rwa [hQn, Complex.ofReal_one, one_mul] at this
  have hout : halfArc g ≤ |Q.arg| := by
    by_contra h
    have h1 := StripDisc.re_chordEnd_pos hL (not_le.1 h)
    rw [StripDisc.chordEnd, hexp, hQ, StripDisc.point,
      PuncturedDisc.moebius_neg_moebius (StripDisc.norm_centre_lt hL0 hL) hcp.le] at h1
    have h2 := StripDisc.re_chordEnd_pos hL hφ
    simp [StripDisc.chordPoint] at h1
    linarith
  have htop : discPoint g !₂[x, 1] =
      (Circle.exp (Real.pi - step g / 2 + Q.arg) : ℂ) := by
    rw [Circle.exp_add, Circle.coe_mul, hexp]
    rfl
  have h8 : 2 * Real.pi = step g * (8 * g) := by rw [pi_eq hg]; ring
  have hπ := Complex.neg_pi_lt_arg Q
  have hπ' := Complex.arg_le_pi Q
  have key : ∀ A : ℝ, Circle.exp A = Circle.exp (Real.pi - step g / 2 + Q.arg) →
      2 * Real.pi - 3 / 4 * step g ≤ A → A ≤ 2 * Real.pi - 1 / 4 * step g →
      ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 4),
        discPoint g !₂[x, 1] = (Circle.exp (step g * (8 * g - 1 + s)) : ℂ) := by
    intro A hA h1 h2
    have e : step g * (8 * g - 1 + ((A - 2 * Real.pi) / step g + 1)) = A := by
      field_simp
      linarith [h8]
    refine ⟨(A - 2 * Real.pi) / step g + 1, ⟨?_, ?_⟩, by rw [e, hA, htop]⟩
    · rw [← sub_le_iff_le_add, le_div_iff₀ hs]
      linarith
    · rw [← le_sub_iff_add_le, div_le_iff₀ hs]
      linarith
  unfold halfArc at hout
  rcases le_abs.1 hout with h | h
  · exact key _ rfl (by linarith) (by linarith)
  · exact key (Real.pi - step g / 2 + Q.arg + 2 * Real.pi)
      (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one]) (by linarith) (by linarith)

/-- The point of the unit circle of the end of the vertical line over `x`. -/
def topPoint (g : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(discPoint g !₂[x, 1]).re, (discPoint g !₂[x, 1]).im]

theorem exists_topPoint_eq (hg : 0 < g) (x : ℝ) :
    ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 4),
      discPoint g !₂[x, 1] = (Circle.exp (step g * (8 * g - 1 + s)) : ℂ) ∧
        topPoint g x = Surface.circlePlane (Circle.exp (step g * (8 * g - 1 + s))) := by
  obtain ⟨s, hs, h⟩ := exists_discPoint_top hg x
  exact ⟨s, hs, h, by rw [topPoint, h]; rfl⟩

theorem norm_topPoint (hg : 0 < g) (x : ℝ) : ‖topPoint g x‖ = 1 := by
  obtain ⟨s, -, -, h⟩ := exists_topPoint_eq hg x
  rw [h]
  exact Surface.norm_circlePlane _

theorem sq_topPoint (hg : 0 < g) (x : ℝ) : topPoint g x 0 ^ 2 + topPoint g x 1 ^ 2 = 1 := by
  have := norm_topPoint hg x
  rwa [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs] at this

/-- The ends of the vertical lines are close together on the circle. -/
theorem le_inner_topPoint (hg : 0 < g) (x : ℝ) :
    7 / 8 ≤ topPoint g x 0 * topPoint g 0 0 + topPoint g x 1 * topPoint g 0 1 := by
  obtain ⟨s, hs, -, h⟩ := exists_topPoint_eq hg x
  obtain ⟨s', hs', -, h'⟩ := exists_topPoint_eq hg 0
  rw [h, h']
  set A := step g * (8 * g - 1 + s)
  set B := step g * (8 * g - 1 + s')
  show _ ≤ (Circle.exp A : ℂ).re * (Circle.exp B : ℂ).re +
    (Circle.exp A : ℂ).im * (Circle.exp B : ℂ).im
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [← Real.cos_sub]
  have hb : step g ≤ 1 := by
    have h1 := step_mul hg
    have h2 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith [Real.pi_le_four, step_pos hg]
  have hd : |A - B| ≤ 1 / 2 := by
    rw [show A - B = step g * (s - s') by simp [A, B]; ring, abs_mul, abs_of_pos (step_pos hg)]
    have := abs_le.2 (show -(1 / 2) ≤ s - s' ∧ s - s' ≤ 1 / 2 from
      ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩)
    nlinarith [step_pos hg, abs_nonneg (s - s')]
  have h3 := Real.one_sub_sq_div_two_le_cos (x := A - B)
  nlinarith [sq_abs (A - B), abs_nonneg (A - B)]

theorem continuous_topPoint (hg : 0 < g) : Continuous (topPoint g) := by
  have hpt : Continuous fun x : ℝ => discPoint g !₂[x, 1] :=
    (continuousOn_discPoint hg).comp_continuous (by fun_prop) fun x => by simp
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [Complex.continuous_re.comp hpt, Complex.continuous_im.comp hpt]

theorem injective_topPoint (hg : 0 < g) : Injective (topPoint g) := by
  intro b b' h
  have e : discPoint g !₂[b, 1] = discPoint g !₂[b', 1] := Complex.ext
    (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h)
    (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h)
  simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0)
    (eq_of_discPoint_eq hg (by simp) (by simp) e)

/-- The segment inward from the end of a vertical line stays in the disc. -/
theorem norm_topPoint_sub_lt (hg : 0 < g) (x : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 3 / 2) :
    ‖topPoint g x - t • topPoint g 0‖ < 1 := by
  have h1 : t * (7 / 8) ≤ t * (topPoint g x 0 * topPoint g 0 0 + topPoint g x 1 * topPoint g 0 1) :=
    mul_le_mul_of_nonneg_left (le_inner_topPoint hg x) ht.le
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show (topPoint g x 0 - t * topPoint g 0 0) ^ 2 + (topPoint g x 1 - t * topPoint g 0 1) ^ 2 =
      1 - 2 * (t * (topPoint g x 0 * topPoint g 0 0 + topPoint g x 1 * topPoint g 0 1)) + t * t by
    linear_combination sq_topPoint hg x + t ^ 2 * sq_topPoint hg 0]
  nlinarith

/-- The segments inward from two ends do not meet. -/
theorem eq_of_topPoint_eq_add (hg : 0 < g) {x x' k : ℝ}
    (h : topPoint g x = topPoint g x' + k • topPoint g 0) : x = x' ∧ k = 0 := by
  have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have hsq := sq_topPoint hg x
  have hin := le_inner_topPoint hg x
  rw [e0, e1] at hsq hin
  have hfac : k * (k + 2 * (topPoint g x' 0 * topPoint g 0 0 +
      topPoint g x' 1 * topPoint g 0 1)) = 0 := by
    linear_combination hsq - sq_topPoint hg x' - k ^ 2 * sq_topPoint hg 0
  have hk : k = 0 := by
    rcases mul_eq_zero.1 hfac with h' | h'
    · exact h'
    · have h4 : k = -2 * (topPoint g x' 0 * topPoint g 0 0 + topPoint g x' 1 * topPoint g 0 1) :=
        by linarith
      have h5 := le_inner_topPoint hg x'
      have h6 : topPoint g 0 0 * topPoint g 0 0 + topPoint g 0 1 * topPoint g 0 1 = 1 := by
        linear_combination sq_topPoint hg 0
      nlinarith
  refine ⟨injective_topPoint hg ?_, hk⟩
  rw [h, hk, zero_smul, add_zero]

/-- The height in the strip of the point at `t` on the line over the plane. -/
def heightOf (t : ℝ) : ℝ :=
  1 + 3 / 4 * squeeze t

theorem heightOf_mem (t : ℝ) : min (heightOf t) 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (by
    have := abs_lt.1 (abs_squeeze_lt t)
    simp only [heightOf]
    linarith) zero_le_one, min_le_right _ _⟩

theorem squeeze_mem_Ioo {t : ℝ} (ht : 0 < t) : squeeze t ∈ Ioo (0 : ℝ) 1 := by
  have := strictMono_squeeze ht
  rw [BandCoordinates.squeeze_zero] at this
  exact ⟨this, (abs_lt.1 (abs_squeeze_lt t)).2⟩

theorem min_heightOf {t : ℝ} (ht : t ≤ 0) : min (heightOf t) 1 = heightOf t := min_eq_left (by
  have := strictMono_squeeze.monotone ht
  rw [BandCoordinates.squeeze_zero] at this
  simp only [heightOf]
  linarith)

/-- The point of the disc below the height one. -/
def lowerPoint (hg : 0 < g) (u : EuclideanSpace ℝ (Fin 2)) : closedBall (0 : ℂ) 1 :=
  ⟨discPoint g !₂[u 0, min (heightOf (u 1)) 1], mem_closedBall_zero_iff.2 (by
    rw [discPoint, norm_mul, Circle.norm_coe, one_mul]
    exact StripDisc.norm_point_le (halfArc_pos hg) (halfArc_lt_pi hg) _ (by
      simpa using heightOf_mem (u 1)))⟩

theorem continuous_lowerPoint (hg : 0 < g) : Continuous (lowerPoint hg) := by
  refine Continuous.subtype_mk ((continuousOn_discPoint hg).comp_continuous ?_
    fun u => by simpa using heightOf_mem (u 1)) _
  have := continuous_squeeze
  simp only [heightOf]
  fun_prop

theorem eq_of_lowerPoint_eq (hg : 0 < g) {u u' : EuclideanSpace ℝ (Fin 2)} (h : u 1 ≤ 0)
    (h' : u' 1 ≤ 0) (e : lowerPoint hg u = lowerPoint hg u') : u = u' := by
  have e' := eq_of_discPoint_eq hg (by simpa using heightOf_mem (u 1))
    (by simpa using heightOf_mem (u' 1)) (congrArg Subtype.val e)
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e'
  · have e1 : heightOf (u 1) = heightOf (u' 1) := by
      simpa [min_heightOf h, min_heightOf h'] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e'
    show u 1 = u' 1
    refine strictMono_squeeze.injective ?_
    simp only [heightOf] at e1
    linarith

variable {M : Type*} [TopologicalSpace M]

/-- The strip over the height `1/4`, continued into the disc `D` along the radius at the end of
the cilium. -/
def stripPlane (hg : 0 < g) (D : EuclideanSpace ℝ (Fin 2) → M) (F : closedBall (0 : ℂ) 1 → M)
    (u : EuclideanSpace ℝ (Fin 2)) : M :=
  if u 1 ≤ 0 then F (lowerPoint hg u)
  else D (topPoint g (u 0) - (3 / 2 * squeeze (u 1)) • topPoint g 0)

variable (hg : 0 < g) {D : EuclideanSpace ℝ (Fin 2) → M} {F : closedBall (0 : ℂ) 1 → M}

omit [TopologicalSpace M] in
theorem stripPlane_of_le {u : EuclideanSpace ℝ (Fin 2)} (h : u 1 ≤ 0) :
    stripPlane hg D F u = F (lowerPoint hg u) :=
  if_pos h

omit [TopologicalSpace M] in
theorem stripPlane_of_pos {u : EuclideanSpace ℝ (Fin 2)} (h : 0 < u 1) :
    stripPlane hg D F u = D (topPoint g (u 0) - (3 / 2 * squeeze (u 1)) • topPoint g 0) :=
  if_neg h.not_ge

/-- Two continuous pieces that agree on the short arc and meet only there make an embedded
plane. -/
theorem isOpenEmbedding_stripPlane (hM : ∀ x : M, Surface.IsPlanarAt x) (hD : IsOpenEmbedding D)
    (hF : Continuous F) (hFi : Injective F) (hFD : Disjoint (range F) (D '' ball 0 1))
    (hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h, F ⟨(Circle.exp (step g * (8 * g - 1 + s)) : ℂ), h⟩ =
      D (Surface.circlePlane (Circle.exp (step g * (8 * g - 1 + s))))) :
    IsOpenEmbedding (stripPlane hg D F) := by
  have hag : ∀ u : EuclideanSpace ℝ (Fin 2), u 1 = 0 → F (lowerPoint hg u) =
      D (topPoint g (u 0) - (3 / 2 * squeeze (u 1)) • topPoint g 0) := by
    intro u hu
    obtain ⟨s, hs, hd, hψ⟩ := exists_topPoint_eq hg (u 0)
    rw [hu, BandCoordinates.squeeze_zero, mul_zero, zero_smul, sub_zero, hψ,
      ← hagree s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)]
    refine congrArg F (Subtype.ext ?_)
    show discPoint g !₂[u 0, min (heightOf (u 1)) 1] = _
    rw [hu, ← hd]
    simp [heightOf, BandCoordinates.squeeze_zero]
  have hc : Continuous (stripPlane hg D F) :=
    Continuous.if_le (hF.comp (continuous_lowerPoint hg))
      (hD.continuous.comp (((continuous_topPoint hg).comp (PiLp.continuous_apply 2 _ 0)).sub
        ((continuous_const.mul (continuous_squeeze.comp (PiLp.continuous_apply 2 _ 1))).smul
          continuous_const)))
      (PiLp.continuous_apply 2 _ 1) continuous_const hag
  have hmixed : ∀ p p' : EuclideanSpace ℝ (Fin 2), p 1 ≤ 0 → 0 < p' 1 →
      stripPlane hg D F p ≠ stripPlane hg D F p' := by
    intro p p' hp hp' e
    rw [stripPlane_of_le hg hp, stripPlane_of_pos hg hp'] at e
    obtain ⟨h1, h2⟩ := squeeze_mem_Ioo hp'
    exact disjoint_left.1 hFD ⟨_, rfl⟩ ⟨_, mem_ball_zero_iff.2
      (norm_topPoint_sub_lt hg (p' 0) (show 0 < 3 / 2 * squeeze (p' 1) by linarith)
        (by linarith)), e.symm⟩
  have hi : Injective (stripPlane hg D F) := by
    intro u u' h
    by_cases h1 : u 1 ≤ 0 <;> by_cases h2 : u' 1 ≤ 0
    · rw [stripPlane_of_le hg h1, stripPlane_of_le hg h2] at h
      exact eq_of_lowerPoint_eq hg h1 h2 (hFi h)
    · exact absurd h (hmixed u u' h1 (not_le.1 h2))
    · exact absurd h.symm (hmixed u' u h2 (not_le.1 h1))
    · rw [stripPlane_of_pos hg (not_le.1 h1), stripPlane_of_pos hg (not_le.1 h2)] at h
      obtain ⟨h0, hk⟩ := eq_of_topPoint_eq_add hg (x := u 0) (x' := u' 0)
        (k := 3 / 2 * squeeze (u 1) - 3 / 2 * squeeze (u' 1)) (by
          rw [sub_smul]
          linear_combination (norm := abel) hD.injective h)
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact h0
      · show u 1 = u' 1
        exact strictMono_squeeze.injective (by linarith)
  let κ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have h := Surface.isOpenEmbedding_of_injective_of_isPlanarAt hM
    (E := stripPlane hg D F ∘ κ) (hc.comp κ.continuous) (hi.comp κ.injective)
  simpa [Function.comp_def] using h.comp κ.symm.isOpenEmbedding

/-- Paths with the same ends that lie in the image of one closed disc are homotopic. -/
theorem homotopic_of_disc_lift {X : Type*} [TopologicalSpace X] {d : C(closedBall (0 : ℂ) 1, X)}
    (hd : Injective d) {p q : X} {γ γ' : Path p q} {a b : C(I, closedBall (0 : ℂ) 1)}
    (ha : ∀ t, γ t = d (a t)) (hb : ∀ t, γ' t = d (b t)) : γ.Homotopic γ' := by
  have h0 : a 0 = b 0 := hd (by rw [← ha, ← hb, γ.source, γ'.source])
  have h1 : a 1 = b 1 := hd (by rw [← ha, ← hb, γ.target, γ'.target])
  have hmem : ∀ s : I × I, (1 - (s.1 : ℝ)) • (a s.2 : ℂ) + (s.1 : ℝ) • (b s.2 : ℂ) ∈
      closedBall (0 : ℂ) 1 := fun s =>
    convex_closedBall (0 : ℂ) 1 (a s.2).2 (b s.2).2 (sub_nonneg.2 s.1.2.2) s.1.2.1
      (sub_add_cancel _ _)
  refine ⟨⟨⟨⟨fun s => d ⟨_, hmem s⟩, d.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩,
    fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · show d _ = γ t
    rw [ha]
    exact congrArg d (Subtype.ext (by simp))
  · show d _ = γ' t
    rw [hb]
    exact congrArg d (Subtype.ext (by simp))
  · intro s t ht
    show d _ = γ t
    rw [ha]
    refine congrArg d (Subtype.ext ?_)
    rcases ht with rfl | rfl
    · simp [← h0]
      ring
    · simp [← h1]
      ring

omit hg in
/-- A loop about the centre of a plane keeps running about it in every other plane with that
centre that holds its base point moved along a radius. -/
theorem isLoopAbout_of_radial {q : M} {j : EuclideanSpace ℝ (Fin 2) → M}
    (hD : IsOpenEmbedding D) (hD0 : D 0 = q) (hj : IsOpenEmbedding j) (hj0 : j 0 = q)
    {v₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ≠ 0)
    (hrad : ∀ c ∈ Ioc (0 : ℝ) 1, D (c • v₀) ∈ range j) {e : ↥({q}ᶜ : Set M)}
    (he : (e : M) = D v₀) {a : FundamentalGroup ↥({q}ᶜ : Set M) e} (ha : IsLoopAbout D a) :
    IsLoopAbout j a := by
  obtain ⟨ρ, hρ, hρj⟩ := Metric.isOpen_iff.1 (hj.isOpen_range.preimage hD.continuous) 0
    (show D 0 ∈ range j from ⟨0, hj0.trans hD0.symm⟩)
  let k : EuclideanSpace ℝ (Fin 2) → M := D ∘ OpenPartialHomeomorph.univBall 0 ρ
  have hk : IsOpenEmbedding k := hD.comp (OpenPartialHomeomorph.isOpenEmbedding _
    (OpenPartialHomeomorph.univBall_source _ _))
  have hk0 : k 0 = q := (congrArg D (OpenPartialHomeomorph.univBall_apply_zero _ _)).trans hD0
  have hkball : range k = D '' ball 0 ρ := by
    rw [range_comp, ← image_univ, ← OpenPartialHomeomorph.univBall_source (0 :
      EuclideanSpace ℝ (Fin 2)) ρ, OpenPartialHomeomorph.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ hρ]
  set n := ‖v₀‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hv₀
  set r := min (ρ / (2 * n)) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (div_pos hρ (by linarith)) (by norm_num)
  have hpos : ∀ t : I, 0 < 1 - (t : ℝ) * (1 - r) := fun t => by
    nlinarith [t.2.1, t.2.2, mul_nonneg t.2.1 hr0.le]
  have hle : ∀ t : I, 1 - (t : ℝ) * (1 - r) ≤ 1 := fun t => by
    nlinarith [t.2.1, min_le_right (ρ / (2 * n)) (1 / 2 : ℝ)]
  have hne : ∀ t : I, D ((1 - (t : ℝ) * (1 - r)) • v₀) ∈ ({q}ᶜ : Set M) := fun t h => by
    rw [mem_singleton_iff, ← hD0] at h
    exact smul_ne_zero (hpos t).ne' hv₀ (hD.injective h)
  let rad : Path e ⟨_, hne 1⟩ :=
    { toFun := fun t => ⟨D ((1 - (t : ℝ) * (1 - r)) • v₀), hne t⟩
      continuous_toFun := (hD.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [he])
      target' := rfl }
  obtain ⟨c, hc⟩ := exists_isLoopAbout (q := q) (x := ⟨_, hne 1⟩) hk hk0 (by
    rw [hkball]
    refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (hpos 1).le, Icc.coe_one, one_mul, sub_sub_cancel, ← hn]
    calc r * n ≤ ρ / (2 * n) * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith)
  have hcD := hc.mono hD hD0 (hkball.subset.trans (image_subset_range _ _))
  have hcj := hc.mono hj hj0 (by rw [hkball]; rintro _ ⟨z, hz, rfl⟩; exact hρj hz)
  have hB : IsLoopAbout j (fundamentalGroupMulEquivOfPath rad a) := by
    rcases (ha.basePointChange rad fun t => ⟨_, rfl⟩).eq_or_eq_inv hcD with h | h <;> rw [h]
    exacts [hcj, hcj.inv]
  have := hB.basePointChange rad.symm fun t => hrad _ ⟨hpos _, hle _⟩
  rwa [fundamentalGroupMulEquivOfPath_symm_apply] at this

/-- **The plane about the cilium.** -/
theorem exists_ciliumPlane (hg : 0 < g) {D : EuclideanSpace ℝ (Fin 2) → Surface.standard g}
    {H : C(↥(carrier g), Surface.standard g)}
    {J : C(GluingPattern.Carrier.{0} (standardPattern g), Surface.standard g)}
    (hD : IsOpenEmbedding D) (hHe : IsEmbedding H) (hHr : range H = (D '' ball 0 1)ᶜ)
    (hH : ∀ (i : ℕ) (hi : i < (chain g).length) (s : I) (hs : (chain g)[i] s ∈ carrier g),
      H ⟨(chain g)[i] s, hs⟩ = D (Surface.circlePlane
        (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (chain g).length))))
    (hJH : ∀ m (h : modelMap g m ∈ carrier g), J m = H ⟨modelMap g m, h⟩)
    {v x : ↥({D 0}ᶜ : Set (Surface.standard g))}
    (hv : (v : Surface.standard g) = J (basePoint (standardPattern g)))
    (w : Path v x) {a : C(I, closedBall (0 : ℂ) 1)}
    (hw : ∀ t, (w t : Surface.standard g) = H ⟨disc (a t), Or.inl ⟨a t, rfl⟩⟩) (ℓ : Path x x)
    (hℓ : ∀ t : I, (ℓ t : Surface.standard g) =
      D !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]) :
    ∃ P : EuclideanSpace ℝ (Fin 2) → Surface.standard g, IsOpenEmbedding P ∧
      P !₂[0, 2] = D 0 ∧ P !₂[0, -2] = v ∧
      (∀ s : ℝ, -2 ≤ s → s < 0 → P !₂[0, s] ∈ J '' cilium (standardPattern g)) ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → P !₂[0, s] ∈ D '' closedBall 0 1) ∧
      IsLoopAbout (fun u => P (u + !₂[0, 2]))
        (fromPath (Path.Homotopic.Quotient.mk ((w.trans ℓ).trans w.symm))) := by
  obtain ⟨hlen, hlast, hchain⟩ := exists_chain_last hg
  let F : C(closedBall (0 : ℂ) 1, Surface.standard g) :=
    ⟨fun z => H ⟨disc z, Or.inl ⟨z, rfl⟩⟩, H.continuous.comp (disc.continuous.subtype_mk _)⟩
  have hFi : Injective F := fun z z' h => Subtype.ext
    (congrArg Prod.fst (congrArg Subtype.val (hHe.injective h) : disc z = disc z'))
  have hFD : Disjoint (range F) (D '' ball 0 1) := disjoint_left.2 fun _ ⟨z, hz⟩ h =>
    (hHr.subset ⟨_, rfl⟩ : F z ∈ _) (hz ▸ h)
  have hF0 : ∀ z, F z ∈ ({D 0}ᶜ : Set (Surface.standard g)) := fun z h =>
    disjoint_left.1 hFD ⟨z, rfl⟩ ⟨0, mem_ball_self one_pos, h.symm⟩
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, ∀ h,
      F ⟨(Circle.exp (step g * (8 * g - 1 + s)) : ℂ), h⟩ =
        D (Surface.circlePlane (Circle.exp (step g * (8 * g - 1 + s)))) := by
    intro s hs h
    have hc : (chain g)[8 * g - 1] (⟨s, hs⟩ : I) ∈ carrier g := by
      rw [hchain]
      exact Or.inl ⟨⟨_, h⟩, rfl⟩
    refine (congrArg H (Subtype.ext ?_)).trans ((hH _ hlast ⟨s, hs⟩ hc).trans
      (congrArg D (congrArg _ (congrArg _ ?_))))
    · show _ = (chain g)[8 * g - 1] (⟨s, hs⟩ : I)
      rw [hchain]
      rfl
    · show 2 * Real.pi * (((8 * g - 1 : ℕ) : ℝ) + s) / ((chain g).length : ℕ) = _
      have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      rw [hlen, Nat.cast_sub (by omega), pi_eq hg]
      push_cast
      field_simp
      ring
  let P := stripPlane hg D F
  have hP : IsOpenEmbedding P := isOpenEmbedding_stripPlane hg
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩) hD F.continuous hFi
    hFD hedge
  obtain ⟨s₀, hs₀, hd₀, hψ₀⟩ := exists_topPoint_eq hg 0
  have hedge₀ : P !₂[0, 0] = D (topPoint g 0) := by
    show stripPlane hg D F _ = _
    rw [stripPlane_of_le hg (by simp), hψ₀,
      ← hedge s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
        (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)]
    refine congrArg F (Subtype.ext ?_)
    rw [← hd₀]
    simp [lowerPoint, heightOf, BandCoordinates.squeeze_zero]
  have hsq2 : squeeze 2 = 2 / 3 := by norm_num [squeeze]
  have hsqn2 : squeeze (-2) = -(2 / 3) := by norm_num [squeeze]
  have hP2 : P !₂[0, 2] = D 0 := by
    show stripPlane hg D F _ = _
    rw [stripPlane_of_pos hg (by norm_num)]
    refine congrArg D ?_
    simp [hsq2]
  have hcil : ∀ s : ℝ, -2 ≤ s → s < 0 → ∃ m ∈ cilium (standardPattern g),
      J m = P !₂[0, s] ∧ m.down.1 = (!₂[0, heightOf s], (0 : ℝ)) := by
    intro s h1 h2
    have hs1 : -(2 / 3) ≤ squeeze s := hsqn2 ▸ strictMono_squeeze.monotone h1
    have hs2 : squeeze s < 0 := BandCoordinates.squeeze_zero ▸ strictMono_squeeze h2
    have hy0 : 0 < heightOf s ∧ heightOf s < 1 ∧ 1 / 2 ≤ heightOf s :=
      ⟨by simp only [heightOf]; linarith, by simp only [heightOf]; linarith,
        by simp only [heightOf]; linarith⟩
    let m : GluingPattern.Carrier.{0} (standardPattern g) :=
      ULift.up ⟨(!₂[0, heightOf s], 0),
        Or.inl ⟨by simpa using hy0.1, by simpa using hy0.2.1, rfl⟩⟩
    have hm : modelMap g m = disc (lowerPoint hg !₂[0, s]) := by
      rw [modelMap_of_nonneg (by simpa [m] using hy0.1.le)]
      simp [m, lowerPoint, disc, min_heightOf h2.le]
    refine ⟨m, ⟨by simpa [m] using hy0.2.2, by simp [m]⟩, ?_, rfl⟩
    rw [hJH m (hm ▸ Or.inl ⟨_, rfl⟩)]
    show _ = stripPlane hg D F _
    rw [stripPlane_of_le hg (by simpa using h2.le)]
    exact congrArg H (Subtype.ext hm)
  have hPv : P !₂[0, -2] = v := by
    obtain ⟨m, -, hm, hmc⟩ := hcil (-2) le_rfl (by norm_num)
    rw [hv, ← hm]
    refine congrArg J (ULift.ext _ _ (Subtype.ext ?_))
    rw [hmc, heightOf, hsqn2]
    norm_num [basePoint, baseVec]
  refine ⟨P, hP, hP2, hPv, fun s h1 h2 => ?_, fun s h1 h2 => ?_, ?_⟩
  · obtain ⟨m, hm, hmP, -⟩ := hcil s h1 h2
    exact ⟨m, hm, hmP⟩
  · rcases h1.lt_or_eq with h | rfl
    · obtain ⟨ha, -⟩ := squeeze_mem_Ioo h
      have hb : squeeze s ≤ 2 / 3 := hsq2 ▸ strictMono_squeeze.monotone h2
      exact ⟨_, mem_closedBall_zero_iff.2 (norm_topPoint_sub_lt hg 0
        (show 0 < 3 / 2 * squeeze s by linarith) (by linarith)).le,
        ((stripPlane_of_pos hg (by simpa using h)).trans (by simp)).symm⟩
    · exact ⟨_, mem_closedBall_zero_iff.2 (norm_topPoint hg 0).le, hedge₀.symm⟩
  -- the loop around the rim
  let j : EuclideanSpace ℝ (Fin 2) → Surface.standard g := fun u => P (u + !₂[0, 2])
  have hj : IsOpenEmbedding j := hP.comp (Homeomorph.addRight _).isOpenEmbedding
  have hj0 : j 0 = D 0 := by simp only [j, zero_add, hP2]
  have hjr : ∀ u, P u ∈ range j := fun u => ⟨u - !₂[0, 2], by simp [j]⟩
  have hF' : ∀ t : I, P !₂[0, -2 * (1 - (t : ℝ))] = F (lowerPoint hg !₂[0, -2 * (1 - (t : ℝ))]) :=
    fun t => stripPlane_of_le hg (by simp; linarith [t.2.2])
  let F' : C(closedBall (0 : ℂ) 1, ↥({D 0}ᶜ : Set (Surface.standard g))) :=
    ⟨fun z => ⟨F z, hF0 z⟩, F.continuous.subtype_mk _⟩
  let e : ↥({D 0}ᶜ : Set (Surface.standard g)) := ⟨D (topPoint g 0), fun h => by
    simpa [hD.injective (mem_singleton_iff.1 h)] using norm_topPoint hg 0⟩
  let q₁ : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => lowerPoint hg !₂[0, -2 * (1 - (t : ℝ))],
      (continuous_lowerPoint hg).comp (by fun_prop)⟩
  let q₂ : C(I, closedBall (0 : ℂ) 1) :=
    ⟨fun t => ⟨(Circle.exp (step g * (8 * g - 1 + ((1 - (t : ℝ)) * s₀ + t))) : ℂ),
      mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hbt : ∀ t : I, (1 - (t : ℝ)) * s₀ + t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by nlinarith [t.2.1, t.2.2, hs₀.1], by nlinarith [t.2.1, t.2.2, hs₀.2]⟩
  have hq₂ : ∀ t, F (q₂ t) = D (Surface.circlePlane
      (Circle.exp (step g * (8 * g - 1 + ((1 - (t : ℝ)) * s₀ + t))))) := fun t =>
    hedge _ (hbt t) _
  let segP : Path v e :=
    { toFun := fun t => F' (q₁ t)
      continuous_toFun := F'.continuous.comp q₁.continuous
      source' := Subtype.ext (by rw [← hPv]; exact (hF' 0).symm.trans (by simp))
      target' := Subtype.ext (by
        refine (hF' 1).symm.trans (Eq.trans ?_ hedge₀)
        simp) }
  have hx : (x : Surface.standard g) = D !₂[1, 0] := by
    have := hℓ 0
    rw [ℓ.source] at this
    simpa using this
  have hend : Circle.exp (step g * (8 * g - 1 + 1)) = 1 := by
    rw [show step g * (8 * g - 1 + 1) = 2 * Real.pi by rw [pi_eq hg]; ring]
    exact Circle.exp_two_pi
  let rim : Path e x :=
    { toFun := fun t => F' (q₂ t)
      continuous_toFun := F'.continuous.comp q₂.continuous
      source' := Subtype.ext (by
        refine (hq₂ 0).trans ?_
        show _ = D (topPoint g 0)
        simp [hψ₀])
      target' := Subtype.ext (by
        refine (hq₂ 1).trans ?_
        rw [hx, show (1 - ((1 : I) : ℝ)) * s₀ + ((1 : I) : ℝ) = 1 by simp, hend]
        simp [Surface.circlePlane]) }
  have hwr : w.Homotopic (segP.trans rim) := by
    let q : Path (q₁ 0) (q₂ 1) :=
      (⟨q₁, rfl, rfl⟩ : Path (q₁ 0) (q₁ 1)).trans
        ((⟨q₂, rfl, rfl⟩ : Path (q₂ 0) (q₂ 1)).cast (Subtype.ext (by
          show discPoint g !₂[_, _] = _
          simp [q₂, heightOf, BandCoordinates.squeeze_zero, hd₀])) rfl)
    refine homotopic_of_disc_lift (d := F') (fun z z' h => hFi (congrArg Subtype.val h))
      (a := a) (b := q.toContinuousMap) (fun t => Subtype.ext (hw t)) fun t => ?_
    show segP.trans rim t = F' (q t)
    simp only [q, Path.trans_apply]
    split_ifs <;> rfl
  -- inside the disc and inside the plane
  have hℓD : IsLoopAbout D (fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
    let L : Path (planeCircle 1 one_pos 1) (planeCircle 1 one_pos 1) :=
      { toFun := fun t => planeCircle 1 one_pos (Circle.exp (2 * Real.pi * t))
        continuous_toFun := (planeCircle 1 one_pos).continuous.comp (by fun_prop)
        source' := by simp
        target' := by simp }
    refine IsLoopAbout.of_path hD rfl L (planeWinding_mk L 0 fun t => ?_) ℓ fun t => ?_
    · exact planeTurn_of_eq_smul one_pos (by rw [zero_add]; rfl)
    · rw [hℓ t]
      refine congrArg D ?_
      show _ = (1 : ℝ) • Surface.circlePlane _
      rw [one_smul]
      ext i
      fin_cases i <;>
        simp [Surface.circlePlane, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  have hA := hℓD.basePointChange rim.symm fun t => ⟨_, (hq₂ _).symm⟩
  have hAj : IsLoopAbout j (fundamentalGroupMulEquivOfPath rim.symm
      (fromPath (Path.Homotopic.Quotient.mk ℓ))) := by
    refine isLoopAbout_of_radial hD rfl hj hj0 (fun h => by
      simpa [h] using norm_topPoint hg 0) (fun c hc => ?_) rfl hA
    rcases hc.2.lt_or_eq with h | rfl
    · set d := 2 * (1 - c) / (3 - 2 * (1 - c)) with hd
      have hpos : 0 < d := div_pos (by linarith) (by linarith [hc.1])
      have hsq : squeeze d = 2 * (1 - c) / 3 := by
        have : (3 - 2 * (1 - c)) ≠ 0 := by linarith [hc.1]
        rw [squeeze, abs_of_pos hpos, hd]
        field_simp
        ring
      have := hjr !₂[0, d]
      simp only [P] at this
      rw [stripPlane_of_pos hg (by simpa using hpos)] at this
      convert this using 2
      simp [hsq]
      match_scalars
      ring
    · rw [one_smul, ← hedge₀]
      exact hjr _
  have hfin := hAj.basePointChange segP.symm fun t => by
    show F (lowerPoint hg !₂[0, -2 * (1 - (unitInterval.symm t : ℝ))]) ∈ range j
    rw [← hF']
    exact hjr _
  rw [← fundamentalGroupMulEquivOfPath_trans, ← Path.trans_symm,
    ← fundamentalGroupMulEquivOfPath_congr hwr.symm₂] at hfin
  convert hfin using 1
  show _ = (Path.Homotopic.Quotient.mk w.symm).symm.trans
    ((Path.Homotopic.Quotient.mk ℓ).trans (.mk w.symm))
  rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  show Path.Homotopic.Quotient.mk ((w.trans ℓ).trans w.symm) = _
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

end DefectTQFT.AGS
