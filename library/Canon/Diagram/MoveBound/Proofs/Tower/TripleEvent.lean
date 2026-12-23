/-
The move at a triple point of a slide of polygons, after rounding.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.EventFamily
import Canon.Lemmas.LowDimensionalTopology.Moves.EventDerivatives
import Canon.Lemmas.LowDimensionalTopology.Moves.NearCrossings
import Canon.Lemmas.LowDimensionalTopology.Moves.RoundedNear
import Canon.Lemmas.Reidemeister.EventSlide
import Canon.Lemmas.Reidemeister.IncidenceFree
import Canon.Lemmas.Reidemeister.IncidenceStable

/-!
# Triple events of rounded slides

Near a time at which exactly three edges of the shadow have a common point and no vertex is on an
edge, all double points of small roundings are off the corners, so they are the double points of
the polygons.  The rounded polygons then form one smooth family with one nondegenerate triple
point, and one Reidemeister move crosses the time.

## Main results

* `LowDimensionalTopology.Tower.exists_joinedWithin_of_triplePoint`.
-/

open Set Reidemeister Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m : ℕ}

/-- A slide is affine in the time. -/
theorem slideAt_eq_add {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : ι → E) (a : ι) (p : E) (τ σ : ℝ) :
    slideAt v a p σ = slideAt v a p τ + (σ - τ) • (Pi.single a (p - v a) : ι → E) := by
  funext b
  rcases eq_or_ne b a with rfl | hb
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, slideAt_self]
    module
  · simp [slideAt_of_ne _ hb, Pi.single_eq_of_ne hb]

/-- The velocity of the shadow of a rounded polygon. -/
theorem deriv_shadow_roundedCurve {ε : ℝ} (hε : 0 < ε) (h4 : ε ≤ 1 / 4)
    (w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (x : ℝ) :
    deriv (fun x => shadowL (roundedCurve ε w i x)) x = shadowL (deriv (roundedCurve ε w i) x) :=
  (shadowL.hasFDerivAt.comp_hasDerivAt x
    ((contDiff_roundedCurve hε h4 w i).differentiable (by simp) x).hasDerivAt).deriv

/-- Off the corners a rounded polygon is the polygon, with the velocity of the edge. -/
theorem eq_edge_of_off {ε : ℝ} (hε : 0 < ε) (h4 : ε ≤ 1 / 4)
    (w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) {x : ℝ}
    (hx : ε ≤ |x - round x|) :
    roundedCurve ε w i x =
      edgePoint (cyclicNext (Fin k) m) w (i, (⌊x⌋ : ℤ)) (Int.fract x) ∧
    deriv (roundedCurve ε w i) x = edgeVec (cyclicNext (Fin k) m) w (i, (⌊x⌋ : ℤ)) := by
  constructor
  · rw [roundedCurve_eq_polyCurve hε w i hx, polyCurve_eq_edgePoint]
  · rw [(hasDerivAt_roundedCurve_of_le hε h4 w i hx).deriv]
    simp [edgeVec, cyclicNext]

/-- The edge and the place on it of a parameter on a closed edge. -/
theorem floor_val_add [NeZero m] (K : ZMod m) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ((⌊(K.val : ℝ) + s⌋ : ℤ) : ZMod m) = K ∧ Int.fract ((K.val : ℝ) + s) = s := by
  constructor
  · rw [show (K.val : ℝ) = (((K.val : ℕ) : ℤ) : ℝ) from rfl, Int.floor_intCast_add,
      Int.floor_eq_zero_iff.2 hs, add_zero]
    simp
  · rw [Int.fract_natCast_add, Int.fract_eq_self.2 hs]

/-- Parameters of one point of the circles lie on one edge. -/
theorem edge_eq_of_sameParam {κ : Type*} {i j : κ} {x y : ℝ}
    (h : SameParam (m : ℝ) i j x y) :
    (i, ((⌊x⌋ : ℤ) : ZMod m)) = (j, ((⌊y⌋ : ℤ) : ZMod m)) := by
  obtain ⟨rfl, l, hl⟩ := h
  rw [show x = y + ((l * m : ℤ) : ℝ) by push_cast; linarith, Int.floor_add_intCast]
  simp

section Fixed

variable {ε : ℝ} {w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  (hoff : ∀ i j x y, shadowL (roundedCurve ε w i x) = shadowL (roundedCurve ε w j y) →
    ¬ SameParam (m : ℝ) i j x y → ε ≤ |x - round x| ∧ ε ≤ |y - round y|)

include hoff

/-- **A double point off the corners is a crossing of the polygons.** -/
theorem crossing_of_eq (hε : 0 < ε) (h4 : ε ≤ 1 / 4)
    (hp : ∀ a b, PairRegular shadowL (cyclicNext (Fin k) m) w a b) {i j : Fin k} {x y : ℝ}
    (h : shadowL (roundedCurve ε w i x) = shadowL (roundedCurve ε w j y))
    (hne : ¬ SameParam (m : ℝ) i j x y) :
    Crosses shadowL (cyclicNext (Fin k) m) w (i, (⌊x⌋ : ℤ)) (j, (⌊y⌋ : ℤ)) ∧
      Int.fract x = xParam shadowL (cyclicNext (Fin k) m) w (i, (⌊x⌋ : ℤ)) (j, (⌊y⌋ : ℤ)) ∧
      roundedCurve ε w i x =
        edgePoint (cyclicNext (Fin k) m) w (i, (⌊x⌋ : ℤ)) (Int.fract x) ∧
      Diagram.planeDet (deriv (fun x => shadowL (roundedCurve ε w i x)) x)
        (deriv (fun y => shadowL (roundedCurve ε w j y)) y) ≠ 0 := by
  obtain ⟨hx, hy⟩ := hoff i j x y h hne
  obtain ⟨e₁, d₁⟩ := eq_edge_of_off hε h4 w i hx
  obtain ⟨e₂, d₂⟩ := eq_edge_of_off hε h4 w j hy
  rw [e₁, e₂] at h
  rcases hp _ _ _ ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ _
    ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩ h with h' | h'
  · exact absurd (sameParam_of_edge h'.1 h'.2) hne
  · refine ⟨h', (xParam_of_map_edgePoint_eq h'.1 h).1, e₁, ?_⟩
    rw [deriv_shadow_roundedCurve hε h4, deriv_shadow_roundedCurve hε h4, d₁, d₂,
      ← pdir_shadowL, ← pdir_shadowL]
    exact h'.1

/-- Regular polygons whose roundings cross off the corners round to generic shadows. -/
theorem isGeneric_rounded [NeZero m] (hε : 0 < ε) (h4 : ε ≤ 1 / 4)
    (hder : ∀ i x, deriv (fun x => shadowL (roundedCurve ε w i x)) x ≠ 0)
    (hr : Regular (cyclicNext (Fin k) m) w) :
    IsGeneric (m : ℝ) fun i x => shadowL (roundedCurve ε w i x) := by
  obtain ⟨hp, h3⟩ := regular_iff_projRegular.1 hr
  refine ⟨Nat.cast_pos.2 (NeZero.pos m),
    fun i => (shadowL.contDiff.comp (contDiff_roundedCurve hε h4 w i)).of_le (by simp),
    fun i x => congrArg shadowL (periodic_roundedCurve ε w i x), hder,
    fun i j x y h => (crossing_of_eq hoff hε h4 hp h.1 h.2).2.2.2,
    fun i j l x y z h₁ h₂ => ?_⟩
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨n₁, n₂, n₃⟩ := hcon
  obtain ⟨c₁, f₁, -, -⟩ := crossing_of_eq hoff hε h4 hp h₁ n₁
  obtain ⟨c₂, -, -, -⟩ := crossing_of_eq hoff hε h4 hp h₂ n₂
  obtain ⟨c₃, f₃, -, -⟩ := crossing_of_eq hoff hε h4 hp (h₁.trans h₂) n₃
  exact h3 _ _ _ c₁ c₃ (fun e => not_crosses_self _ _ (e ▸ c₂)) (f₁.symm.trans f₃)

end Fixed

/-- **A resting pair and a branch sliding along itself keep the triple point.**  If at the crossing
the moving edge moves along its own shadow, the three edges keep a common point. -/
theorem eventually_triplePoint_of_planeDet_eq_zero {ι : Type*} [DecidableEq ι] {next : ι → ι}
    (h₁ : ∀ a, next a ≠ a) {v : ι → EuclideanSpace ℝ (Fin 3)} {a : ι}
    {p : EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ} {e f g : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) (hf : f ≠ a ∧ next f ≠ a) (hg : g ≠ a ∧ next g ≠ a)
    (hzf : shadowL (edgePoint next (slideAt v a p τ₀) e s) ∈
      segment ℝ (shadowL (slideAt v a p τ₀ f)) (shadowL (slideAt v a p τ₀ (next f))))
    (hzg : shadowL (edgePoint next (slideAt v a p τ₀) e s) ∈
      segment ℝ (shadowL (slideAt v a p τ₀ g)) (shadowL (slideAt v a p τ₀ (next g))))
    (hP : shadowL (edgeVec next (slideAt v a p τ₀) e) ≠ 0)
    (h0 : Diagram.planeDet
      (shadowL (edgePoint next (Pi.single a (p - v a)) e s))
      (shadowL (edgeVec next (slideAt v a p τ₀) e)) = 0) :
    ∀ᶠ σ in 𝓝 τ₀, TriplePoint next (fun b => shadowL (slideAt v a p σ b)) e f g := by
  set V := slideAt v a p τ₀
  set Δ : ι → EuclideanSpace ℝ (Fin 3) := Pi.single a (p - v a)
  set A := shadowL (V e)
  set P := shadowL (edgeVec next V e)
  have hdec : ∀ σ b, slideAt v a p σ b = V b + (σ - τ₀) • Δ b := fun σ b =>
    congrFun (slideAt_eq_add v a p τ₀ σ) b
  obtain ⟨q₀, q₁, hq₀, hq₁⟩ : ∃ q₀ q₁ : ℝ,
      shadowL (Δ e) = q₀ • P ∧ shadowL (Δ (next e)) = q₁ • P := by
    rw [edgePoint, map_add, map_smul, map_smul] at h0
    by_cases he : e = a
    · have hn : Δ (next e) = 0 := Pi.single_eq_of_ne (fun hh => h₁ e (hh.trans he.symm)) _
      rw [hn, map_zero, smul_zero, add_zero, planeDet_smul_left, mul_eq_zero] at h0
      obtain ⟨r, hr⟩ := exists_smul_eq_of_planeDet_eq_zero hP (w := shadowL (Δ e)) (by
        have := h0.resolve_left (by linarith [hs.2])
        simp only [Diagram.planeDet] at this ⊢
        linarith)
      exact ⟨r, 0, hr, by rw [hn, map_zero, zero_smul]⟩
    · have he0 : Δ e = 0 := Pi.single_eq_of_ne he _
      rw [he0, map_zero, smul_zero, zero_add, planeDet_smul_left, mul_eq_zero] at h0
      obtain ⟨r, hr⟩ := exists_smul_eq_of_planeDet_eq_zero hP (w := shadowL (Δ (next e))) (by
        have := h0.resolve_left hs.1.ne'
        simp only [Diagram.planeDet] at this ⊢
        linarith)
      exact ⟨0, r, by rw [he0, map_zero, zero_smul], hr⟩
  let den : ℝ → ℝ := fun σ => 1 + (σ - τ₀) * (q₁ - q₀)
  let s' : ℝ → ℝ := fun σ => (s - (σ - τ₀) * q₀) / den σ
  have hden : ContinuousAt den τ₀ := by fun_prop
  have hs' : ContinuousAt s' τ₀ :=
    ContinuousAt.div (by fun_prop) hden (by simp [den])
  filter_upwards [hden.eventually_ne (show den τ₀ ≠ 0 by simp [den]),
    hs'.eventually_mem (isOpen_Ioo.mem_nhds
      (show s' τ₀ ∈ Ioo (0 : ℝ) 1 by simpa [s', den] using hs))]
    with σ hd hmem
  have hrest : ∀ b, b ≠ a → slideAt v a p σ b = V b := fun b hb => by
    simp [V, slideAt_of_ne _ hb]
  refine ⟨hef, heg, hfg, shadowL (edgePoint next V e s), ?_, ?_, ?_⟩
  · have hz : shadowL (edgePoint next V e s) =
        edgePoint next (fun b => shadowL (slideAt v a p σ b)) e (s' σ) := by
      have hk : s = (σ - τ₀) * q₀ + s' σ * den σ := by
        simp only [s', div_mul_cancel₀ _ hd]; ring
      have hn : shadowL (V (next e)) = A + P := by simp [A, P, edgeVec]
      simp only [edgePoint, map_add, map_smul, hdec, hq₀, hq₁, hn]
      rw [hk]
      simp only [den]
      module
    rw [hz]
    exact edgePoint_mem_segment next (fun b => shadowL (slideAt v a p σ b)) e
      (Ioo_subset_Icc_self hmem)
  · show _ ∈ segment ℝ (shadowL (slideAt v a p σ f)) (shadowL (slideAt v a p σ (next f)))
    rw [hrest f hf.1, hrest _ hf.2]; exact hzf
  · show _ ∈ segment ℝ (shadowL (slideAt v a p σ g)) (shadowL (slideAt v a p σ (next g)))
    rw [hrest g hg.1, hrest _ hg.2]; exact hzg

/-- **The triple time of the rounded family.**  If the roundings of polygons with exactly one
triple point cross off the corners, two of the three edges rest and the first one moves across
them, the rounded family has a nondegenerate triple point then. -/
theorem isTripleTime_rounded [NeZero m] {ε : ℝ} (hε : 0 < ε) (h4 : ε ≤ 1 / 4)
    {V Δ : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {u₀ : ℝ}
    (hr0 : r u₀ = 0) (hr' : deriv r u₀ ≠ 0)
    (hp : ∀ a b, PairRegular shadowL (cyclicNext (Fin k) m) V a b)
    (hder : ∀ i x, deriv (fun x => shadowL (roundedCurve ε V i x)) x ≠ 0)
    (hoff : ∀ i j x y, shadowL (roundedCurve ε V i x) = shadowL (roundedCurve ε V j y) →
      ¬ SameParam (m : ℝ) i j x y → ε ≤ |x - round x| ∧ ε ≤ |y - round y|)
    {e f g : Fin k × ZMod m} {se sf sg : ℝ}
    (hse : se ∈ Icc ε (1 - ε)) (hsf : sf ∈ Icc ε (1 - ε)) (hsg : sg ∈ Icc ε (1 - ε))
    {z : EuclideanSpace ℝ (Fin 2)}
    (hef : Crosses shadowL (cyclicNext (Fin k) m) V e f)
    (heg : Crosses shadowL (cyclicNext (Fin k) m) V e g)
    (hfg : Crosses shadowL (cyclicNext (Fin k) m) V f g)
    (hze : shadowL (edgePoint (cyclicNext (Fin k) m) V e se) = z)
    (hzf : shadowL (edgePoint (cyclicNext (Fin k) m) V f sf) = z)
    (hzg : shadowL (edgePoint (cyclicNext (Fin k) m) V g sg) = z)
    (hrf : edgePoint (cyclicNext (Fin k) m) Δ f sf = 0)
    (hrg : edgePoint (cyclicNext (Fin k) m) Δ g sg = 0)
    (hdet : Diagram.planeDet (shadowL (edgePoint (cyclicNext (Fin k) m) Δ e se))
      (shadowL (edgeVec (cyclicNext (Fin k) m) V e)) ≠ 0)
    (huniq : ∀ x y z, TriplePoint (cyclicNext (Fin k) m) (fun x => shadowL (V x)) x y z →
      (x = e ∨ x = f ∨ x = g) ∧ (y = e ∨ y = f ∨ y = g) ∧ (z = e ∨ z = f ∨ z = g)) :
    Diagram.IsTripleTime
      (fun u i x => shadowL (roundedCurve ε (V + r u • Δ) i (x * (m / (2 * Real.pi)))))
      u₀ e.1 f.1 g.1 (((e.2.val : ℝ) + se) / (m / (2 * Real.pi)))
      (((f.2.val : ℝ) + sf) / (m / (2 * Real.pi)))
      (((g.2.val : ℝ) + sg) / (m / (2 * Real.pi))) := by
  set nx := cyclicNext (Fin k) m
  set C : ℝ := m / (2 * Real.pi) with hC
  have hC0 : C ≠ 0 := rate_pos.ne'
  have hV : V + r u₀ • Δ = V := by rw [hr0, zero_smul, add_zero]
  set P := fun i x => shadowL (roundedCurve ε V i x) with hP
  -- a point of an edge away from its ends
  have hat : ∀ (b : Fin k × ZMod m) {s : ℝ}, s ∈ Icc ε (1 - ε) →
      ∀ w : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3),
      roundedCurve ε w b.1 ((b.2.val : ℝ) + s) = edgePoint nx w b s ∧
      deriv (roundedCurve ε w b.1) ((b.2.val : ℝ) + s) = edgeVec nx w b ∧
      ((b.1, ((⌊(b.2.val : ℝ) + s⌋ : ℤ) : ZMod m)) = b) ∧
      Int.fract ((b.2.val : ℝ) + s) = s := by
    intro b s hs w
    obtain ⟨hfl, hfr⟩ := floor_val_add b.2 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx : ε ≤ |(b.2.val : ℝ) + s - round ((b.2.val : ℝ) + s)| := by
      rw [abs_sub_round_eq_min, hfr]; exact le_min hs.1 (by linarith [hs.2])
    obtain ⟨h₁, h₂⟩ := eq_edge_of_off hε h4 w b.1 hx
    rw [hfl, hfr] at h₁
    rw [hfl] at h₂
    exact ⟨h₁, h₂, by rw [hfl], hfr⟩
  have val : ∀ {b : Fin k × ZMod m} {s : ℝ}, s ∈ Icc ε (1 - ε) →
      shadowL (edgePoint nx V b s) = z → P b.1 ((b.2.val : ℝ) + s) = z := fun {b s} hs hz => by
    simp only [P, (hat b hs V).1, hz]
  have unit : ∀ {s : ℝ}, s ∈ Icc ε (1 - ε) → s ∈ Icc (0 : ℝ) 1 :=
    fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  have diff : ∀ {b c : Fin k × ZMod m} {s t : ℝ}, b ≠ c → s ∈ Icc ε (1 - ε) →
      t ∈ Icc ε (1 - ε) → ¬ SameParam (m : ℝ) b.1 c.1 ((b.2.val : ℝ) + s) ((c.2.val : ℝ) + t) :=
    fun {b c s t} hbc hs ht h => hbc (by
      have := edge_eq_of_sameParam h
      rwa [(hat b hs V).2.2.1, (hat c ht V).2.2.1] at this)
  have ne : ∀ {b c}, Crosses shadowL nx V b c → b ≠ c := fun h e => not_crosses_self _ _ (e ▸ h)
  -- the three branches are the only ones through the point
  have only : ∀ l q, P l q = z →
      SameParam (m : ℝ) e.1 l ((e.2.val : ℝ) + se) q ∨
      SameParam (m : ℝ) f.1 l ((f.2.val : ℝ) + sf) q ∨
      SameParam (m : ℝ) g.1 l ((g.2.val : ℝ) + sg) q := by
    intro l q hq
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    obtain ⟨ce, -, -, -⟩ := crossing_of_eq hoff hε h4 hp ((val hse hze).trans hq.symm) n₁
    obtain ⟨cf, -, -, -⟩ := crossing_of_eq hoff hε h4 hp ((val hsf hzf).trans hq.symm) n₂
    obtain ⟨cg, -, -, -⟩ := crossing_of_eq hoff hε h4 hp ((val hsg hzg).trans hq.symm) n₃
    rw [(hat e hse V).2.2.1] at ce
    rw [(hat f hsf V).2.2.1] at cf
    rw [(hat g hsg V).2.2.1] at cg
    obtain ⟨hx, -⟩ := hoff l e.1 q _ (hq.trans (val hse hze).symm)
      fun h => n₁ ⟨h.1.symm, h.2.elim fun i hi => ⟨-i, by push_cast; linarith⟩⟩
    have hT : TriplePoint nx (fun b => shadowL (V b)) e f (l, ((⌊q⌋ : ℤ) : ZMod m)) := by
      refine ⟨ne hef, ne ce, ne cf, z, ?_, ?_, ?_⟩
      · rw [← hze]; exact map_edgePoint_mem_segment V e (unit hse)
      · rw [← hzf]; exact map_edgePoint_mem_segment V f (unit hsf)
      · rw [← hq]
        simp only [P, (eq_edge_of_off hε h4 V l hx).1]
        exact map_edgePoint_mem_segment V _ ⟨Int.fract_nonneg q, (Int.fract_lt_one q).le⟩
    rcases (huniq _ _ _ hT).2.2 with h | h | h
    · exact ne ce h.symm
    · exact ne cf h.symm
    · exact ne cg h.symm
  -- every triple point is this one
  have unique : ∀ l o q x y w, P l x = P o y → P o y = P q w →
      ¬ SameParam (m : ℝ) l o x y → ¬ SameParam (m : ℝ) o q y w →
      ¬ SameParam (m : ℝ) l q x w → P l x = z := by
    intro l o q x y w h₁ h₂ n₁ n₂ n₃
    obtain ⟨c₁, f₁, e₁, -⟩ := crossing_of_eq hoff hε h4 hp h₁ n₁
    obtain ⟨c₂, -, e₂, -⟩ := crossing_of_eq hoff hε h4 hp h₂ n₂
    obtain ⟨c₃, -, -, -⟩ := crossing_of_eq hoff hε h4 hp (h₁.trans h₂) n₃
    obtain ⟨-, hw⟩ := hoff o q y w h₂ n₂
    have hT : TriplePoint nx (fun b => shadowL (V b)) (l, ((⌊x⌋ : ℤ) : ZMod m))
        (o, ((⌊y⌋ : ℤ) : ZMod m)) (q, ((⌊w⌋ : ℤ) : ZMod m)) := by
      refine ⟨ne c₁, ne c₃, ne c₂, P l x, ?_, ?_, ?_⟩
      · simp only [P, e₁]
        exact map_edgePoint_mem_segment V _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      · rw [h₁]; simp only [P, e₂]
        exact map_edgePoint_mem_segment V _ ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
      · rw [h₁, h₂]; simp only [P, (eq_edge_of_off hε h4 V q hw).1]
        exact map_edgePoint_mem_segment V _ ⟨Int.fract_nonneg w, (Int.fract_lt_one w).le⟩
    obtain ⟨hl, ho, -⟩ := huniq _ _ _ hT
    have thru : ∀ {b}, (b = e ∨ b = f ∨ b = g) → ∃ s, shadowL (edgePoint nx V b s) = z := by
      rintro b (rfl | rfl | rfl) <;> exact ⟨_, by assumption⟩
    obtain ⟨sl, hl⟩ := thru hl
    obtain ⟨so, ho⟩ := thru ho
    simp only [P, e₁, f₁, ← (xParam_of_map_edgePoint_eq c₁.1 (hl.trans ho.symm)).1]
    exact hl
  -- the velocities in the two variables
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      shadowL (roundedCurve ε (V + r q.1 • Δ) i (q.2 * C)) := fun i => by
    simp only [roundedCurve_add, roundedCurve_smul, map_add, map_smul]
    exact (shadowL.contDiff.comp ((contDiff_roundedCurve hε h4 V i).comp
      (contDiff_snd.mul contDiff_const))).add
      ((hr.comp contDiff_fst).smul (shadowL.contDiff.comp
        ((contDiff_roundedCurve hε h4 Δ i).comp (contDiff_snd.mul contDiff_const))))
  have hspace : ∀ i q, deriv (fun x => shadowL (roundedCurve ε (V + r u₀ • Δ) i (x * C))) q =
      C • deriv (P i) (q * C) := fun i q => by
    rw [hV]
    exact deriv_comp_rate C q ((shadowL.contDiff.comp
      (contDiff_roundedCurve hε h4 V i)).differentiable (by simp) _)
  have htime : ∀ i x, deriv (fun u => shadowL (roundedCurve ε (V + r u • Δ) i x)) u₀ =
      deriv r u₀ • shadowL (roundedCurve ε Δ i x) := fun i x => by
    simp only [roundedCurve_add, roundedCurve_smul, map_add, map_smul]
    exact (((hr.differentiable (by simp) u₀).hasDerivAt.smul_const _).const_add _).deriv
  have hEdge : ∀ (b : Fin k × ZMod m) {s : ℝ}, s ∈ Icc ε (1 - ε) →
      deriv (P b.1) ((b.2.val : ℝ) + s) = pdir shadowL nx V b := fun b s hs => by
    simp only [P, deriv_shadow_roundedCurve hε h4, (hat b hs V).2.1, pdir_shadowL]
  have hiff : ∀ (i j : Fin k) (x y : ℝ),
      SameParam (m : ℝ) i j (x * C) (y * C) ↔ Diagram.SameParam i j x y := sameParam_rate_iff
  set Te := ((e.2.val : ℝ) + se) / C with hTe
  set Tf := ((f.2.val : ℝ) + sf) / C with hTf
  set Tg := ((g.2.val : ℝ) + sg) / C with hTg
  have te : Te * C = e.2.val + se := div_mul_cancel₀ _ hC0
  have tf : Tf * C = f.2.val + sf := div_mul_cancel₀ _ hC0
  have tg : Tg * C = g.2.val + sg := div_mul_cancel₀ _ hC0
  have ze : P e.1 (Te * C) = z := by rw [te]; exact val hse hze
  have zf : P f.1 (Tf * C) = z := by rw [tf]; exact val hsf hzf
  have zg : P g.1 (Tg * C) = z := by rw [tg]; exact val hsg hzg
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_, fun l q => ?_,
    fun l o q q' h hne => ?_, fun l q h => ?_, fun l o q x y w h₁ h₂ n₁ n₂ n₃ => ?_⟩
  · have := (hiff _ _ _ _).2 h
    rw [te, tf] at this
    exact diff (ne hef) hse hsf this
  · have := (hiff _ _ _ _).2 h
    rw [te, tg] at this
    exact diff (ne heg) hse hsg this
  · have := (hiff _ _ _ _).2 h
    rw [tf, tg] at this
    exact diff (ne hfg) hsf hsg this
  · simp only [hV]; exact ze.trans zf.symm
  · simp only [hV]; exact zf.trans zg.symm
  · refine Moves.injective_fderiv_triple
      (a := fun u x => shadowL (roundedCurve ε (V + r u • Δ) e.1 (x * C)))
      (b := fun u x => shadowL (roundedCurve ε (V + r u • Δ) f.1 (x * C)))
      (c := fun u x => shadowL (roundedCurve ε (V + r u • Δ) g.1 (x * C)))
      (hsmooth e.1) (hsmooth f.1) (hsmooth g.1) ?_ ?_ ?_ ?_
    · rw [htime, tf, (hat f hsf Δ).1, hrf, map_zero, smul_zero]
    · rw [htime, tg, (hat g hsg Δ).1, hrg, map_zero, smul_zero]
    · rw [hspace, hspace, tf, tg, hEdge f hsf, hEdge g hsg, planeDet_smul_left,
        planeDet_smul_right]
      exact mul_ne_zero hC0 (mul_ne_zero hC0 hfg.1)
    · rw [htime, hspace, te, (hat e hse Δ).1, hEdge e hse, planeDet_smul_left,
        planeDet_smul_right, pdir_shadowL]
      exact mul_ne_zero hr' (mul_ne_zero hC0 hdet)
  · rw [hspace]
    exact smul_ne_zero hC0 (hder l _)
  · simp only [hV] at h
    rw [hspace, hspace, planeDet_smul_left, planeDet_smul_right]
    exact mul_ne_zero hC0 (mul_ne_zero hC0
      (crossing_of_eq hoff hε h4 hp h fun hs => hne ((hiff _ _ _ _).1 hs)).2.2.2)
  · simp only [hV] at h
    refine Or.imp (fun h' => (hiff _ _ _ _).1 ?_)
      (Or.imp (fun h' => (hiff _ _ _ _).1 ?_) fun h' => (hiff _ _ _ _).1 ?_)
      (only l (q * C) (h.trans ze))
    · rwa [te]
    · rwa [tf]
    · rwa [tg]
  · simp only [hV] at h₁ h₂ ⊢
    exact (unique _ _ _ _ _ _ h₁ h₂ (fun hs => n₁ ((hiff _ _ _ _).1 hs))
      (fun hs => n₂ ((hiff _ _ _ _).1 hs)) fun hs => n₃ ((hiff _ _ _ _).1 hs)).trans ze.symm

/-- **One move at a triple point.**  Let at the time `τ₀` of a slide no vertex of the shadow be on
an edge and exactly the three edges `e`, `f`, `g` have a common point, and let them not have one
at times arbitrarily near `τ₀`.  Then roundings at times on the two sides close to `τ₀` are joined
within one move. -/
theorem exists_joinedWithin_of_triplePoint [NeZero m]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {a : Fin k × ZMod m} {p : EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ}
    (hemb : IsEmbedded (cyclicNext (Fin k) m) (slideAt v a p τ₀))
    (hno : ∀ c e, ¬ VertexOnEdge (cyclicNext (Fin k) m)
      (fun x => shadowL (slideAt v a p τ₀ x)) c e) {e f g : Fin k × ZMod m}
    (hT : TriplePoint (cyclicNext (Fin k) m) (fun x => shadowL (slideAt v a p τ₀ x)) e f g)
    (huniq : ∀ x y z, TriplePoint (cyclicNext (Fin k) m)
      (fun x => shadowL (slideAt v a p τ₀ x)) x y z →
      (x = e ∨ x = f ∨ x = g) ∧ (y = e ∨ y = f ∨ y = g) ∧ (z = e ∨ z = f ∨ z = g))
    (hfree : ∃ᶠ τ in nhds τ₀,
      ¬ TriplePoint (cyclicNext (Fin k) m) (fun x => shadowL (slideAt v a p τ x)) e f g) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      ∀ D D' : Diagram.PlaneDiagram k,
      IsRoundingOf D (slideAt v a p s) → IsRoundingOf D' (slideAt v a p t) →
        JoinedWithin 1 D D' := by
  classical
  set nx := cyclicNext (Fin k) m with hnx
  have hinj : Function.Injective nx := cyclicNext_injective (Fin k) m
  set V := slideAt v a p τ₀ with hV
  have h₁ : ∀ b, nx b ≠ b := IsEmbedded.next_ne hemb
  have h₂ : ∀ b, nx (nx b) ≠ b := IsEmbedded.next_next_ne hemb
  have hpair : ∀ b c, PairRegular shadowL nx V b c := fun b c =>
    (pairStable_of_forall_not_vertexOnEdge hinj h₁ h₂ hno b c).pairRegular
  have hd0 : ∀ b, pdir shadowL nx V b ≠ 0 := fun b h => by
    rcases hpair b b 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
      (by
        rw [pdir, ← map_sub] at h
        simp only [edgePoint_eq_add, map_add, map_smul, h, smul_zero]) with h' | h'
    · norm_num at h'
    · exact not_crosses_self _ _ h'
  -- crossing edges do not both move
  have hmoved : ∀ {b c}, Crosses shadowL nx V b c → (b = a ∨ nx b = a) → c ≠ a ∧ nx c ≠ a := by
    intro b c hc hb
    refine ⟨fun hca => ?_, fun hca => ?_⟩ <;> rcases hb with hb | hb
    · exact not_crosses_self V b (by rwa [hca.trans hb.symm] at hc)
    · exact not_crosses_next V b (by rwa [hca.trans hb.symm] at hc)
    · obtain rfl : nx c = b := hca.trans hb.symm
      exact not_crosses_next V c hc.symm
    · exact not_crosses_self V b (by rwa [hinj (hca.trans hb.symm)] at hc)
  -- the edge that may move comes first
  obtain ⟨e, f, g, hT, huniq, hfree, hf, hg⟩ : ∃ e f g,
      TriplePoint nx (fun x => shadowL (V x)) e f g ∧
      (∀ x y z, TriplePoint nx (fun x => shadowL (V x)) x y z →
        (x = e ∨ x = f ∨ x = g) ∧ (y = e ∨ y = f ∨ y = g) ∧ (z = e ∨ z = f ∨ z = g)) ∧
      (∃ᶠ τ in nhds τ₀, ¬ TriplePoint nx (fun x => shadowL (slideAt v a p τ x)) e f g) ∧
      (f ≠ a ∧ nx f ≠ a) ∧ g ≠ a ∧ nx g ≠ a := by
    obtain ⟨hef, heg, hfg, -⟩ := hT.crosses hinj hno hpair
    by_cases he : e = a ∨ nx e = a
    · exact ⟨e, f, g, hT, huniq, hfree, hmoved hef he, hmoved heg he⟩
    obtain ⟨he1, he2⟩ := not_or.1 he
    by_cases hf : f = a ∨ nx f = a
    · refine ⟨f, e, g, hT.swap₁₂, fun x y z h => ?_, hfree.mono fun τ h h' => h h'.swap₁₂,
        ⟨he1, he2⟩, hmoved hfg hf⟩
      have hw : ∀ {w}, w = e ∨ w = f ∨ w = g → w = f ∨ w = e ∨ w = g := fun {w} h => by
        rcases h with h | h | h <;> simp only [h, true_or, or_true]
      obtain ⟨hx, hy, hz⟩ := huniq x y z h
      exact ⟨hw hx, hw hy, hw hz⟩
    · refine ⟨g, e, f, hT.rotate.rotate, fun x y z h => ?_,
        hfree.mono fun τ h h' => h h'.rotate, ⟨he1, he2⟩, not_or.1 hf⟩
      have hw : ∀ {w}, w = e ∨ w = f ∨ w = g → w = g ∨ w = e ∨ w = f := fun {w} h => by
        rcases h with h | h | h <;> simp only [h, true_or, or_true]
      obtain ⟨hx, hy, hz⟩ := huniq x y z h
      exact ⟨hw hx, hw hy, hw hz⟩
  obtain ⟨hef, heg, hfg, -⟩ := hT.crosses hinj hno hpair
  obtain ⟨nef, neg, nfg, z, hze, hzf, hzg⟩ := hT
  obtain ⟨se, hse, hze'⟩ := exists_param_of_mem_three hinj hno nef neg nfg hze hzf hzg
  obtain ⟨sf, hsf, hzf'⟩ := exists_param_of_mem_three hinj hno nef.symm nfg neg hzf hze hzg
  obtain ⟨sg, hsg, hzg'⟩ := exists_param_of_mem_three hinj hno neg.symm nfg.symm nef hzg hze hzf
  -- the window of times
  obtain ⟨η, hη, hcross⟩ := exists_near_crossings shadowL V hpair
    fun b => (hpair b (nx b)).noFold (hd0 b) (hd0 (nx b))
  obtain ⟨δS, hδS, hnearS⟩ := exists_isNearPolygon_roundedCurve (fun b => shadowL (V b)) hη
  obtain ⟨ηL, hηL, hlink⟩ := exists_link_of_isNearPolygon hemb
  obtain ⟨δL, hδL, hnearL⟩ := exists_isNearPolygon_roundedCurve V hηL
  set Δ : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3) := Pi.single a (p - v a) with hΔ
  have hdec : ∀ σ, slideAt v a p σ = V + (σ - τ₀) • Δ := slideAt_eq_add v a p τ₀
  have hdet : Diagram.planeDet (shadowL (edgePoint nx Δ e se)) (shadowL (edgeVec nx V e)) ≠ 0 :=
    fun h0 => hfree (by
      filter_upwards [eventually_triplePoint_of_planeDet_eq_zero h₁ hse nef neg nfg hf hg
        (by rw [hze']; exact hzf) (by rw [hze']; exact hzg)
        (by rw [← pdir_shadowL]; exact hd0 e) h0] with σ hσ
      exact not_not.2 hσ)
  obtain ⟨δT, hδT, hreg⟩ := exists_tripleFlip_of_triplePoint hinj v a p hemb hno
    ⟨nef, neg, nfg, z, hze, hzf, hzg⟩ huniq hfree
  have hev : ∀ᶠ σ in 𝓝 τ₀, ∀ b, ‖slideAt v a p σ b - V b‖ < δL ∧
      ‖shadowL (slideAt v a p σ b) - shadowL (V b)‖ < δS := by
    refine eventually_all.2 fun b => ?_
    have hc : Continuous fun σ => slideAt v a p σ b := continuous_slideAt v a p b
    exact ((hc.sub continuous_const).norm.continuousAt.eventually
      (eventually_lt_nhds (by simpa [V] using hδL))).and
      (((shadowL.continuous.comp hc).sub continuous_const).norm.continuousAt.eventually
        (eventually_lt_nhds (by simpa [V] using hδS)))
  obtain ⟨δE, hδE, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min δT δE, lt_min hδT hδE, fun s t hs hs0 ht0 ht D D' hD hD' => ?_⟩
  have hsT := min_le_left δT δE
  have hsE := min_le_right δT δE
  -- the rounding
  obtain ⟨εD, hεD, hD⟩ := hD
  obtain ⟨εD', hεD', hD'⟩ := hD'
  obtain ⟨ε, hε, hlt⟩ := exists_between
    (show 0 < min (min (min εD εD') (min δS δL)) (min (min η (1 / 4))
      (min (min (min se (1 - se)) (min sf (1 - sf))) (min sg (1 - sg)))) from
      lt_min (lt_min (lt_min hεD hεD') (lt_min hδS hδL)) (lt_min (lt_min hη (by norm_num))
        (lt_min (lt_min (lt_min hse.1 (by linarith [hse.2]))
          (lt_min hsf.1 (by linarith [hsf.2]))) (lt_min hsg.1 (by linarith [hsg.2])))))
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨⟨lD, lD'⟩, lS, lL⟩, ⟨lη, l4⟩, ⟨⟨be, be'⟩, bf, bf'⟩, bg, bg'⟩ := hlt
  have h4 : ε ≤ 1 / 4 := l4.le
  have hnear : ∀ σ ∈ Icc s t, ∀ b, ‖slideAt v a p σ b - V b‖ < δL ∧
      ‖shadowL (slideAt v a p σ b) - shadowL (V b)‖ < δS := fun σ hσ =>
    hball (y := σ) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hσ.1, hσ.2])
  have hplain : ∀ σ ∈ Icc s t,
      (∀ i x, deriv (fun x => shadowL (roundedCurve ε (slideAt v a p σ) i x)) x ≠ 0) ∧
      ∀ i j x y, shadowL (roundedCurve ε (slideAt v a p σ) i x) =
        shadowL (roundedCurve ε (slideAt v a p σ) j y) →
        ¬ SameParam (m : ℝ) i j x y → ε ≤ |x - round x| ∧ ε ≤ |y - round y| := by
    intro σ hσ
    obtain ⟨hd, hdd⟩ := hcross _ (hnearS ε ⟨hε, lS⟩ _ fun b => (hnear σ hσ b).2)
    simp only [roundedCurve_map]
    exact ⟨hd, fun i j x y h hne =>
      (hdd i j x y h hne).imp lη.le.trans lη.le.trans⟩
  obtain ⟨L, E, hL, hE, hDE⟩ := hD ε ⟨hε, lD⟩
  obtain ⟨L', E', hL', hE', hDE'⟩ := hD' ε ⟨hε, lD'⟩
  have hτ₀ : τ₀ ∈ Icc s t := ⟨hs0.le, ht0.le⟩
  have key : JoinedWithin 1 E E' := by
    have h := joinedWithin_of_curves (fun σ i x => roundedCurve ε (slideAt v a p σ) i x)
      (hs0.trans ht0)
      (fun i => by
        simp only [hdec, roundedCurve_add, roundedCurve_smul]
        exact ((contDiff_roundedCurve hε h4 V i).comp contDiff_snd).add
          ((contDiff_fst.sub contDiff_const).smul
            ((contDiff_roundedCurve hε h4 Δ i).comp contDiff_snd)))
      (fun σ hσ => hlink _ (hnearL ε ⟨hε, lL⟩ _ fun b => (hnear σ hσ b).1)
        fun i => contDiff_roundedCurve hε h4 _ i)
      (finite_singleton τ₀) (fun h => hs0.ne h) (fun h => ht0.ne' h)
      (fun σ hσ hne => ?_) (fun σ hσ u hu _ huT => ?_) hL hL' hE hE'
    · simpa using h
    · refine isGeneric_comp_rate (isGeneric_rounded (hplain σ hσ).2 hε h4 (hplain σ hσ).1 ?_)
      rcases lt_or_gt_of_ne (show σ ≠ τ₀ from hne) with h' | h'
      · exact (hreg σ t (by linarith [hσ.1]) h' ht0 (by linarith)).1
      · exact (hreg s σ (by linarith) hs0 h' (by linarith [hσ.2])).2.1
    · have hu₀ : σ u = τ₀ := huT
      refine ⟨_, Or.inr (Or.inr ⟨e.1, f.1, g.1, ((e.2.val : ℝ) + se) / (m / (2 * Real.pi)),
        ((f.2.val : ℝ) + sf) / (m / (2 * Real.pi)), ((g.2.val : ℝ) + sg) / (m / (2 * Real.pi)),
        ?_, rfl⟩)⟩
      simp only [hdec]
      exact isTripleTime_rounded hε h4 (hσ.sub contDiff_const) (by rw [hu₀, sub_self])
        (by rwa [deriv_sub_const]) hpair (hplain τ₀ hτ₀).1 (hplain τ₀ hτ₀).2
        ⟨be.le, by linarith⟩ ⟨bf.le, by linarith⟩ ⟨bg.le, by linarith⟩ hef heg hfg hze' hzf' hzg'
        (by simp [edgePoint, Δ, Pi.single_eq_of_ne hf.1,
          Pi.single_eq_of_ne (show cyclicNext (Fin k) m f ≠ a from hf.2)])
        (by simp [edgePoint, Δ, Pi.single_eq_of_ne hg.1,
          Pi.single_eq_of_ne (show cyclicNext (Fin k) m g ≠ a from hg.2)]) hdet huniq
  simpa using ((joinedWithin_of_planeIsotopic hDE 0).trans key).trans
    (joinedWithin_of_planeIsotopic hDE'.symm 0)

end LowDimensionalTopology.Tower
