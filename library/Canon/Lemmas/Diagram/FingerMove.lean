/-
Pushing a point of an arc across a face next to another arc.
-/
import Canon.Lemmas.Diagram.MarkedFaceRegion
import Canon.Lemmas.Diagram.PushSite
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fingers across a face

Let `x` and `e` be two darts of one face of a marked code with the same direction, on different
Seifert circles.  A motion of the plane supported near the arc of `e` and in the region of the
face brings a point of this arc next to the arc of `x`; the shortest segment between the two
stretches is then a push site.  The sides of the segment are right: on the arc of `x` because
the two sides of an arc are told apart by the flow of the directions, on that of `e` by the same
flow and the two darts having the same direction.

## Main result

* `Diagram.PD.IsDefectPair.exists_finger`.
-/

open Set Filter Metric AffineMap

open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace Diagram

/-- Where the distance to a point is least along a curve, the direction to the point is across
the curve. -/
theorem planeDet_ne_zero_of_isLocalMin_dist {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v b : EuclideanSpace ℝ (Fin 2)} {α : ℝ}
    (hc : HasDerivAt c v α) (hv : v ≠ 0) (hb : c α ≠ b)
    (hmin : IsLocalMin (fun θ => dist (c θ) b) α) : planeDet (b - c α) v ≠ 0 := by
  intro hdet
  have h1 : IsLocalMin (fun θ => ‖c θ - b‖ ^ 2) α := hmin.mono fun θ hθ => by
    simp only [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hθ 2
  have h2 := h1.hasDerivAt_eq_zero (hc.sub_const b).norm_sq
  simp only [planeDet, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    PiLp.sub_apply] at h2 hdet
  have h3 : ((b 0 - c α 0) ^ 2 + (b 1 - c α 1) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination ((b 0 - c α 0) * v 1 - (b 1 - c α 1) * v 0) * hdet +
      (-((b 0 - c α 0) * v 0 + (b 1 - c α 1) * v 1) / 2) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h4
    refine hb (PiLp.ext fun i => ?_)
    fin_cases i
    · show c α 0 = b 0
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h5]
    · show c α 1 = b 1
      linarith [pow_eq_zero_iff two_ne_zero |>.1 h6]
  · obtain ⟨h5, h6⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h4
    refine hv (PiLp.ext fun i => ?_)
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 h5
    · exact pow_eq_zero_iff two_ne_zero |>.1 h6

/-- The vector obtained by a clockwise quarter turn points to the right. -/
theorem planeDet_quarterTurn_neg {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    planeDet v !₂[v 1, -v 0] < 0 := by
  have h : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h => hv (PiLp.ext fun i => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 h1
    · exact pow_eq_zero_iff two_ne_zero |>.1 h2)
  have h1 : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-- A determinant with a multiple of a vector vanishes with the one with the vector. -/
theorem planeDet_eq_zero_of_smul {σ : ℝ} {v w : EuclideanSpace ℝ (Fin 2)} (hσ : σ ≠ 0)
    (h : planeDet (σ • v) w = 0) : planeDet w v = 0 := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h ⊢
  have : σ * (w 0 * v 1 - w 1 * v 0) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left hσ

/-- A motion supported in a ball and in a region off a closed set brings the centre of the ball as
near as wanted to a point that the region reaches along a straight line. -/
theorem exists_motion_near {T : Set (EuclideanSpace ℝ (Fin 2))} (hT : IsClosed T)
    {z q₀ q u : EuclideanSpace ℝ (Fin 2)} {r r₁ κ : ℝ} (hz : z ∈ T) (hr : 0 < r) (hκ : 0 < κ)
    (hq : q ∈ Metric.ball q₀ r₁) (hqT : q ∉ T)
    (hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, z + τ • u ∈ connectedComponentIn Tᶜ q) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
      (ρ : ℝ) (W : Set (EuclideanSpace ℝ (Fin 2))),
      Manifold.IsSmoothlyIsotopicRefl φ ∧ ρ < r ∧ ρ < κ ∧ dist z (φ q₀) ≤ ρ ∧
        (∀ y ∉ W, φ y = y) ∧ W ⊆ Metric.ball q₀ r₁ ∪
          (connectedComponentIn Tᶜ q ∩ (Metric.ball z r ∪ {y | ρ < infDist y T})) := by
  set U := connectedComponentIn Tᶜ q
  have hUo : IsOpen U := hT.isOpen_compl.connectedComponentIn
  have hUT : U ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hqU : q ∈ U := mem_connectedComponentIn hqT
  have htend : Tendsto (fun τ : ℝ => z + τ • u) (𝓝[>] 0) (𝓝 z) :=
    (((continuous_id.smul continuous_const).const_add z).tendsto' 0 z (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨εx, hεx, hεxS⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hev.and (htend.eventually (Metric.ball_mem_nhds z hr)))
  have hmid : εx / 2 ∈ Ioo 0 εx := ⟨by linarith, by linarith⟩
  set p₀ := z + (εx / 2) • u
  have hp₀ : p₀ ∈ U := (hεxS hmid).1
  have hUpc : IsPathConnected U := hUo.isConnected_iff_isPathConnected.1
    ⟨⟨q, hqU⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hUpc.joinedIn q hqU p₀ hp₀
  obtain ⟨m, hmr, hm⟩ := (isCompact_range γ.continuous).exists_isMinOn (range_nonempty γ)
    (continuous_infDist_pt T).continuousOn
  have hκ₁ : 0 < infDist m T := (hT.notMem_iff_infDist_pos ⟨z, hz⟩).1 <| by
    obtain ⟨τ, rfl⟩ := hmr
    exact hUT (hγ τ)
  have hIoo : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 εx := Ioo_mem_nhdsGT hεx
  obtain ⟨ε, hε, hερ⟩ := (hIoo.and
    (htend.eventually (Metric.ball_mem_nhds z (lt_min hκ₁ (lt_min hκ hr))))).exists
  rw [dist_comm, lt_min_iff, lt_min_iff] at hερ
  set p' := z + ε • u
  set ρ := dist z p'
  set W₀ := U ∩ (Metric.ball z r ∪ {y | ρ < infDist y T})
  have hW₀o : IsOpen W₀ :=
    hUo.inter (isOpen_ball.union (isOpen_lt continuous_const (continuous_infDist_pt T)))
  have hγW : range γ ⊆ W₀ := by
    rintro _ ⟨τ, rfl⟩
    exact ⟨hγ τ, Or.inr (hερ.1.trans_le (isMinOn_iff.1 hm _ (mem_range_self τ)))⟩
  have hqW : q ∈ W₀ := hγW ⟨0, γ.source⟩
  set V := connectedComponentIn W₀ q
  have hγV : range γ ⊆ V :=
    (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn ⟨0, γ.source⟩ hγW
  have hp'V : p' ∈ V := by
    have hJW : (fun τ : ℝ => z + τ • u) '' Ioo 0 εx ⊆ W₀ := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨(hεxS hτ).1, Or.inl (hεxS hτ).2⟩
    have hJ : IsPreconnected ((fun τ : ℝ => z + τ • u) '' Ioo 0 εx) :=
      isPreconnected_Ioo.image _ (by fun_prop)
    rw [show V = connectedComponentIn W₀ p₀ from connectedComponentIn_eq (hγV ⟨1, γ.target⟩)]
    exact hJ.subset_connectedComponentIn ⟨εx / 2, hmid, rfl⟩ hJW ⟨ε, hε, rfl⟩
  have hWc : IsPreconnected (Metric.ball q₀ r₁ ∪ V) :=
    (convex_ball q₀ r₁).isPreconnected.union q hq (mem_connectedComponentIn hqW)
      isPreconnected_connectedComponentIn
  obtain ⟨φ, hφq, hφW, -, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (isOpen_ball.union hW₀o.connectedComponentIn) hWc
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (show q₀ ∈ Metric.ball q₀ r₁ ∪ V from Or.inl (mem_ball_self (dist_nonneg.trans_lt hq)))
    (show p' ∈ Metric.ball q₀ r₁ ∪ V from Or.inr hp'V)
  exact ⟨φ, ρ, _, hφi, hερ.2.2, hερ.2.1, by rw [hφq], hφW,
    union_subset_union_right _ (connectedComponentIn_subset _ _)⟩

/-- The segment between two points is near the first one. -/
theorem eventually_add_smul_mem_segment (a b : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, a + τ • (b - a) ∈ lineMap a b '' Ioo (0 : ℝ) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ hτ
  exact ⟨τ, hτ, by rw [lineMap_apply_module']; abel⟩

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The sign of a dart is `1` or `-1`. -/
theorem sgn_eq_or (o : P.Orientation) (d : P.Dart) : o.sgn d = 1 ∨ o.sgn d = -1 := by
  unfold Orientation.sgn
  split_ifs <;> simp

/-- Near a point inside an arc the diagram has only the points near it on the arc. -/
theorem IsMarking.exists_ball_stretch {d : P.Dart} {θ₀ η : ℝ} (hη : 0 < η)
    (hfree : D (comp d) (par d + o.sgn d * θ₀) ∉ D.crossings) :
    ∃ r > 0, ∀ l v, dist (D l v) (D (comp d) (par d + o.sgn d * θ₀)) < r →
      ∃ θ, |θ - θ₀| < η ∧ D l v = D (comp d) (par d + o.sgn d * θ) := by
  obtain ⟨r, hr, hnear⟩ := ComplexCurve.exists_near_param_of_dist_lt Real.two_pi_pos
    (f := fun i => D i) (fun i => (D.contDiff i).continuous) D.periodic
    (D (comp d) (par d + o.sgn d * θ₀)) hη
  refine ⟨r, hr, fun l v hv => ?_⟩
  obtain ⟨s', hs', hss⟩ := hnear l v hv
  have hsame : SameParam l (comp d) s' (par d + o.sgn d * θ₀) :=
    by_contra fun hne => hfree (hs' ▸ D.mem_crossings hs' hne)
  have hs : o.sgn d * o.sgn d = 1 := by
    rcases sgn_eq_or o d with h | h <;> simp [h]
  refine ⟨θ₀ + o.sgn d * (v - s'), ?_, D.apply_eq_of_sameParam ?_⟩
  · rcases sgn_eq_or o d with h | h <;>
      simpa [h, abs_sub_comm] using hss
  · obtain ⟨hl, m, hm⟩ := hsame
    refine ⟨hl, m, ?_⟩
    rw [mul_add, ← mul_assoc, hs]
    linarith

/-- An arc passes no point twice strictly inside. -/
theorem IsMarking.eq_of_apply_eq (h : P.IsMarking o D comp par) {d : P.Dart} {l θ θ' : ℝ}
    (hfree : ∀ τ ∈ Ioo 0 l, D (comp d) (par d + o.sgn d * τ) ∉ D.crossings)
    (hθ : θ ∈ Ioo 0 l) (hθ' : θ' ∈ Ioo 0 l)
    (heq : D (comp d) (par d + o.sgn d * θ) = D (comp d) (par d + o.sgn d * θ')) : θ = θ' := by
  obtain ⟨-, m, hm⟩ : SameParam (comp d) (comp d) (par d + o.sgn d * θ) (par d + o.sgn d * θ') :=
    by_contra fun hne => hfree θ hθ (D.mem_crossings heq hne)
  have hl : l ≤ 2 * Real.pi := le_of_not_gt fun hl => hfree _ ⟨Real.two_pi_pos, hl⟩ <| by
    have : D (comp d) (par d + o.sgn d * (2 * Real.pi)) = D (comp d) (par d) := by
      refine D.apply_eq_of_sameParam ?_
      rcases sgn_eq_or o d with hs | hs
      · exact ⟨rfl, 1, by rw [hs]; push_cast; ring⟩
      · exact ⟨rfl, -1, by rw [hs]; push_cast; ring⟩
    rw [this]
    exact h.mem_crossings d
  have hm0 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [show |(m : ℝ)| * (2 * Real.pi) = |(m : ℝ) * (2 * Real.pi)| by
      rw [abs_mul, abs_of_pos Real.two_pi_pos], ← hm]
    rcases sgn_eq_or o d with hs | hs <;> rw [hs, abs_lt] <;>
      constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  have hm1 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hm0 Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff] at hm1
  rw [hm1, Int.cast_zero, zero_mul] at hm
  rcases sgn_eq_or o d with hs | hs <;> rw [hs] at hm <;> linarith

/-- The flow of the directions. -/
theorem sum_direction (o : P.Orientation) (c : P.Crossing) :
    ∑ i : ZMod 4, (if o.out (c, i) = true then (1 : ℤ) else -1) = 0 := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) →
      ∑ i : ZMod 4, (if f i = true then (1 : ℤ) else -1) = 0 := by decide
  exact key (fun j => o.out (c, j)) fun j => o.out_opp (c, j)

/-- Of two arcs of one face, if a connected set off the diagram has points to the right of the
first, then those that it has next to the second are to the right of it as well. -/
theorem IsMarking.planeDet_neg_of_region (h : P.IsMarking o D comp par) {len : P.Dart → ℝ}
    (hlyn' : ∀ d, len (P.edge d) = len d)
    (harc : ∀ d θ, SameParam (comp d) (comp (P.edge d)) (par d + o.sgn d * θ)
      (par (P.edge d) + o.sgn (P.edge d) * (len d - θ)))
    (hfree : ∀ d, ∀ θ ∈ Ioo 0 (len d), D (comp d) (par d + o.sgn d * θ) ∉ D.crossings)
    {x e : P.Dart} (hface : P.facePerm.SameCycle x e) {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (len x))
    (hθ' : θ' ∈ Ioo 0 (len e)) {u u' : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hu : planeDet (o.sgn x • deriv (D (comp x)) (par x + o.sgn x * θ)) u < 0)
    (hu' : planeDet (o.sgn e • deriv (D (comp e)) (par e + o.sgn e * θ')) u' ≠ 0)
    (hS : IsPreconnected S) (hoff : ∀ l v, D l v ∉ S)
    (hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, D (comp x) (par x + o.sgn x * θ) + ε • u ∈ S)
    (hev' : ∀ᶠ ε : ℝ in 𝓝[>] 0, D (comp e) (par e + o.sgn e * θ') + ε • u' ∈ S) :
    planeDet (o.sgn e • deriv (D (comp e)) (par e + o.sgn e * θ')) u' < 0 := by
  refine hu'.lt_or_gt.resolve_right fun h1 => ?_
  obtain ⟨g, hg₁, hg₂, hg⟩ := h.exists_potential_of_region
    (fun d => if o.out d = true then (1 : ℤ) else -1)
    (fun d => by simp only [o.out_edge]; cases o.out d <;> simp) (sum_direction o)
  have hgface : g x = g e := by
    obtain ⟨i, hi⟩ := hface.exists_pow_eq'
    rw [← hi.2]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, facePerm_apply, hg₁, ih]
  have hsame := harc e θ'
  have hpt : D (comp (P.edge e)) (par (P.edge e) + o.sgn (P.edge e) * (len e - θ')) =
      D (comp e) (par e + o.sgn e * θ') := (D.apply_eq_of_sameParam hsame).symm
  have h2 : g x = g (P.edge e) := by
    refine hg (u := u) (u' := u') (S := S)
      (reaches_of_lt o (θ := θ) hθ.1 fun τ hτ => hfree x τ ⟨hτ.1, hτ.2.trans hθ.2⟩)
      (reaches_of_lt o (θ := len e - θ') (by linarith [hθ'.2]) fun τ hτ => hfree _ τ
        ⟨hτ.1, by rw [hlyn']; linarith [hτ.2, hθ'.1]⟩)
      (hfree x θ hθ) (hpt ▸ hfree e θ' hθ') hu ?_ hS hoff hev (hpt.symm ▸ hev')
    rw [← D.deriv_eq_of_sameParam hsame,
      show o.sgn (P.edge e) = -o.sgn e by
        simp only [Orientation.sgn, o.out_edge]; cases o.out e <;> simp, neg_smul]
    simp only [planeDet, PiLp.neg_apply] at h1 ⊢
    linarith
  have h3 := hg₂ e
  rw [← hgface, h2, sub_self] at h3
  split_ifs at h3 <;> norm_num at h3

/-- **A finger across a face.**  At a defect an isotopy of the plane brings the two arcs so near
each other that a push site joins them. -/
theorem IsDefectPair.exists_finger {x e : P.Dart} (hd : P.IsDefectPair o x e)
    (h : P.IsMarking o D comp par) :
    ∃ (D' : PlaneDiagram k) (s t : ℝ), D.PlaneIsotopic D' ∧ P.IsMarking o D' comp par ∧
      D'.IsPushSite o comp par x e s t := by
  obtain ⟨hface, hout, hseif⟩ := hd
  obtain ⟨len, hlyn, hlyn', harc, hfree, hreg⟩ := h.exists_arc_lengths
  have hfree' : ∀ d, ∀ θ ∈ Ioo 0 (len d), ∀ τ ∈ Ioo 0 θ,
      D (comp d) (par d + o.sgn d * τ) ∉ D.crossings := fun d θ hθ τ hτ =>
    hfree d τ ⟨hτ.1, hτ.2.trans hθ.2⟩
  let c : P.Dart → ℝ → EuclideanSpace ℝ (Fin 2) := fun d θ => D (comp d) (par d + o.sgn d * θ)
  have hcc : ∀ d, Continuous (c d) := fun d => (D.contDiff _).continuous.comp (by fun_prop)
  have hsgn : ∀ d, o.sgn d ≠ 0 := fun d => by rcases sgn_eq_or o d with h | h <;> simp [h]
  -- the two arcs have no common point
  have hdisj : ∀ θ ∈ Ioo 0 (len x), ∀ θ' ∈ Ioo 0 (len e), c x θ ≠ c e θ' := by
    intro θ hθ θ' hθ' heq
    have hsame : SameParam (comp e) (comp x) (par e + o.sgn e * θ') (par x + o.sgn x * θ) :=
      by_contra fun hne => hfree x θ hθ (D.mem_crossings heq fun hs => hne hs.symm)
    have hre := (reaches_of_lt o hθ'.1 (hfree' e θ' hθ')).of_sameParam hsame
    have hrx := reaches_of_lt o hθ.1 (hfree' x θ hθ)
    refine hseif ((h.eq_of_reaches_alike hrx hre ?_) ▸ Equiv.Perm.SameCycle.refl _ _)
    rw [← hrx.2.2.1, ← hre.2.2.1, hout]
  -- the region of the face
  obtain ⟨S, hS, hSoff, hSx⟩ := hreg x e hface
  set lx := len x
  set ly := len e
  have hlx : 0 < lx := hlyn x
  have hly : 0 < ly := hlyn e
  set z := c x (lx / 2)
  set q₀ := c e (ly / 2) 
  obtain ⟨r₂, hr₂, hball₂⟩ := IsMarking.exists_ball_stretch (d := x) (η := lx / 4) (by linarith)
    (hfree x (lx / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨r₁, hr₁, hball₁⟩ := IsMarking.exists_ball_stretch (d := e) (η := ly / 4) (by linarith)
    (hfree e (ly / 2) ⟨by linarith, by linarith⟩)
  set Kx := c x '' Icc (lx / 4) (3 * lx / 4)
  set L := c e '' Icc (ly / 4) (3 * ly / 4) ∪ closedBall q₀ (r₁ / 2)
  have hKL : Disjoint Kx L := by
    refine disjoint_left.2 ?_
    rintro y ⟨θ, hθ, rfl⟩ hyL
    rcases hyL with ⟨θ', hθ', hy'⟩ | hyb
    · exact hdisj θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ θ'
        ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ hy'.symm
    · obtain ⟨θ', hθ', hy'⟩ := hball₁ (comp x) (par x + o.sgn x * θ)
        ((mem_closedBall.1 hyb).trans_lt (by linarith))
      rw [abs_lt] at hθ'
      exact hdisj θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ θ'
        ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩ hy'
  have hzK : z ∈ Kx := mem_image_of_mem _ ⟨by linarith, by linarith⟩
  have hqL : q₀ ∈ L := Or.inr (mem_closedBall_self (by linarith))
  have hKc : IsCompact (Kx ×ˢ L) := (isCompact_Icc.image (hcc x)).prod
    ((isCompact_Icc.image (hcc e)).union (isCompact_closedBall _ _))
  obtain ⟨⟨m₁, m₂⟩, ⟨hm₁, hm₂⟩, hκmin⟩ :=
    hKc.exists_isMinOn ⟨(z, q₀), mk_mem_prod hzK hqL⟩
      (f := fun p => dist p.1 p.2) continuous_dist.continuousOn
  set κ₂ := dist m₁ m₂
  have hκ₂ : 0 < κ₂ := dist_pos.2 fun hm => disjoint_left.1 hKL hm₁ (hm ▸ hm₂)
  have hκ₂le : ∀ a ∈ Kx, ∀ b ∈ L, κ₂ ≤ dist a b := fun a ha b hb =>
    isMinOn_iff.1 hκmin (a, b) (mk_mem_prod ha hb)
  -- the diagram as a closed set
  set T : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i, range (D i)
  have hTc : IsClosed T := (isCompact_iUnion fun i =>
    (D.periodic i).compact_of_continuous Real.two_pi_pos.ne' (D.contDiff i).continuous).isClosed
  have hmemT : ∀ l v, D l v ∈ T := fun l v => mem_iUnion.2 ⟨l, v, rfl⟩
  have hST : S ⊆ Tᶜ := fun y hy hyT => by
    obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hyT
    exact hSoff l v hy
  -- points of the region next to the two arcs
  set vx := o.sgn x • deriv (D (comp x)) (par x + o.sgn x * (lx / 2))
  set ve := o.sgn e • deriv (D (comp e)) (par e + o.sgn e * (ly / 2))
  set ux : EuclideanSpace ℝ (Fin 2) := !₂[vx 1, -vx 0]
  set ue : EuclideanSpace ℝ (Fin 2) := !₂[ve 1, -ve 0]
  have hux : planeDet vx ux < 0 :=
    planeDet_quarterTurn_neg (smul_ne_zero (hsgn x) (D.deriv_ne_zero _ _))
  have hue : planeDet ve ue < 0 :=
    planeDet_quarterTurn_neg (smul_ne_zero (hsgn e) (D.deriv_ne_zero _ _))
  have hevx := hSx x (.inl rfl) (lx / 2) ⟨by linarith, by linarith⟩ ux hux
  have heve := hSx e (.inr rfl) (ly / 2) ⟨by linarith, by linarith⟩ ue hue
  have htend : ∀ p w : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun τ : ℝ => p + τ • w) (𝓝[>] 0) (𝓝 p) := fun p w =>
    (((continuous_id.smul continuous_const).const_add p).tendsto' 0 p (by simp)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨εe, hεe, hεer⟩ := (heve.and ((htend q₀ ue).eventually
    (Metric.ball_mem_nhds q₀ (show 0 < r₁ / 2 by linarith)))).exists
  set q := q₀ + εe • ue
  have hqT : q ∉ T := hST hεe
  set U := connectedComponentIn Tᶜ q
  have hUT : U ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hSU : S ⊆ U := hS.subset_connectedComponentIn hεe hST
  obtain ⟨φ, ρ, W, hφi, hρr, hρκ₂, hφq, hφW, hWsub⟩ := exists_motion_near hTc
    (show z ∈ T from hmemT _ _) (show 0 < r₂ / 4 by linarith) hκ₂ hεer hqT
    (hevx.mono fun τ hτ => hSU hτ)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hφi.exists_family
  have hψid : ψ 0 = Diffeomorph.refl 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) ∞ := Diffeomorph.ext hψ0
  set D' := D.mapDiffeo (ψ 1)
  have h' : P.IsMarking o D' comp par := h.mapDiffeo ψ hψ hψid
  have hD' : ∀ l v, D' l v = φ (D l v) := fun l v => hψ1 _
  have hfreeD' : ∀ d, ∀ θ ∈ Ioo 0 (len d),
      D' (comp d) (par d + o.sgn d * θ) ∉ D'.crossings := by
    rintro d θ hθ ⟨i, j, u, v, hu, hv, hne⟩
    rw [hD', hD'] at hu hv
    exact hfree d θ hθ ⟨i, j, u, v, φ.injective hu, φ.injective hv, hne⟩
  -- the diagram meets the support only in the stretch of `e`
  have hTW : ∀ l v, D l v ∈ W → ∃ β, |β - ly / 2| < ly / 4 ∧ D l v = c e β := fun l v hv =>
    hball₁ l v (lt_trans (mem_ball.1 ((hWsub hv).resolve_right fun hV => hUT hV.1 (hmemT l v)))
      (by linarith))
  -- the shortest segment
  obtain ⟨⟨α, β⟩, hαβ, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (lx / 4) (3 * lx / 4) ×ˢ
      Icc (ly / 4) (3 * ly / 4))).exists_isMinOn
      ⟨(lx / 2, ly / 2), ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      (f := fun p : ℝ × ℝ => dist (c x p.1) (φ (c e p.2)))
      (((hcc x).comp continuous_fst).dist ((φ.continuous.comp (hcc e)).comp
        continuous_snd)).continuousOn
  obtain ⟨hα, hβ⟩ : α ∈ Icc (lx / 4) (3 * lx / 4) ∧ β ∈ Icc (ly / 4) (3 * ly / 4) := hαβ
  have hmin' : ∀ α' ∈ Icc (lx / 4) (3 * lx / 4), ∀ β' ∈ Icc (ly / 4) (3 * ly / 4),
      dist (c x α) (φ (c e β)) ≤ dist (c x α') (φ (c e β')) := fun α' hα' β' hβ' =>
    isMinOn_iff.1 hmin (α', β') (mk_mem_prod hα' hβ')
  set a := c x α with ha
  set b := φ (c e β) with hb
  have hab : dist a b ≤ ρ := by
    have := hmin' (lx / 2) ⟨by linarith, by linarith⟩ (ly / 2) ⟨by linarith, by linarith⟩
    exact this.trans hφq
  have haK : a ∈ Kx := mem_image_of_mem _ hα
  have hbL : b ∉ L := fun hb => absurd ((hκ₂le a haK b hb).trans hab) (not_le.2 hρκ₂)
  have hβW : c e β ∈ W := by_contra fun hW => hbL <| by
    rw [hb, hφW _ hW]
    exact Or.inl (mem_image_of_mem _ hβ)
  have hβi : |β - ly / 2| < ly / 4 := by
    obtain ⟨β', hβ', heq⟩ := hTW _ _ hβW
    rw [abs_lt] at hβ'
    have := h.eq_of_apply_eq (hfree e) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩ heq
    rw [this, abs_lt]
    exact hβ'
  have hbW : b ∈ W := by_contra fun hW => by
    have := φ.injective (hφW b hW)
    exact hW (this.symm ▸ hβW)
  have hbV := (hWsub hbW).resolve_left fun hB => hbL (Or.inr (ball_subset_closedBall hB))
  have hbball : b ∈ Metric.ball z (r₂ / 4) := hbV.2.resolve_right fun hlt => by
    have h1 := infDist_le_dist_of_mem (x := b) (hmemT (comp x) (par x + o.sgn x * α))
    rw [dist_comm] at hab
    exact absurd (show ρ < infDist b T from hlt) (not_lt.2 (h1.trans hab))
  have haz : a ∈ Metric.ball z r₂ := by
    rw [mem_ball] at hbball ⊢
    linarith [dist_triangle a b z]
  have hbz : b ∈ Metric.ball z r₂ := ball_subset_ball (by linarith) hbball
  have hαi : |α - lx / 2| < lx / 4 := by
    obtain ⟨α', hα', heq⟩ := hball₂ _ _ (mem_ball.1 haz)
    rw [abs_lt] at hα'
    rw [h.eq_of_apply_eq (hfree x) ⟨by linarith [hα.1], by linarith [hα.2]⟩
      ⟨by linarith [hα'.1], by linarith [hα'.2]⟩ heq, abs_lt]
    exact hα'
  rw [abs_lt] at hαi hβi
  have hαo : α ∈ Ioo 0 lx := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hβo : β ∈ Ioo 0 ly := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hane : a ≠ b := fun hab' => hUT hbV.1 (hab' ▸ hmemT _ _)
  have hpos : 0 < dist a b := dist_pos.2 hane
  set s := par x + o.sgn x * α with hs
  set t := par e + o.sgn e * β with ht
  have haW : a ∉ W := fun hW => by
    obtain ⟨β', hβ', heq⟩ := hTW _ _ hW
    rw [abs_lt] at hβ'
    exact hdisj α hαo β' ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩ heq
  have haD' : D' (comp x) s = a := (hD' _ _).trans (hφW _ haW)
  have hbD' : D' (comp e) t = b := hD' _ _
  have hball : ∀ θ ∈ Icc (0 : ℝ) 1, lineMap a b θ ∈ Metric.ball z r₂ := fun θ hθ =>
    (convex_ball z r₂).segment_subset haz hbz
      (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ hθ)
  -- the segment meets no stretch of `x`
  have hoffx : ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ l v, D l v ≠ lineMap a b θ := by
    intro θ hθ l v heq
    obtain ⟨α', hα', heq'⟩ := hball₂ l v (heq ▸ mem_ball.1 (hball θ ⟨hθ.1.le, hθ.2⟩))
    rw [abs_lt] at hα'
    have h1 := hmin' α' ⟨by linarith [hα'.1], by linarith [hα'.2]⟩ β hβ
    rw [show c x α' = lineMap a b θ from heq'.symm.trans heq, dist_lineMap_right,
      Real.norm_of_nonneg (by linarith [hθ.2])] at h1
    nlinarith [hθ.1]
  have hoff : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ l v, D' l v ≠ lineMap a b θ := by
    intro θ hθ l v heq
    rw [hD'] at heq
    by_cases hW : D l v ∈ W
    · obtain ⟨β', hβ', hv⟩ := hTW l v hW
      rw [abs_lt] at hβ'
      rw [hv] at heq
      have h1 := hmin' α hα β' ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩
      rw [heq, ← ha, dist_left_lineMap, Real.norm_of_nonneg hθ.1.le] at h1
      nlinarith [hθ.2]
    · rw [hφW _ hW] at heq
      exact hoffx θ ⟨hθ.1, hθ.2.le⟩ l v heq
  -- the segment crosses both stretches
  have hderivx : deriv (D' (comp x)) s = deriv (D (comp x)) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    have : ∀ᶠ u in 𝓝 s, o.sgn x * (u - par x) ∈ Ioo (lx / 4) (3 * lx / 4) := by
      refine (Continuous.continuousAt (by fun_prop)).eventually_mem (Ioo_mem_nhds ?_ ?_) <;>
        rcases sgn_eq_or o x with hσ | hσ <;> rw [hs, hσ] <;> linarith
    filter_upwards [this] with u hu
    rw [hD']
    refine hφW _ fun hW => ?_
    obtain ⟨β', hβ', hv⟩ := hTW _ _ hW
    rw [abs_lt] at hβ'
    refine hdisj (o.sgn x * (u - par x)) ⟨by linarith [hu.1], by linarith [hu.2]⟩ β'
      ⟨by linarith [hβ'.1], by linarith [hβ'.2]⟩ ?_
    rw [← hv]
    show D (comp x) _ = _
    congr 1
    rcases sgn_eq_or o x with hσ | hσ <;> rw [hσ] <;> ring
  have hdx : planeDet (b - a) (deriv (D' (comp x)) s) ≠ 0 := by
    rw [hderivx]
    have hc : HasDerivAt (c x) (o.sgn x • deriv (D (comp x)) s) α := by
      have h1 : HasDerivAt (fun θ => par x + o.sgn x * θ) (o.sgn x) α := by
        simpa using ((hasDerivAt_id α).const_mul (o.sgn x)).const_add (par x)
      exact ((D.contDiff _).differentiable (by simp) _).hasDerivAt.scomp α h1
    have := planeDet_ne_zero_of_isLocalMin_dist hc
      (smul_ne_zero (hsgn x) (D.deriv_ne_zero _ _)) hane
      (by filter_upwards [Icc_mem_nhds (by linarith : lx / 4 < α) (by linarith : α < 3 * lx / 4)]
        with α' hα' using hmin' α' hα' β hβ)
    intro h0
    exact this (by rw [← ha]; simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
                   linear_combination o.sgn x * h0)
  have hde : planeDet (b - a) (deriv (D' (comp e)) t) ≠ 0 := by
    have hc : HasDerivAt (fun θ => D' (comp e) (par e + o.sgn e * θ))
        (o.sgn e • deriv (D' (comp e)) t) β := by
      have h1 : HasDerivAt (fun θ => par e + o.sgn e * θ) (o.sgn e) β := by
        simpa using ((hasDerivAt_id β).const_mul (o.sgn e)).const_add (par e)
      exact ((D'.contDiff _).differentiable (by simp) _).hasDerivAt.scomp β h1
    have := planeDet_ne_zero_of_isLocalMin_dist hc
      (smul_ne_zero (hsgn e) (D'.deriv_ne_zero _ _)) (b := a) (hbD'.trans_ne hane.symm)
      (by filter_upwards [Icc_mem_nhds (by linarith : ly / 4 < β) (by linarith : β < 3 * ly / 4)]
        with β' hβ'
          rw [← ht, hbD', hD', dist_comm b a, dist_comm _ a]
          exact hmin' α hα β' hβ')
    intro h0
    exact this (by rw [← ht, hbD']; simp only [planeDet, PiLp.smul_apply, PiLp.sub_apply,
                     smul_eq_mul] at h0 ⊢
                   linear_combination -(o.sgn e) * h0)
  -- the segment leaves the arc of `x` to the right and reaches that of `e` from the right
  have hin : lineMap a b '' Ioo (0 : ℝ) 1 ⊆ U := by
    have hsub : lineMap a b '' Ioc (0 : ℝ) 1 ⊆ Tᶜ := by
      rintro _ ⟨θ, hθ, rfl⟩ hmem
      obtain ⟨l, v, hv⟩ := mem_iUnion.1 hmem
      exact hoffx θ hθ l v hv
    have := (isPreconnected_Ioc.image _ lineMap_continuous.continuousOn).subset_connectedComponentIn
      (⟨1, ⟨one_pos, le_rfl⟩, lineMap_apply_one a b⟩ : b ∈ lineMap a b '' Ioc (0 : ℝ) 1) hsub
    rw [show U = connectedComponentIn Tᶜ b from connectedComponentIn_eq hbV.1]
    exact (image_mono Ioo_subset_Ioc_self).trans this
  have hsideX : planeDet (o.sgn x • deriv (D' (comp x)) s) (b - a) < 0 := by
    have hne : planeDet (o.sgn x • deriv (D (comp x)) s) (b - a) ≠ 0 := fun h1 =>
      hdx (hderivx.symm ▸ planeDet_eq_zero_of_smul (hsgn x) h1)
    rw [hderivx]
    exact h.planeDet_neg_of_region hlyn' harc hfree (.refl _ _)
      (θ := lx / 2) ⟨by linarith, by linarith⟩ hαo hux hne isPreconnected_connectedComponentIn
      (fun l v hv => hUT hv (hmemT l v)) (hevx.mono fun τ hτ => hSU hτ)
      ((eventually_add_smul_mem_segment a b).mono fun τ hτ => hin hτ)
  have hsideE : planeDet (o.sgn e • deriv (D' (comp e)) t) (a - b) < 0 := by
    refine h'.planeDet_neg_of_region hlyn' harc hfreeD' hface hαo hβo hsideX
      (fun h1 => hde ?_) (isPreconnected_Ioo.image _ lineMap_continuous.continuousOn)
      (fun l v ⟨θ, hθ, hv⟩ => hoff θ hθ l v hv.symm)
      ((eventually_add_smul_mem_segment a b).mono fun τ hτ => haD'.symm ▸ hτ) ?_
    · have h2 := planeDet_eq_zero_of_smul (hsgn e) h1
      simp only [planeDet, PiLp.sub_apply] at h2 ⊢
      linarith
    · refine (eventually_add_smul_mem_segment b a).mono fun τ hτ => ?_
      obtain ⟨θ, hθ, hτ⟩ := hτ
      rw [hbD', ← hτ, ← lineMap_apply_one_sub]
      exact ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, rfl⟩
  refine ⟨D', s, t, ⟨1, fun _ => id,
    fun _ => ⟨contDiff_id, fun _ => rfl, fun u => by simp⟩,
    ⟨inferInstance, inferInstance, ψ, hψ, hψid, rfl⟩, fun _ _ => Iff.rfl⟩, h', ?_⟩
  constructor
  · exact ⟨α, hαo.1, rfl, fun θ hθ => hfreeD' x θ ⟨hθ.1, hθ.2.trans_lt hαo.2⟩⟩
  · exact ⟨β, hβo.1, rfl, fun θ hθ => hfreeD' e θ ⟨hθ.1, hθ.2.trans_lt hβo.2⟩⟩
  · rw [haD', hbD']
    exact hoff
  · rw [haD', hbD']
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hsideX ⊢
    change 0 < o.sgn x * _
    linarith
  · rw [haD', hbD']
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hsideE ⊢
    change o.sgn e * _ < 0
    linarith

end PD

end Diagram
