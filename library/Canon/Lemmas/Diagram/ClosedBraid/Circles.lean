/-
The Seifert circles of a closed braid diagram, drawn in discs that miss the axis point.
-/
import Canon.Diagram.SeifertSmoothing
import Canon.Lemmas.Diagram.ClosedBraid.CircleAngle
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Seifert circles of a closed braid diagram

Outside the discs a smoothed curve runs along the braid, and in each disc it goes from an entry
of the braid to an exit, every entry lying behind the crossing and every exit ahead of it.  So the
angle grows on the parameters outside the discs, and each circle winds once.  A generic ray is
passed once by each circle, either outside the discs or by a jump over a disc; disc by disc there
are as many jumps over the ray as points of the braid on it.

## Main results

* `Diagram.PlaneDiagram.IsClosedBraidDiagram.of_isSeifertSmoothing`: any smoothing of a closed
  `n`-braid diagram in discs that miss the axis point consists of `n` nested circles, each winding
  once around it.
-/

open Set Filter Topology Metric

namespace Diagram

/-- Two numbers less than a full turn apart with the same direction are equal. -/
theorem eq_of_exp_eq_of_abs_lt {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (hlt : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
    rwa [hz, add_sub_cancel_left] at hlt
  have h2 : |z| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [hz, Int.abs_lt_one_iff.1 h2]
  simp

/-- Along a curve in a disc that misses the base point, the angle and the relative angle differ by
a constant. -/
theorem relAngle_sub {O p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hO : O ∉ closedBall p r)
    (hp : p ≠ O) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ θ : ℝ → ℝ} (hγc : Continuous γ)
    (hθ : Continuous θ)
    (hpol : ∀ t, 0 < ρ t ∧ γ t = polarPoint O (ρ t) (θ t)) {a b : ℝ}
    (hin : ∀ t ∈ Icc a b, γ t ∈ closedBall p r) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    relAngle O p (γ s) - relAngle O p (γ t) = θ s - θ t := by
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have : Nonempty (Icc a b) := ⟨⟨s, hs⟩⟩
  obtain ⟨z, hz⟩ := Circle.exists_int_of_exp_eq (A := Icc a b)
    (F := fun u : Icc a b => θ u) (G := fun u : Icc a b => relAngle O p (γ u) +
      Complex.arg (Complex.orthonormalBasisOneI.repr.symm (p - O)))
    (hθ.comp continuous_subtype_val)
    (((continuousOn_relAngle hO).comp hγc.continuousOn hin).domRestrict.add continuous_const)
    fun u => exp_relAngle_add (hpol u).1 (norm_pos_iff.2 (sub_ne_zero.2 hp)) (hpol u).2
      (eq_polarPoint_norm_arg O p)
  linarith [hz ⟨s, hs⟩, hz ⟨t, ht⟩]

namespace PlaneDiagram

variable {k m : ℕ}

/-! ### A disc that meets a diagram in two arcs -/

/-- The disc about `c` of radius `ρ` meets `X` in the two arcs `[a e, b e]` of the circles `f e`,
which are disjoint as parameters. -/
def IsTwoArcs (X : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (f : Bool → Fin k)
    (a b : Bool → ℝ) : Prop :=
  (∀ e, a e < b e ∧ b e < a e + 2 * Real.pi) ∧
    (∀ e e' l u, OnArc (f e) (a e) (b e) l u → OnArc (f e') (a e') (b e') l u → e = e') ∧
    (∀ l u, X l u ∈ closedBall c ρ ↔ ∃ e, OnArc (f e) (a e) (b e) l u) ∧
    ∀ l u, X l u ∈ ball c ρ ↔ ∃ e, InArc (f e) (a e) (b e) l u

/-- A disc that meets a diagram in two arcs does so in a family indexed by the two truth
values. -/
theorem MeetsInTwoArcs.exists_isTwoArcs {X : PlaneDiagram k} {c : EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ} {i j : Fin k} {a b a' b' : ℝ} (h : X.MeetsInTwoArcs c ρ i j a b a' b') :
    X.IsTwoArcs c ρ (fun e => bif e then i else j) (fun e => bif e then a else a')
      (fun e => bif e then b else b') := by
  obtain ⟨h1, h2, h3, h4, hdis, hC, hB⟩ := h
  refine ⟨?_, ?_, fun l u => ?_, fun l u => ?_⟩
  · rintro (_ | _) <;> simp [h1, h2, h3, h4]
  · rintro (_ | _) (_ | _) l u hl hl'
    · rfl
    · exact absurd hl (hdis l u hl')
    · exact absurd hl' (hdis l u hl)
    · rfl
  · rw [hC, Bool.exists_bool]
    exact or_comm
  · rw [hB, Bool.exists_bool]
    exact or_comm

/-- A parameter outside an arc and less than a turn before its end is not on it. -/
theorem add_int_mul_notMem_Icc {a b t : ℝ} (z : ℤ) (h₁ : b - 2 * Real.pi < t) (h₂ : t < a) :
    t + z * (2 * Real.pi) ∉ Icc a b := by
  rintro ⟨h, h'⟩
  rcases le_or_gt z 0 with hz | hz
  · have : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [Real.pi_pos]

/-- The parameters of a circle on a closed arc form a closed set. -/
theorem isClosed_onArc (i l : Fin k) (a b : ℝ) : IsClosed {t | OnArc i a b l t} := by
  by_cases hl : l = i
  · have : {t | OnArc i a b l t} = Circle.exp ⁻¹' (Circle.exp '' Icc a b) := by
      ext t
      refine ⟨fun ⟨_, z, hz⟩ => ⟨_, hz, Circle.exp_eq_exp.2 ⟨z, rfl⟩⟩, fun ⟨s, hs, he⟩ => ?_⟩
      obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 he
      exact ⟨hl, z, hz ▸ hs⟩
    rw [this]
    exact (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage Circle.exp.continuous
  · simp [OnArc, hl]

namespace IsTwoArcs

variable {X : PlaneDiagram k} {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} {f : Bool → Fin k}
  {a b : Bool → ℝ}

/-- The arcs lie in the closed disc. -/
theorem mem_closedBall (h : X.IsTwoArcs c ρ f a b) (e : Bool) {s : ℝ} (hs : s ∈ Icc (a e) (b e)) :
    X (f e) s ∈ closedBall c ρ :=
  (h.2.2.1 _ _).2 ⟨e, rfl, 0, by simpa using hs⟩

/-- The open arcs lie in the open disc. -/
theorem mem_ball (h : X.IsTwoArcs c ρ f a b) (e : Bool) {s : ℝ} (hs : s ∈ Ioo (a e) (b e)) :
    X (f e) s ∈ ball c ρ :=
  (h.2.2.2 _ _).2 ⟨e, rfl, 0, by simpa using hs⟩

/-- A point of an arc that is not one of the open arc is not in the open disc. -/
theorem notMem_ball_of_forall (h : X.IsTwoArcs c ρ f a b) (e : Bool) {s : ℝ}
    (hs : s ∈ Icc (a e) (b e)) (hn : ∀ z : ℤ, s + z * (2 * Real.pi) ∉ Ioo (a e) (b e)) :
    X (f e) s ∉ ball c ρ := by
  intro hmem
  obtain ⟨e', hl, z, hz⟩ := (h.2.2.2 _ _).1 hmem
  obtain rfl := h.2.1 e e' (f e) s ⟨rfl, 0, by simpa using hs⟩
    ⟨hl, z, Ioo_subset_Icc_self hz⟩
  exact hn z hz

/-- The first ends are on the boundary circle. -/
theorem left_mem (h : X.IsTwoArcs c ρ f a b) (e : Bool) :
    X (f e) (a e) ∈ closedBall c ρ ∧ X (f e) (a e) ∉ ball c ρ := by
  obtain ⟨h1, h2⟩ := h.1 e
  refine ⟨h.mem_closedBall e ⟨le_rfl, h1.le⟩, h.notMem_ball_of_forall e ⟨le_rfl, h1.le⟩ ?_⟩
  rintro z ⟨h3, h4⟩
  rcases le_or_gt z 0 with hz | hz
  · have : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [Real.pi_pos]

/-- The last ends are on the boundary circle. -/
theorem right_mem (h : X.IsTwoArcs c ρ f a b) (e : Bool) :
    X (f e) (b e) ∈ closedBall c ρ ∧ X (f e) (b e) ∉ ball c ρ := by
  obtain ⟨h1, h2⟩ := h.1 e
  refine ⟨h.mem_closedBall e ⟨h1.le, le_rfl⟩, h.notMem_ball_of_forall e ⟨h1.le, le_rfl⟩ ?_⟩
  rintro z ⟨h3, h4⟩
  rcases lt_or_ge z 0 with hz | hz
  · have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · have : (0 : ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [Real.pi_pos]

/-- A point on the boundary circle is an end of one of the arcs. -/
theorem eq_end (h : X.IsTwoArcs c ρ f a b) {l : Fin k} {u : ℝ} (hu : X l u ∈ closedBall c ρ)
    (hn : X l u ∉ ball c ρ) :
    ∃ e, l = f e ∧ (Circle.exp u = Circle.exp (a e) ∨ Circle.exp u = Circle.exp (b e)) := by
  obtain ⟨e, hl, z, hz⟩ := (h.2.2.1 _ _).1 hu
  refine ⟨e, hl, ?_⟩
  have he : Circle.exp (u + z * (2 * Real.pi)) = Circle.exp u := by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hz with h1 | h1 | h1
  · exact Or.inl (he.symm.trans (congrArg _ h1))
  · exact Or.inr (he.symm.trans (congrArg _ h1))
  · exact absurd ((h.2.2.2 _ _).2 ⟨e, hl, z, h1⟩) hn

/-- Just before an arc begins and just after it ends the curve is outside the closed disc. -/
theorem eventually_notMem (h : X.IsTwoArcs c ρ f a b) (e : Bool) :
    (∀ᶠ t in 𝓝[<] a e, X (f e) t ∉ closedBall c ρ) ∧
      ∀ᶠ t in 𝓝[>] b e, X (f e) t ∉ closedBall c ρ := by
  obtain ⟨h1, h2⟩ := h.1 e
  have key : ∀ (s : ℝ) (F : Filter ℝ), F ≤ 𝓝 s → s ∈ Icc (a e) (b e) →
      (∀ᶠ t in F, ∀ z : ℤ, t + z * (2 * Real.pi) ∉ Icc (a e) (b e)) →
      ∀ᶠ t in F, X (f e) t ∉ closedBall c ρ := by
    intro s F hF hs hev
    have hoth : ∀ᶠ t in 𝓝 s, ¬ OnArc (f !e) (a !e) (b !e) (f e) t :=
      (isClosed_onArc _ _ _ _).isOpen_compl.mem_nhds fun hs' =>
        (Bool.not_ne_self e) (h.2.1 e (!e) (f e) s ⟨rfl, 0, by simpa using hs⟩ hs').symm
    filter_upwards [hev, hoth.filter_mono hF] with t ht ht' hmem
    obtain ⟨e', hl, z, hz⟩ := (h.2.2.1 _ _).1 hmem
    rcases eq_or_ne e' e with rfl | hne
    · exact ht z hz
    · rw [Bool.eq_not.2 hne] at hl hz
      exact ht' ⟨hl, z, hz⟩
  refine ⟨key (a e) _ nhdsWithin_le_nhds ⟨le_rfl, h1.le⟩ ?_,
    key (b e) _ nhdsWithin_le_nhds ⟨h1.le, le_rfl⟩ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (show b e - 2 * Real.pi < a e by linarith)] with t ht z
    exact add_int_mul_notMem_Icc z ht.1 ht.2
  · filter_upwards [Ioo_mem_nhdsGT (show b e < a e + 2 * Real.pi by linarith)] with t ht z
    have := add_int_mul_notMem_Icc (a := a e) (b := b e) (z + 1)
      (t := t - 2 * Real.pi) (by linarith [ht.1]) (by linarith [ht.2])
    push_cast at this
    rwa [show t - 2 * Real.pi + ((z : ℝ) + 1) * (2 * Real.pi) = t + z * (2 * Real.pi) by ring]
      at this

/-- Just after a first end the curve is in the open disc, just before a last end too. -/
theorem eventually_mem_ball (h : X.IsTwoArcs c ρ f a b) (e : Bool) {u : ℝ} :
    (Circle.exp u = Circle.exp (a e) → ∀ᶠ t in 𝓝[>] u, X (f e) t ∈ ball c ρ) ∧
      (Circle.exp u = Circle.exp (b e) → ∀ᶠ t in 𝓝[<] u, X (f e) t ∈ ball c ρ) := by
  obtain ⟨h1, -⟩ := h.1 e
  constructor <;> intro he <;> obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 he
  · filter_upwards [Ioo_mem_nhdsGT (show u < u + (b e - a e) by linarith)] with t ht
    rw [← (X.periodic (f e)).sub_int_mul_eq (n := z)]
    exact h.mem_ball e ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · filter_upwards [Ioo_mem_nhdsLT (show u - (b e - a e) < u by linarith)] with t ht
    rw [← (X.periodic (f e)).sub_int_mul_eq (n := z)]
    exact h.mem_ball e ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- On a lifted arc the angle and the relative angle differ by a constant. -/
theorem relAngle_lift_sub (h : X.IsTwoArcs c ρ f a b) {O : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∉ Metric.closedBall c ρ) (hc : c ≠ O) {σ θ : ℝ → ℝ} {e : Bool} (hθ : Continuous θ)
    (hpol : ∀ t, 0 < σ t ∧ X (f e) t = polarPoint O (σ t) (θ t)) (z : ℤ) {s t : ℝ}
    (hs : s ∈ Icc (a e) (b e)) (ht : t ∈ Icc (a e) (b e)) :
    relAngle O c (X (f e) s) - relAngle O c (X (f e) t) =
      θ (s + z * (2 * Real.pi)) - θ (t + z * (2 * Real.pi)) :=
  relAngle_sub hO hc (γ := X (f e)) (θ := fun u => θ (u + z * (2 * Real.pi)))
    (ρ := fun u => σ (u + z * (2 * Real.pi))) (X.contDiff (f e)).continuous (by fun_prop)
    (fun u => ⟨(hpol _).1, ((X.periodic (f e)).int_mul z u).symm.trans (hpol _).2⟩)
    (fun u hu => h.mem_closedBall e hu) hs ht

end IsTwoArcs

/-! ### The exterior of the discs -/

/-- The points outside the open discs of radius `r p` about the crossings of `D`. -/
def smoothingExterior (D : PlaneDiagram k) (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ p ∈ D.crossings, x ∉ ball p (r p)}

/-- The exterior of the discs is closed. -/
theorem isClosed_smoothingExterior (D : PlaneDiagram k) (r : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsClosed (D.smoothingExterior r) := by
  simp only [smoothingExterior, ← mem_compl_iff, ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isOpen_ball.isClosed_compl

variable {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ} {S : PlaneDiagram m}
  {O : EuclideanSpace ℝ (Fin 2)}

namespace IsSeifertSmoothing

/-- The closed discs are disjoint. -/
theorem eq_of_mem_closedBall (hS : D.IsSeifertSmoothing r S) {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) (hq : q ∈ D.crossings) (hxp : x ∈ closedBall p (r p))
    (hxq : x ∈ closedBall q (r q)) : p = q := by
  by_contra hne
  exact disjoint_left.1 (hS.2.2.1 hp hq hne) hxp hxq

/-- A boundary point of one disc is outside all open discs. -/
theorem mem_exterior (hS : D.IsSeifertSmoothing r S) {p x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) (hx : x ∈ closedBall p (r p)) (hx' : x ∉ ball p (r p)) :
    x ∈ D.smoothingExterior r := fun _ hq hxq =>
  hx' (hS.eq_of_mem_closedBall hp hq hx (ball_subset_closedBall hxq) ▸ hxq)

/-- Near a boundary point of one disc the points outside that closed disc are outside all. -/
theorem eventually_mem_exterior (hS : D.IsSeifertSmoothing r S) {p x : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) (hx : x ∈ closedBall p (r p)) :
    ∀ᶠ y in 𝓝 x, y ∉ closedBall p (r p) → y ∈ D.smoothingExterior r := by
  have hU : IsClosed (⋃ q ∈ D.crossings \ {p}, closedBall q (r q)) :=
    D.finite_crossings.sdiff.isClosed_biUnion fun q _ => isClosed_closedBall
  filter_upwards [hU.isOpen_compl.mem_nhds (mem_iUnion₂.not.2 fun ⟨q, hq, hxq⟩ =>
    hq.2 (hS.eq_of_mem_closedBall hp hq.1 hx hxq).symm)] with y hy hyp q hq hyq
  rcases eq_or_ne q p with rfl | hne
  · exact hyp (ball_subset_closedBall hyq)
  · exact hy (mem_iUnion₂.2 ⟨q, ⟨hq, hne⟩, ball_subset_closedBall hyq⟩)

/-- Outside the discs the diagram passes every point once. -/
theorem sameParam_of_eq (hS : D.IsSeifertSmoothing r S) {i j : Fin k} {s t : ℝ}
    (h : D i s = D j t) (hx : D i s ∈ D.smoothingExterior r) : SameParam i j s t := by
  by_contra hne
  exact hx _ (D.mem_crossings h hne) (mem_ball_self (hS.2.1 _ (D.mem_crossings h hne)))

/-- The smoothed diagram passes every point once. -/
theorem sameParam_of_apply_eq (hS : D.IsSeifertSmoothing r S) {i j : Fin m} {s t : ℝ}
    (h : S i s = S j t) : SameParam i j s t := by
  by_contra hne
  have := S.mem_crossings h hne
  rw [hS.1] at this
  exact this

/-- Outside the discs a smoothed curve runs forward along the diagram. -/
theorem exists_forward (hS : D.IsSeifertSmoothing r S) (i : Fin m) {t : ℝ}
    (ht : S i t ∈ D.smoothingExterior r) :
    ∃ j u, D j u = S i t ∧ ∀ δ > 0, ∀ᶠ s in 𝓝 t, S i s ∈ D.smoothingExterior r →
      ∃ v, |v - u| < δ ∧ D j v = S i s ∧ (t < s → u < v) ∧ (s < t → v < u) := by
  obtain ⟨j, u, c, hc, hju, hderiv⟩ := hS.2.2.2.2.2.1 i t ht
  refine ⟨j, u, hju, fun δ hδ => ?_⟩
  set w := deriv (S i) t with hw
  have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 (S.deriv_ne_zero i t)) 2
  have hsign : ∀ {l : ℕ} (X : PlaneDiagram l) (o : Fin l) (s : ℝ) (q : ℝ), 0 < q →
      deriv (X o) s = q • w → ∀ᶠ v in 𝓝 s,
        SignType.sign (inner ℝ (X o v - X o s) w) = SignType.sign (v - s) := by
    intro l X o s q hq hd
    have hX : HasDerivAt (fun v => inner ℝ (X o v - X o s) w) (q * ‖w‖ ^ 2) s := by
      have h1 := (((X.contDiff o).differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
      have h2 := (h1.sub_const (X o s)).inner ℝ (hasDerivAt_const s w)
      simp only [inner_zero_right, zero_add, hd, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq] at h2
      exact h2
    exact eventually_nhdsWithin_sign_eq_of_deriv_pos (by rw [hX.deriv]; positivity) (by simp)
  obtain ⟨δ₀, hδ₀, hu₀⟩ := Metric.eventually_nhds_iff.1 (hsign D j u c hc hderiv)
  set δ' := min (min δ δ₀) Real.pi with hδ'
  have hδ'pos : 0 < δ' := lt_min (lt_min hδ hδ₀) Real.pi_pos
  set I : Fin k → Set ℝ := fun l =>
    if l = j then Icc (u + δ') (u + 2 * Real.pi - δ') else Icc u (u + 2 * Real.pi) with hI
  have hK : IsClosed (⋃ l, D l '' I l) := isClosed_iUnion_of_finite fun l => by
    refine (IsCompact.image ?_ (D.contDiff l).continuous).isClosed
    simp only [hI]
    split_ifs <;> exact isCompact_Icc
  have hxK : S i t ∉ ⋃ l, D l '' I l := by
    rw [mem_iUnion]
    rintro ⟨l, w', hw', he⟩
    obtain ⟨rfl, z, hz⟩ := hS.sameParam_of_eq (hju.trans he.symm) (hju ▸ ht)
    rw [hI] at hw'
    simp only [↓reduceIte] at hw'
    have hpi := Real.pi_pos
    rcases le_or_gt 0 z with hz0 | hz0
    · have : (0 : ℝ) ≤ z := by exact_mod_cast hz0
      nlinarith [hw'.1, hw'.2]
    · have : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith [hw'.1, hw'.2]
  filter_upwards [(S.contDiff i).continuous.continuousAt.preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds hxK), hsign S i t 1 one_pos (one_smul ℝ w).symm]
    with s hsK hss hs
  obtain ⟨l, w', q, -, hlw, -⟩ := hS.2.2.2.2.2.1 i s hs
  obtain ⟨v, hv, hev⟩ := (D.periodic l).exists_mem_Ico Real.two_pi_pos w' (u - δ')
  have hvS : D l v = S i s := hev.symm.trans hlw
  have hnot : v ∉ I l ∧ v + 2 * Real.pi ∉ I l :=
    ⟨fun hm => hsK (mem_iUnion.2 ⟨l, v, hm, hvS⟩),
      fun hm => hsK (mem_iUnion.2 ⟨l, _, hm, (D.periodic l v).trans hvS⟩)⟩
  have hlj : l = j := by
    by_contra hne
    simp only [hI, if_neg hne, mem_Icc] at hnot
    rcases le_or_gt u v with h | h
    · exact hnot.1 ⟨h, by linarith [hv.2]⟩
    · exact hnot.2 ⟨by linarith [hv.1, min_le_right (min δ δ₀) Real.pi, hδ'pos], by linarith⟩
  subst hlj
  simp only [hI, if_pos rfl, mem_Icc, not_and, not_le] at hnot
  have hclose : |v - u| < δ' ∨ v = u - δ' := by
    rcases hv.1.lt_or_eq with h | h
    · refine Or.inl (abs_lt.2 ⟨by linarith, ?_⟩)
      by_contra hge
      linarith [hnot.1 (by linarith [not_lt.1 hge]), hv.2]
    · exact Or.inr h.symm
  rcases hclose with hclose | hclose
  swap
  · linarith [hnot.2 (by linarith [min_le_right (min δ δ₀) Real.pi, Real.pi_pos])]
  have hh := hu₀ (show dist v u < δ₀ by
    rw [Real.dist_eq]
    exact hclose.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hvS, hju, hss] at hh
  refine ⟨v, hclose.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hvS, fun hts => ?_,
    fun hts => ?_⟩
  · rw [sign_pos (sub_pos.2 hts)] at hh
    exact sub_pos.1 (sign_eq_one_iff.1 hh.symm)
  · rw [sign_neg (sub_neg.2 hts)] at hh
    exact sub_neg.1 (sign_eq_neg_one_iff.1 hh.symm)

/-- Each crossing has a disc that meets the diagram in two arcs through it. -/
theorem exists_diagram_arcs (hS : D.IsSeifertSmoothing r S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) : ∃ (f : Bool → Fin k) (a b : Bool → ℝ),
      D.IsTwoArcs p (r p) f a b ∧ ∀ e, ∃ s ∈ Ioo (a e) (b e), D (f e) s = p := by
  obtain ⟨i, j, a, b, a', b', h, ⟨s, hs, hsp⟩, t, ht, htp⟩ := hS.2.2.2.1 p hp
  exact ⟨_, _, _, h.exists_isTwoArcs, fun e => by
    cases e
    exacts [⟨t, ht, htp⟩, ⟨s, hs, hsp⟩]⟩

/-- The smoothed arcs begin where the diagram enters the disc and end where it leaves it. -/
theorem exists_ends (hS : D.IsSeifertSmoothing r S) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) {g : Bool → Fin m} {α β : Bool → ℝ}
    (hSA : S.IsTwoArcs p (r p) g α β) {f : Bool → Fin k} {a b : Bool → ℝ}
    (hDA : D.IsTwoArcs p (r p) f a b) (e : Bool) :
    (∃ d, S (g e) (α e) = D (f d) (a d)) ∧ ∃ d, S (g e) (β e) = D (f d) (b d) := by
  have heq : ∀ {j : Fin k} {u v : ℝ}, Circle.exp u = Circle.exp v → D j u = D j v := by
    intro j u v h
    obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h
    exact D.apply_eq_of_sameParam ⟨rfl, z, by linarith⟩
  have hext : ∀ {s : ℝ}, S (g e) s ∈ closedBall p (r p) →
      ∀ᶠ t in 𝓝 s, S (g e) t ∉ closedBall p (r p) → S (g e) t ∈ D.smoothingExterior r :=
    fun hs => (S.contDiff (g e)).continuous.continuousAt.eventually
      (hS.eventually_mem_exterior hp hs)
  constructor
  · have hs := hSA.left_mem e
    obtain ⟨j, u, hju, hfw⟩ := hS.exists_forward (g e) (hS.mem_exterior hp hs.1 hs.2)
    obtain ⟨d, rfl, hd | hd⟩ := hDA.eq_end (hju ▸ hs.1) (hju ▸ hs.2)
    · exact ⟨d, hju.symm.trans (heq hd)⟩
    · exfalso
      obtain ⟨l, hl, hball⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
        ((hDA.eventually_mem_ball d).2 hd)
      obtain ⟨t, ht, hte, htv, htlt⟩ := ((hSA.eventually_notMem e).1.and
        (((hext hs.1).filter_mono nhdsWithin_le_nhds).and
          (((hfw _ (sub_pos.2 hl)).filter_mono nhdsWithin_le_nhds).and
            self_mem_nhdsWithin))).exists
      obtain ⟨v, hv, hvS, -, hlt⟩ := htv (hte ht)
      refine ht (hvS ▸ ball_subset_closedBall (hball ⟨?_, hlt htlt⟩))
      linarith [(abs_lt.1 hv).1]
  · have hs := hSA.right_mem e
    obtain ⟨j, u, hju, hfw⟩ := hS.exists_forward (g e) (hS.mem_exterior hp hs.1 hs.2)
    obtain ⟨d, rfl, hd | hd⟩ := hDA.eq_end (hju ▸ hs.1) (hju ▸ hs.2)
    · exfalso
      obtain ⟨l, hl, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((hDA.eventually_mem_ball d).1 hd)
      obtain ⟨t, ht, hte, htv, htlt⟩ := ((hSA.eventually_notMem e).2.and
        (((hext hs.1).filter_mono nhdsWithin_le_nhds).and
          (((hfw _ (sub_pos.2 hl)).filter_mono nhdsWithin_le_nhds).and
            self_mem_nhdsWithin))).exists
      obtain ⟨v, hv, hvS, hlt, -⟩ := htv (hte ht)
      refine ht (hvS ▸ ball_subset_closedBall (hball ⟨hlt htlt, ?_⟩))
      linarith [(abs_lt.1 hv).2]
    · exact ⟨d, hju.symm.trans (heq hd)⟩

/-- A diagram that turns forward about `O` avoids it, and so does its smoothing in discs that
miss `O`. -/
theorem apply_ne (hS : D.IsSeifertSmoothing r S) (hD : ∀ j, AngleIncreases (D j) O)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) :
    (∀ j u, D j u ≠ O) ∧ (∀ i t, S i t ≠ O) ∧ ∀ p ∈ D.crossings, p ≠ O := by
  have h1 : ∀ j u, D j u ≠ O := fun j u h => by
    obtain ⟨ρ, θ, -, -, hp⟩ := hD j
    have h2 := congrArg (fun x => Complex.orthonormalBasisOneI.repr.symm (x - O))
      ((hp u).2.symm.trans h)
    simp only [repr_symm_polarPoint_sub, sub_self, map_zero, mul_eq_zero,
      Complex.ofReal_eq_zero, Circle.coe_ne_zero, or_false] at h2
    exact (hp u).1.ne' h2
  refine ⟨h1, fun i t h => ?_, fun p hp h => ?_⟩
  · by_cases hx : S i t ∈ D.smoothingExterior r
    · obtain ⟨j, u, hju, -⟩ := hS.exists_forward i hx
      exact h1 j u (hju.trans h)
    · simp only [smoothingExterior, mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      exact hO p hp (h ▸ ball_subset_closedBall hxp)
  · exact hO p hp (h ▸ mem_closedBall_self (hS.2.1 p hp).le)

/-- At every crossing the entries of the diagram lie behind the crossing and the exits ahead. -/
theorem relAngle_neg_pos (hS : D.IsSeifertSmoothing r S) (hD : ∀ j, AngleIncreases (D j) O)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) {f : Bool → Fin k} {a b : Bool → ℝ}
    (hDA : D.IsTwoArcs p (r p) f a b) {e : Bool} (hcr : ∃ s ∈ Ioo (a e) (b e), D (f e) s = p) :
    relAngle O p (D (f e) (a e)) < 0 ∧ 0 < relAngle O p (D (f e) (b e)) := by
  obtain ⟨s, hs, hsp⟩ := hcr
  obtain ⟨ρ, θ, hθ, hmono, hpol⟩ := hD (f e)
  have h := fun t (ht : t ∈ Icc (a e) (b e)) => relAngle_sub (hO p hp)
    ((hS.apply_ne hD hO).2.2 p hp) (D.contDiff (f e)).continuous hθ hpol
    (fun u hu => hDA.mem_closedBall e hu) ht
    (Ioo_subset_Icc_self hs)
  rw [hsp, relAngle_self ((hS.apply_ne hD hO).2.2 p hp)] at h
  constructor
  · linarith [h _ ⟨le_rfl, (hDA.1 e).1.le⟩, hmono hs.1]
  · linarith [h _ ⟨(hDA.1 e).1.le, le_rfl⟩, hmono hs.2]

/-- The smoothed arcs in a disc begin behind the crossing and end ahead of it. -/
theorem relAngle_neg_pos' (hS : D.IsSeifertSmoothing r S) (hD : ∀ j, AngleIncreases (D j) O)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) {g : Bool → Fin m} {α β : Bool → ℝ}
    (hSA : S.IsTwoArcs p (r p) g α β) (e : Bool) :
    relAngle O p (S (g e) (α e)) < 0 ∧ 0 < relAngle O p (S (g e) (β e)) := by
  obtain ⟨f, a, b, hDA, hcr⟩ := hS.exists_diagram_arcs hp
  obtain ⟨⟨d, hd⟩, d', hd'⟩ := hS.exists_ends hp hSA hDA e
  exact ⟨hd ▸ (hS.relAngle_neg_pos hD hO hp hDA (hcr d)).1,
    hd' ▸ (hS.relAngle_neg_pos hD hO hp hDA (hcr d')).2⟩

/-- An interval of parameters between two consecutive exterior ones is a lifted arc of a disc. -/
theorem exists_gap_arc (hS : D.IsSeifertSmoothing r S) {i : Fin m} {u v : ℝ}
    (hu : S i u ∈ D.smoothingExterior r) (hv : S i v ∈ D.smoothingExterior r) (huv : u < v)
    (hgap : Ioo u v ∩ {t | S i t ∈ D.smoothingExterior r} = ∅) :
    ∃ p ∈ D.crossings, ∀ g α β, S.IsTwoArcs p (r p) g α β → ∃ e, g e = i ∧
      ∃ z : ℤ, u = α e + z * (2 * Real.pi) ∧ v = β e + z * (2 * Real.pi) := by
  have hno : ∀ t ∈ Ioo u v, S i t ∉ D.smoothingExterior r := fun t ht h =>
    eq_empty_iff_forall_notMem.1 hgap t ⟨ht, h⟩
  set w := (u + v) / 2 with hw
  have hw' : w ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hmid := hno w hw'
  simp only [smoothingExterior, mem_ofPred_eq, not_forall, not_not] at hmid
  obtain ⟨p, hp, hmid⟩ := hmid
  refine ⟨p, hp, fun g α β hSA => ?_⟩
  obtain ⟨e, rfl, z, hz⟩ := (hSA.2.2.2 _ _).1 hmid
  have hz₁ := hz.1
  have hz₂ := hz.2
  have hper : ∀ t, S (g e) (t + z * (2 * Real.pi)) = S (g e) t := fun t =>
    (S.periodic (g e)).int_mul z t
  have hout : ∀ t, t + z * (2 * Real.pi) = α e ∨ t + z * (2 * Real.pi) = β e →
      S (g e) t ∈ D.smoothingExterior r := by
    rintro t (h | h) <;> rw [← hper t, h]
    · exact hS.mem_exterior hp (hSA.left_mem e).1 (hSA.left_mem e).2
    · exact hS.mem_exterior hp (hSA.right_mem e).1 (hSA.right_mem e).2
  have hin : ∀ t, t + z * (2 * Real.pi) ∈ Ioo (α e) (β e) →
      S (g e) t ∉ D.smoothingExterior r := fun t ht h => h p hp (hper t ▸ hSA.mem_ball e ht)
  refine ⟨e, rfl, -z, ?_, ?_⟩ <;> push_cast
  · rcases lt_trichotomy u (α e - z * (2 * Real.pi)) with h | h | h
    · exact absurd (hout (α e - z * (2 * Real.pi)) (Or.inl (by ring)))
        (hno _ ⟨h, by linarith [hw'.2]⟩)
    · linarith
    · exact absurd hu (hin u ⟨by linarith, by linarith [hw'.1]⟩)
  · rcases lt_trichotomy v (β e - z * (2 * Real.pi)) with h | h | h
    · exact absurd hv (hin v ⟨by linarith [hw'.2], by linarith⟩)
    · linarith
    · exact absurd (hout (β e - z * (2 * Real.pi)) (Or.inr (by ring)))
        (hno _ ⟨by linarith [hw'.1], h⟩)

/-- Each smoothed curve has a continuous angle that grows on the parameters outside the discs
and by one turn over a period. -/
theorem exists_angle (hS : D.IsSeifertSmoothing r S) (hD : ∀ j, AngleIncreases (D j) O)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) (i : Fin m) :
    ∃ ρ θ : ℝ → ℝ, Continuous θ ∧ (∀ t, 0 < ρ t ∧ S i t = polarPoint O (ρ t) (θ t)) ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      StrictMonoOn θ {t | S i t ∈ D.smoothingExterior r} ∧
      ∃ t, S i t ∈ D.smoothingExterior r := by
  obtain ⟨-, hne, hpne⟩ := hS.apply_ne hD hO
  have hc := (S.contDiff i).continuous
  obtain ⟨θ, hθ, hpol'⟩ := exists_angle_lift hc (hne i)
  have hpol : ∀ t, 0 < ‖S i t - O‖ ∧ S i t = polarPoint O ‖S i t - O‖ (θ t) := fun t =>
    ⟨norm_pos_iff.2 (sub_ne_zero.2 (hne i t)), hpol' t⟩
  set T := {t | S i t ∈ D.smoothingExterior r} with hT
  have hTc : IsClosed T := (isClosed_smoothingExterior D r).preimage hc
  have hmono : StrictMonoOn θ T := by
    refine strictMonoOn_of_forward hTc hθ (fun t ht => ?_) fun u hu v hv huv hgap => ?_
    · obtain ⟨j, w, hjw, hfw⟩ := hS.exists_forward i ht
      obtain ⟨σ, η, hη, hηmono, hDpol⟩ := hD j
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 (hη.continuousAt (x := w)) 1 one_pos
      filter_upwards [(hfw δ hδ).filter_mono nhdsWithin_le_nhds,
        ((hθ.continuousAt (x := t)).eventually
          (Metric.ball_mem_nhds (θ t) one_pos)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with s hs hθs hts hsT
      obtain ⟨v, hv, hvS, hfwd, -⟩ := hs hsT
      have hex : ∀ {x y : ℝ}, D j x = S i y → Circle.exp (η x) = Circle.exp (θ y) := fun h =>
        (polarPoint_eq_polarPoint (hDpol _).1 (hpol _).1
          (((hDpol _).2.symm.trans h).trans (hpol _).2)).2
      have h1 := hδ' (show dist v w < δ from hv)
      rw [Real.dist_eq] at h1
      rw [Real.dist_eq] at hθs
      have h2 : η v - η w = θ s - θ t := eq_of_exp_eq_of_abs_lt
        (by rw [Circle.exp_sub, Circle.exp_sub, hex hvS, hex hjw]) (by
          have := abs_sub (η v - η w) (θ s - θ t)
          linarith [Real.two_le_pi])
      linarith [hηmono (hfwd hts)]
    · obtain ⟨p, hp, harc⟩ := hS.exists_gap_arc hu hv huv hgap
      obtain ⟨i', j', α, α', β, β', hS2⟩ := hS.2.2.2.2.1 p hp
      have hSA := hS2.exists_isTwoArcs
      obtain ⟨e, rfl, z, rfl, rfl⟩ := harc _ _ _ hSA
      have hlt := hSA.relAngle_lift_sub (hO p hp) (hpne p hp) (e := e) hθ hpol z
        (⟨(hSA.1 e).1.le, le_rfl⟩) (⟨le_rfl, (hSA.1 e).1.le⟩)
      obtain ⟨h1, h2⟩ := hS.relAngle_neg_pos' hD hO hp hSA e
      linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t, t ∈ T := by
    by_contra hnone
    have h0 : S i 0 ∉ D.smoothingExterior r := fun h => hnone ⟨0, h⟩
    simp only [smoothingExterior, mem_ofPred_eq, not_forall, not_not] at h0
    obtain ⟨p, hp, h0⟩ := h0
    obtain ⟨i', j', α, α', β, β', hS2⟩ := hS.2.2.2.2.1 p hp
    have hSA := hS2.exists_isTwoArcs
    obtain ⟨e, rfl, -⟩ := (hSA.2.2.2 _ _).1 h0
    exact hnone ⟨_, hS.mem_exterior hp (hSA.left_mem e).1 (hSA.left_mem e).2⟩
  obtain ⟨d, hd⟩ := Circle.exists_int_of_exp_eq (F := fun t => θ (t + 2 * Real.pi)) (G := θ)
    (by fun_prop) hθ fun t => (polarPoint_eq_polarPoint (hpol (t + 2 * Real.pi)).1 (hpol t).1
      (((hpol _).2.symm.trans (S.periodic i t)).trans (hpol t).2)).2
  have hper : t₀ + 2 * Real.pi ∈ T := by
    rw [hT, mem_ofPred_eq, S.periodic i]
    exact ht₀
  have hd1 : d = 1 := by
    have h1 := hmono ht₀ hper (by linarith [Real.pi_pos])
    rw [hd] at h1
    have h2 : (0 : ℝ) < d := by nlinarith [Real.pi_pos]
    have h3 := abs_turns_le_one hc (S.periodic i) (fun s t h => by
      obtain ⟨-, z, hz⟩ := hS.sameParam_of_apply_eq h
      exact Circle.exp_eq_exp.2 ⟨z, by linarith⟩) hθ hpol hd
    have : (0 : ℤ) < d := by exact_mod_cast h2
    linarith [(abs_le.1 h3).2]
  subst hd1
  exact ⟨_, θ, hθ, hpol, fun t => by rw [hd]; simp, hmono, t₀, ht₀⟩

end IsSeifertSmoothing

/-- A polar point lies on the ray of the direction `φ` exactly when its angle has that direction. -/
theorem exp_eq_of_onRay {O x : EuclideanSpace ℝ (Fin 2)} {φ ρ θ : ℝ} (hρ : 0 < ρ)
    (hx : x = polarPoint O ρ θ) : (∃ σ, 0 < σ ∧ x = polarPoint O σ φ) ↔
      Circle.exp θ = Circle.exp φ :=
  ⟨fun ⟨_, hσ, h⟩ => (polarPoint_eq_polarPoint hρ hσ (hx.symm.trans h)).2,
    fun h => ⟨ρ, hρ, hx.trans (polarPoint_congr h)⟩⟩

/-- The number of the two arcs whose ends straddle a level, counted as a set. -/
theorem encard_straddle (u v : Bool → ℝ) (l : ℝ) :
    {e | u e < l ∧ l < v e}.encard =
      ((if u true < l ∧ l < v true then 1 else 0) +
        if u false < l ∧ l < v false then 1 else 0 : ℕ) := by
  by_cases h1 : u true < l ∧ l < v true <;> by_cases h2 : u false < l ∧ l < v false
  · rw [show {e | u e < l ∧ l < v e} = {true, false} from ?_, encard_pair (by simp)]
    · simp [h1, h2]
    · ext e
      cases e <;> simp [h1, h2]
  · rw [show {e | u e < l ∧ l < v e} = {true} from ?_, encard_singleton]
    · simp [h1, h2]
    · ext e
      cases e <;> simp [h1, h2]
  · rw [show {e | u e < l ∧ l < v e} = {false} from ?_, encard_singleton]
    · simp [h1, h2]
    · ext e
      cases e <;> simp [h1, h2]
  · rw [show {e | u e < l ∧ l < v e} = ∅ from ?_, encard_empty]
    · simp [h1, h2]
    · ext e
      cases e <;> simp [h1, h2]

namespace IsClosedBraidDiagram

variable {n : ℕ}

/-- The points of the diagram on a ray in a disc are as many as its straddling arcs. -/
theorem encard_ray_ball (hS : D.IsSeifertSmoothing r S) (hD : ∀ j, AngleIncreases (D j) O)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) {f : Bool → Fin k} {a b : Bool → ℝ}
    (hDA : D.IsTwoArcs p (r p) f a b) {φ l : ℝ} (hl : |l| ≤ Real.pi)
    (hlφ : ∀ t, Circle.exp t = Circle.exp φ ↔ Circle.exp (t - Complex.arg
      (Complex.orthonormalBasisOneI.repr.symm (p - O))) = Circle.exp l)
    (hφp : ∀ σ, 0 < σ → p ≠ polarPoint O σ φ) :
    {x | x ∈ ball p (r p) ∧ (∃ σ, 0 < σ ∧ x = polarPoint O σ φ) ∧ ∃ j u, D j u = x}.encard =
      {e | relAngle O p (D (f e) (a e)) < l ∧ l < relAngle O p (D (f e) (b e))}.encard := by
  obtain ⟨hne₁, -, hpne⟩ := hS.apply_ne hD hO
  choose ρ θ hθ hmono hpol using hD
  set R := fun e t => relAngle O p (D (f e) t) with hR
  have hsub : ∀ e, ∀ s ∈ Icc (a e) (b e), ∀ t ∈ Icc (a e) (b e),
      R e s - R e t = θ (f e) s - θ (f e) t := fun e s hs t ht =>
    relAngle_sub (hO p hp) (hpne p hp) (D.contDiff (f e)).continuous (hθ (f e)) (hpol (f e))
      (fun u hu => hDA.mem_closedBall e hu) hs ht
  have hray : ∀ e, ∀ t ∈ Icc (a e) (b e),
      ((∃ σ, 0 < σ ∧ D (f e) t = polarPoint O σ φ) ↔ R e t = l) := by
    intro e t ht
    rw [exp_eq_of_onRay (hpol (f e) t).1 (hpol (f e) t).2, hlφ]
    have h1 := exp_relAngle_add (hpol (f e) t).1 (norm_pos_iff.2 (sub_ne_zero.2 (hpne p hp)))
      (hpol (f e) t).2 (eq_polarPoint_norm_arg O p)
    rw [Circle.exp_sub, h1, Circle.exp_add, mul_div_cancel_right]
    refine ⟨fun h => eq_of_exp_eq_of_abs_lt h ?_, fun h => congrArg _ h⟩
    have h2 := abs_relAngle_lt (hO p hp) (hDA.mem_closedBall e ht)
    linarith [abs_sub (R e t) l, Real.pi_pos]
  have hRmono : ∀ e, StrictMonoOn (R e) (Icc (a e) (b e)) := fun e s hs t ht hst => by
    linarith [hsub e s hs t ht, hmono (f e) hst]
  have hcont : ∀ e, ContinuousOn (R e) (Icc (a e) (b e)) := fun e =>
    (continuousOn_relAngle (hO p hp)).comp (D.contDiff (f e)).continuous.continuousOn
      fun u hu => hDA.mem_closedBall e hu
  have hex : ∀ e, ∃ s, R e (a e) < l ∧ l < R e (b e) → s ∈ Ioo (a e) (b e) ∧ R e s = l := by
    intro e
    by_cases h : R e (a e) < l ∧ l < R e (b e)
    · obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (hDA.1 e).1.le (hcont e) ⟨h.1, h.2⟩
      exact ⟨s, fun _ => ⟨hs, he⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hex
  have himage : {x | x ∈ ball p (r p) ∧ (∃ σ, 0 < σ ∧ x = polarPoint O σ φ) ∧ ∃ j u, D j u = x} =
      (fun e => D (f e) (z e)) '' {e | R e (a e) < l ∧ l < R e (b e)} := by
    ext x
    constructor
    · rintro ⟨hx, hxray, j, u, rfl⟩
      obtain ⟨e, rfl, y, hy⟩ := (hDA.2.2.2 _ _).1 hx
      have he := (D.periodic (f e)).int_mul y u
      have h1 := (hray e _ (Ioo_subset_Icc_self hy)).1 (by rw [he]; exact hxray)
      have hstr : R e (a e) < l ∧ l < R e (b e) :=
        ⟨h1 ▸ hRmono e ⟨le_rfl, (hDA.1 e).1.le⟩ (Ioo_subset_Icc_self hy) hy.1,
          h1 ▸ hRmono e (Ioo_subset_Icc_self hy) ⟨(hDA.1 e).1.le, le_rfl⟩ hy.2⟩
      refine ⟨e, hstr, ?_⟩
      dsimp only
      rw [← (hRmono e).injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self (hz e hstr).1)
        (h1.trans (hz e hstr).2.symm)]
      exact he
    · rintro ⟨e, he, rfl⟩
      exact ⟨hDA.mem_ball e (hz e he).1,
        (hray e _ (Ioo_subset_Icc_self (hz e he).1)).2 (hz e he).2, _, _, rfl⟩
  rw [himage, InjOn.encard_image]
  intro e he e' he' h
  by_contra hee
  have hns : ¬ SameParam (f e) (f e') (z e) (z e') := by
    rintro ⟨hf, y, hy⟩
    refine hee (hDA.2.1 e e' (f e) (z e) ⟨rfl, 0, ?_⟩ ⟨hf, -y, ?_⟩)
    · simpa using Ioo_subset_Icc_self (hz e he).1
    · rw [show z e + ((-y : ℤ) : ℝ) * (2 * Real.pi) = z e' by push_cast; linarith]
      exact Ioo_subset_Icc_self (hz e' he').1
  have hcr := D.mem_crossings h hns
  have hpeq : D (f e) (z e) = p := hS.eq_of_mem_closedBall hcr hp
    (mem_closedBall_self (hS.2.1 _ hcr).le) (hDA.mem_closedBall e (Ioo_subset_Icc_self (hz e he).1))
  obtain ⟨σ, hσ, hσ'⟩ := (hray e _ (Ioo_subset_Icc_self (hz e he).1)).2 (hz e he).2
  exact hφp σ hσ (hpeq ▸ hσ')

/-- **Seifert circles of a closed braid diagram.**  Smoothed in discs that miss the axis point, a
closed `n`-braid diagram consists of `n` nested circles, each winding once around that point. -/
theorem of_isSeifertSmoothing (hD : D.IsClosedBraidDiagram O n) (hS : D.IsSeifertSmoothing r S)
    (hO : ∀ p ∈ D.crossings, O ∉ closedBall p (r p)) :
    m = n ∧ (∀ i, WindsOnceAround (S i) O) ∧ IsNestedFamily S.toFun := by
  choose ρ θ hθ hpol hθp hmono hTne using hS.exists_angle hD.1 hO
  have hwind : ∀ i, WindsOnceAround (S i) O := fun i =>
    ⟨(S.contDiff i).continuous, S.periodic i, ρ i, θ i, hθ i, hθp i, hpol i⟩
  have hinj : ∀ i, InjOn (S i) (Ico 0 (2 * Real.pi)) := fun i s hs t ht h => by
    obtain ⟨-, z, hz⟩ := hS.sameParam_of_apply_eq h
    refine eq_of_exp_eq_of_abs_lt (Circle.exp_eq_exp.2 ⟨z, by linarith⟩) ?_
    exact abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  refine ⟨?_, hwind, isNestedFamily_of_windsOnceAround (fun i => (S.contDiff i).continuous)
    S.periodic (fun i j hij => disjoint_left.2 fun x hx hx' => ?_) hinj hwind⟩
  swap
  · obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, ht⟩ := hx'
    exact hij (hS.sameParam_of_apply_eq ht.symm).1
  obtain ⟨hDne, hSne, hpne⟩ := hS.apply_ne hD.1 hO
  let C := ↥D.crossings
  have : Finite C := D.finite_crossings
  choose f a b hDA hcr using fun p : C => hS.exists_diagram_arcs p.2
  choose i' j' α' α'' β' β'' hS2 using fun p : C => hS.2.2.2.2.1 p.1 p.2
  let g : C → Bool → Fin m := fun p e => bif e then i' p else j' p
  let α : C → Bool → ℝ := fun p e => bif e then α' p else β' p
  let β : C → Bool → ℝ := fun p e => bif e then α'' p else β'' p
  have hSA : ∀ p : C, S.IsTwoArcs p (r p) (g p) (α p) (β p) := fun p => (hS2 p).exists_isTwoArcs
  let arg' := fun x => Complex.arg (Complex.orthonormalBasisOneI.repr.symm (x - O))
  obtain ⟨φ, hφ⟩ := exists_exp_ne
    (B := arg' '' (D.crossings ∪ range fun q : C × Bool => D (f q.1 q.2) (a q.1 q.2)))
    ((D.finite_crossings.union (finite_range _)).image _).countable
  -- the level of the ray in a disc
  let l : C → ℝ := fun p => Complex.arg (Circle.exp (φ - arg' p) : ℂ)
  have hl : ∀ p, |l p| ≤ Real.pi := fun p => Complex.abs_arg_le_pi _
  have hlφ : ∀ (p : C) (t : ℝ),
      Circle.exp t = Circle.exp φ ↔ Circle.exp (t - arg' p) = Circle.exp (l p) := fun p t => by
    rw [Circle.exp_arg, Circle.exp_sub, Circle.exp_sub, div_left_inj]
  have hoff : ∀ x ∈ D.crossings ∪ range (fun q : C × Bool => D (f q.1 q.2) (a q.1 q.2)),
      ∀ σ, 0 < σ → x ≠ polarPoint O σ φ := by
    intro x hx σ hσ h
    have hxO : x ≠ O := by
      rcases hx with hx | ⟨q, rfl⟩
      exacts [hpne x hx, hDne _ _]
    exact hφ _ ⟨x, hx, rfl⟩ (polarPoint_eq_polarPoint hσ (norm_pos_iff.2 (sub_ne_zero.2 hxO))
      (h.symm.trans (eq_polarPoint_norm_arg O x))).2
  -- the event of each circle
  set T : Fin m → Set ℝ := fun i => {t | S i t ∈ D.smoothingExterior r} with hT
  have hTc : ∀ i, IsClosed (T i) := fun i =>
    (isClosed_smoothingExterior D r).preimage (S.contDiff i).continuous
  have hTshift : ∀ i t (y : ℤ), t + y * (2 * Real.pi) ∈ T i ↔ t ∈ T i := fun i t y => by
    simp only [hT, mem_ofPred_eq, (S.periodic i).int_mul y t]
  have hθshift : ∀ i t (y : ℤ), θ i (t + y * (2 * Real.pi)) = θ i t + y * (2 * Real.pi) := by
    intro i t y
    have hp : Function.Periodic (fun s => θ i s - s) (2 * Real.pi) := fun s => by
      simp only [hθp]
      ring
    have := hp.int_mul y t
    linarith
  have hlow : ∀ i M, ∃ t ∈ T i, θ i t ≤ M := fun i M => by
    obtain ⟨t₀, ht₀⟩ := hTne i
    obtain ⟨y, hy⟩ := exists_int_lt ((M - θ i t₀) / (2 * Real.pi))
    refine ⟨t₀ + y * (2 * Real.pi), (hTshift i t₀ y).2 ht₀, ?_⟩
    rw [lt_div_iff₀ Real.two_pi_pos] at hy
    rw [hθshift]
    linarith
  have hhigh : ∀ i M, ∃ t ∈ T i, M < θ i t := fun i M => by
    obtain ⟨t₀, ht₀⟩ := hTne i
    obtain ⟨y, hy⟩ := exists_int_gt ((M - θ i t₀) / (2 * Real.pi))
    refine ⟨t₀ + y * (2 * Real.pi), (hTshift i t₀ y).2 ht₀, ?_⟩
    rw [div_lt_iff₀ Real.two_pi_pos] at hy
    rw [hθshift]
    linarith
  have hlevel := fun i => existsUnique_level (hTc i) (hθ i) (hmono i) (hlow i) (hhigh i) φ
  choose τ hτ using fun i => (hlevel i).exists
  set q : Fin m → EuclideanSpace ℝ (Fin 2) := fun i => S i (τ i) with hq
  set Rout : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x ∈ D.smoothingExterior r ∧ (∃ σ, 0 < σ ∧ x = polarPoint O σ φ) ∧ ∃ j u, D j u = x}
  set P : C → Set (EuclideanSpace ℝ (Fin 2)) := fun p => (fun e => S (g p e) (α p e)) ''
    {e | relAngle O p (S (g p e) (α p e)) < l p ∧ l p < relAngle O p (S (g p e) (β p e))}
  set Z : C → Set (EuclideanSpace ℝ (Fin 2)) := fun p =>
    {x | x ∈ ball (p : EuclideanSpace ℝ (Fin 2)) (r p) ∧ (∃ σ, 0 < σ ∧ x = polarPoint O σ φ) ∧
      ∃ j u, D j u = x}
  have hrange : range q = Rout ∪ ⋃ p, P p := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨hτT, hτl, hafter⟩ := hτ i
      rcases hτl.lt_or_eq with hlt | heq
      · obtain ⟨u, hu, hu'⟩ := hhigh i φ
        obtain ⟨v, hv, hτv, hgap, hlv⟩ := exists_gap_of_lt (hTc i) (hθ i) hu
          (not_le.1 fun h => (hu'.trans_le ((hmono i).monotoneOn hu hτT h)).not_gt hlt) hlt hafter
        obtain ⟨p, hp, harc⟩ := hS.exists_gap_arc hτT hv hτv hgap
        obtain ⟨e, rfl, y, hy₁, hy₂⟩ := harc _ _ _ (hSA ⟨p, hp⟩)
        set P' : C := ⟨p, hp⟩
        set t := τ (g P' e) with ht
        have hst := fun s => (hSA P').relAngle_lift_sub (hO p hp) (hpne p hp) (e := e)
          (hθ _) (hpol _) y (s := s) (t := α P' e)
        have he₀ := exp_relAngle_add (hpol (g P' e) t).1
          (norm_pos_iff.2 (sub_ne_zero.2 (hpne p hp))) (hpol (g P' e) t).2
          (eq_polarPoint_norm_arg O p)
        have hval : S (g P' e) t = S (g P' e) (α P' e) := by
          rw [hy₁]
          exact (S.periodic _).int_mul y _
        rw [hval] at he₀
        obtain ⟨hA, hB⟩ := hS.relAngle_neg_pos' hD.1 hO hp (hSA P') e
        have hAl := abs_lt.1 (abs_relAngle_lt (hO p hp) ((hSA P').left_mem e).1)
        have hBl := abs_lt.1 (abs_relAngle_lt (hO p hp) ((hSA P').right_mem e).1)
        have hAB := hst (β P' e) ⟨((hSA P').1 e).1.le, le_rfl⟩ ⟨le_rfl, ((hSA P').1 e).1.le⟩
        rw [← hy₁, ← hy₂] at hAB
        have hlev : φ - θ (g P' e) t + relAngle O p (S (g P' e) (α P' e)) = l P' := by
          refine eq_of_exp_eq_of_abs_lt ?_ ?_
          · rw [Circle.exp_add, Circle.exp_sub, he₀, Circle.exp_add, Circle.exp_arg,
              Circle.exp_sub]
            rw [div_mul_eq_mul_div, mul_comm (Circle.exp φ), mul_div_mul_left_eq_div]
          · obtain ⟨h1, h2⟩ := abs_le.1 (hl P')
            exact abs_lt.2 ⟨by linarith, by linarith⟩
        refine Or.inr (mem_iUnion.2 ⟨P', e, ⟨?_, ?_⟩, hval.symm⟩) <;> linarith
      · obtain ⟨j, u, hju, -⟩ := hS.exists_forward i hτT
        exact Or.inl ⟨hτT, (exp_eq_of_onRay (hpol i _).1 (hpol i _).2).2 (congrArg _ heq),
          j, u, hju⟩
    · rintro (⟨hxE, hray, j, u, rfl⟩ | hx)
      · obtain ⟨i, t, hit⟩ := hS.2.2.2.2.2.2 j u hxE
        rw [← hit] at hxE hray ⊢
        obtain ⟨y, hy⟩ := Circle.exp_eq_exp.1 ((exp_eq_of_onRay (hpol i t).1 (hpol i t).2).1 hray)
        refine ⟨i, ?_⟩
        rw [hq]
        dsimp only
        rw [← (hlevel i).unique ⟨(hTshift i t (-y)).2 hxE, ?_, fun s hs hlt => ?_⟩ (hτ i)]
        · exact (S.periodic i).int_mul (-y) t
        · rw [hθshift, hy]
          push_cast
          linarith
        · have := hmono i ((hTshift i t (-y)).2 hxE) hs hlt
          rw [hθshift, hy] at this
          push_cast at this
          linarith
      · obtain ⟨p, e, ⟨he₁, he₂⟩, rfl⟩ := mem_iUnion.1 hx
        set i := g p e
        have hαT : α p e ∈ T i := hS.mem_exterior p.2 ((hSA p).left_mem e).1 ((hSA p).left_mem e).2
        have he₀ := exp_relAngle_add (hpol i (α p e)).1
          (norm_pos_iff.2 (sub_ne_zero.2 (hpne p p.2))) (hpol i (α p e)).2
          (eq_polarPoint_norm_arg O (p : EuclideanSpace ℝ (Fin 2)))
        have hAB := (hSA p).relAngle_lift_sub (hO p p.2) (hpne p p.2) (e := e) (hθ i) (hpol i) 0
          (s := β p e) (t := α p e) ⟨((hSA p).1 e).1.le, le_rfl⟩ ⟨le_rfl, ((hSA p).1 e).1.le⟩
        simp only [Int.cast_zero, zero_mul, add_zero] at hAB
        obtain ⟨y, hy⟩ := Circle.exp_eq_exp.1 (show Circle.exp
            (l p + θ i (α p e) - relAngle O p (S i (α p e))) = Circle.exp φ by
          rw [Circle.exp_sub, Circle.exp_add, he₀, Circle.exp_add, Circle.exp_arg, Circle.exp_sub]
          simp only [arg']
          rw [mul_left_comm, div_mul_cancel, mul_div_cancel_left])
        refine ⟨i, ?_⟩
        rw [hq]
        dsimp only
        rw [← (hlevel i).unique ⟨(hTshift i _ (-y)).2 hαT, ?_, fun s hs hlt => ?_⟩ (hτ i)]
        · exact (S.periodic i).int_mul (-y) _
        · rw [hθshift]
          push_cast
          linarith
        · push_cast at hlt
          have hs' := (hTshift i s y).2 hs
          have hge : β p e ≤ s + y * (2 * Real.pi) := by
            by_contra hlt'
            exact hs' p p.2 ((hSA p).mem_ball e ⟨by linarith, not_le.1 hlt'⟩)
          have := (hmono i).monotoneOn
            (hS.mem_exterior p.2 ((hSA p).right_mem e).1 ((hSA p).right_mem e).2) hs' hge
          rw [hθshift] at this
          linarith
  have hinj : Function.Injective q := fun i j h => (hS.sameParam_of_apply_eq h).1
  have hPdisj : Pairwise (Function.onFun Disjoint P) := fun p p' hpp => by
    refine disjoint_left.2 ?_
    rintro _ ⟨e, -, rfl⟩ ⟨e', -, he'⟩
    dsimp only at he'
    exact hpp (Subtype.ext (hS.eq_of_mem_closedBall p.2 p'.2 ((hSA p).left_mem e).1
      (he' ▸ ((hSA p').left_mem e').1)))
  have hZdisj : Pairwise (Function.onFun Disjoint Z) := fun p p' hpp =>
    disjoint_left.2 fun _ h h' =>
    hpp (Subtype.ext (hS.eq_of_mem_closedBall p.2 p'.2 (ball_subset_closedBall h.1)
      (ball_subset_closedBall h'.1)))
  have hRP : Disjoint Rout (⋃ p, P p) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, e, -, rfl⟩ := mem_iUnion.1 hx'
    obtain ⟨⟨d, hd⟩, -⟩ := hS.exists_ends p.2 (hSA p) (hDA p) e
    obtain ⟨σ, hσ, hσ'⟩ := hx.2.1
    exact hoff _ (Or.inr ⟨(p, d), rfl⟩) σ hσ (hd.symm.trans hσ')
  have hRZ : Disjoint Rout (⋃ p, Z p) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx'
    exact hx.1 p p.2 hp.1
  have hn : Rout.encard + ∑ᶠ p, (Z p).encard = n := by
    rw [← encard_iUnion_of_finite hZdisj, ← encard_union_eq hRZ,
      ← hD.2 φ fun σ hσ h => hoff _ (Or.inl h) σ hσ rfl]
    congr 1
    ext x
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, Rout, Z]
    refine ⟨fun h => h.elim (fun h => h.2) fun ⟨_, h⟩ => h.2, fun h => ?_⟩
    by_cases hx : x ∈ D.smoothingExterior r
    · exact Or.inl ⟨hx, h⟩
    · simp only [smoothingExterior, mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨p, hp, hxp⟩ := hx
      exact Or.inr ⟨⟨p, hp⟩, hxp, h⟩
  have hm : Rout.encard + ∑ᶠ p, (P p).encard = m := by
    rw [← encard_iUnion_of_finite hPdisj, ← encard_union_eq hRP, ← hrange,
      ← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  have hPZ : ∀ p, (P p).encard = (Z p).encard := by
    intro p
    have hSinj : Function.Injective fun e => S (g p e) (α p e) := fun e e' h => by
      obtain ⟨hg, y, hy⟩ := hS.sameParam_of_apply_eq h
      refine (hSA p).2.1 e e' (g p e) (α p e) ⟨rfl, 0, ?_⟩ ⟨hg, -y, ?_⟩
      · simpa using ((hSA p).1 e).1.le
      · rw [show α p e + ((-y : ℤ) : ℝ) * (2 * Real.pi) = α p e' by push_cast; linarith]
        exact ⟨le_rfl, ((hSA p).1 e').1.le⟩
    have hSinj' : Function.Injective fun e => S (g p e) (β p e) := fun e e' h => by
      obtain ⟨hg, y, hy⟩ := hS.sameParam_of_apply_eq h
      refine (hSA p).2.1 e e' (g p e) (β p e) ⟨rfl, 0, ?_⟩ ⟨hg, -y, ?_⟩
      · simpa using ((hSA p).1 e).1.le
      · rw [show β p e + ((-y : ℤ) : ℝ) * (2 * Real.pi) = β p e' by push_cast; linarith]
        exact ⟨((hSA p).1 e').1.le, le_rfl⟩
    obtain ⟨⟨d₁, hd₁⟩, d₁', hd₁'⟩ := hS.exists_ends p.2 (hSA p) (hDA p) true
    obtain ⟨⟨d₀, hd₀⟩, d₀', hd₀'⟩ := hS.exists_ends p.2 (hSA p) (hDA p) false
    have hd : d₁ ≠ d₀ := fun h => Bool.false_ne_true
      (hSinj (hd₀.trans (h ▸ hd₁.symm)))
    have hd' : d₁' ≠ d₀' := fun h => Bool.false_ne_true
      (hSinj' (hd₀'.trans (h ▸ hd₁'.symm)))
    rw [encard_ray_ball hS hD.1 hO p.2 (hDA p) (hl p) (hlφ p)
      (hoff _ (Or.inl p.2))]
    rw [show (P p).encard = _ from hSinj.injOn.encard_image, encard_straddle, encard_straddle,
      hd₁, hd₀, hd₁', hd₀', Bool.eq_not.2 hd.symm, Bool.eq_not.2 hd'.symm]
    obtain ⟨hA₁, hB₁⟩ := hS.relAngle_neg_pos hD.1 hO p.2 (hDA p) (hcr p true)
    obtain ⟨hA₀, hB₀⟩ := hS.relAngle_neg_pos hD.1 hO p.2 (hDA p) (hcr p false)
    rcases d₁ <;> rcases d₁' <;> norm_cast <;> simp only [Bool.not_true, Bool.not_false]
    · exact add_comm _ _
    · rw [straddle_count_swap hA₀ hA₁ hB₀ hB₁, add_comm]
    · exact straddle_count_swap hA₁ hA₀ hB₁ hB₀
  have hcast : (m : ℕ∞) = n := by rw [← hm, ← hn, funext hPZ]
  exact_mod_cast hcast

end IsClosedBraidDiagram

end PlaneDiagram

end Diagram
