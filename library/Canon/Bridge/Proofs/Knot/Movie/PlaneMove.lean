import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Movie.DrawnMove
import Canon.Lemmas.Diagram.PresentsTriangle
import Canon.Lemmas.Diagram.PlaneMoveWrithe
import Canon.Lemmas.Diagram.TriangleSigns

/-!
# Moves of plane diagrams as drawn moves

If a moving link of period one has at two times the plane diagrams of one Reidemeister move in a
disc and is at rest over the outside, then it has drawings at these times that differ by a drawn
Reidemeister move over a slightly larger disc.

## Main definitions

* `Canon.CurveFamily.Draws`: a plane diagram of period `2π` of the moving link at a time.
* `Canon.CurveFamily.arcWindow`: an arc, with period one.

## Main results

* `Canon.CurveFamily.hasMoveOver_of_addsKink`, `Canon.CurveFamily.hasMoveOver_of_addsBigon`,
  `Canon.CurveFamily.hasMoveOver_of_slidesTriangle`.
-/

noncomputable section

open Set Function Real
open Diagram (coordPairL planeDet)
open Diagram.PlaneDiagram (OnArc InArc ChangedInDisc AddsKink AddsBigon SlidesTriangle)

namespace Canon.CurveFamily

variable {F : CurveFamily}

/-- The plane diagram `D` is that of the moving link at the time `τ`, read with period `2π`. -/
def Draws (F : CurveFamily) (τ : ℝ) (D : Diagram.PlaneDiagram F.numComponents) : Prop :=
  (∀ i t, F.plane i (τ, t) = coordPairL (D i (2 * π * t))) ∧
    ∀ i j s t, D i (2 * π * s) = D j (2 * π * t) →
      ¬ Diagram.SameParam i j (2 * π * s) (2 * π * t) →
        (D.IsOver i (2 * π * s) ↔ F.height j (τ, t) < F.height i (τ, s))

/-- An arc of period `2π` as a window of period one. -/
def arcWindow {n : ℕ} (i : Fin n) (a b : ℝ) : Fin n × ℝ × ℝ := (i, a / (2 * π), b / (2 * π))

/-- Being in the window of an arc is being on the arc. -/
theorem onWindow_arcWindow_iff {n : ℕ} {i j : Fin n} {a b t : ℝ} :
    OnWindow (arcWindow i a b) (j, t) ↔ OnArc i a b j (2 * π * t) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine and_congr_right fun _ => exists_congr fun k => ?_
  simp only [arcWindow, mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp]
  ring_nf

/-- Sameness of parameters in the two periods. -/
theorem sameParam_iff_two_pi_mul {n : ℕ} {p q : Fin n × ℝ} :
    SameParam p q ↔ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) := by
  rw [Diagram.sameParam_two_pi_mul_iff_add]
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩ <;>
    (push_cast; linarith)

/-- A closed ball of the plane and the round disc of the coordinate pairs. -/
theorem mem_roundDisc_iff {c y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    coordPairL y ∈ roundDisc (coordPairL c) r ↔ y ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hr, Fin.sum_univ_two]
  simp [roundDisc, Real.dist_eq, sq_abs]

variable {σ τ : ℝ} {D D' : Diagram.PlaneDiagram F.numComponents}

/-- The velocity of the projection. -/
theorem Draws.partialParam_eq (hD : F.Draws τ D) (i : Fin F.numComponents) (t : ℝ) :
    partialParam (F.plane i) (τ, t) = (2 * π) • coordPairL (deriv (D i) (2 * π * t)) := by
  refine (F.hasDerivAt_plane i τ t).unique ?_
  rw [funext (hD.1 i)]
  have h : HasDerivAt (fun u => coordPairL (D i u)) (coordPairL (deriv (D i) (2 * π * t)))
      (2 * π * t) :=
    coordPairL.hasFDerivAt.comp_hasDerivAt _
      ((D.contDiff i).differentiable (by simp) _).hasDerivAt
  exact h.scomp t (by simpa using (hasDerivAt_id t).const_mul (2 * π))

/-- The sign of the cross product is that of the determinant of the velocities of the diagram. -/
theorem Draws.cross_pos_iff (hD : F.Draws τ D) (i j : Fin F.numComponents) (u v : ℝ) :
    0 < F.cross τ (i, u / (2 * π)) (j, v / (2 * π)) ↔
      0 < planeDet (deriv (D i) u) (deriv (D j) v) := by
  have hp : (2 * π) ≠ 0 := by positivity
  rw [cross, hD.partialParam_eq, hD.partialParam_eq, Diagram.planeCross_smul_coordPairL,
    mul_div_cancel₀ _ hp, mul_div_cancel₀ _ hp]
  exact mul_pos_iff_of_pos_left (by positivity)

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {ι N : Type*} {i : ι → Fin F.numComponents}
  {a b : ι → ℝ} {C O : Fin F.numComponents → ℝ → Prop}

/-- Diagrams that differ in a disc on disjoint short arcs, with the link at rest outside, give
times that differ over the disc in the windows of the arcs. -/
theorem isChangedOver_of_changedInDisc (hr : 0 ≤ r) (hD : F.Draws σ D) (hD' : F.Draws τ D')
    (h : ChangedInDisc D D' c r C O) (hC : ∀ j u, C j u ↔ ∃ m, OnArc (i m) (a m) (b m) j u)
    (hle : ∀ m, a m ≤ b m) (hlen : ∀ m, b m < a m + 2 * π)
    (hdisj : ∀ m, ∀ m', m ≠ m' → ∀ u ∈ Icc (a m) (b m), ¬ OnArc (i m') (a m') (b m') (i m) u)
    (hrest : ∀ j t, D j (2 * π * t) ∉ Metric.closedBall c r →
      F.height j (τ, t) = F.height j (σ, t)) :
    F.IsChangedOver σ τ (coordPairL c) r fun m => arcWindow (i m) (a m) (b m) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have hmem : ∀ p : Fin F.numComponents × ℝ,
      C p.1 (2 * π * p.2) ↔ ∃ m, OnWindow (arcWindow (i m) (a m) (b m)) p := fun p => by
    rw [hC]
    exact exists_congr fun m => onWindow_arcWindow_iff.symm
  refine ⟨fun m => div_le_div_of_nonneg_right (hle m) hp.le, fun m => ?_, fun m m' p hm hm' => ?_,
    fun p => ?_, fun p => ?_, fun p hp' => ?_, fun p hp' => hrest p.1 p.2 fun hin => ?_⟩
  · show b m / (2 * π) < a m / (2 * π) + 1
    rw [div_add_one hp.ne']
    exact div_lt_div_of_pos_right (hlen m) hp
  · by_contra hne
    obtain ⟨v, hv, hs⟩ := (onWindow_arcWindow_iff.1 hm).exists_sameParam
    obtain ⟨hj, k, hk⟩ := onWindow_arcWindow_iff.1 hm'
    obtain ⟨he, l, hl⟩ := hs
    refine hdisj m m' hne v hv ⟨he.symm.trans hj, k + l, ?_⟩
    push_cast
    rwa [show v + (k + l) * (2 * π) = 2 * π * p.2 + k * (2 * π) by linarith]
  · rw [hD.1, mem_roundDisc_iff hr, h.2.1.1, hmem]
  · rw [hD'.1, mem_roundDisc_iff hr, h.2.2.1, hmem]
  · rw [hD.1, hD'.1, (h.1 _ _ fun hO => ?_).1]
    obtain ⟨m, hm⟩ := (hmem p).1 (h.2.1.closed_of_open hO)
    exact hp' m hm
  · obtain ⟨m, hm⟩ := (hmem p).1 ((h.2.1.1 _ _).1 hin)
    exact hp' m hm

/-- Crossings of a diagram on the arcs, given by their parameters, the upper ones over, list the
crossings in the windows once they are all meetings of the arcs. -/
theorem Draws.isInnerList (hD : F.Draws τ D)
    (h : F.IsChangedOver σ τ (coordPairL c) r fun m => arcWindow (i m) (a m) (b m))
    {arc : N × Bool → ι} {par : N × Bool → ℝ} (hmem : ∀ x, par x ∈ Icc (a (arc x)) (b (arc x)))
    (hmeet : ∀ k, D (i (arc (k, true))) (par (k, true)) = D (i (arc (k, false))) (par (k, false)))
    (hover : ∀ k, D.IsOver (i (arc (k, true))) (par (k, true)))
    (heq : ∀ x y, arc x = arc y → par x = par y → x = y)
    (hcov : ∀ m m', ∀ u ∈ Icc (a m) (b m), ∀ v ∈ Icc (a m') (b m'), D (i m) u = D (i m') v →
      ¬ Diagram.SameParam (i m) (i m') u v → ∃ k β,
        arc (k, β) = m ∧ par (k, β) = u ∧ arc (k, !β) = m' ∧ par (k, !β) = v) :
    F.IsInnerList τ (fun m => arcWindow (i m) (a m) (b m)) arc
      fun x => (i (arc x), par x / (2 * π)) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have h2 : ∀ u, 2 * π * (u / (2 * π)) = u := fun u => mul_div_cancel₀ u hp.ne'
  have hwin : ∀ x, par x / (2 * π) ∈ Icc (a (arc x) / (2 * π)) (b (arc x) / (2 * π)) := fun x =>
    ⟨div_le_div_of_nonneg_right (hmem x).1 hp.le, div_le_div_of_nonneg_right (hmem x).2 hp.le⟩
  have hne : ∀ k, ¬ Diagram.SameParam (i (arc (k, true))) (i (arc (k, false))) (par (k, true))
      (par (k, false)) := fun k hs => by
    have hs' : SameParam ((i (arc (k, true))), par (k, true) / (2 * π))
        (i (arc (k, false)), par (k, false) / (2 * π)) := by
      rw [sameParam_iff_two_pi_mul, h2, h2]
      exact hs
    have harc := h.eq_of_onWindow _ _ _ ((onWindow_of_mem
      (A := arcWindow (i (arc (k, true))) _ _) (hwin (k, true))).congr hs')
      (onWindow_of_mem (A := arcWindow (i (arc (k, false))) _ _) (hwin (k, false)))
    obtain ⟨-, l, hl⟩ := hs'
    have he := eq_of_mem_Icc_of_eq_add_int (h.lt_add_one (arc (k, false)))
      (harc ▸ hwin (k, true)) (hwin (k, false)) hl
    simpa using congrArg Prod.snd (heq _ _ harc ((div_left_inj' hp.ne').1 he))
  have hlt : ∀ k, F.height (i (arc (k, false))) (τ, par (k, false) / (2 * π)) <
      F.height (i (arc (k, true))) (τ, par (k, true) / (2 * π)) := fun k =>
    (hD.2 _ _ _ _ (by rw [h2, h2]; exact hmeet k) (by rw [h2, h2]; exact hne k)).1
      (by rw [h2]; exact hover k)
  refine ⟨fun _ => rfl, hwin, fun k => ?_, hlt,
    fun x y hxy he => heq x y hxy ((div_left_inj' hp.ne').1 he), fun p q m hm hpq hz => ?_⟩
  · rw [hD.1, hD.1, h2, h2, hmeet]
  obtain ⟨m', hm'⟩ : ∃ m', OnWindow (arcWindow (i m') (a m') (b m')) q :=
    (h.mem_right q).1 (hpq.1 ▸ (h.mem_right p).2 ⟨m, hm⟩)
  obtain ⟨u, hu, hsu⟩ := (onWindow_arcWindow_iff.1 hm).exists_sameParam
  obtain ⟨v, hv, hsv⟩ := (onWindow_arcWindow_iff.1 hm').exists_sameParam
  have hpl := hpq.1
  rw [hD.1, hD.1] at hpl
  obtain ⟨k, β, h₁, h₁', h₂, h₂'⟩ := hcov m m' u hu v hv
    ((D.apply_eq_of_sameParam hsu).symm.trans
      ((Diagram.coordPairL_injective hpl).trans (D.apply_eq_of_sameParam hsv)))
    fun hs => hpq.2 (sameParam_iff_two_pi_mul.2 (hsu.trans (hs.trans hsv.symm)))
  have hsp : SameParam (i (arc (k, β)), par (k, β) / (2 * π)) p := by
    rw [sameParam_iff_two_pi_mul, h2, h₁, h₁']
    exact hsu.symm
  have hsq : SameParam (i (arc (k, !β)), par (k, !β) / (2 * π)) q := by
    rw [sameParam_iff_two_pi_mul, h2, h₂, h₂']
    exact hsv.symm
  cases β
  · rw [height_eq_of_sameParam hsp τ, height_eq_of_sameParam hsq τ] at hz
    exact absurd (hlt k) hz.not_gt
  · exact ⟨k, hsp, hsq⟩

variable {hσ : σ ∈ Icc (0 : ℝ) 1} {hτ : τ ∈ Icc (0 : ℝ) 1} (hgσ : (F.link hσ).IsGeneric)
  (hgτ : (F.link hτ).IsGeneric) (hD : F.Draws σ D) (hD' : F.Draws τ D')
  (hrest : ∀ j t, D j (2 * π * t) ∉ Metric.closedBall c r →
    F.height j (τ, t) = F.height j (σ, t))
include hgσ hgτ hD hD' hrest

/-- A kink added to the diagram of a moving link is a first move. -/
theorem hasMoveOver_of_addsKink {i : Fin F.numComponents} {a b s t : ℝ}
    (h : AddsKink D D' c r i a b s t) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    F.HasMoveOver hσ hτ (coordPairL c) r T := by
  classical
  obtain ⟨C, _, S, hS⟩ := hgσ.exists_finite_crossingList
  have hch := isChangedOver_of_changedInDisc (ι := Unit) (i := fun _ => i) (a := fun _ => a)
    (b := fun _ => b) h.radius_pos.le hD hD' h.1
    (fun j u => ⟨fun hu => ⟨(), hu⟩, fun ⟨_, hu⟩ => hu⟩)
    (fun _ => h.left_lt_right.le) (fun _ => h.lt_add_two_pi)
    (fun m m' hne => absurd (Subsingleton.elim m m') hne) hrest
  have hst := h.mem_arcSelfMeet
  have hs : ¬ Diagram.SameParam i i s t := fun e => h.lt.ne
    (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc h.lt_add_two_pi hst.1 hst.2.1 e)
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, if b₀ then D'.IsOver i s else D'.IsOver i t := by
    by_cases e : D'.IsOver i s
    · exact ⟨true, e⟩
    · exact ⟨false, not_not.1 fun e' => e ((D'.isOver_xor h.apply_eq hs).2 e')⟩
  refine hch.hasMoveOver_one hgσ hgτ hS (fun p q hpq m hm => ?_) (T := T)
    (hD'.isInnerList hch (N := Unit) (arc := fun _ => ())
      (par := fun x => if x.2 = b₀ then s else t) (fun x => ?_) (fun k => ?_) (fun k => ?_)
      (fun x y _ he => ?_) fun m m' u hu v hv he hne => ?_)
  · refine h.notMem_crossings_of_mem_closedBall ((h.1.2.1.1 _ _).2 (onWindow_arcWindow_iff.1 hm)) ?_
    have hpl := hpq.1
    rw [hD.1, hD.1] at hpl
    exact D.mem_crossings (Diagram.coordPairL_injective hpl) fun e =>
      hpq.2 (sameParam_iff_two_pi_mul.2 e)
  · show (if x.2 = b₀ then s else t) ∈ Icc a b
    split_ifs
    exacts [hst.1, hst.2.1]
  · cases b₀ <;> simp [h.apply_eq]
  · cases b₀ <;> simpa using hb₀
  · obtain ⟨⟨⟩, β⟩ := x
    obtain ⟨⟨⟩, β'⟩ := y
    cases β <;> cases β' <;> cases b₀ <;> simp [h.lt.ne, h.lt.ne'] at he ⊢
  · have key : ∀ u v, u < v → u ∈ Icc a b → v ∈ Icc a b → D' i u = D' i v → u = s ∧ v = t :=
      fun u v hlt hu hv he => by
        have hm : (u, v) ∈ D'.arcSelfMeet i a b := ⟨hu, hv, hlt, he⟩
        rw [h.2.2] at hm
        exact Prod.ext_iff.1 hm
    rcases lt_or_gt_of_ne fun e : u = v => hne ⟨rfl, 0, by simp [e]⟩ with hlt | hlt
    · obtain ⟨rfl, rfl⟩ := key u v hlt hu hv he
      exact ⟨(), b₀, rfl, if_pos rfl, rfl, if_neg (Bool.not_ne_self _)⟩
    · obtain ⟨rfl, rfl⟩ := key v u hlt hv hu he.symm
      exact ⟨(), !b₀, rfl, if_neg (Bool.not_ne_self _), rfl, if_pos (Bool.not_not _)⟩

/-- A strand pushed over another is a second move. -/
theorem hasMoveOver_of_addsBigon {i j : Fin F.numComponents} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) (T : Set ((ℝ × ℝ) × (ℝ × ℝ))) :
    F.HasMoveOver hσ hτ (coordPairL c) r T := by
  obtain ⟨C, _, S, hS⟩ := hgσ.exists_finite_crossingList
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hch := isChangedOver_of_changedInDisc (ι := Bool) (i := fun m => bif m then i else j)
    (a := fun m => bif m then a else a') (b := fun m => bif m then b else b') h.radius_pos.le hD hD'
    h.1 (fun k u => by simp [Bool.exists_bool, or_comm])
    (fun m => by cases m; exacts [hp.2.1.1.trans hp.2.1.2, hp.1.1.trans hp.1.2])
    (fun m => by cases m; exacts [h.lt_add_two_pi', h.lt_add_two_pi])
    (fun m m' hne u hu hu' => by
      obtain ⟨he, k, hk⟩ := hu'
      cases m <;> cases m' <;> try exact hne rfl
      · exact h.not_sameParam hk hu ⟨he.symm, k, by ring⟩
      · exact h.not_sameParam hu hk ⟨he, -k, by push_cast; ring⟩) hrest
  have hR := hD'.isInnerList hch (N := Bool) (arc := Prod.snd)
    (par := fun x => bif x.1 then (bif x.2 then q.1 else q.2) else (bif x.2 then p.1 else p.2))
    (fun x => by
      obtain ⟨_ | _, _ | _⟩ := x
      exacts [hp.2.1, hp.1, hq.2.1, hq.1])
    (fun k => by cases k; exacts [hp.2.2, hq.2.2])
    (fun k => by cases k; exacts [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2])
    (fun x y hxy he => by
      obtain ⟨_ | _, _ | _⟩ := x <;> obtain ⟨_ | _, _ | _⟩ := y <;>
        simp [h.fst_lt.ne, h.fst_lt.ne', h.snd_ne, h.snd_ne.symm] at hxy he ⊢)
    (fun m m' u hu v hv he hne => by
      have hself : ∀ {k : Fin F.numComponents} {x y u v : ℝ}, D'.arcSelfMeet k x y = ∅ →
          u ∈ Icc x y → v ∈ Icc x y → D' k u = D' k v → u = v := fun h0 hu hv he =>
        by_contra fun e => Diagram.PlaneDiagram.SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty
          h0 hu hv e he
      cases m <;> cases m'
      · exact absurd ⟨rfl, 0, by simp [hself h.2.2.2.2.2.1 hu hv he]⟩ hne
      · have hm : (v, u) ∈ D'.arcMeet i a b j a' b' := ⟨hv, hu, he.symm⟩
        rw [h.2.2.2.2.2.2.1] at hm
        rcases hm with rfl | rfl
        exacts [⟨false, false, rfl, rfl, rfl, rfl⟩, ⟨true, false, rfl, rfl, rfl, rfl⟩]
      · have hm : (u, v) ∈ D'.arcMeet i a b j a' b' := ⟨hu, hv, he⟩
        rw [h.2.2.2.2.2.2.1] at hm
        rcases hm with rfl | rfl
        exacts [⟨false, true, rfl, rfl, rfl, rfl⟩, ⟨true, true, rfl, rfl, rfl, rfl⟩]
      · exact absurd ⟨rfl, 0, by simp [hself h.2.2.2.2.1 hu hv he]⟩ hne)
  refine hch.hasMoveOver_two hgσ hgτ hS (T := T) (fun x y hxy m hm => ?_) hR
    (div_lt_div_of_pos_right h.fst_lt (by positivity)) fun hiff => ?_
  · refine h.notMem_crossings_of_mem_closedBall ((h.1.2.1.1 x.1 (2 * π * x.2)).2 ?_) ?_
    · cases m
      exacts [.inr (onWindow_arcWindow_iff.1 hm), .inl (onWindow_arcWindow_iff.1 hm)]
    have hpl := hxy.1
    rw [hD.1, hD.1] at hpl
    exact D.mem_crossings (Diagram.coordPairL_injective hpl) fun e =>
      hxy.2 (sameParam_iff_two_pi_mul.2 e)
  · simp only [cond_true, cond_false, hD'.cross_pos_iff, h.planeDet_pos_iff_neg] at hiff
    rcases lt_or_gt_of_ne (D'.planeDet_deriv_ne_zero hq.2.2 (h.not_sameParam hq.1 hq.2.1)) with
      e | e
    · exact (hiff.1 e).not_gt e
    · exact e.not_gt (hiff.2 e)

/-- A strand moved across a crossing is a third move. -/
theorem hasMoveOver_of_slidesTriangle {i j k : Fin F.numComponents} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    F.HasMoveOver hσ hτ (coordPairL c) r
      {(coordPairL (D i x.1), coordPairL (D' i x'.1)),
        (coordPairL (D i y.1), coordPairL (D' i y'.1)),
        (coordPairL (D j z.1), coordPairL (D' j z'.1))} := by
  obtain ⟨C, _, S, hS⟩ := hgσ.exists_finite_crossingList
  have ht := h.2.1
  have hx := ht.mem_top_middle
  have hy := ht.mem_top_bottom
  obtain ⟨hi, hj, hk⟩ := h.not_onArc
  have hch := isChangedOver_of_changedInDisc (ι := Fin 3) (i := ![i, j, k]) (a := ![a, a', a''])
    (b := ![b, b', b'']) h.radius_pos.le hD hD' h.changedInDisc
    (fun l u => by simp [Fin.exists_fin_succ])
    (fun m => by fin_cases m; exacts [hx.1.1.trans hx.1.2, hx.2.1.1.trans hx.2.1.2,
      hy.2.1.1.trans hy.2.1.2])
    (fun m => by fin_cases m; exacts [h.top_lt_add_two_pi, h.middle_lt_add_two_pi,
      h.bottom_lt_add_two_pi])
    (fun m m' hne u hu => by
      fin_cases m <;> fin_cases m' <;> try exact absurd rfl hne
      exacts [(hi u hu).1, (hi u hu).2, (hj u hu).1, (hj u hu).2, (hk u hu).1, (hk u hu).2]) hrest
  have key : ∀ {E : Diagram.PlaneDiagram F.numComponents} {ρ ρ' : ℝ} {u v w : ℝ × ℝ}, F.Draws ρ E →
      F.IsChangedOver ρ' ρ (coordPairL c) r
        (fun m => arcWindow (![i, j, k] m) (![a, a', a''] m) (![b, b', b''] m)) →
      E.IsTriangle c r i j k a b a' b' a'' b'' u v w → u.1 ≠ v.1 → u.2 ≠ w.1 → v.2 ≠ w.2 →
      F.IsInnerList ρ (fun m => arcWindow (![i, j, k] m) (![a, a', a''] m) (![b, b', b''] m))
        triangleArc fun x => (![i, j, k] (triangleArc x),
          (if x.2 then ![u.1, v.1, w.1] x.1 else ![u.2, v.2, w.2] x.1) / (2 * π)) := by
    intro E ρ ρ' u v w hE hch ht hne₁ hne₂ hne₃
    have hu := ht.mem_top_middle
    have hv := ht.mem_top_bottom
    have hw := ht.mem_middle_bottom
    refine hE.isInnerList hch (fun x => ?_) (fun l => ?_) (fun l => ?_) (fun x y hxy he => ?_)
      fun m m' s hs t ht' he hne => ?_
    · obtain ⟨l, β⟩ := x
      fin_cases l <;> cases β
      exacts [hu.2.1, hu.1, hv.2.1, hv.1, hw.2.1, hw.1]
    · fin_cases l
      exacts [hu.2.2, hv.2.2, hw.2.2]
    · fin_cases l
      exacts [ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2]
    · obtain ⟨l, β⟩ := x
      obtain ⟨l', β'⟩ := y
      fin_cases l <;> cases β <;> fin_cases l' <;> cases β' <;>
        simp [triangleArc, hne₁, hne₁.symm, hne₂, hne₂.symm, hne₃, hne₃.symm] at hxy he ⊢
    · have hself : ∀ {l : Fin F.numComponents} {x y s t : ℝ}, E.arcSelfMeet l x y = ∅ →
          s ∈ Icc x y → t ∈ Icc x y → E l s = E l t → s = t := fun h0 hs ht he =>
        by_contra fun e => Diagram.PlaneDiagram.SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty
          h0 hs ht e he
      have hone : ∀ {l l' : Fin F.numComponents} {x y x' y' : ℝ} {e : ℝ × ℝ} {s t : ℝ},
          E.arcMeet l x y l' x' y' = {e} → s ∈ Icc x y → t ∈ Icc x' y' → E l s = E l' t →
            e.1 = s ∧ e.2 = t := fun {l l' x y x' y' e s t} h0 hs ht he => by
        have hm : (s, t) ∈ E.arcMeet l x y l' x' y' := ⟨hs, ht, he⟩
        rw [h0] at hm
        rw [← (hm : (s, t) = e)]
        exact ⟨rfl, rfl⟩
      fin_cases m <;> fin_cases m'
      · exact absurd ⟨rfl, 0, by simp [hself ht.2.1 hs ht' he]⟩ hne
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.1 hs ht' he
        exact ⟨0, true, rfl, h₁, rfl, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.2.1 hs ht' he
        exact ⟨1, true, rfl, h₁, rfl, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.1 ht' hs he.symm
        exact ⟨0, false, rfl, h₂, rfl, h₁⟩
      · exact absurd ⟨rfl, 0, by simp [hself ht.2.2.1 hs ht' he]⟩ hne
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.2.2.1 hs ht' he
        exact ⟨2, true, rfl, h₁, rfl, h₂⟩
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.2.1 ht' hs he.symm
        exact ⟨1, false, rfl, h₂, rfl, h₁⟩
      · obtain ⟨h₁, h₂⟩ := hone ht.2.2.2.2.2.2.1 ht' hs he.symm
        exact ⟨2, false, rfl, h₂, rfl, h₁⟩
      · exact absurd ⟨rfl, 0, by simp [hself ht.2.2.2.1 hs ht' he]⟩ hne
  have h' := h.reverse
  obtain ⟨hpx, hpy, hpz⟩ := h.planeDet_pos_iff
  have key' : ∀ {A B C d₁ d₂ d₃ : Prop}, (((A ↔ B) ↔ d₁) ↔ ((A ↔ C) ↔ d₂)) →
      (((A ↔ C) ↔ d₂) ↔ ((B ↔ C) ↔ d₃)) →
      (B ↔ ((A ↔ d₂) ↔ d₃)) ∧ (C ↔ (A ↔ (d₁ ↔ d₃))) := by grind
  obtain ⟨hM, hB⟩ := key' h.turns.1 h.turns.2
  have hlt : ∀ u v : ℝ, u / (2 * π) < v / (2 * π) ↔ u < v := fun u v =>
    div_lt_div_iff_of_pos_right (by positivity)
  refine hch.hasMoveOver_three hgσ hgτ hS
    (key hD hch.symm ht h.top_ne h.middle_ne h.bottom_ne)
    (key hD' hch h.2.2.1 h'.top_ne h'.middle_ne h'.bottom_ne) (fun w => ?_)
    (p := ![decide (0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)),
      decide (0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)),
      decide (0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2))])
    (fun l => by rw [decide_eq_decide.2 (hD.cross_pos_iff ..)]; fin_cases l <;> rfl) (fun l => ?_)
    ?_ ?_ fun l => ?_
  · have hord₁ := h.2.2.2.1
    have hord₂ := h.2.2.2.2.1
    have hord₃ := h.2.2.2.2.2
    obtain ⟨l, β⟩ := w
    fin_cases l <;> cases β <;>
      simp only [LinkDiagram.triangleVisits, hlt, Equiv.Perm.mul_apply] <;>
      simp [Equiv.swap_apply_def] <;> grind
  · rw [decide_eq_decide.2 (hD'.cross_pos_iff ..)]
    fin_cases l
    exacts [(decide_eq_decide.2 hpx).symm, (decide_eq_decide.2 hpy).symm,
      (decide_eq_decide.2 hpz).symm]
  · simp [hlt, hM]
  · simp [hlt, hB]
  · rw [hD.1, hD'.1, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
    fin_cases l <;> simp [triangleArc]

end Canon.CurveFamily
