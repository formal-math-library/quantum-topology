/-
The code of a plane diagram with a saddle disc satisfies Euler's formula.
-/
import Canon.Lemmas.Diagram.Raw.SaddleFlows
import Canon.Lemmas.Diagram.Raw.Bridge
import Canon.Lemmas.Diagram.RightBridge
import Canon.Lemmas.Diagram.SaddleMarking

/-!
# The code of a saddle disc is planar

Let a plane diagram `D` consist, in a round disc, of two arcs without crossings, and let the
darts of `N` crossings be placed on `D` as for a code with a crossing `c` at the disc: the
darts at the other crossings at the crossings of `D`, the four darts at `c` at the four points
where `D` meets the boundary circle, the arcs `E` along the pieces of the curves off the disc.
If the two arcs of `D` in the disc join the darts `0`, `3` and `2`, `1` of `c`, and a straight
segment joins the two arcs on their right, then `E` satisfies Euler's formula for the sphere
(`Diagram.faceCount_eq_of_saddleMarking`).

The proof smooths the crossing `c`: the arcs of `E` that end at `c` are joined through the disc,
which gives a raw code of `D` itself, marked on `D`.  On it every flow has a face potential with
the same value on the right of the two arcs in the disc, because of the segment
(`Diagram.RawPD.IsMarking.exists_flow_potential_of_segment`), and this is what the arcs `E` need
(`Diagram.faceCount_eq_of_smoothed_saddle`).
-/

open Metric Set

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Let `a`, `b` and `a'`, `b'` be two pairs of partners of a second pairing `S`, four different
points.  After both pairs are cut out of the pairing `e`, a point `d` outside the pairs whose
partner lay in the pairs, while the point reached from there along `S` and `e` lies outside the
pairs, is joined to that point. -/
theorem detach_detach_eq_of_apply_notMem {S : α → α} (he : Function.Involutive e)
    (hne : ∀ x, e x ≠ x) (hS : Function.Involutive S) {a b a' b' d : α} (hSa : S a = b)
    (hSa' : S a' = b') (hab : a ≠ b) (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a')
    (hbb' : b ≠ b') (ha'b' : a' ≠ b') (hda : d ≠ a) (hdb : d ≠ b) (hda' : d ≠ a') (hdb' : d ≠ b')
    (h1 : e d = a ∨ e d = b ∨ e d = a' ∨ e d = b')
    (h2a : e (S (e d)) ≠ a) (h2b : e (S (e d)) ≠ b) (h2a' : e (S (e d)) ≠ a')
    (h2b' : e (S (e d)) ≠ b') :
    detach (detach e a b) a' b' d = e (S (e d)) := by
  have hSb' : S b' = a' := by rw [← hSa', hS]
  have he1 := detach_involutive he a b
  have hne1 := detach_ne hne a b
  have hA : (e d = a ∨ e d = b) → detach (detach e a b) a' b' d = e (S (e d)) := by
    intro h
    have e1d : detach e a b d = e (S (e d)) := detach_of_apply_eq he hne hS hab hSa h
    rw [detach_of_apply_ne he1 hda' hdb' (by rw [e1d]; exact h2a') (by rw [e1d]; exact h2b'),
      e1d]
  have hB : (e d = a' ∨ e d = b') → detach (detach e a b) a' b' d = e (S (e d)) := by
    intro h
    have hpa : e d ≠ a ∧ e d ≠ b := by
      rcases h with h | h
      · exact ⟨fun h' => haa' (h'.symm.trans h), fun h' => hba' (h'.symm.trans h)⟩
      · exact ⟨fun h' => hab' (h'.symm.trans h), fun h' => hbb' (h'.symm.trans h)⟩
    have e1d : detach e a b d = e d := detach_of_apply_ne he hda hdb hpa.1 hpa.2
    rw [detach_of_apply_eq he1 hne1 hS ha'b' hSa'
      (h.imp (fun h => e1d.trans h) fun h => e1d.trans h), e1d]
    have hSp : S (e d) ≠ a ∧ S (e d) ≠ b := by
      rcases h with h | h
      · rw [h, hSa']
        exact ⟨hab'.symm, hbb'.symm⟩
      · rw [h, hSb']
        exact ⟨haa'.symm, hba'.symm⟩
    exact detach_of_apply_ne he hSp.1 hSp.2 h2a h2b
  rcases h1 with h | h | h | h
  · exact hA (Or.inl h)
  · exact hA (Or.inr h)
  · exact hB (Or.inl h)
  · exact hB (Or.inr h)

end Detach

variable {N k : ℕ}

/-- **The code of a saddle disc is planar.**  Let `E` pair the darts of `N` crossings, and let
the darts be placed on the plane diagram `D` by `comp` and `par`, with directions `out`, as for a
code with the crossing `c` at the closed disc of radius `r` about `x`: the darts at the crossings
other than `c` sit at the crossings of `D`, two opposite darts at one parameter point, the four
darts in counterclockwise order; no crossing of `D` lies in the closed disc, where the four
darts at `c` sit, the curves entering at the darts `0`, `2` and leaving at `1`, `3`; and from
every dart at which it leaves, a curve runs to the other end of the arc of `E` without meeting a
crossing.  Let `D` run through the open disc from the dart `0` of `c` to the dart `3` and from
the dart `2` to the dart `1`, and let a straight segment join these two arcs on their right.
Then `E` satisfies Euler's formula for the sphere. -/
theorem faceCount_eq_of_saddleMarking (E : Fin N × ZMod 4 → Fin N × ZMod 4)
    (hE : ∀ d, E (E d) = d) (hne : ∀ d, E d ≠ d) (c : Fin N)
    (out : Fin N × ZMod 4 → Bool) (D : PlaneDiagram k) (x : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (comp : Fin N × ZMod 4 → Fin k) (par : Fin N × ZMod 4 → ℝ)
    (out_edge : ∀ d, out (E d) = !out d)
    (out_opp : ∀ d : Fin N × ZMod 4, d.1 ≠ c → out (d.1, d.2 + 2) = !out d)
    (out_saddle : ∀ j, out (c, j) = decide (j = 1 ∨ j = 3))
    (opp : ∀ d : Fin N × ZMod 4, d.1 ≠ c →
      comp (d.1, d.2 + 2) = comp d ∧ par (d.1, d.2 + 2) = par d)
    (point : ∀ c', c' ≠ c → D (comp (c', 0)) (par (c', 0)) = D (comp (c', 1)) (par (c', 1)) ∧
      ¬ SameParam (comp (c', 0)) (comp (c', 1)) (par (c', 0)) (par (c', 1)))
    (hand : ∀ c', c' ≠ c → (out (c', 0) = out (c', 1) ↔
      0 < planeDet (deriv (D (comp (c', 0))) (par (c', 0)))
        (deriv (D (comp (c', 1))) (par (c', 1)))))
    (bij : BijOn (fun c' => D (comp (c', 0)) (par (c', 0))) {c' | c' ≠ c} D.crossings)
    (free : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (mem : ∀ j, D (comp (c, j)) (par (c, j)) ∈ closedBall x r)
    (run : ∀ d, out d = true → ∃ δ > 0,
      SameParam (comp (E d)) (comp d) (par (E d)) (par d + δ) ∧
        ∀ θ ∈ Ioo 0 δ, D (comp d) (par d + θ) ∉ D.crossings)
    (arc0 : ∃ l > 0, SameParam (comp (c, 3)) (comp (c, 0)) (par (c, 3)) (par (c, 0) + l) ∧
      ∀ θ ∈ Ioo 0 l, D (comp (c, 0)) (par (c, 0) + θ) ∈ ball x r)
    (arc2 : ∃ l > 0, SameParam (comp (c, 1)) (comp (c, 2)) (par (c, 1)) (par (c, 2) + l) ∧
      ∀ θ ∈ Ioo 0 l, D (comp (c, 2)) (par (c, 2) + θ) ∈ ball x r)
    (bridge : D.HasRightBridgeIn x r (D (comp (c, 0)) (par (c, 0)))
      (D (comp (c, 2)) (par (c, 2)))) :
    faceCount E hE = N + 2 * pieceCount E := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.pos; omega⟩
  classical
  -- the four darts at `c` and the pairing of the smoothing
  have dne : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : Fin (n + 1) × ZMod 4) ≠ (c, j) :=
    fun hij h' => hij (congrArg Prod.snd h')
  have n03 : (0 : ZMod 4) ≠ 3 := by decide
  have n02 : (0 : ZMod 4) ≠ 2 := by decide
  have n01 : (0 : ZMod 4) ≠ 1 := by decide
  have n32 : (3 : ZMod 4) ≠ 2 := by decide
  have n31 : (3 : ZMod 4) ≠ 1 := by decide
  have n21 : (2 : ZMod 4) ≠ 1 := by decide
  obtain ⟨S, hSdef⟩ : ∃ S : Fin (n + 1) × ZMod 4 → Fin (n + 1) × ZMod 4,
      ∀ d, S d = (d.1, 3 - d.2) := ⟨_, fun _ => rfl⟩
  have hS : Function.Involutive S := fun d => by
    rw [hSdef, hSdef]
    simp
  have hSne : ∀ d, S d ≠ d := by
    intro d h
    rw [hSdef] at h
    have h1 : ∀ j : ZMod 4, 3 - j ≠ j := by decide
    exact h1 d.2 (congrArg Prod.snd h)
  have hS0 : S (c, 0) = (c, 3) := by rw [hSdef]; rfl
  have hS2 : S (c, 2) = (c, 1) := by rw [hSdef]; rfl
  have hSfst : ∀ d, (S d).1 = d.1 := fun d => by rw [hSdef]
  have hT : ∀ y : Fin (n + 1) × ZMod 4, y.1 = c →
      y = (c, 0) ∨ y = (c, 3) ∨ y = (c, 2) ∨ y = (c, 1) := by
    rintro ⟨c', j⟩ h
    obtain rfl : c' = c := h
    have hj : j = 0 ∨ j = 3 ∨ j = 2 ∨ j = 1 := by
      revert j
      decide
    rcases hj with rfl | rfl | rfl | rfl <;> simp
  have hT' : ∀ y : Fin (n + 1) × ZMod 4,
      (y = (c, 0) ∨ y = (c, 3) ∨ y = (c, 2) ∨ y = (c, 1)) → y.1 = c := by
    rintro y (rfl | rfl | rfl | rfl) <;> rfl
  obtain ⟨E', hE'def⟩ : ∃ E' : Fin (n + 1) × ZMod 4 → Fin (n + 1) × ZMod 4,
      E' = detach (detach E (c, 0) (c, 3)) (c, 2) (c, 1) := ⟨_, rfl⟩
  have hE'inv : ∀ d, E' (E' d) = d := by
    rw [hE'def]
    exact detach_involutive (detach_involutive hE _ _) _ _
  have hE'ne : ∀ d, E' d ≠ d := by
    rw [hE'def]
    exact detach_ne (detach_ne hne _ _) _ _
  have hE'fst : ∀ d : Fin (n + 1) × ZMod 4, d.1 ≠ c → (E' d).1 ≠ c := by
    intro d hd h
    have h1 := detach_detach_mem hE hne (dne n03) (dne n21) (dne n02) (dne n01) (dne n32)
      (dne n31) (x := d) (by rw [← hE'def]; exact hT _ h)
    exact hd (hT' d h1)
  -- the arc of the smoothing that starts at a dart off `c`
  have hcases : ∀ d : Fin (n + 1) × ZMod 4, d.1 ≠ c → ((E d).1 ≠ c ∧ E' d = E d) ∨
      ((E d).1 = c ∧ (E (S (E d))).1 ≠ c ∧ E' d = E (S (E d))) ∨
      ((E d).1 = c ∧ (E (S (E d))).1 = c ∧ E' d = E (S (E (S (E d))))) := by
    intro d hd
    have hd0 : d ≠ (c, 0) := fun h => hd (by rw [h])
    have hd3 : d ≠ (c, 3) := fun h => hd (by rw [h])
    have hd2 : d ≠ (c, 2) := fun h => hd (by rw [h])
    have hd1 : d ≠ (c, 1) := fun h => hd (by rw [h])
    by_cases h1 : (E d).1 = c
    · by_cases h2 : (E (S (E d))).1 = c
      · refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
        rw [hE'def]
        exact detach_detach_eq_of_apply_mem hE hne hS hSne hS0 hS2 (dne n03) (dne n02) (dne n01)
          (dne n32) (dne n31) (dne n21) hd0 hd3 hd2 hd1 (hT _ h1) (hT _ h2)
      · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
        rw [hE'def]
        exact detach_detach_eq_of_apply_notMem hE hne hS hS0 hS2 (dne n03) (dne n02) (dne n01)
          (dne n32) (dne n31) (dne n21) hd0 hd3 hd2 hd1 (hT _ h1) (fun h => h2 (by rw [h]))
          (fun h => h2 (by rw [h])) (fun h => h2 (by rw [h])) (fun h => h2 (by rw [h]))
    · refine Or.inl ⟨h1, ?_⟩
      have e1 : detach E (c, 0) (c, 3) d = E d :=
        detach_of_apply_ne hE hd0 hd3 (fun h => h1 (by rw [h])) (fun h => h1 (by rw [h]))
      rw [hE'def, detach_of_apply_ne (detach_involutive hE _ _) hd2 hd1
        (by rw [e1]; exact fun h => h1 (by rw [h])) (by rw [e1]; exact fun h => h1 (by rw [h])),
        e1]
  -- the directions
  have hout_S : ∀ y : Fin (n + 1) × ZMod 4, y.1 = c → out (S y) = !out y := by
    rintro ⟨c', j⟩ h
    obtain rfl : c' = c := h
    have key : ∀ i : ZMod 4, decide (3 - i = 1 ∨ 3 - i = 3) = !decide (i = 1 ∨ i = 3) := by
      decide
    rw [hSdef, out_saddle, out_saddle]
    exact key j
  have hout_E' : ∀ d : Fin (n + 1) × ZMod 4, d.1 ≠ c → out (E' d) = !out d := by
    intro d hd
    rcases hcases d hd with ⟨-, h⟩ | ⟨h1, -, h⟩ | ⟨h1, h2, h⟩
    · rw [h, out_edge]
    · rw [h, out_edge, hout_S _ h1, out_edge, Bool.not_not]
    · rw [h, out_edge, hout_S _ h2, out_edge, hout_S _ h1, out_edge, Bool.not_not, Bool.not_not]
  -- the runs of the curves along the arcs of the smoothing
  have hrunE : ∀ d, out d = true → D.RunsTo (comp d) (par d) (comp (E d)) (par (E d)) :=
    fun d hd => run d hd
  have hncr : ∀ y : Fin (n + 1) × ZMod 4, y.1 = c → D (comp y) (par y) ∉ D.crossings := by
    rintro ⟨c', j⟩ h
    obtain rfl : c' = c := h
    exact fun hc => free _ hc (mem j)
  have harc : ∀ y : Fin (n + 1) × ZMod 4, y.1 = c → out y = false →
      D.RunsTo (comp y) (par y) (comp (S y)) (par (S y)) := by
    intro y hy ho
    have hy' : y = (c, 0) ∨ y = (c, 2) := by
      rcases hT y hy with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [out_saddle] at ho
        exact absurd ho (by decide)
      · exact Or.inr rfl
      · rw [out_saddle] at ho
        exact absurd ho (by decide)
    rcases hy' with rfl | rfl
    · obtain ⟨l, hl, hsp, hb⟩ := arc0
      rw [hS0]
      exact ⟨l, hl, hsp, fun θ hθ hc => free _ hc (ball_subset_closedBall (hb θ hθ))⟩
    · obtain ⟨l, hl, hsp, hb⟩ := arc2
      rw [hS2]
      exact ⟨l, hl, hsp, fun θ hθ hc => free _ hc (ball_subset_closedBall (hb θ hθ))⟩
  have hstep : ∀ y : Fin (n + 1) × ZMod 4, y.1 = c → out y = false →
      D.RunsTo (comp y) (par y) (comp (E (S y))) (par (E (S y))) := by
    intro y hy ho
    have h1 : out (S y) = true := by
      rw [hout_S y hy, ho]
      rfl
    exact (harc y hy ho).trans (hncr (S y) ((hSfst y).trans hy)) (hrunE (S y) h1)
  have hruns : ∀ d : Fin (n + 1) × ZMod 4, d.1 ≠ c → out d = true →
      D.RunsTo (comp d) (par d) (comp (E' d)) (par (E' d)) := by
    intro d hd ho
    have ho1 : out (E d) = false := by
      rw [out_edge, ho]
      rfl
    rcases hcases d hd with ⟨-, h⟩ | ⟨h1, -, h⟩ | ⟨h1, h2, h⟩
    · rw [h]
      exact hrunE d ho
    · rw [h]
      exact (hrunE d ho).trans (hncr _ h1) (hstep _ h1 ho1)
    · rw [h]
      have ho2 : out (E (S (E d))) = false := by
        rw [out_edge, hout_S _ h1, ho1]
        rfl
      exact ((hrunE d ho).trans (hncr _ h1) (hstep _ h1 ho1)).trans (hncr _ h2)
        (hstep _ h2 ho2)
  -- the smoothed code, on the crossings other than `c`
  obtain ⟨lift, hlift⟩ : ∃ lift : Fin n × ZMod 4 → Fin (n + 1) × ZMod 4,
      ∀ u, lift u = (c.succAbove u.1, u.2) := ⟨_, fun _ => rfl⟩
  have hlift_fst : ∀ u, (lift u).1 ≠ c := fun u => by
    rw [hlift]
    exact Fin.succAbove_ne c u.1
  have hlift_inj : Function.Injective lift := by
    intro u v h
    rw [hlift, hlift] at h
    have h' := Prod.mk.inj h
    exact Prod.ext (Fin.succAbove_right_injective h'.1) h'.2
  have hlift_surj : ∀ d : Fin (n + 1) × ZMod 4, d.1 ≠ c → ∃ u, lift u = d := by
    intro d hd
    obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hd
    exact ⟨(u, d.2), by rw [hlift]; exact Prod.ext hu rfl⟩
  choose e he using fun u => hlift_surj (E' (lift u)) (hE'fst _ (hlift_fst u))
  have he_e : ∀ u, e (e u) = u := fun u => hlift_inj (by rw [he, he, hE'inv])
  have he_ne : ∀ u, e u ≠ u := fun u h => hE'ne (lift u) (by rw [← he, h])
  obtain ⟨ov, hov⟩ : ∃ ov : Fin n → Bool,
      ∀ c', ov c' = true ↔ D.IsOver (comp (lift (c', 1))) (par (lift (c', 1))) :=
    ⟨fun c' => decide (D.IsOver (comp (lift (c', 1))) (par (lift (c', 1)))),
      fun c' => decide_eq_true_iff⟩
  let R : RawPD := ⟨n, e, he_e, he_ne, PD.overOfOdd ov, PD.overOfOdd_rot ov,
    Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings}⟩
  let o : R.Orientation :=
    { out := fun u => out (lift u)
      out_edge := fun u => by
        show out (lift (e u)) = !out (lift u)
        rw [he]
        exact hout_E' _ (hlift_fst u)
      out_opp := fun u => by
        have e1 : lift (R.opp u) = ((lift u).1, (lift u).2 + 2) := by
          rw [hlift, hlift]
          rfl
        rw [e1]
        exact out_opp (lift u) (hlift_fst u)
      loopDir := fun _ => false }
  have hM : R.IsMarking o D (fun u => comp (lift u)) (fun u => par (lift u)) := by
    refine ⟨fun u => ?_, fun c' => ?_, fun c' => ?_, fun c' => ?_, ?_, fun u hu => ?_, rfl⟩
    · have e1 : lift (R.opp u) = ((lift u).1, (lift u).2 + 2) := by
        rw [hlift, hlift]
        rfl
      show comp (lift (R.opp u)) = comp (lift u) ∧ par (lift (R.opp u)) = par (lift u)
      rw [e1]
      exact opp (lift u) (hlift_fst u)
    · have h := point (c.succAbove c') (Fin.succAbove_ne c c')
      simp only [hlift]
      exact h
    · have h1 : R.oddOver c' = ov c' := by
        show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == ov c') = ov c'
        cases ov c' <;> decide
      rw [h1]
      exact hov c'
    · have h := hand (c.succAbove c') (Fin.succAbove_ne c c')
      show out (lift (c', 0)) = out (lift (c', 1)) ↔ _
      simp only [hlift]
      exact h
    · refine ⟨fun c' _ => ?_, fun c₁ _ c₂ _ h => ?_, fun p hp => ?_⟩
      · simp only [hlift]
        exact bij.mapsTo (Fin.succAbove_ne c c')
      · simp only [hlift] at h
        exact Fin.succAbove_right_injective
          (bij.injOn (Fin.succAbove_ne c c₁) (Fin.succAbove_ne c c₂) h)
      · obtain ⟨c₁, hc₁, rfl⟩ := bij.surjOn hp
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hc₁
        exact ⟨u, mem_univ _, by simp only [hlift]⟩
    · have h := hruns (lift u) (hlift_fst u) hu
      rw [← he] at h
      exact h
  -- the two arcs in the disc lie on one face of the smoothed code
  have he0 : E (c, 0) ≠ (c, 2) := by
    intro h
    have h1 := out_edge (c, 0)
    rw [h, out_saddle, out_saddle] at h1
    exact absurd h1 (by decide)
  refine faceCount_eq_of_smoothed_saddle E hE hne c he0 e c.succAbove
    Fin.succAbove_right_injective (Fin.succAbove_ne c) (fun c' hc' => Fin.exists_succAbove_eq hc')
    (fun u => ?_) (fun z₀ hz₀ hc₀ => ?_)
  · have h := he u
    rw [hlift, hlift, hE'def] at h
    exact h
  · by_cases hex : ∃ uA uB, lift uA = E (c, 0) ∧ lift uB = E (c, 2)
    · obtain ⟨uA, uB, hA, hB⟩ := hex
      have hoA : out (lift uA) = true := by
        rw [hA, out_edge, out_saddle]
        decide
      have hoB : out (lift uB) = true := by
        rw [hB, out_edge, out_saddle]
        decide
      obtain ⟨δA, hδA, hspA, hfrA⟩ := run (lift uA) hoA
      obtain ⟨δB, hδB, hspB, hfrB⟩ := run (lift uB) hoB
      have hEA : E (lift uA) = (c, 0) := by rw [hA, hE]
      have hEB : E (lift uB) = (c, 2) := by rw [hB, hE]
      have hsA : D (comp (lift uA)) (par (lift uA) + δA) = D (comp (c, 0)) (par (c, 0)) := by
        have h := D.apply_eq_of_sameParam hspA
        rw [hEA] at h
        exact h.symm
      have hsB : D (comp (lift uB)) (par (lift uB) + δB) = D (comp (c, 2)) (par (c, 2)) := by
        have h := D.apply_eq_of_sameParam hspB
        rw [hEB] at h
        exact h.symm
      obtain ⟨t, t', ht, ht', hfree, hfree', hseg, hw, hw'⟩ :=
        bridge.exists_runs free (mem 0) (mem 2) hδA hδB hsA hsB hfrA hfrB
      obtain ⟨g, hg1, hg2, hg3⟩ := hM.exists_flow_potential_of_segment (d := uA) (d' := uB)
        hoA hoB ht ht' hfree hfree' hseg hw hw' z₀ hz₀ hc₀
      refine ⟨g, hg1, hg2, fun xA xB hxA hxB => ?_⟩
      have e1 : xA = uA := hlift_inj (by rw [hlift, hxA, hA])
      have e2 : xB = uB := hlift_inj (by rw [hlift, hxB, hB])
      rw [e1, e2]
      exact hg3
    · obtain ⟨g, hg1, hg2⟩ := hM.isPlanar.exists_flow_potential z₀ hz₀ hc₀
      exact ⟨g, hg1, hg2, fun xA xB hxA hxB =>
        absurd ⟨xA, xB, by rw [hlift]; exact hxA, by rw [hlift]; exact hxB⟩ hex⟩

end Diagram
