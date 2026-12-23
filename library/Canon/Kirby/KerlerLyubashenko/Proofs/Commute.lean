/-
Diagrams beside each other commute.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.CupMoves
import Canon.Kirby.KerlerLyubashenko.Proofs.Passing

/-!
# Diagrams beside each other

Two pieces with a gap between them act alike in either order.  For two minima on one loop one of
them is carried to the other across the strands between them, and turned round if the loop is
crossed.  Hence two diagrams beside each other act alike in either order.

## Main results

* `Kirby.KL.sim_cup_cup`: two minima commute.
* `Kirby.KL.sim_exchange_op`: two remote pieces commute.
* `Kirby.KL.sim_exchange`: two diagrams beside each other commute.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

theorem not_loop_of_not_cup {x y : Op} {m : ℕ → ℕ}
    (h : (∀ i, x ≠ .cup i) ∨ ∀ k, y ≠ .cup k) : ¬ Loop x y m := by
  cases x <;> cases y <;> simp_all [Loop]

theorem Op.at'_at' (y : Op) (p q : ℕ) : (y.at' p).at' q = y.at' q := by cases y <;> rfl

theorem Op.at'_pos (y : Op) : y.at' y.pos = y := by cases y <;> rfl

/-- Crossings of bundles lie within the bundles. -/
theorem mem_crossOps {o : Bool} {i : ℕ} : ∀ {a b : ℕ} {x : Op}, x ∈ crossOps o i a b →
    ∃ p, x = .cross p o ∧ i ≤ p ∧ p + 2 ≤ i + a + b
  | 0, _, _, hx => by simp [crossOps] at hx
  | a + 1, b, x, hx => by
    rw [crossOps, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩ | hx
    · exact ⟨_, rfl, by omega, by simp at hk; omega⟩
    · obtain ⟨p, rfl, h₁, h₂⟩ := mem_crossOps hx
      exact ⟨p, rfl, h₁, by omega⟩

theorem crossOps_add (o : Bool) (i t : ℕ) : ∀ a b,
    crossOps o (i + t) a b = (crossOps o i a b).map fun y => y.at' (y.pos + t)
  | 0, _ => rfl
  | a + 1, b => by
    simp [crossOps, crossOps_add o i t a b, Op.at', Op.pos, Function.comp_def]
    intro k _
    omega

/-- The word of a diagram moves with its place. -/
theorem ops_add (t : ℕ) : ∀ {a b : ℕ} (g : KirbyDiagram a b) (o : ℕ),
    ops g (o + t) = (ops g o).map fun y => y.at' (y.pos + t)
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, o => by simp [ops, ops_add t f o, ops_add t g o]
  | _, _, @KirbyDiagram.tensor _ b _ _ f g, o => by
    simp [ops, ops_add t f o, ← ops_add t g (o + b), Nat.add_right_comm o t b]
  | _, _, .crossing a b, o => crossOps_add true o t a b
  | _, _, .crossingInv a b, o => crossOps_add false o t b a
  | _, _, .cup, _ => rfl
  | _, _, .cap, _ => rfl
  | _, _, .ring _, _ => rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}

/-- Remote pieces that are not two minima act alike in either order. -/
theorem sim_exchange_of_not_loop (hj : IsRightDualCoend F j) {x y : Op} {n : ℕ}
    (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n)
    (hl : (∀ i, x ≠ .cup i) ∨ ∀ k, y ≠ .cup k) : Sim j α h n [x, y] [x.past y, x] := by
  obtain ⟨hx', hx, hp, hw⟩ := past_ok hxy hy
  exact ⟨⟨hx', hy, trivial⟩, ⟨hp, hx, trivial⟩, hw.symm, fun s hs hn => by
    subst hn; exact eqv_exchange_of_not_loop hj hs hxy hy (not_loop_of_not_cup hl)⟩

/-- Two neighbouring minima commute. -/
theorem sim_cup_cup_adjacent (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {n i : ℕ}
    (hi : i + 3 < n) : Sim j α h n [.cup i, .cup (i + 2)] [.cup i, .cup i] := by
  refine ⟨⟨show i + 1 < n - 2 by omega, show i + 2 + 1 < n by omega, trivial⟩,
    ⟨show i + 1 < n - 2 by omega, show i + 1 < n by omega, trivial⟩, rfl, fun s hs hn => ?_⟩
  subst hn
  by_cases hl : Loop (.cup i) (.cup (i + 2)) s.m
  swap
  · exact eqv_exchange_of_not_loop hj hs (x := .cup i) (y := .cup (i + 2)) (Nat.le_refl _)
      (show i + 2 + 1 < s.n by omega) hl
  rcases hl with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact eqv_loop_adjacent hj hs hi h₀ h₁
  -- the loop is crossed
  have hm := hs.pairing
  have hk : i + 2 + 1 < s.n := by omega
  have okF : OkW (flipOps (i + 2)) s.n := by
    simp only [flipOps, OkW, widthW, Op.width, Op.Ok, and_true]; omega
  have hF : Good (run j α h (flipOps (i + 2)) s) := hs.run hj okF
  have hFn : (run j α h (flipOps (i + 2)) s).n = s.n := by
    rw [n_run]; simp only [flipOps, widthW, Op.width]; omega
  have hFm : ∀ z < s.n, (run j α h (flipOps (i + 2)) s).m z = crossM (i + 2) s.m z := fun z hz => by
    rw [mate_run_flip]; exact flipMate_eq hk hm z hz
  have e₀ : Eqv (run j α h [.cup i, .cup (i + 2)] s)
      (run j α h ([.cup i, .cup (i + 2)] ++ flipOps (i + 2)) s) :=
    (Sim.append hj (sim_cup_flip hj hα hk) (Sim.refl (w := [.cup i])
      ⟨show i + 1 < s.n - 2 by omega, trivial⟩)).eqv s hs rfl
  have e₁ : Eqv (run j α h ([.cup i, .cup (i + 2)] ++ flipOps (i + 2)) s)
      (run j α h ([.cup i, .cup i] ++ flipOps (i + 2)) s) := by
    rw [append_run, append_run]
    refine eqv_loop_adjacent hj hF (by rw [hFn]; omega) ?_ ?_
    · rw [hFm _ (by omega)]
      unfold crossM
      rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega), h₀, Equiv.swap_apply_left]
    · rw [hFm _ (by omega)]
      unfold crossM
      rw [Equiv.swap_apply_of_ne_of_ne (x := i + 1) (by omega) (by omega), h₁,
        Equiv.swap_apply_right]
  let w : List Op := [.cross (i + 2) true, .cap (i + 3), .cross (i + 2) true]
  have okw : OkW w s.n := okF.2
  have hwn : (run j α h w s).n = s.n + 2 := by rw [n_run]; rfl
  have hw : Good (run j α h w s) := hs.run hj okw
  have e₂ : Eqv (run j α h [.cup i, .cup (i + 3)] (run j α h w s))
      (run j α h [.cup (i + 1), .cup i] (run j α h w s)) := by
    refine eqv_exchange_of_not_loop hj hw (x := .cup i) (y := .cup (i + 3))
      (show i + 2 ≤ i + 3 by omega) (by rw [hwn]; show i + 3 + 1 < s.n + 2; omega) ?_
    have := hm.ne i (by omega)
    have := hm.ne (i + 1) (by omega)
    simp only [w, Loop, run, mate_step, Op.mate, crossM, capM, ins2, del2, Equiv.swap_apply_def]
    grind
  have t₁ : Sim j α h (s.n + 2) [.cup i, .cross (i + 2) true] [.cross i true, .cup i] :=
    sim_exchange_of_not_loop hj (x := .cup i) (y := .cross (i + 2) true) (Nat.le_refl _)
      (show i + 2 + 1 < s.n + 2 by omega) (Or.inr fun k => by simp)
  have t₂ : Sim j α h s.n [.cup i, .cap (i + 3)] [.cap (i + 1), .cup i] :=
    sim_exchange_of_not_loop hj (x := .cup i) (y := .cap (i + 3))
      (show i + 2 ≤ i + 3 by omega) (show i + 3 ≤ s.n by omega) (Or.inr fun k => by simp)
  have t₃ : Sim j α h s.n [.cup i, .cross (i + 2) true] [.cross i true, .cup i] :=
    sim_exchange_of_not_loop hj (x := .cup i) (y := .cross (i + 2) true) (Nat.le_refl _)
      (show i + 2 + 1 < s.n by omega) (Or.inr fun k => by simp)
  have t : Sim j α h s.n ([.cup i] ++ w) [.cross i true, .cap (i + 1), .cross i true, .cup i] := by
    refine (Sim.append hj (Sim.refl (w := [.cap (i + 3), .cross (i + 2) true]) okw.2) t₁).trans
      ((?_ : Sim j α h s.n ([.cross i true, .cup i] ++ [.cap (i + 3), .cross (i + 2) true])
        ([.cross i true] ++ ([.cap (i + 1), .cup i] ++ [.cross (i + 2) true]))).trans ?_)
    · change Sim j α h s.n ([.cross i true] ++ ([.cup i, .cap (i + 3)] ++ [.cross (i + 2) true]))
        ([.cross i true] ++ ([.cap (i + 1), .cup i] ++ [.cross (i + 2) true]))
      refine Sim.append hj (Sim.append hj (Sim.refl (w := [.cross (i + 2) true]) okw.2.2) t₂)
        (Sim.refl (w := [.cross i true]) ⟨?_, trivial⟩)
      show i + 1 < s.n + 2 - 2
      omega
    · refine Sim.append (a := [.cross i true, .cap (i + 1)]) hj t₃ (Sim.refl ⟨?_, ?_, trivial⟩)
      · show i + 1 < s.n - 2 + 2
        omega
      · show i + 1 ≤ s.n - 2
        omega
  have ok₃ : OkW [Op.cup i, .cup (i + 1)] (widthW ([.cup i] ++ w) s.n) := by
    show i + 1 < s.n + 2 - 2 - 2 ∧ i + 1 + 1 < s.n + 2 - 2 ∧ True
    simp only [and_true]; omega
  have e₃ : Eqv (run j α h [.cup i, .cup (i + 1)] (run j α h ([.cup i] ++ w) s))
      (run j α h (.cup i :: flipOps i) (run j α h [.cup i] s)) :=
    (Sim.append hj t (Sim.refl (w := [.cup i, .cup (i + 1)]) ok₃)).eqv s hs rfl
  have hs' : Good (run j α h [.cup i] s) := hs.run hj ⟨show i + 1 < s.n by omega, trivial⟩
  have e₄ : Eqv (run j α h (.cup i :: flipOps i) (run j α h [.cup i] s))
      (run j α h [.cup i] (run j α h [.cup i] s)) :=
    ((sim_cup_flip hj hα (show i + 1 < s.n - 2 by omega)).eqv _ hs' rfl).symm
  refine e₀.trans (e₁.trans (Eqv.trans ?_ (e₃.trans e₄)))
  have hx : (Op.cup i).Ok (run j α h [.cup i, .cup (i + 3)] (run j α h w s)).n := by
    rw [n_run, hwn]; show i + 1 < s.n + 2 - 2 - 2; omega
  refine e₂.step (hw.run hj ?_).pairing hx
  rw [hwn]
  exact ⟨show i + 1 < s.n + 2 - 2 by omega, show i + 3 + 1 < s.n + 2 by omega, trivial⟩

/-- Two remote minima commute. -/
theorem sim_cup_cup (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) :
    ∀ (g : ℕ) {n i : ℕ}, i + g + 3 < n →
      Sim j α h n [.cup i, .cup (i + g + 2)] [.cup (i + g), .cup i]
  | 0, n, i, hi => sim_cup_cup_adjacent hj hα hi
  | g + 1, n, i, hi => by
    have hc : ∀ p, p + 1 < n → (Op.cross p true).Ok n := fun p hp => hp
    have sp : Sim j α h (n - 2) [.cup (i + 1), .cross i true, .cross (i + 1) true] [.cup i] :=
      sim_pass_cup hj true (show i + 2 < n - 2 by omega)
    have sp' : Sim j α h n [.cup (i + 1), .cross i true, .cross (i + 1) true] [.cup i] :=
      sim_pass_cup hj true (show i + 2 < n by omega)
    have x₁ : ∀ p, p + 2 ≤ i + g + 3 → Sim j α h n
        [.cross p true, .cup (i + g + 3)] [.cup (i + g + 3), .cross p true] := fun p hp =>
      sim_exchange_of_not_loop hj (x := .cross p true) (y := .cup (i + g + 3)) hp
        (show i + g + 3 + 1 < n by omega) (Or.inl fun k => by simp)
    rw [show i + (g + 1) + 2 = i + g + 3 by omega, show i + (g + 1) = i + 1 + g by omega]
    have ih := sim_cup_cup hj hα g (n := n) (i := i + 1) (by omega)
    rw [show i + 1 + g + 2 = i + g + 3 by omega] at ih
    have w₁ : widthW [Op.cross i true, .cross (i + 1) true] n = n := rfl
    have hcc : OkW [Op.cross i true, .cross (i + 1) true] n :=
      ⟨hc i (by omega), hc (i + 1) (by omega), trivial⟩
    refine ((Sim.append hj (Sim.refl (w := [.cup (i + g + 3)]) ⟨?_, trivial⟩)
      sp.symm).trans ?_ : Sim j α h n ([.cup i] ++ [.cup (i + g + 3)]) _)
    · show i + g + 3 + 1 < n
      omega
    refine (Sim.append (a := [.cup (i + 1), .cross i true]) hj (x₁ (i + 1) (by omega))
      (Sim.refl ⟨?_, ?_, trivial⟩)).trans ?_
    · show i + 1 + 1 < n - 2
      omega
    · show i + 1 < n - 2
      omega
    refine (Sim.append (a := [.cup (i + 1)]) hj
      (Sim.append hj (Sim.refl (w := [.cross (i + 1) true]) ⟨hc _ (by omega), trivial⟩)
        (x₁ i (by omega))) (Sim.refl ⟨?_, trivial⟩)).trans ?_
    · show i + 1 + 1 < n - 2
      omega
    refine (Sim.append hj (Sim.refl (w := [.cross i true, .cross (i + 1) true]) hcc)
      (w₁.symm ▸ ih)).trans ?_
    exact Sim.append (a := [.cup (i + 1 + g)]) hj sp'
      (Sim.refl ⟨show i + 1 + g + 1 < n - 2 by omega, trivial⟩)

/-- Two remote pieces commute. -/
theorem sim_exchange_op (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {x y : Op} {n : ℕ}
    (hxy : x.pos + x.top ≤ y.pos) (hy : y.Ok n) : Sim j α h n [x, y] [x.past y, x] := by
  cases x with
  | cup i =>
    cases y with
    | cup k =>
      change i + 2 ≤ k at hxy
      change k + 1 < n at hy
      obtain ⟨g, rfl⟩ : ∃ g, k = i + g + 2 := ⟨k - i - 2, by omega⟩
      exact sim_cup_cup hj hα g (by omega)
    | _ => exact sim_exchange_of_not_loop hj hxy hy (Or.inr fun k => by simp)
  | _ => exact sim_exchange_of_not_loop hj hxy hy (Or.inl fun k => by simp)

/-- A piece passes a word to its right. -/
theorem sim_exchange_word (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) (x : Op)
    {n : ℕ} : ∀ {v : List Op}, OkW v n → x.Ok (widthW v n) →
      (∀ y ∈ v, x.pos + x.top ≤ y.pos) →
      Sim j α h n (x :: v) (v.map x.past ++ [x])
  | [], _, hx, _ => Sim.refl ⟨hx, trivial⟩
  | y :: v, hv, _, hle => by
    obtain ⟨hy, hv⟩ := hv
    have hxy := hle y (List.mem_cons_self ..)
    obtain ⟨-, hx, hp, -⟩ := past_ok hxy hy
    have s₁ := sim_exchange_op (h := h) hj hα hxy hy
    have s₂ := sim_exchange_word hj hα x hv hx fun z hz => hle z (List.mem_cons_of_mem _ hz)
    refine (Sim.append hj (Sim.refl (w := v) hv) s₁).trans ?_
    change Sim j α h n ([x.past y] ++ (x :: v)) ([x.past y] ++ (v.map x.past ++ [x]))
    refine Sim.append hj s₂ (Sim.refl ⟨?_, trivial⟩)
    exact hp

/-- A piece and a diagram to its right commute. -/
theorem sim_exchange_piece (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) (x : Op)
    {c d : ℕ} (g : KirbyDiagram c d) {n : ℕ} (o q r : ℕ) (hx : x.pos + x.top = o)
    (hn : n = o + q + d + r) :
    Sim j α h n (x :: ops g (o + q)) (ops g (x.pos + x.bot + q) ++ [x]) := by
  obtain ⟨hv, hvn⟩ := ops_ok g (o + q) r
  rw [← hn] at hv hvn
  have e : (ops g (o + q)).map x.past = ops g (x.pos + x.bot + q) := by
    rw [← Nat.zero_add (o + q), ops_add, ← Nat.zero_add (x.pos + x.bot + q), ops_add,
      List.map_map]
    refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply, Op.past, Op.pos_at', Op.at'_at']
    congr 1
    omega
  rw [← e]
  refine sim_exchange_word hj hα x hv ((Op.ok_iff x _).2 (by omega)) fun y hy => ?_
  rw [← Nat.zero_add (o + q), ops_add, List.mem_map] at hy
  obtain ⟨z, -, rfl⟩ := hy
  rw [Op.pos_at']
  omega

/-- A word of crossings and a word to its right commute. -/
theorem sim_exchange_crossings (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {n : ℕ}
    {v : List Op} (hv : OkW v n) : ∀ {u : List Op}, OkW u (widthW v n) →
      (∀ x ∈ u, ∃ p o, x = .cross p o ∧ p + 1 < n ∧ ∀ y ∈ v, p + 2 ≤ y.pos) →
      widthW u n = n ∧ Sim j α h n (u ++ v) (v ++ u)
  | [], _, _ => ⟨rfl, by simpa using Sim.refl hv⟩
  | x :: u, hu, hmem => by
    obtain ⟨p, o, rfl, hp, hle⟩ := hmem x (List.mem_cons_self ..)
    obtain ⟨hw, ih⟩ := sim_exchange_crossings hj hα hv hu.2 fun z hz =>
      hmem z (List.mem_cons_of_mem _ hz)
    refine ⟨show (Op.cross p o).width (widthW u n) = n from hw, ?_⟩
    refine (Sim.append (a := [.cross p o]) hj ih (Sim.refl
      ⟨by show (Op.cross p o).Ok (widthW (u ++ v) n); rw [widthW_append]; exact hu.1,
          trivial⟩)).trans
        ?_
    have hx : (Op.cross p o).Ok (widthW v n) := by
      have h₁ : (Op.cross p o).Ok (widthW u (widthW v n)) := hu.1
      have h₂ := ih.width
      rw [widthW_append, widthW_append, hw] at h₂
      exact h₂ ▸ h₁
    have s := sim_exchange_word (h := h) hj hα (.cross p o) hv hx hle
    rw [show v.map (Op.past (.cross p o)) = v from
      (List.map_congr_left fun y _ => by
        simp only [Op.past, Op.bot, Op.top, Nat.add_sub_cancel, Op.at'_pos, id_eq]).trans
        v.map_id] at s
    have hu' : OkW u n := (okW_append v u n).1 ih.ok' |>.2
    have s' := Sim.append hj (Sim.refl (w := u) hu') (hw.symm ▸ s)
    simpa [List.append_assoc] using s'

/-- Two diagrams beside each other act alike in either order. -/
theorem sim_exchange (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) {a b c d : ℕ}
    (f : KirbyDiagram a b) (g : KirbyDiagram c d) {n : ℕ} (o q r : ℕ)
    (hn : n = o + b + q + d + r) :
    Sim j α h n (ops f o ++ ops g (o + b + q)) (ops g (o + a + q) ++ ops f o) := by
  have crossCase : ∀ (v : Bool) (A B : ℕ) {n o q r : ℕ}, n = o + (A + B) + q + d + r →
      Sim j α h n (crossOps v o A B ++ ops g (o + (A + B) + q))
        (ops g (o + (A + B) + q) ++ crossOps v o A B) := by
    intro v A B n o q r hn
    obtain ⟨hv, hvn⟩ := ops_ok g (o + (A + B) + q) r
    rw [← hn] at hv hvn
    refine (sim_exchange_crossings hj hα hv ?_ fun x hx => ?_).2
    · rw [hvn]; exact (crossOps_ok v o B _ A (by omega)).1
    · obtain ⟨p, rfl, h₁, h₂⟩ := mem_crossOps hx
      refine ⟨p, v, rfl, by omega, fun y hy => ?_⟩
      rw [← Nat.zero_add (o + (A + B) + q), ops_add, List.mem_map] at hy
      obtain ⟨z, -, rfl⟩ := hy
      rw [Op.pos_at']
      omega
  induction f generalizing n o q r with
  | id a =>
    obtain ⟨hv, -⟩ := ops_ok g (o + a + q) r
    rw [← hn] at hv
    simpa [ops] using Sim.refl hv
  | @comp a b b' f f' ih ih' =>
    obtain ⟨hv, hvn⟩ := ops_ok g (o + b' + q) r
    obtain ⟨hf, hfn⟩ := ops_ok f' o (q + d + r)
    rw [show o + b' + (q + d + r) = n by omega] at hf hfn
    rw [← hn] at hv hvn
    have s₂ := ih' o q r hn
    obtain ⟨hok, -⟩ := ops_ok f o (q + c + r)
    have s₁ := ih o q r (n := widthW (ops f' o) n) (by omega)
    have t₂ := Sim.append hj s₂ (Sim.refl (w := ops f o) (by
      rw [widthW_append, hvn, show o + b' + q + c + r = o + b' + (q + c + r) by omega,
        (ops_ok f' o (q + c + r)).2]
      exact hok))
    have t₁ := Sim.append hj (Sim.refl (w := ops f' o) hf) s₁
    simp only [List.append_assoc] at t₂ t₁
    simpa [ops, List.append_assoc] using t₂.trans t₁
  | @tensor a b a' b' f f' ih ih' =>
    have s₂ := ih' (o + b) q r (n := n) (by omega)
    obtain ⟨hv, hvn⟩ := ops_ok g (o + b + b' + q) r
    rw [show o + b + b' + q + d + r = n by omega] at hv hvn
    obtain ⟨hf, hfn⟩ := ops_ok f' (o + b) (q + d + r)
    rw [show o + b + b' + (q + d + r) = n by omega] at hf hfn
    obtain ⟨hok, -⟩ := ops_ok f o (a' + q + c + r)
    have s₁ := ih o (a' + q) r (n := widthW (ops f' (o + b)) n) (by omega)
    have t₂ := Sim.append hj s₂ (Sim.refl (w := ops f o) (by
      rw [widthW_append, hvn, show o + b + b' + q + c + r = o + b + b' + (q + c + r) by omega,
        (ops_ok f' (o + b) (q + c + r)).2,
        show o + b + a' + (q + c + r) = o + b + (a' + q + c + r) by omega]
      exact hok))
    have t₁ := Sim.append hj (Sim.refl (w := ops f' (o + b)) hf) s₁
    rw [show o + b + (a' + q) = o + b + a' + q by omega,
      show o + a + (a' + q) = o + (a + a') + q by omega] at t₁
    simp only [List.append_assoc] at t₂ t₁
    rw [show o + (b + b') + q = o + b + b' + q by omega]
    simpa [ops, List.append_assoc] using t₂.trans t₁
  | crossing A B =>
    simp only [ops]
    rw [show o + (B + A) + q = o + (A + B) + q by omega]
    exact crossCase true A B (n := n) (r := r) (by omega)
  | crossingInv A B =>
    simp only [ops]
    rw [show o + (A + B) + q = o + (B + A) + q by omega]
    exact crossCase false B A (n := n) (r := r) (by omega)
  | cup => exact sim_exchange_piece hj hα (.cup o) g (o + 2) q r rfl hn
  | cap => exact sim_exchange_piece hj hα (.cap o) g (o + 0) q r rfl hn
  | ring k => exact sim_exchange_piece hj hα (.ring o k) g (o + k) q r rfl hn

end Kirby.KL
