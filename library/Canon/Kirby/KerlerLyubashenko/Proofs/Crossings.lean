/-
The crossing moves on words of pieces.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.Commute
import Canon.Kirby.KerlerLyubashenko.Proofs.Passing

/-!
# The crossing moves

Diagrams are carried across a passing strand piece by piece, hence across a crossing of bundles,
and crossings of bundles are composed of one another and invertible, as words of pieces.

## Main results

* `Kirby.KL.sim_crossing_inv`, `Kirby.KL.sim_inv_crossing`: crossings have inverses.
* `Kirby.KL.sim_crossing_natural`: diagrams slide past a crossing.
* `Kirby.KL.sim_crossing_add_right`, `Kirby.KL.sim_crossing_add_left`: a crossing of a compound
  bundle is composed of crossings.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

theorem crossOps_succ (o : Bool) (i a b : ℕ) :
    crossOps o i (a + 1) b = passOps o (i + a) b ++ crossOps o i a b :=
  rfl

theorem crossOps_zero_right (o : Bool) (i : ℕ) : ∀ a, crossOps o i a 0 = []
  | 0 => rfl
  | a + 1 => by rw [crossOps_succ, crossOps_zero_right o i a]; rfl

theorem crossOps_one_left (o : Bool) (i b : ℕ) : crossOps o i 1 b = passOps o i b := by
  rw [crossOps_succ]
  exact List.append_nil _

theorem passOps_add (o : Bool) (i p q : ℕ) :
    passOps o i (p + q) = passOps o i p ++ passOps o (i + p) q := by
  simp [passOps, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem crossOps_add_left (o : Bool) (i a c : ℕ) :
    ∀ b, crossOps o i (a + b) c = crossOps o (i + a) b c ++ crossOps o i a c
  | 0 => by simp [crossOps]
  | b + 1 => by
    rw [← Nat.add_assoc, crossOps_succ, crossOps_succ, crossOps_add_left o i a c b,
      List.append_assoc, Nat.add_assoc i a b]

theorem ops_bundleCrossing (o : Bool) (a b i : ℕ) :
    ops (KirbyDiagram.bundleCrossing o a b) i = crossOps o i a b := by
  cases o <;> rfl

theorem passOps_ok_of_le {o : Bool} {i m n : ℕ} (h : i + 1 + m ≤ n) :
    OkW (passOps o i m) n ∧ widthW (passOps o i m) n = n :=
  passOps_ok o i n m (by omega)

theorem crossOps_ok_of_le {o : Bool} {i a b n : ℕ} (h : i + a + b ≤ n) :
    OkW (crossOps o i a b) n ∧ widthW (crossOps o i a b) n = n :=
  crossOps_ok o i b n a h

theorem ops_ok_of_eq {a b : ℕ} (f : KirbyDiagram a b) {o r n : ℕ} (h : n = o + b + r) :
    OkW (ops f o) n ∧ widthW (ops f o) n = o + a + r :=
  h ▸ ops_ok f o r

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}
  (hj : IsRightDualCoend F j) (hrev : IsReversalFixed j α)

include hj

/-- A word put below similar words. -/
theorem Sim.left {n m : ℕ} {w b b' : List Op} (hm : widthW b n = m) (hw : OkW w m)
    (e : Sim j α h n b b') : Sim j α h n (w ++ b) (w ++ b') :=
  Sim.append hj e (hm.symm ▸ Sim.refl hw)

/-- A word put above similar words. -/
theorem Sim.right {n m : ℕ} {w a a' : List Op} (hw : OkW w n) (hm : widthW w n = m)
    (e : Sim j α h m a a') : Sim j α h n (a ++ w) (a' ++ w) :=
  Sim.append hj (Sim.refl hw) (hm.symm ▸ e)

/-- A strand that passes back cancels. -/
theorem sim_pass_back (o : Bool) (i : ℕ) : ∀ m {n : ℕ}, i + 1 + m ≤ n →
    Sim j α h n (passOps o i m ++ crossOps (!o) i m 1) [] ∧
      Sim j α h n (crossOps o i m 1 ++ passOps (!o) i m) []
  | 0, n, _ => ⟨Sim.refl trivial, Sim.refl trivial⟩
  | m + 1, n, hn => by
    obtain ⟨h₁, h₂⟩ := sim_pass_back o i m (n := n) (by omega)
    have hc : ∀ s, crossOps s i (m + 1) 1 = Op.cross (i + m) s :: crossOps s i m 1 := fun s => rfl
    have hp : ∀ s, passOps s i (m + 1) = passOps s i m ++ [Op.cross (i + m) s] := fun s => by
      simp [passOps, List.range_succ]
    have hpair : ∀ s, Sim j α h n [Op.cross (i + m) s, Op.cross (i + m) (!s)] [] := fun s =>
      sim_crossingPair s (by omega)
    have hpo : ∀ s, OkW (passOps s i m) n ∧ widthW (passOps s i m) n = n := fun s =>
      passOps_ok_of_le (by omega)
    have hco : ∀ s, OkW (crossOps s i m 1) n ∧ widthW (crossOps s i m 1) n = n := fun s =>
      crossOps_ok_of_le (by omega)
    constructor
    · rw [hc, hp, List.append_assoc, List.singleton_append]
      refine Sim.trans ?_ h₁
      exact Sim.right hj (hco _).1 (hco _).2 (hpair o) |>.left hj (m := n)
        (by simp [widthW, (hco (!o)).2, Op.width]) (hpo _).1
    · rw [hc, hp, List.cons_append, ← List.append_assoc]
      have e := Sim.right hj (w := [Op.cross (i + m) (!o)]) (n := n) (m := n)
        ⟨show i + m + 1 < n by omega, trivial⟩ rfl h₂
      refine Sim.trans ?_ (hpair o)
      exact Sim.left hj (w := [Op.cross (i + m) o]) (m := n)
        (by simp [widthW, widthW_append, (hco o).2, (hpo (!o)).2, Op.width])
        ⟨show i + m + 1 < n by omega, trivial⟩ e

include hrev

/-- Two diagrams side by side commute. -/
theorem sim_beside {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d) (o r : ℕ)
    {n p p' : ℕ} (hn : n = o + b + d + r) (hp : p = o + b) (hp' : p' = o + a) :
    Sim j α h n (ops f o ++ ops g p) (ops g p' ++ ops f o) := by
  subst hn hp hp'
  simpa only [Nat.add_zero] using sim_exchange hj hrev f g (n := o + b + d + r) o 0 r (by omega)

/-- Two crossings of bundles side by side commute. -/
theorem sim_crossOps_beside (s s' : Bool) (o a b c d : ℕ) {n p : ℕ} (hp : p = o + (a + b))
    (hn : p + (c + d) ≤ n) :
    Sim j α h n (crossOps s o a b ++ crossOps s' p c d)
      (crossOps s' p c d ++ crossOps s o a b) := by
  have e := sim_beside (h := h) hj hrev (KirbyDiagram.bundleCrossing s a b)
    (KirbyDiagram.bundleCrossing s' c d) o (n - (p + (c + d))) (n := n) (p := p) (p' := p)
    (by omega) (by omega) hp
  rwa [ops_bundleCrossing, ops_bundleCrossing] at e

/-- One crossing is carried across a longer passing strand. -/
theorem sim_pass_cross_mid (s s' : Bool) (o p q : ℕ) {n : ℕ} (hn : o + (p + 2 + q) < n) :
    Sim j α h n (Op.cross (o + p + 1) s' :: passOps s o (p + 2 + q))
      (passOps s o (p + 2 + q) ++ [Op.cross (o + p) s']) := by
  have hx : ∀ i, crossOps s' i 1 1 = [Op.cross i s'] := fun i => rfl
  have hP : ∀ i m, i + 1 + m ≤ n → OkW (passOps s i m) n ∧ widthW (passOps s i m) n = n :=
    fun i m => passOps_ok_of_le
  have hc : ∀ i, i + 1 < n → OkW [Op.cross i s'] n := fun i hi => ⟨hi, trivial⟩
  rw [passOps_add, passOps_add, ← Nat.add_assoc o p 2]
  have h₁ := hP o p (by omega)
  have h₂ := hP (o + p) 2 (by omega)
  have h₃ := hP (o + p + 2) q (by omega)
  have e₁ : Sim j α h n ([Op.cross (o + p + 1) s'] ++ passOps s o p)
      (passOps s o p ++ [Op.cross (o + p + 1) s']) := by
    rw [← hx, ← crossOps_one_left s o p]
    exact (sim_crossOps_beside hj hrev s s' o 1 p 1 1 (by omega) (by omega)).symm
  have e₂ : Sim j α h n ([Op.cross (o + p + 1) s'] ++ passOps s (o + p) 2)
      (passOps s (o + p) 2 ++ [Op.cross (o + p) s']) := sim_pass_cross s s' (by omega)
  have e₃ : Sim j α h n ([Op.cross (o + p) s'] ++ passOps s (o + p + 2) q)
      (passOps s (o + p + 2) q ++ [Op.cross (o + p) s']) := by
    rw [← hx, ← crossOps_one_left s (o + p + 2) q]
    exact sim_crossOps_beside hj hrev s' s (o + p) 1 1 1 q (by omega) (by omega)
  have k₁ := Sim.right hj (w := passOps s (o + p) 2 ++ passOps s (o + p + 2) q) (m := n)
    ((okW_append _ _ _).2 ⟨h₃.2.symm ▸ h₂.1, h₃.1⟩) (by rw [widthW_append, h₃.2, h₂.2]) e₁
  have k₂ := (Sim.right hj h₃.1 h₃.2 e₂).left hj (w := passOps s o p) (m := n)
    (by rw [widthW_append, widthW_append, h₃.2, h₂.2]; rfl) h₁.1
  have k₃ := e₃.left hj (w := passOps s o p ++ passOps s (o + p) 2) (m := n)
    (by rw [widthW_append, h₃.2]; rfl) ((okW_append _ _ _).2 ⟨h₂.2.symm ▸ h₁.1, h₂.1⟩)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at k₁ k₂ k₃ ⊢
  exact k₁.trans (k₂.trans k₃)

/-- A passing strand carries the crossings of a passing strand. -/
theorem sim_pass_passOps (s s' : Bool) (o p : ℕ) : ∀ (q : ℕ) {t n : ℕ}, o + (p + 1 + q + t) < n →
    Sim j α h n (passOps s' (o + 1 + p) q ++ passOps s o (p + 1 + q + t))
      (passOps s o (p + 1 + q + t) ++ passOps s' (o + p) q)
  | 0, t, n, hn => by
    have hw : passOps s' (o + p) 0 = [] ∧ passOps s' (o + 1 + p) 0 = [] := ⟨rfl, rfl⟩
    rw [hw.1, hw.2, List.nil_append, List.append_nil]
    exact Sim.refl (passOps_ok_of_le (by omega)).1
  | q + 1, t, n, hn => by
    have hp : ∀ i, passOps s' i (q + 1) = passOps s' i q ++ [Op.cross (i + q) s'] := fun i => by
      simp [passOps, List.range_succ]
    rw [show p + 1 + (q + 1) + t = p + 1 + q + (t + 1) by omega, hp, hp]
    have e₁ := sim_pass_passOps s s' o p q (t := t + 1) (n := n) (by omega)
    have e₂ := sim_pass_cross_mid (h := h) hj hrev s s' o (p + q) t (n := n) (by omega)
    rw [show p + q + 2 + t = p + 1 + q + (t + 1) by omega,
      show o + (p + q) + 1 = o + 1 + p + q by omega, show o + (p + q) = o + p + q by omega] at e₂
    have hP := passOps_ok_of_le (o := s) (i := o) (m := p + 1 + q + (t + 1)) (n := n) (by omega)
    have k₂ := e₂.left hj (w := passOps s' (o + 1 + p) q) (m := n)
      (by simp [widthW, hP.2, Op.width]) (passOps_ok_of_le (by omega)).1
    have k₁ := Sim.right hj (w := [Op.cross (o + p + q) s']) (n := n)
      ⟨show o + p + q + 1 < n by omega, trivial⟩ rfl e₁
    simp only [List.append_assoc, List.cons_append] at k₁ k₂ ⊢
    exact k₂.trans k₁

/-- A passing strand carries a crossing of bundles. -/
theorem sim_pass_crossOps (s s' : Bool) (o : ℕ) : ∀ (a b : ℕ) {t n : ℕ}, o + (a + b + t) < n →
    Sim j α h n (crossOps s' (o + 1) a b ++ passOps s o (a + b + t))
      (passOps s o (a + b + t) ++ crossOps s' o a b)
  | 0, b, t, n, hn => by
    rw [show crossOps s' (o + 1) 0 b = [] from rfl, show crossOps s' o 0 b = [] from rfl,
      List.nil_append, List.append_nil]
    exact Sim.refl (passOps_ok_of_le (by omega)).1
  | a + 1, b, t, n, hn => by
    rw [crossOps_succ, crossOps_succ]
    have e₁ := sim_pass_crossOps s s' o a b (t := t + 1) (n := n) (by omega)
    have e₂ := sim_pass_passOps (h := h) hj hrev s s' o a b (t := t) (n := n) (by omega)
    rw [show a + b + (t + 1) = a + 1 + b + t by omega] at e₁
    have hP := passOps_ok_of_le (o := s) (i := o) (m := a + 1 + b + t) (n := n) (by omega)
    have hX := crossOps_ok_of_le (o := s') (i := o + 1) (a := a) (b := b) (n := n) (by omega)
    have hX' := crossOps_ok_of_le (o := s') (i := o) (a := a) (b := b) (n := n) (by omega)
    have k₁ := e₁.left hj (w := passOps s' (o + 1 + a) b) (m := n)
      (by rw [widthW_append, hP.2, hX.2]) (passOps_ok_of_le (by omega)).1
    have k₂ := Sim.right hj hX'.1 hX'.2 e₂
    simp only [List.append_assoc] at k₁ k₂ ⊢
    exact k₁.trans k₂

/-- A diagram is carried across a passing strand. -/
theorem sim_pass : ∀ {a b : ℕ} (f : KirbyDiagram a b) (s : Bool) (o : ℕ) {r n : ℕ},
    n = o + 1 + b + r →
    Sim j α h n (ops f (o + 1) ++ passOps s o b) (passOps s o a ++ ops f o)
  | _, _, .id a, s, o, r, n, hn => by
    rw [ops, ops, List.nil_append, List.append_nil]
    exact Sim.refl (passOps_ok_of_le (by omega)).1
  | a, c, @KirbyDiagram.comp _ b _ f g, s, o, r, n, hn => by
    have e₁ := sim_pass g s o (r := r) hn
    have e₂ := sim_pass f s o (n := o + 1 + b + r) rfl
    have hf := ops_ok_of_eq f (o := o + 1) (r := r) (n := o + 1 + b + r) rfl
    have hg := ops_ok_of_eq g (o := o + 1) (r := r) hn
    have hgo := ops_ok_of_eq g (o := o) (r := r + 1) (n := n) (by omega)
    have hP := passOps_ok_of_le (o := s) (i := o) (m := c) (n := n) (by omega)
    have k₁ := e₁.left hj (w := ops f (o + 1)) (m := o + 1 + b + r)
      (by rw [widthW_append, hP.2, hg.2]) hf.1
    have k₂ := Sim.right hj hgo.1 (hgo.2.trans (by omega)) e₂
    simp only [ops, List.append_assoc] at k₁ k₂ ⊢
    exact k₁.trans k₂
  | _, _, @KirbyDiagram.tensor a b c d f g, s, o, r, n, hn => by
    have hPb : ∀ {n}, o + 1 + b ≤ n →
        OkW (passOps s o b) n ∧ widthW (passOps s o b) n = n := fun h => passOps_ok_of_le h
    have e₁ : Sim j α h n (ops g (o + 1 + b) ++ passOps s o b)
        (passOps s o b ++ ops g (o + b + 1)) := by
      have e := sim_beside (h := h) hj hrev (KirbyDiagram.bundleCrossing s 1 b) g o r (n := n)
        (p := o + b + 1) (p' := o + 1 + b) (by omega) (by omega) (by omega)
      rw [ops_bundleCrossing, crossOps_one_left] at e
      exact e.symm
    have e₂ := sim_pass g s (o + b) (r := r) (n := n) (by omega)
    have e₃ := sim_pass f s o (r := c + r) (n := o + 1 + b + (c + r)) rfl
    have e₄ : Sim j α h (o + b + 1 + c + r) (ops f o ++ passOps s (o + b) c)
        (passOps s (o + a) c ++ ops f o) := by
      have e := sim_beside (h := h) hj hrev f (KirbyDiagram.bundleCrossing s 1 c) o r
        (n := o + b + 1 + c + r) (p := o + b) (p' := o + a) (by omega) rfl rfl
      rwa [ops_bundleCrossing, ops_bundleCrossing, crossOps_one_left, crossOps_one_left] at e
    have hPd := passOps_ok_of_le (o := s) (i := o + b) (m := d) (n := n) (by omega)
    have hPc := passOps_ok_of_le (o := s) (i := o + b) (m := c) (n := o + b + 1 + c + r) (by omega)
    have hf1 := ops_ok_of_eq f (o := o + 1) (r := c + r) (n := o + 1 + b + (c + r)) rfl
    have hg1 := ops_ok_of_eq g (o := o + b + 1) (r := r) (n := n) (by omega)
    have hg := ops_ok_of_eq g (o := o + b) (r := r + 1) (n := n) (by omega)
    have hf := ops_ok_of_eq f (o := o) (r := 1 + c + r) (n := o + b + 1 + c + r) (by omega)
    have k₁ := (Sim.right hj hPd.1 hPd.2 e₁).left hj (w := ops f (o + 1))
      (m := o + 1 + b + (c + r))
      (by rw [widthW_append, widthW_append, hPd.2, (hPb (by omega)).2]
          exact (ops_ok_of_eq g (o := o + 1 + b) (r := r) (by omega)).2.trans (by omega)) hf1.1
    have k₂ := e₂.left hj (w := ops f (o + 1) ++ passOps s o b) (m := o + 1 + b + (c + r))
      (by rw [widthW_append, hPd.2, hg1.2]; omega)
      ((okW_append _ _ _).2 ⟨(hPb (n := o + 1 + b + (c + r)) (by omega)).2.symm ▸ hf1.1,
        (hPb (by omega)).1⟩)
    have k₃ := Sim.right hj (w := passOps s (o + b) c ++ ops g (o + b)) (n := n)
      ((okW_append _ _ _).2 ⟨by rw [hg.2]; exact (passOps_ok_of_le (by omega)).1, hg.1⟩)
      (m := o + 1 + b + (c + r))
      (by rw [widthW_append, hg.2, (passOps_ok_of_le (by omega)).2]; omega) e₃
    have k₄ := (Sim.right hj hg.1 (hg.2.trans (by omega)) e₄).left hj (w := passOps s o a)
      (m := o + 1 + a + (c + r))
      (by rw [widthW_append, widthW_append, hg.2.trans (by omega : _ = o + b + 1 + c + r), hPc.2,
          hf.2]; omega)
      (passOps_ok_of_le (by omega)).1
    rw [ops, ops, passOps_add, passOps_add]
    simp only [List.append_assoc] at k₁ k₂ k₃ k₄ ⊢
    exact k₁.trans (k₂.trans (k₃.trans k₄))
  | _, _, .crossing a b, s, o, r, n, hn => by
    have e := sim_pass_crossOps (h := h) hj hrev s true o a b (t := 0) (n := n) (by omega)
    simp only [Nat.add_zero] at e
    simp only [ops]
    rw [Nat.add_comm b a]
    exact e
  | _, _, .crossingInv a b, s, o, r, n, hn => by
    have e := sim_pass_crossOps (h := h) hj hrev s false o b a (t := 0) (n := n) (by omega)
    simp only [Nat.add_zero] at e
    simp only [ops]
    rw [Nat.add_comm a b]
    exact e
  | _, _, .cup, s, o, r, n, hn => sim_pass_cup hj s (by omega)
  | _, _, .cap, s, o, r, n, hn => sim_pass_cap s (by omega)
  | _, _, .ring k, s, o, r, n, hn => sim_pass_ring s (by omega)

/-- A diagram is carried across a strand that passes to the left. -/
theorem sim_pass_left {a b : ℕ} (f : KirbyDiagram a b) (s : Bool) (o : ℕ) {r n : ℕ}
    (hn : n = o + 1 + b + r) :
    Sim j α h n (ops f o ++ crossOps s o b 1) (crossOps s o a 1 ++ ops f (o + 1)) := by
  have e := sim_pass (h := h) hj hrev f (!s) o (r := r) hn
  have c₁ := (sim_pass_back (j := j) (α := α) (h := h) hj s o a (n := o + 1 + a + r) (by omega)).2
  have c₂ := (sim_pass_back (j := j) (α := α) (h := h) hj (!s) o b (n := n) (by omega)).1
  rw [Bool.not_not] at c₂
  have hf := ops_ok_of_eq f (o := o) (r := 1 + r) (n := n) (by omega)
  have hf1 := ops_ok_of_eq f (o := o + 1) (r := r) hn
  have hLb := crossOps_ok_of_le (o := s) (i := o) (a := b) (b := 1) (n := n) (by omega)
  have hLa := crossOps_ok_of_le (o := s) (i := o) (a := a) (b := 1) (n := o + 1 + a + r) (by omega)
  have hPb := passOps_ok_of_le (o := !s) (i := o) (m := b) (n := n) (by omega)
  have k₁ := Sim.right hj (w := ops f o ++ crossOps s o b 1) (n := n) (m := o + 1 + a + r)
    ((okW_append _ _ _).2 ⟨hLb.2.symm ▸ hf.1, hLb.1⟩)
    (by rw [widthW_append, hLb.2, hf.2]; omega) c₁.symm
  have k₂ := (Sim.right hj hLb.1 hLb.2 e.symm).left hj (w := crossOps s o a 1)
    (m := o + 1 + a + r)
    (by rw [widthW_append, widthW_append, hLb.2, hf.2, (passOps_ok_of_le (by omega)).2]; omega)
    hLa.1
  have k₃ := c₂.left hj (w := crossOps s o a 1 ++ ops f (o + 1)) (m := n)
    (by rw [widthW_append, hLb.2, hPb.2]) ((okW_append _ _ _).2 ⟨hf1.2.symm ▸ hLa.1, hf1.1⟩)
  simp only [List.nil_append, List.append_nil, List.append_assoc] at k₁ k₂ k₃ ⊢
  exact k₁.trans (k₂.trans k₃)

/-- A crossing of a compound bundle on the right is composed of crossings. -/
theorem sim_crossOps_add_right (s : Bool) (o b c : ℕ) : ∀ (a : ℕ) {n : ℕ}, o + a + (b + c) ≤ n →
    Sim j α h n (crossOps s o a (b + c)) (crossOps s o a b ++ crossOps s (o + b) a c)
  | 0, n, _ => Sim.refl trivial
  | a + 1, n, hn => by
    have e₁ := sim_crossOps_add_right s o b c a (n := n) (by omega)
    have hP₁ := passOps_ok_of_le (o := s) (i := o + a) (m := b) (n := n) (by omega)
    have hP₂ := passOps_ok_of_le (o := s) (i := o + a + b) (m := c) (n := n) (by omega)
    have hX := crossOps_ok_of_le (o := s) (i := o + b) (a := a) (b := c) (n := n) (by omega)
    have e₂ : Sim j α h n (passOps s (o + a + b) c ++ crossOps s o a b)
        (crossOps s o a b ++ passOps s (o + a + b) c) := by
      rw [← crossOps_one_left]
      exact (sim_crossOps_beside hj hrev s s o a b 1 c (by omega) (by omega)).symm
    have k₁ := e₁.left hj (w := passOps s (o + a) b ++ passOps s (o + a + b) c) (m := n)
      (crossOps_ok_of_le (by omega)).2 ((okW_append _ _ _).2 ⟨hP₂.2.symm ▸ hP₁.1, hP₂.1⟩)
    have k₂ := (Sim.right hj hX.1 hX.2 e₂).left hj (w := passOps s (o + a) b) (m := n)
      (by rw [widthW_append, widthW_append, hX.2, (crossOps_ok_of_le (by omega)).2, hP₂.2]) hP₁.1
    rw [crossOps_succ, crossOps_succ, crossOps_succ, passOps_add, Nat.add_right_comm o b a]
    simp only [List.append_assoc] at k₁ k₂ ⊢
    exact k₁.trans k₂

/-- Opposite crossings of bundles cancel. -/
theorem sim_crossOps_inv (s : Bool) (o b : ℕ) : ∀ (a : ℕ) {n : ℕ}, o + a + b ≤ n →
    Sim j α h n (crossOps s o a b ++ crossOps (!s) o b a) []
  | 0, n, _ => by
    rw [crossOps_zero_right]
    exact Sim.refl trivial
  | a + 1, n, hn => by
    have e₁ := sim_crossOps_add_right (h := h) hj hrev (!s) o a 1 b (n := n) (by omega)
    have e₂ := sim_crossOps_inv s o b a (n := n) (by omega)
    have c := (sim_pass_back (j := j) (α := α) (h := h) hj s (o + a) b (n := n) (by omega)).1
    have hP := passOps_ok_of_le (o := s) (i := o + a) (m := b) (n := n) (by omega)
    have hX := crossOps_ok_of_le (o := s) (i := o) (a := a) (b := b) (n := n) (by omega)
    have hL := crossOps_ok_of_le (o := !s) (i := o + a) (a := b) (b := 1) (n := n) (by omega)
    have k₁ := e₁.left hj (w := passOps s (o + a) b ++ crossOps s o a b) (m := n)
      (crossOps_ok_of_le (by omega)).2 ((okW_append _ _ _).2 ⟨hX.2.symm ▸ hP.1, hX.1⟩)
    have k₂ := (Sim.right hj hL.1 hL.2 e₂).left hj (w := passOps s (o + a) b) (m := n)
      (by rw [widthW_append, widthW_append, hL.2,
        (crossOps_ok_of_le (o := !s) (i := o) (a := b) (b := a) (n := n) (by omega)).2, hX.2]) hP.1
    rw [crossOps_succ]
    simp only [List.nil_append, List.append_assoc] at k₁ k₂ ⊢
    exact k₁.trans (k₂.trans c)

/-- A diagram moves left across a crossing of bundles. -/
theorem sim_crossOps_natural_right {c d : ℕ} (g : KirbyDiagram c d) (s : Bool) (o : ℕ) :
    ∀ (b : ℕ) {r n : ℕ}, n = o + b + d + r →
    Sim j α h n (ops g (o + b) ++ crossOps s o b d) (crossOps s o b c ++ ops g o)
  | 0, r, n, hn => by
    rw [show crossOps s o 0 d = [] from rfl, show crossOps s o 0 c = [] from rfl, List.append_nil,
      List.nil_append]
    exact Sim.refl (ops_ok_of_eq g (o := o) (r := r) (by omega)).1
  | b + 1, r, n, hn => by
    have e₁ := sim_pass (h := h) hj hrev g s (o + b) (r := r) (n := n) (by omega)
    have e₂ := sim_crossOps_natural_right g s o b (r := r + 1) (n := n) (by omega)
    have hX := crossOps_ok_of_le (o := s) (i := o) (a := b) (b := d) (n := n) (by omega)
    have hg := ops_ok_of_eq g (o := o + b) (r := r + 1) (n := n) (by omega)
    have k₁ := Sim.right hj hX.1 hX.2 e₁
    have k₂ := e₂.left hj (w := passOps s (o + b) c) (m := o + b + c + (r + 1))
      (by rw [widthW_append, hX.2, hg.2]) (passOps_ok_of_le (by omega)).1
    rw [crossOps_succ, crossOps_succ, ← Nat.add_assoc]
    simp only [List.append_assoc] at k₁ k₂ ⊢
    exact k₁.trans k₂

/-- A diagram moves right across a crossing of bundles. -/
theorem sim_crossOps_natural_left {a b : ℕ} (f : KirbyDiagram a b) (s : Bool) (o : ℕ) :
    ∀ (c : ℕ) {r n : ℕ}, n = o + b + c + r →
    Sim j α h n (ops f o ++ crossOps s o b c) (crossOps s o a c ++ ops f (o + c))
  | 0, r, n, hn => by
    rw [crossOps_zero_right, crossOps_zero_right, List.append_nil, List.nil_append]
    exact Sim.refl (ops_ok_of_eq f (o := o) (r := r) (by omega)).1
  | c + 1, r, n, hn => by
    have e₁ := sim_crossOps_natural_left f s o c (r := 1 + r) (n := n) (by omega)
    have e₂ := sim_pass_left (h := h) hj hrev f s (o + c) (r := r) (n := n) (by omega)
    have hL := crossOps_ok_of_le (o := s) (i := o + c) (a := b) (b := 1) (n := n) (by omega)
    have hX := crossOps_ok_of_le (o := s) (i := o) (a := a) (b := c) (n := o + a + (c + 1) + r)
      (by omega)
    have hf := ops_ok_of_eq f (o := o) (r := c + 1 + r) (n := n) (by omega)
    have hf1 := ops_ok_of_eq f (o := o + c + 1) (r := r) (n := n) (by omega)
    have k₀ := (sim_crossOps_add_right (h := h) hj hrev s o c 1 b (n := n) (by omega)).left hj
      (w := ops f o) (m := n) (crossOps_ok_of_le (by omega)).2 hf.1
    have k₁ := Sim.right hj hL.1 hL.2 e₁
    have k₂ := e₂.left hj (w := crossOps s o a c) (m := o + a + (c + 1) + r)
      (by rw [widthW_append, hL.2,
        (ops_ok_of_eq f (o := o + c) (r := 1 + r) (n := n) (by omega)).2]; omega) hX.1
    have k₃ := Sim.right hj hf1.1 (m := o + a + (c + 1) + r) (hf1.2.trans (by omega))
      (sim_crossOps_add_right (h := h) hj hrev s o c 1 a (n := o + a + (c + 1) + r)
        (by omega)).symm
    rw [← Nat.add_assoc]
    simp only [List.append_assoc] at k₀ k₁ k₂ k₃ ⊢
    exact k₀.trans (k₁.trans (k₂.trans k₃))

/-- The first crossing move. -/
theorem sim_crossing_inv (a b o r : ℕ) :
    Sim j α h (o + (a + b) + r)
      (ops ((KirbyDiagram.crossing a b).comp (KirbyDiagram.crossingInv a b)) o)
      (ops (KirbyDiagram.id (a + b)) o) :=
  sim_crossOps_inv hj hrev true o b a (by omega)

/-- The inverse crossing first. -/
theorem sim_inv_crossing (a b o r : ℕ) :
    Sim j α h (o + (b + a) + r)
      (ops ((KirbyDiagram.crossingInv a b).comp (KirbyDiagram.crossing a b)) o)
      (ops (KirbyDiagram.id (b + a)) o) :=
  sim_crossOps_inv hj hrev false o a b (by omega)

/-- Diagrams slide past a crossing. -/
theorem sim_crossing_natural {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram c d)
    (o r : ℕ) :
    Sim j α h (o + (d + b) + r) (ops ((f.tensor g).comp (KirbyDiagram.crossing b d)) o)
      (ops ((KirbyDiagram.crossing a c).comp (g.tensor f)) o) := by
  set n := o + (d + b) + r with hn
  have e₁ := sim_crossOps_natural_right (h := h) hj hrev g true o b (r := r) (n := n) (by omega)
  have e₂ := sim_crossOps_natural_left (h := h) hj hrev f true o c (r := r)
    (n := o + b + c + r) rfl
  have e₃ := (sim_beside (h := h) hj hrev g f o r (n := n) (p := o + d) (p' := o + c)
    (by omega) rfl rfl).symm
  have hX := crossOps_ok_of_le (o := true) (i := o) (a := b) (b := d) (n := n) (by omega)
  have hgb := ops_ok_of_eq g (o := o + b) (r := r) (n := n) (by omega)
  have hg := ops_ok_of_eq g (o := o) (r := b + r) (n := n) (by omega)
  have hfo := ops_ok_of_eq f (o := o) (r := c + r) (n := o + b + c + r) (by omega)
  have hfc := ops_ok_of_eq f (o := o + c) (r := r) (n := o + b + c + r) (by omega)
  have k₁ := e₁.left hj (w := ops f o) (m := o + b + c + r)
    (by rw [widthW_append, hX.2, hgb.2]) hfo.1
  have k₂ := Sim.right hj hg.1 (m := o + b + c + r) (hg.2.trans (by omega)) e₂
  have k₃ := e₃.left hj (w := crossOps true o a c) (m := o + c + a + r)
    (by rw [widthW_append, hg.2.trans (by omega : _ = o + b + c + r), hfc.2])
    (crossOps_ok_of_le (by omega)).1
  simp only [ops, List.append_assoc] at k₁ k₂ k₃ ⊢
  exact k₁.trans (k₂.trans k₃)

/-- A crossing past a compound bundle. -/
theorem sim_crossing_add_right (a b c o r : ℕ) :
    Sim j α h (o + (b + c + a) + r) (ops (KirbyDiagram.crossing a (b + c)) o)
      (ops ((KirbyDiagram.strands (Nat.add_assoc a b c).symm).comp
        (((KirbyDiagram.crossing a b).tensor (KirbyDiagram.id c)).comp
          ((KirbyDiagram.strands (Nat.add_assoc b a c)).comp
            (((KirbyDiagram.id b).tensor (KirbyDiagram.crossing a c)).comp
              (KirbyDiagram.strands (Nat.add_assoc b c a).symm))))) o) := by
  simp only [ops, ops_strands, List.nil_append, List.append_nil]
  exact sim_crossOps_add_right hj hrev true o b c a (by omega)

omit hj hrev in
/-- A compound bundle past a bundle. -/
theorem sim_crossing_add_left (a b c o r : ℕ) :
    Sim j α h (o + (c + (a + b)) + r) (ops (KirbyDiagram.crossing (a + b) c) o)
      (ops ((KirbyDiagram.strands (Nat.add_assoc a b c)).comp
        (((KirbyDiagram.id a).tensor (KirbyDiagram.crossing b c)).comp
          ((KirbyDiagram.strands (Nat.add_assoc a c b).symm).comp
            (((KirbyDiagram.crossing a c).tensor (KirbyDiagram.id b)).comp
              (KirbyDiagram.strands (Nat.add_assoc c a b)))))) o) := by
  simp only [ops, ops_strands, List.nil_append, List.append_nil]
  rw [crossOps_add_left]
  refine Sim.refl ?_
  rw [← crossOps_add_left]
  exact (crossOps_ok_of_le (by omega)).1

end Kirby.KL
