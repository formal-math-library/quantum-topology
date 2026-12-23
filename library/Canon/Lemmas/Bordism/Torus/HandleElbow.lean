/-
Elbows over the objects.
-/
import Canon.Lemmas.Bordism.Torus.BaseObject
import Canon.Lemmas.Bordism.Torus.HandleInvertible

/-!
# The elbows of a saddle handle

On `B × ℝ²`, coordinates `(x, y)`, the cup `(x, 1/4 - (x - 1)² - y²)` is moved straight to the
parabola `(x, x - y² - 1/2)`, and its first function then to `y²/4 - 1`: this is a 1-morphism
from the empty object to the two points `y² = 4` on either side of a handle.  So it is invertible
when the saddle and the circle over `B × ℝ²` are.

## Main definitions

* `HigherBord.parabolaFun`, `HigherBord.elbowFun`: the functions of the elbow.

## Main results

* `HigherBord.Torus.invHor_cell_elbow`: the elbows are invertible.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  FurtherTheorems.TorusCircles
open scoped ContDiff

namespace HigherBord

/-- The parabola `x - y² - 1/2`. -/
def parabolaFun (x y : ℝ) : ℝ := x - y ^ 2 - 1 / 2

/-- The first function `y²/4 - 1` of the elbow. -/
def elbowFun (_x y : ℝ) : ℝ := y ^ 2 / 4 - 1

namespace Cuts

variable {I : Cuts 0 0}

/-- The cups between the circle and the parabola fit. -/
theorem planeFits_parabola (h : ∀ i j, I.left i j = -10 ∧ I.right i j = 10) (p : Icc (0 : ℝ) 1) :
    I.PlaneFits univ univ (fun x _ => x)
      (fun x y => (1 - p.1) * circleFun x y + p.1 * parabolaFun x y) cupCuts := by
  obtain ⟨p, hp0, hp1⟩ := p
  have hφ : ∀ x y, (1 - p) * circleFun x y + p * parabolaFun x y =
      (1 - p) * (1 / 4 - (x - 1) ^ 2) + p * (x - 1 / 2) - y ^ 2 := fun x y => by
    rw [circleFun_apply, parabolaFun]
    ring
  have hdx : ∀ x y, deriv (fun x' => (1 - p) * circleFun x' y + p * parabolaFun x' y) x =
      (1 - p) * (-(2 * (x - 1))) + p := fun x y => by
    simp only [hφ]
    have h1 : HasDerivAt (fun x' : ℝ => 1 / 4 - (x' - 1) ^ 2) (-(2 * (x - 1))) x :=
      ((((hasDerivAt_id x).sub_const 1).fun_pow 2).const_sub _).congr_deriv (by simp)
    have h2 := ((hasDerivAt_id x).sub_const (1 / 2)).const_mul p
    exact (((h1.const_mul (1 - p)).add h2).sub_const _).deriv.trans (by simp)
  have hdy : ∀ x y, deriv (fun y' => (1 - p) * circleFun x y' + p * parabolaFun x y') y =
      -(2 * y) := fun x y => by
    simp only [hφ]
    exact ((((hasDerivAt_id y).fun_pow 2).const_sub _).congr_deriv (by simp)).deriv
  have hin : ∀ x y, cupCuts.InBox ![x, (1 - p) * circleFun x y + p * parabolaFun x y] →
      (-1 / 8 < x ∧ x < 9 / 8) ∧ -1 / 16 < (1 - p) * (1 / 4 - (x - 1) ^ 2) + p * (x - 1 / 2) -
        y ^ 2 ∧ (1 - p) * (1 / 4 - (x - 1) ^ 2) + p * (x - 1 / 2) - y ^ 2 < 1 / 16 :=
    fun x y hb => ⟨hb 0, hφ x y ▸ hb 1⟩
  have low : ∀ x, -1 / 8 < x → x ≤ 1 / 8 →
      (1 - p) * (1 / 4 - (x - 1) ^ 2) + p * (x - 1 / 2) ≤ -1 / 8 := fun x h1 h2 => by
    have := mul_le_mul_of_nonneg_left (show 1 / 4 - (x - 1) ^ 2 ≤ -1 / 8 by nlinarith)
      (sub_nonneg.2 hp1)
    have := mul_le_mul_of_nonneg_left (show x - 1 / 2 ≤ -1 / 8 by linarith) hp0
    linarith
  have high : ∀ x, 7 / 8 ≤ x → x < 9 / 8 →
      1 / 8 ≤ (1 - p) * (1 / 4 - (x - 1) ^ 2) + p * (x - 1 / 2) := fun x h1 h2 => by
    have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ 1 / 4 - (x - 1) ^ 2 by nlinarith)
      (sub_nonneg.2 hp1)
    have := mul_le_mul_of_nonneg_left (show 1 / 8 ≤ x - 1 / 2 by linarith) hp0
    linarith
  have hzone : ∀ x, -1 / 8 < x → x < 9 / 8 → I.Zone x := fun x h0 h1 =>
    ⟨0, (h 0 0).1.trans_le (by linarith), (show x ≤ 10 by linarith).trans_eq (h 0 0).2.symm⟩
  refine ⟨fun x y _ hb => ?_, fun x y _ hb j _ _ => ?_, fun x y _ hb j hlo hhi => ?_⟩ <;>
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hin x y hb
  · refine ⟨Fin.forall_fin_two.2 ⟨⟨(h _ _).1.trans_lt ?_, lt_of_lt_of_eq ?_ (h _ _).2.symm⟩,
      ⟨(h _ _).1.trans_lt ?_, lt_of_lt_of_eq ?_ (h _ _).2.symm⟩⟩, mem_univ _⟩
    · show -10 < x; linarith
    · show x < 10; linarith
    all_goals
      have := mul_le_mul_of_nonneg_left
        (show 1 / 4 - (x - 1) ^ 2 ≤ 1 by nlinarith [sq_nonneg (x - 1)]) (sub_nonneg.2 hp1)
      have := mul_le_mul_of_nonneg_left (show x - 1 / 2 ≤ 1 by linarith) hp0
    · show -10 < y; nlinarith
    · show y < 10; nlinarith
  · refine Or.inr ⟨hzone x h0 h0', ?_⟩
    rw [hdx, hdy]
    by_contra hc
    push Not at hc
    obtain ⟨hx, hy⟩ := hc
    obtain rfl : y = 0 := by linarith
    have hlt : x < 7 / 8 := lt_of_not_ge fun hx => by
      have := high x hx h0'
      linarith
    rcases eq_or_lt_of_le hp0 with hp | hp
    · subst hp
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hp1) (show 0 ≤ 1 - x by linarith)]
  · refine ⟨hzone x h0 h0', ?_⟩
    rw [deriv_id'', hdy, deriv_const, zero_mul, sub_zero, one_mul]
    intro hy
    obtain rfl : y = 0 := by linarith
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · have := low x h0 hhi
      linarith
    · have := high x hlo h0'
      linarith

/-- The first function of the parabola moves to that of the elbow, and the intervals to those of
the side `r` of a handle. -/
theorem planeFits_elbow (h : ∀ i j, I.left i j = -10 ∧ I.right i j = 10) (r : Fin 2)
    (p : Icc (0 : ℝ) 1) :
    I.PlaneFits univ univ (fun x y => (1 - p.1) * x + p.1 * elbowFun x y) parabolaFun
      (Cuts.lerp cupCuts (mk TorusHandle.handleStrips (TorusHandle.sideTimes r)) p) := by
  obtain ⟨p, hp0, hp1⟩ := p
  have htimes : -1 ≤ (TorusHandle.sideTimes r).a 0 (ExtSimplex.vertex 0) ∧
      (TorusHandle.sideTimes r).b 0 (ExtSimplex.vertex 0) ≤ 1 := by
    fin_cases r
    · exact ⟨show (-1 : ℝ) ≤ 1 / 2 by norm_num, show (1 : ℝ) ≤ 1 by norm_num⟩
    · exact ⟨show (-1 : ℝ) ≤ -1 by norm_num, show (-(1 / 2) : ℝ) ≤ 1 by norm_num⟩
  have hin : ∀ x y, (Cuts.lerp cupCuts (mk TorusHandle.handleStrips (TorusHandle.sideTimes r))
      ⟨p, hp0, hp1⟩).InBox ![(1 - p) * x + p * elbowFun x y, parabolaFun x y] →
      (1 - p) * x + p * (y ^ 2 / 4 - 1) < (1 - p) * (9 / 8) + p * (1 / 4) ∧
      -(1 / 16) * (1 - p) - p < x - y ^ 2 - 1 / 2 ∧
        x - y ^ 2 - 1 / 2 < 1 / 16 * (1 - p) + p := fun x y hb => by
    obtain ⟨-, h0⟩ := hb 0
    obtain ⟨h1, h1'⟩ := hb 1
    change (1 - p) * x + p * (y ^ 2 / 4 - 1) < (1 - p) * (9 / 8) + p * (1 / 4) at h0
    change (1 - p) * (-1 / 16) + p * (TorusHandle.sideTimes r).a 0 _ < x - y ^ 2 - 1 / 2 at h1
    change x - y ^ 2 - 1 / 2 < (1 - p) * (1 / 16) + p * (TorusHandle.sideTimes r).b 0 _ at h1'
    have := mul_le_mul_of_nonneg_left htimes.1 hp0
    have := mul_le_mul_of_nonneg_left htimes.2 hp0
    exact ⟨h0, by linarith, by linarith⟩
  have hy : ∀ {x y : ℝ}, (1 - p) * x + p * (y ^ 2 / 4 - 1) < (1 - p) * (9 / 8) + p * (1 / 4) →
      -(1 / 16) * (1 - p) - p < x - y ^ 2 - 1 / 2 → y ^ 2 < 7 := fun {x y} h0 h1 => by
    by_contra hy
    have := mul_le_mul_of_nonneg_left (show y ^ 2 + 1 / 2 - 1 / 16 * (1 - p) - p ≤ x by linarith)
      (sub_nonneg.2 hp1)
    nlinarith
  have hzone : ∀ {x y : ℝ}, (1 - p) * x + p * (y ^ 2 / 4 - 1) < (1 - p) * (9 / 8) + p * (1 / 4) →
      -(1 / 16) * (1 - p) - p < x - y ^ 2 - 1 / 2 →
      x - y ^ 2 - 1 / 2 < 1 / 16 * (1 - p) + p → I.Zone x := fun {x y} h0 h1 h2 =>
    ⟨0, (h 0 0).1.trans_le (by nlinarith), (show x ≤ 10 by nlinarith [hy h0 h1]).trans_eq
      (h 0 0).2.symm⟩
  have hTx : ∀ x y, deriv (fun x' => parabolaFun x' y) x = 1 := fun x y => by
    simp [parabolaFun]
  have hTy : ∀ x y, deriv (parabolaFun x) y = -(2 * y) := fun x y =>
    ((((hasDerivAt_id y).fun_pow 2).const_sub x).sub_const (1 / 2)).deriv.trans (by simp)
  have hSx : ∀ x y, deriv (fun x' => (1 - p) * x' + p * elbowFun x' y) x = 1 - p := fun x y => by
    simp [elbowFun]
  have hSy : ∀ x y, deriv (fun y' => (1 - p) * x + p * elbowFun x y') y = p * (y / 2) := fun x y =>
    ((((((hasDerivAt_id y).fun_pow 2).div_const 4).sub_const 1).const_mul p).const_add
      ((1 - p) * x)).deriv.trans (by simp; left; ring)
  refine ⟨fun x y _ hb => ?_, fun x y _ hb j _ _ => ?_, fun x y _ hb j hlo hhi => ?_⟩ <;>
    obtain ⟨h0, h1, h2⟩ := hin x y hb
  · refine ⟨Fin.forall_fin_two.2 ⟨⟨(h _ _).1.trans_lt ?_, lt_of_lt_of_eq ?_ (h _ _).2.symm⟩,
      ⟨(h _ _).1.trans_lt ?_, lt_of_lt_of_eq ?_ (h _ _).2.symm⟩⟩, mem_univ _⟩
    all_goals have := hy h0 h1
    · show -10 < x; nlinarith
    · show x < 10; nlinarith
    · show -10 < y; nlinarith
    · show y < 10; nlinarith
  · exact Or.inr ⟨hzone h0 h1 h2, Or.inl (by rw [hTx]; exact one_ne_zero)⟩
  · refine ⟨hzone h0 h1 h2, ?_⟩
    rw [hSx, hSy, hTx, hTy, mul_one]
    intro he
    obtain rfl : y = 0 := by
      have : (-(2 - 3 / 2 * p)) * y = 0 := by linear_combination he
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := by
      rcases j with ⟨_ | _ | j, hj⟩
      exacts [Or.inl rfl, Or.inr rfl, absurd hj (show ¬ j + 2 < 2 by omega)]
    · change (1 - p) * x + p * (0 ^ 2 / 4 - 1) ≤ (1 - p) * (1 / 8) + p * (-(17 / 4)) at hhi
      nlinarith
    · change (1 - p) * (7 / 8) + p * (-(1 / 4)) ≤ (1 - p) * x + p * (0 ^ 2 / 4 - 1) at hlo
      nlinarith

end Cuts

namespace Torus

variable {κ : Type} [Fintype κ] {a : κ → ℕ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **The elbows are invertible** when the saddles and the closed products `B × S¹` are. -/
theorem invHor_cell_elbow (hC : IsSymmetricMonoidalComplete C) (hn : n = ∑ i, a i + 2)
    (hP : ClosedInvertible Z (sphereDims a 1)) (hS : SaddleInvertible Z a) (r : Fin 2)
    (N : StructuredSubset F E n (PlaneSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    (hf : ContDiff ℝ ∞ (planeMap elbowFun parabolaFun ∘ (Prod.snd : PlaneSpace a → _)))
    (h : N.Fits (planeMap elbowFun parabolaFun ∘ Prod.snd)
      (Cuts.mk TorusHandle.handleStrips (TorusHandle.sideTimes r))) :
    InvHor C Z (N.cell _ hf _ h) := by
  let I : Cuts 0 0 := Cuts.mk (IntSimplex.const 0 0 (-10) 10 (by norm_num))
    (IntSimplex.const 0 0 (-10) 10 (by norm_num))
  have hI : ∀ i j, I.left i j = -10 ∧ I.right i j = 10 :=
    Fin.forall_fin_two.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  have hcup : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.cupCuts :=
    fits_cupFun N hN fun h => Cuts.planeFits_cupCuts h 1
  have key := invHor_cell_cup_of_circleInvertible hC
    (circleInvertible_of_closedInvertible hC hP hn N hN) (hS N hN) hcup
  -- from the circle to the parabola
  let T' : ℝ → ℝ → ℝ → ℝ := fun p x y => (1 - p) * circleFun x y + p * parabolaFun x y
  have hc : ∀ j, ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => z.1 j := fun j =>
    (contDiff_apply ℝ ℝ j).comp contDiff_fst
  have hpara : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ => parabolaFun (z.1 0) (z.1 1) :=
    ((hc 0).sub ((hc 1).pow 2)).sub contDiff_const
  have hT' : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      planeMap (fun x _ => x) (T' z.2) z.1 := by
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hc 0, ?_⟩)
    show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      (1 - z.2) * circleFun (z.1 0) (z.1 1) + z.2 * parabolaFun (z.1 0) (z.1 1)
    exact ((contDiff_const.sub contDiff_snd).mul
      ((contDiff_pi.1 (contDiff_planeMap_cupFun_apply 1) 1).comp contDiff_fst)).add
      (contDiff_snd.mul hpara)
  let S' : ℝ → ℝ → ℝ → ℝ := fun p x y => (1 - p) * x + p * elbowFun x y
  have hS' : ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      planeMap (S' z.2) parabolaFun z.1 := by
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, hpara⟩)
    show ContDiff ℝ ∞ fun z : (Fin (1 + 1) → ℝ) × ℝ =>
      (1 - z.2) * z.1 0 + z.2 * ((z.1 1) ^ 2 / 4 - 1)
    exact ((contDiff_const.sub contDiff_snd).mul (hc 0)).add
      (contDiff_snd.mul ((((hc 1).pow 2).div_const 4).sub contDiff_const))
  have hTp : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (fun x _ => x) (T' p)) := fun p =>
    hT'.comp (contDiff_id.prodMk contDiff_const)
  have hSp : ∀ p : ℝ, ContDiff ℝ ∞ (planeMap (S' p) parabolaFun) := fun p =>
    hS'.comp (contDiff_id.prodMk contDiff_const)
  have hbig := fits_snd N hN I
  have h₀ : N.Fits (planeMap (fun x _ => x) (T' 0) ∘ Prod.snd) Cuts.cupCuts :=
    hbig.comp_planeMap contDiff_snd (hTp 0) (fun _ _ => mem_univ _)
      (Cuts.planeFits_parabola hI 0)
  have h₁ : N.Fits (planeMap (fun x _ => x) (T' 1) ∘ Prod.snd) Cuts.cupCuts :=
    hbig.comp_planeMap contDiff_snd (hTp 1) (fun _ _ => mem_univ _)
      (Cuts.planeFits_parabola hI 1)
  have e₁ := StructuredSubset.piZero_mk_cell_eq_of_planeMap (S' := fun _ x _ => x) (T' := T')
    (R := univ) (J₀ := Cuts.cupCuts) (J₁ := Cuts.cupCuts) hbig contDiff_snd hT'
    (fun _ _ => mem_univ _)
    (fun p => (Cuts.lerp_self Cuts.cupCuts p).symm ▸ Cuts.planeFits_parabola hI p)
    (hf₀ := (hTp 0).comp contDiff_snd) (hf₁ := (hTp 1).comp contDiff_snd) h₀ h₁
  have eT₀ : planeMap (fun x _ => x) (T' 0) ∘ Prod.snd =
      planeMap (fun x _ => x) circleFun ∘ (Prod.snd : PlaneSpace a → _) :=
    funext fun v => funext fun i => by fin_cases i <;> simp [T', planeMap]
  have eS₀ : planeMap (S' 0) parabolaFun ∘ Prod.snd =
      planeMap (fun x _ => x) (T' 1) ∘ (Prod.snd : PlaneSpace a → _) :=
    funext fun v => funext fun i => by fin_cases i <;> simp [S', T', planeMap]
  have eS₁ : planeMap (S' 1) parabolaFun ∘ Prod.snd =
      planeMap elbowFun parabolaFun ∘ (Prod.snd : PlaneSpace a → _) :=
    funext fun v => funext fun i => by fin_cases i <;> simp [S', planeMap]
  -- from the parabola to the elbow
  have k₀ : N.Fits (planeMap (S' 0) parabolaFun ∘ Prod.snd) Cuts.cupCuts := eS₀ ▸ h₁
  have k₁ : N.Fits (planeMap (S' 1) parabolaFun ∘ Prod.snd)
      (Cuts.mk TorusHandle.handleStrips (TorusHandle.sideTimes r)) := eS₁ ▸ h
  have e₂ := StructuredSubset.piZero_mk_cell_eq_of_planeMap (S' := S')
    (T' := fun _ => parabolaFun) (R := univ) hbig contDiff_snd hS' (fun _ _ => mem_univ _)
    (fun p => Cuts.planeFits_elbow hI r p)
    (hf₀ := (hSp 0).comp contDiff_snd) (hf₁ := (hSp 1).comp contDiff_snd) k₀ k₁
  rw [← N.cell_congr (hf := (hTp 0).comp contDiff_snd) h₀ hcup eT₀ rfl] at key
  rw [← N.cell_congr (hf := (hSp 1).comp contDiff_snd) k₁ h eS₁ rfl]
  have key' := (invHor_congr hC e₁).1 key
  rw [← N.cell_congr (hf := (hSp 0).comp contDiff_snd) k₀ h₁ eS₀ rfl] at key'
  exact (invHor_congr hC e₂).1 key'

end Torus

end HigherBord
