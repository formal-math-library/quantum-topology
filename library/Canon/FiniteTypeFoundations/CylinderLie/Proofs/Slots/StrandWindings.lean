/-
The turns about strands which rise detect the classes off the strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Window
import Canon.Lemmas.FiniteTypeFoundations.Topology.TubeFirstHomology
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Turns about rising strands

Let finitely many strands in space be graphs over the height, apart at every height.  A class off
the strands which turns about no strand is zero: by the Mayer–Vietoris sequence the classes which
die when a strand is filled in come from its punctured tube, which has the homology of a circle.

## Main definitions

* `FiniteTypeFoundations.Slots.strandOffset`: the horizontal place beside a strand.
* `FiniteTypeFoundations.Slots.turnMap`: the direction from a strand.

## Main results

* `FiniteTypeFoundations.Slots.eq_zero_of_map_turnMap`: the turns detect the classes.
-/

open Set Topology AlgebraicTopology SingularHomology

noncomputable section

namespace FiniteTypeFoundations.Slots

/-- The horizontal place of a point beside the strand at `c t` at the height `t`. -/
def strandOffset (c : ℝ → ℂ) (x : Space) : ℂ :=
  ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I) - c (x 2)

/-- The point at the place `w` and the height `t`. -/
def heightPoint (w : ℂ) (t : ℝ) : Space := !₂[w.re, w.im, t]

theorem strandOffset_heightPoint (c : ℝ → ℂ) (w : ℂ) (t : ℝ) :
    strandOffset c (heightPoint w t) = w - c t := by
  simp [strandOffset, heightPoint]

theorem heightPoint_two (w : ℂ) (t : ℝ) : heightPoint w t 2 = t := by simp [heightPoint]

theorem heightPoint_strandOffset (c : ℝ → ℂ) (x : Space) :
    heightPoint (c (x 2) + strandOffset c x) (x 2) = x := by
  ext i
  fin_cases i <;> simp [heightPoint, strandOffset]

theorem continuous_heightPoint : Continuous fun q : ℂ × ℝ => heightPoint q.1 q.2 := by
  unfold heightPoint
  fun_prop

theorem continuous_strandOffset {c : ℝ → ℂ} (hc : Continuous c) :
    Continuous (strandOffset c) := by
  unfold strandOffset
  fun_prop

/-- The direction from the strand at `c`, on a part of space off it. -/
def turnMap {c : ℝ → ℂ} (hc : Continuous c) {S : Set Space}
    (hS : ∀ x ∈ S, strandOffset c x ≠ 0) : C(S, Circle) :=
  Circle.unitDirection ⟨fun x => strandOffset c x,
    (continuous_strandOffset hc).comp continuous_subtype_val⟩ fun x => hS x x.2

variable {ι : Type} {c : ι → ℝ → ℂ} (hc : ∀ i, Continuous (c i))
  (hne : ∀ i j, i ≠ j → ∀ t, c i t ≠ c j t)

/-- The part of space off some of the strands. -/
def offStrands (c : ι → ℝ → ℂ) (s : Finset ι) : Set Space :=
  {x | ∀ i ∈ s, strandOffset (c i) x ≠ 0}

include hc in
theorem isOpen_offStrands (s : Finset ι) : IsOpen (offStrands c s) := by
  rw [show offStrands c s = ⋂ i ∈ s, (strandOffset (c i)) ⁻¹' {0}ᶜ from by
    ext x; simp [offStrands]]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_compl_singleton.preimage (continuous_strandOffset (hc i))

include hc hne in
/-- The classes off some of the strands which turn about none of them are zero. -/
theorem eq_zero_of_map_turnMap_finset [DecidableEq ι] : ∀ (s : Finset ι)
    (u : integralH1 ↥(offStrands c s)),
    (∀ i (hi : i ∈ s),
      integralH1.map (turnMap (hc i) (S := offStrands c s) fun _ hx => hx i hi) u = 0) → u = 0 := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u _
    have hcv : Convex ℝ (offStrands c ∅) := by
      rw [show offStrands c ∅ = univ from eq_univ_of_forall fun x => by simp [offStrands]]
      exact convex_univ
    have : ContractibleSpace ↥(offStrands c ∅) :=
      hcv.contractibleSpace ⟨0, by simp [offStrands]⟩
    have : Subsingleton (integralH1 ↥(offStrands c ∅)) :=
      AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace _ one_ne_zero _
    exact Subsingleton.elim _ _
  | @insert j s hj ih =>
    intro u hu
    -- a positive width below the distances to the other strands
    let β : ℝ → ℝ := fun t => (2 * (1 + ∑ i ∈ s, ‖c i t - c j t‖⁻¹))⁻¹
    have hsum : ∀ t, 0 ≤ ∑ i ∈ s, ‖c i t - c j t‖⁻¹ := fun t =>
      Finset.sum_nonneg fun i _ => inv_nonneg.2 (norm_nonneg _)
    have hβ : ∀ t, 0 < β t := fun t => by
      have := hsum t
      positivity
    have hβc : Continuous β := by
      refine (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i hi => ?_))
        ).inv₀ fun t => (by linarith [hsum t] : (0 : ℝ) < 2 * (1 + ∑ i ∈ s, ‖c i t - c j t‖⁻¹)).ne'
      exact (((hc i).sub (hc j)).norm).inv₀ fun t =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 (hne i j (fun e => hj (e ▸ hi)) t))
    have hβlt : ∀ i ∈ s, ∀ t, β t < ‖c i t - c j t‖ := fun i hi t => by
      have hd : 0 < ‖c i t - c j t‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (hne i j (fun e => hj (e ▸ hi)) t))
      refine inv_lt_of_inv_lt₀ hd ?_
      have := Finset.single_le_sum (f := fun i => ‖c i t - c j t‖⁻¹)
        (fun k _ => inv_nonneg.2 (norm_nonneg _)) hi
      linarith [inv_pos.2 hd]
    let A := offStrands c (insert j s)
    let B : Set Space := {x | ‖strandOffset (c j) x‖ < β (x 2)}
    let Q : Set Space := {x | x ∈ B ∧ strandOffset (c j) x ≠ 0}
    let S := offStrands c s
    have hBS : B ⊆ S := fun x hx i hi h0 => by
      have e : strandOffset (c j) x = c i (x 2) - c j (x 2) := by
        simp only [strandOffset, sub_eq_zero] at h0 ⊢
        rw [h0]
      have hx' : ‖strandOffset (c j) x‖ < β (x 2) := hx
      rw [e] at hx'
      exact lt_asymm hx' (hβlt i hi _)
    have hA : ∀ x, x ∈ A ↔ strandOffset (c j) x ≠ 0 ∧ x ∈ S := fun x => by
      simp [A, S, offStrands]
    have hsq : IsCoverSquare Q A B S := ⟨isOpen_offStrands hc _,
      isOpen_lt (continuous_strandOffset (hc j)).norm (hβc.comp (PiLp.continuous_apply 2 _ 2)), by
        ext x
        exact ⟨fun h => ⟨h.2, ((hA x).1 h.1).1⟩, fun h => ⟨(hA x).2 ⟨h.2, hBS h.1⟩, h.1⟩⟩, by
        ext x
        refine ⟨fun h => h.elim (fun hx => ((hA x).1 hx).2) (fun hx => hBS hx), fun hx => ?_⟩
        by_cases h0 : strandOffset (c j) x = 0
        · exact .inr (show ‖strandOffset (c j) x‖ < β (x 2) by rw [h0, norm_zero]; exact hβ _)
        · exact .inl ((hA x).2 ⟨h0, hx⟩)⟩
    let M := ModuleCat.of ℤ (ULift.{0} ℤ)
    let a : C(Q, A) := restrictPair (ContinuousMap.id _) hsq.subset_left
    let b : C(A, S) := restrictPair (ContinuousMap.id _) hsq.left_subset
    have h0 : integralH1.map b u = 0 := ih _ fun i hi => by
      rw [← integralH1.map_comp_apply]
      exact hu i (Finset.mem_insert_of_mem hi)
    obtain ⟨z, hz, -⟩ := (hsq.incl_eq_incl_iff M 1 u 0).1 (h0.trans (map_zero _).symm)
    change integralH1.map a z = u at hz
    let p : C(Q, Circle) := turnMap (hc j) fun x hx => hx.2
    have hp : integralH1.map p z = 0 := by
      have := hu j (Finset.mem_insert_self j s)
      rw [← hz, ← integralH1.map_comp_apply] at this
      exact this
    -- the punctured tube is a circle
    have hmem : ∀ (ρ t : ℝ) (v : ℂ), 0 < ρ → ρ < 1 → ‖v‖ = 1 →
        heightPoint (c j t + ((β t * ρ : ℝ) : ℂ) * v) t ∈ Q := fun ρ t v h₀ h₁ hv => by
      have hnorm : ‖((β t * ρ : ℝ) : ℂ) * v‖ = β t * ρ := by
        rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg]
        exact (mul_pos (hβ t) h₀).le
      refine ⟨?_, ?_⟩
      · show ‖strandOffset _ _‖ < β _
        rw [strandOffset_heightPoint, add_sub_cancel_left, heightPoint_two, hnorm]
        exact mul_lt_of_lt_one_right (hβ t) h₁
      · rw [strandOffset_heightPoint, add_sub_cancel_left]
        exact fun h => (mul_pos (hβ t) h₀).ne' (hnorm ▸ norm_eq_zero.2 h)
    let s₀ : C(Circle, Q) := ⟨fun z => ⟨_, hmem (1 / 2) 0 z (by norm_num) (by norm_num)
      (Circle.norm_coe z)⟩, (continuous_heightPoint.comp (by fun_prop :
        Continuous fun z : Circle => (c j 0 + ((β 0 * (1 / 2) : ℝ) : ℂ) * z, (0 : ℝ)))).subtype_mk
          _⟩
    let ρ : unitInterval × Q → ℝ := fun a =>
      (1 - (a.1 : ℝ)) * (1 / 2) + a.1 * (‖strandOffset (c j) a.2‖ / β ((a.2 : Space) 2))
    have hρ : ∀ a, 0 < ρ a ∧ ρ a < 1 := fun a => by
      have h1 : 0 < ‖strandOffset (c j) a.2‖ / β ((a.2 : Space) 2) :=
        div_pos (norm_pos_iff.2 a.2.2.2) (hβ _)
      have h2 : ‖strandOffset (c j) a.2‖ / β ((a.2 : Space) 2) < 1 :=
        (div_lt_one (hβ _)).2 a.2.2.1
      obtain ⟨⟨r, hr0, hr1⟩, x⟩ := a
      rcases hr0.lt_or_eq with h | h
      · constructor <;> simp only [ρ] <;> nlinarith
      · subst h
        norm_num [ρ]
    have hρc : Continuous ρ := by
      have hoff : Continuous fun a : unitInterval × Q => strandOffset (c j) a.2 :=
        (continuous_strandOffset (hc j)).comp (by fun_prop)
      have hb : Continuous fun a : unitInterval × Q => β ((a.2 : Space) 2) := hβc.comp (by fun_prop)
      exact ((continuous_const.sub (by fun_prop)).mul continuous_const).add
        ((show Continuous fun a : unitInterval × Q => (a.1 : ℝ) by fun_prop).mul
          (hoff.norm.div hb fun a => (hβ _).ne'))
    let H : C(unitInterval × Q, Q) :=
      ⟨fun a => ⟨heightPoint (c j (a.1 * (a.2 : Space) 2) +
          ((β (a.1 * (a.2 : Space) 2) * ρ a : ℝ) : ℂ) * (p a.2 : ℂ)) (a.1 * (a.2 : Space) 2),
        hmem _ _ _ (hρ a).1 (hρ a).2 (Circle.norm_coe _)⟩, by
        have ht : Continuous fun a : unitInterval × Q => (a.1 : ℝ) * (a.2 : Space) 2 := by fun_prop
        refine (continuous_heightPoint.comp
          ((((hc j).comp ht).add ?_).prodMk ht)).subtype_mk _
        exact (Complex.continuous_ofReal.comp ((hβc.comp ht).mul hρc)).mul (by fun_prop)⟩
    have hhom : (s₀.comp p).Homotopic (ContinuousMap.id _) := by
      refine ⟨⟨H, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩⟩
      · show heightPoint _ _ = heightPoint _ _
        simp [ρ]
      · show heightPoint _ _ = x.1
        have hn : ‖strandOffset (c j) x‖ ≠ 0 := norm_ne_zero_iff.2 x.2.2
        have hb : β ((x : Space) 2) ≠ 0 := (hβ _).ne'
        refine Eq.trans ?_ (heightPoint_strandOffset (c j) x.1)
        have hpx : (p x : ℂ) = strandOffset (c j) x / (‖strandOffset (c j) x‖ : ℂ) := rfl
        rw [hpx]
        simp only [ρ, Icc.coe_one, one_mul, sub_self, zero_mul, zero_add]
        rw [mul_div_cancel₀ _ hb, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn)]
    have hz0 : z = 0 := by
      have e := congrArg (fun φ => φ z) (integralH1.map_eq_of_homotopic hhom)
      rw [integralH1.map_id, LinearMap.id_apply] at e
      rw [← e]
      show integralH1.map (s₀.comp p) z = 0
      rw [integralH1.map_comp_apply, hp, map_zero]
    rw [← hz, hz0, map_zero]

include hne in
/-- **A class which turns about no strand is zero.** -/
theorem eq_zero_of_map_turnMap [Fintype ι] {S : Set Space}
    (hS : ∀ x, x ∈ S ↔ ∀ i, strandOffset (c i) x ≠ 0) (u : integralH1 S)
    (hu : ∀ i, integralH1.map (turnMap (hc i) fun x hx => (hS x).1 hx i) u = 0) : u = 0 := by
  classical
  obtain rfl : S = offStrands c Finset.univ := Set.ext fun x => (hS x).trans (by simp [offStrands])
  exact eq_zero_of_map_turnMap_finset hc hne _ u fun i _ => hu i

end FiniteTypeFoundations.Slots

end
