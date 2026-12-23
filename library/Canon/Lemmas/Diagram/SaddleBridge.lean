/-
A saddle of plane diagrams is a merge or a split of labelled codes.
-/
import Canon.Lemmas.Diagram.PlaneCode
import Canon.Lemmas.Diagram.SaddleLabels
import Canon.Lemmas.Diagram.SaddleResolve
import Canon.Lemmas.Diagram.SaddleStations
import Canon.Lemmas.Diagram.SaddleSwitch
import Canon.Lemmas.Diagram.SaddleShare
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.SaddleMergeSplit

/-!
# Saddles of plane diagrams on labelled codes

Two plane diagrams that differ by a saddle in a round disc are the two smoothings of one crossing
of a code `Q`, placed at the disc (`Diagram.PlaneDiagram.exists_saddleCode`; for a saddle read in
either direction, `Diagram.PlaneDiagram.exists_saddleCode_of_isSaddleIn`).  Every edge of the
cube of resolutions of `Q` merges two circles or splits one, so labelled codes of the two
diagrams differ by a merge or by a split, and the labels of curves with a common branch off the
disc are related by the step (`Diagram.PlaneDiagram.IsSaddleIn.exists_isLabelledStep`).
-/

open Metric Set

namespace Diagram

namespace PlaneDiagram

variable {ι : Type*} {n n' : ℕ}

/-- Four points in counterclockwise order on a circle are different. -/
theorem IsCcwOn.injective {a : Fin 4 → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r) (h : IsCcwOn a x r) : Function.Injective a := by
  obtain ⟨α, hα, hlt, ha⟩ := h
  have key : ∀ k k' : Fin 4, k < k' → a k ≠ a k' := by
    intro k k' hkk' heq
    rw [ha k, ha k', add_right_inj] at heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hang : (α k : Real.Angle) = α k' :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1)
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
    obtain ⟨m, hm⟩ := hang
    have e1 : α k < α k' := hα hkk'
    have e2 : α k' ≤ α 3 := hα.monotone (Fin.le_last k')
    have e3 : α 0 ≤ α k := hα.monotone (Fin.zero_le k)
    have hm0 : (m : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hm1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    have hm0' : m < 0 := by exact_mod_cast hm0
    have hm1' : -1 < m := by exact_mod_cast hm1
    omega
  intro k k' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt' | hgt
  · exact key k k' hlt' heq
  · exact key k' k hgt heq.symm

/-- **The code of a saddle.**  Let `a 0`, `a 1`, `a 2`, `a 3` be four different points of the
circle of radius `r` about `x`.  Let the plane diagrams `D` and `D'` have the same branches, with
the same directions and overcrossings, off the open disc; let `D` consist, in the closed disc, of
an arc from `a 0` to `a 3` and an arc from `a 2` to `a 1`, and `D'` of an arc from `a 0` to `a 1`
and an arc from `a 2` to `a 3`, all without crossings; let a straight segment join the two arcs of
`D` on their right.  Then there is a code `Q` with a crossing `c`, placed on both diagrams off
the disc with every dart on a common branch, such that `D` consists, in the disc, of the two arcs
of the `0`-smoothing of `c`, and `D'` of the two arcs of the `1`-smoothing. -/
theorem exists_saddleCode {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {a : ZMod 4 → EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ j, a j ∈ sphere x r) (hinj : Function.Injective a)
    (h1 : ∀ i s, D i s ∉ ball x r →
      ∃ j t, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (h2 : ∀ j t, D' j t ∉ ball x r →
      ∃ i s, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (hD : D.HasArcsIn x r ![a 0, a 2] ![a 3, a 1])
    (hD' : D'.HasArcsIn x r ![a 0, a 2] ![a 1, a 3])
    (hb : D.HasRightBridgeIn x r (a 0) (a 2)) :
    ∃ (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin n)
      (par : Q.Dart → ℝ) (comp' : Q.Dart → Fin n') (par' : Q.Dart → ℝ),
      Q.IsSaddleMarking c out D x r comp par ∧ Q.HasSaddleArcs c false D x r comp par ∧
        Q.IsSaddleMarking c out D' x r comp' par' ∧ Q.HasSaddleArcs c true D' x r comp' par' ∧
        ∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d) := by
  obtain ⟨Q, c, out, comp, par, hodd, hm, hpos⟩ := D.exists_isSaddleMarking ha hinj hD hb
  obtain ⟨comp', par', hm', hsb⟩ := hm.transfer hD'.1 h1 h2
  have hpos' : ∀ j, D' (comp' (c, j)) (par' (c, j)) = a j := fun j =>
    (hsb (c, j)).1.trans (hpos j)
  have hov : ∀ j : ZMod 4, Q.isOver (c, j) = (decide (j = 1 ∨ j = 3) == false) := fun j => by
    rw [Q.isOver_eq, hodd]
  have hs0f : Q.smooth (fun _ => false) (c, 0) = (c, 3) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs2f : Q.smooth (fun _ => false) (c, 2) = (c, 1) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs0t : Q.smooth (fun _ => true) (c, 0) = (c, 1) := by
    unfold PD.smooth
    rw [hov]
    rfl
  have hs2t : Q.smooth (fun _ => true) (c, 2) = (c, 3) := by
    unfold PD.smooth
    rw [hov]
    rfl
  refine ⟨Q, c, out, comp, par, comp', par', hm, hm.hasSaddleArcs ?_, hm',
    hm'.hasSaddleArcs ?_, hsb⟩
  · rw [hs0f, hs2f, hpos, hpos, hpos, hpos]
    exact hD
  · rw [hs0t, hs2t, hpos', hpos', hpos', hpos']
    exact hD'

/-- **The code of a saddle read in either direction.**  Let the plane diagrams `D` and `D'`
differ by a saddle in a round disc, read from `D` to `D'` or from `D'` to `D`.  Then there is a
code `Q` with a crossing `c`, placed on both diagrams off the disc with every dart on a common
branch, such that `D` consists, in the disc, of the two arcs of the `0`-smoothing of `c`, and `D'`
of the two arcs of the `1`-smoothing.

In both directions the four darts at `c` sit at the four points of the boundary circle in their
counterclockwise order, and the segment that joins the two arcs of the first diagram of the saddle
on their right is handed to the code: for the saddle read backwards, `Q` is the code of the saddle
read forwards with the crossing `c` changed, which exchanges its two smoothings. -/
theorem exists_saddleCode_of_isSaddleIn {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r) :
    ∃ (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin n)
      (par : Q.Dart → ℝ) (comp' : Q.Dart → Fin n') (par' : Q.Dart → ℝ),
      Q.IsSaddleMarking c out D x r comp par ∧ Q.HasSaddleArcs c false D x r comp par ∧
        Q.IsSaddleMarking c out D' x r comp' par' ∧ Q.HasSaddleArcs c true D' x r comp' par' ∧
        (∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d)) ∧
        (∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t) ∧
        ∀ j t, D' j t ∉ ball x r → ∃ i s, D.SameBranch D' i s j t := by
  rcases h with ⟨hr, h1, h2, a, hccw, hD, hD', hb⟩ | ⟨hr, h1, h2, a, hccw, hD', hD, hb⟩
  · obtain ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, hsb⟩ :=
      exists_saddleCode (fun j => hccw.mem_sphere hr.le j) (hccw.injective hr) h1 h2 hD hD' hb
    exact ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, hsb,
      fun i s hs => (h1 i s hs).imp fun j hj => hj.imp fun t ht => ht.1,
      fun j t ht => (h2 j t ht).imp fun i hi => hi.imp fun s hs => hs.1⟩
  · obtain ⟨Q, c, out, comp', par', comp, par, hm', ha0, hm, ha1, hsb⟩ :=
      exists_saddleCode (fun j => hccw.mem_sphere hr.le j) (hccw.injective hr) h1 h2 hD' hD hb
    refine ⟨Q.crossingChange c, c, out, comp, par, comp', par', hm.crossingChange,
      ha1.crossingChange, hm'.crossingChange, ha0.crossingChange, fun d => (hsb d).symm,
      fun i s hs => ?_, fun j t ht => ?_⟩
    · obtain ⟨j, t, hb, -⟩ := h2 i s hs
      exact ⟨j, t, hb.symm⟩
    · obtain ⟨i, s, hb, -⟩ := h1 j t ht
      exact ⟨i, s, hb.symm⟩

/-- **A saddle on labelled codes.**  At a saddle of plane diagrams, read in either direction,
suitable labelled codes of the two diagrams differ by a merge or by a split: they are the two
smoothings of a crossing of one code, placed at the disc of the saddle.  The curves of the
second diagram are labelled with the labels of the first and, at a split, with one given new
label `b`; curves with a common branch off the disc carry labels related by the step. -/
theorem IsSaddleIn.exists_isLabelledStep {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsSaddleIn D' x r ∨ D'.IsSaddleIn D x r)
    {ℓ : Fin n → ι} (hℓ : Function.Injective ℓ) {b : ι} (hb : b ∉ Set.range ℓ) :
    ∃ (κ : PD.StepKind ι) (ℓ' : Fin n' → ι) (X Y : PD.LabelledCode ι),
      κ.isSaddle = true ∧ Function.Injective ℓ' ∧ Set.range ℓ' ⊆ insert b (Set.range ℓ) ∧
      D.IsCodeOf ℓ X ∧ D'.IsCodeOf ℓ' Y ∧ PD.IsLabelledStep κ X Y ∧
      ∀ i j, D.SharesBranchOff D' x r i j → κ.Rel (ℓ i) (ℓ' j) := by
  obtain ⟨Q, c, out, comp, par, comp', par', hm, ha0, hm', ha1, hsb, h1', h2'⟩ :=
    exists_saddleCode_of_isSaddleIn h
  -- the two smoothings, their directions and their placements
  obtain ⟨o₀, ho₀⟩ := hm.exists_orientation false
  obtain ⟨o₁, ho₁⟩ := hm'.exists_orientation true
  have ho : o₁.out = o₀.out := funext fun u => (ho₁ u).trans (ho₀ u).symm
  have hM₀ := hm.isMarking_resolve ha0 o₀ ho₀
  have hM₁ := hm'.isMarking_resolve ha1 o₁ ho₁
  have hP₀ : (Q.resolve c false).IsPlanar := hM₀.isPlanar
  have hP₁ : (Q.resolve c true).IsPlanar := hM₁.isPlanar
  have he0 : Q.edge (c, 0) ≠ (c, 2) := fun he => by
    have h3 := hm.out_edge (c, 0)
    rw [he, hm.out_saddle, hm.out_saddle] at h3
    exact absurd h3 (by decide)
  have he1 : Q.edge (c, 1) ≠ (c, 3) := fun he => by
    have h3 := hm.out_edge (c, 1)
    rw [he, hm.out_saddle, hm.out_saddle] at h3
    exact absurd h3 (by decide)
  have hQ : KhovanovB.IsMergeSplit Q :=
    KhovanovB.isMergeSplit_of_isPlanar_resolve Q c hP₀ hP₁ o₀ o₁ ho he0 he1
  -- the loops of `Q` are the curves off the disc and off the crossings, in both diagrams
  obtain ⟨γ⟩ : Nonempty (Fin Q.loops ≃
      {i : Fin n // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r}) :=
    ⟨(Finite.equivFinOfCardEq hm.loops.symm).symm⟩
  obtain ⟨β, hβ⟩ := exists_equiv_sameBranch hm.free hm'.free h1' h2'
  obtain ⟨g₀, hg₀, hg₀'⟩ := exists_equiv_castAdd
    (P := fun i : Fin n => (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r)
    (Q := fun i : Fin n => ∀ t, D i t ∉ D.crossings) (fun _ hi => hi.1) γ hM₀.loops_eq
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_equiv_castAdd
    (P := fun j : Fin n' => (∀ t, D' j t ∉ D'.crossings) ∧ ∀ t, D' j t ∉ closedBall x r)
    (Q := fun j : Fin n' => ∀ t, D' j t ∉ D'.crossings) (fun _ hj => hj.1) (γ.trans β)
    hM₁.loops_eq
  obtain ⟨e₀, he₀d, he₀l⟩ := hM₀.exists_componentEquiv_of_loops g₀
  obtain ⟨e₁, he₁d, he₁l⟩ := hM₁.exists_componentEquiv_of_loops g₁
  -- the labels
  have hr₀ : Set.range (fun C => ℓ (e₀ C)) = Set.range ℓ := e₀.surjective.range_comp ℓ
  obtain ⟨κ, lab₁, hlab₁, hκ, hstep, hsub, R1, R2, R3⟩ :=
    PD.exists_isLabelledStep_resolve hQ c hP₀ hP₁ o₀ o₁ ho (fun C => ℓ (e₀ C))
      (hℓ.comp e₀.injective) b (by rw [hr₀]; exact hb)
  have hr₁ : Set.range (fun j => lab₁ (e₁.symm j)) = Set.range lab₁ :=
    e₁.symm.surjective.range_comp lab₁
  -- a curve through the disc gives a component that touches the saddle
  have touch₀ : ∀ i, (∃ t, D i t ∈ closedBall x r) →
      PD.TouchesSaddle Q c false (e₀.symm i) := by
    intro i hi
    by_cases hc : ∃ t, D i t ∈ D.crossings
    · obtain ⟨u, hu1, hu2⟩ := hm.exists_dart_of_mem_closedBall ha0 hi hc
      exact Or.inl ⟨u, hu1, by rw [← hu2, ← he₀d u, e₀.symm_apply_apply]⟩
    · have hc' : ∀ t, D i t ∉ D.crossings := fun t ht => hc ⟨t, ht⟩
      refine Or.inr ⟨g₀.symm ⟨i, hc'⟩, ?_, ?_⟩
      · by_contra hlt
        obtain ⟨t, ht⟩ := hi
        have h3 := hg₀ ⟨(g₀.symm ⟨i, hc'⟩).1, not_le.1 hlt⟩
        have h4 : Fin.castAdd (Q.resolveLoops c false) ⟨(g₀.symm ⟨i, hc'⟩).1, not_le.1 hlt⟩ =
            g₀.symm ⟨i, hc'⟩ := Fin.ext rfl
        rw [h4, g₀.apply_symm_apply] at h3
        have h5 := (γ ⟨(g₀.symm ⟨i, hc'⟩).1, not_le.1 hlt⟩).2.2 t
        rw [← h3] at h5
        exact h5 ht
      · rw [Equiv.symm_apply_eq]
        exact ((he₀l _).trans (congrArg Subtype.val (g₀.apply_symm_apply ⟨i, hc'⟩))).symm
  have touch₁ : ∀ j, (∃ t, D' j t ∈ closedBall x r) →
      PD.TouchesSaddle Q c true (e₁.symm j) := by
    intro j hj
    by_cases hc : ∃ t, D' j t ∈ D'.crossings
    · obtain ⟨u, hu1, hu2⟩ := hm'.exists_dart_of_mem_closedBall ha1 hj hc
      exact Or.inl ⟨u, hu1, by rw [← hu2, ← he₁d u, e₁.symm_apply_apply]⟩
    · have hc' : ∀ t, D' j t ∉ D'.crossings := fun t ht => hc ⟨t, ht⟩
      refine Or.inr ⟨g₁.symm ⟨j, hc'⟩, ?_, ?_⟩
      · by_contra hlt
        obtain ⟨t, ht⟩ := hj
        have h3 := hg₁ ⟨(g₁.symm ⟨j, hc'⟩).1, not_le.1 hlt⟩
        have h4 : Fin.castAdd (Q.resolveLoops c true) ⟨(g₁.symm ⟨j, hc'⟩).1, not_le.1 hlt⟩ =
            g₁.symm ⟨j, hc'⟩ := Fin.ext rfl
        rw [h4, g₁.apply_symm_apply] at h3
        have h5 := ((γ.trans β) ⟨(g₁.symm ⟨j, hc'⟩).1, not_le.1 hlt⟩).2.2 t
        rw [← h3] at h5
        exact h5 ht
      · rw [Equiv.symm_apply_eq]
        exact ((he₁l _).trans (congrArg Subtype.val (g₁.apply_symm_apply ⟨j, hc'⟩))).symm
  refine ⟨κ, fun j => lab₁ (e₁.symm j), ⟨Q.resolve c false, o₀, fun C => ℓ (e₀ C),
    hℓ.comp e₀.injective⟩, ⟨Q.resolve c true, o₁, lab₁, hlab₁⟩, hκ,
    hlab₁.comp e₁.symm.injective, ?_, ⟨_, _, hM₀, fun d => congrArg ℓ (he₀d d), hr₀⟩,
    ⟨_, _, hM₁, fun d => ?_, hr₁.symm⟩, hstep, fun i j hij => ?_⟩
  · rw [hr₁, ← hr₀]
    exact hsub
  · show lab₁ ((Q.resolve c true).componentOf d) = lab₁ (e₁.symm _)
    rw [← he₁d d, e₁.symm_apply_apply]
  · have hℓi : ℓ i = ℓ (e₀ (e₀.symm i)) := by rw [e₀.apply_symm_apply]
    show κ.Rel (ℓ i) (lab₁ (e₁.symm j))
    rw [hℓi]
    rcases hm.sharesBranchOff_cases hm' hsb h1' h2' hij with
      ⟨hi, hj⟩ | ⟨u, hu, rfl, rfl⟩ | ⟨hi1, hi2, hj1, hj2⟩
    · exact R3 _ _ (touch₀ i hi) (touch₁ j hj)
    · obtain ⟨v, rfl⟩ := Q.exists_resolveDart_eq c false hu
      have e3 : e₀.symm (comp (Q.resolveDart c false v)) = (Q.resolve c false).componentOf v := by
        rw [← he₀d v, e₀.symm_apply_apply]
      have e4 : e₁.symm (comp' (Q.resolveDart c false v)) = (Q.resolve c true).componentOf v := by
        rw [Equiv.symm_apply_eq]
        exact (he₁d v).symm
      rw [e3, e4]
      exact R1 v
    · obtain ⟨l, hl⟩ : ∃ l, γ l = ⟨i, hi1, hi2⟩ := γ.surjective _
      have e3 : e₀.symm i = (Q.resolve c false).loopComponent (Fin.castAdd _ l) := by
        rw [Equiv.symm_apply_eq]
        exact ((he₀l _).trans ((hg₀ l).trans (congrArg Subtype.val hl))).symm
      have e5 : (β (γ l)).1 = j := by
        obtain ⟨s, t, hst⟩ := hβ (γ l)
        obtain ⟨s₀, t₀, -, hst₀⟩ := hij
        rw [congrArg Subtype.val hl] at hst
        exact SameBranch.eq_of_forall_notMem_closedBall h1' hi2 hst hst₀
      have e4 : e₁.symm j = (Q.resolve c true).loopComponent (Fin.castAdd _ l) := by
        rw [Equiv.symm_apply_eq]
        exact ((he₁l _).trans ((hg₁ l).trans e5)).symm
      rw [e3, e4]
      exact R2 l

end PlaneDiagram

end Diagram
