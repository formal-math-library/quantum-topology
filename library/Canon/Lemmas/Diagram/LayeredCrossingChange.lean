/-
Crossing changes between different components that lead to a split link.
-/
import Canon.Lemmas.Diagram.MarkingCrossingChange
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Translate

/-!
# Layering a diagram by changes of mixed crossings

A diagram of a link in which, wherever two components cross, the one with the smaller number is
on top is a diagram of a split union of its components: lift the `i`-th component high enough,
the higher the smaller `i` is.  Every diagram becomes such a diagram after changing some
crossings between different components, and such a change keeps the isotopy classes of the
components.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.component_isotopic`: a component depends only on its own
  curve and self crossings.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_layered`: a layered diagram is a diagram of a link
  with components in disjoint balls.
* `Diagram.PD.induction_mixed_crossingChange`: induction on numbered codes by changes of mixed
  crossings, down to codes of split links.
* `Diagram.PD.exists_mixed_crossingChange_sequence_le`: the number of changes is at most the
  number of crossings at which the component with the larger number passes over.
* `Diagram.PD.exists_mixed_crossingChange_sequence`: every link becomes a split union of its
  components after finitely many such changes.
-/

open scoped Manifold ContDiff
open Metric

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A component depends only on its own curve and self crossings.**  Two links with the same
vertical curves and, at the self crossings of the `i`-th one, the same overcrossings have isotopic
`i`-th components. -/
theorem IsProjectionOf.component_isotopic (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L')
    (hcurve : ∀ i t, D' i t = D i t) (i : Fin n)
    (hov : ∀ s t, D i s = D i t → ¬ SameParam i i s t → (D'.IsOver i s ↔ D.IsOver i s)) :
    (L'.component i).IsotopicB (L.component i) := by
  let f : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have heq : D'.subdiagram f = D.subdiagram f := by
    refine PlaneDiagram.ext (fun a t => hcurve i t) fun a s => ?_
    change (D'.IsOver i s ∧ ∃ b t, D' i s = D' i t ∧ ¬ SameParam a b s t) ↔
      (D.IsOver i s ∧ ∃ b t, D i s = D i t ∧ ¬ SameParam a b s t)
    simp only [hcurve]
    refine and_congr_left ?_
    rintro ⟨b, t, hst, hne⟩
    exact hov s t hst ((sameParam_embedding_iff f).not.2 hne)
  have h2 := h'.subdiagram f
  rw [heq] at h2
  exact h2.isotopic (h.subdiagram f)

/-- **A layered diagram is a diagram of a split link.**  If at every crossing of two different
components of a diagram of `L` the one with the smaller number is on top, the diagram is the
projection of a link whose components lie in disjoint balls and are isotopic to those of `L`. -/
theorem IsProjectionOf.exists_layered (h : D.IsProjectionOf L)
    (hlay : ∀ i j s t, i ≠ j → D i s = D j t → (D.IsOver i s ↔ i < j)) :
    ∃ (M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
      D.IsProjectionOf M ∧
      Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
      ∀ i, (M.component i).IsotopicB (L.component i) ∧ ∀ t, M i t ∈ closedBall (p i) (r i) := by
  classical
  -- a bound of the link
  have hbd : ∀ i, ∃ b : ℝ, ∀ t, ‖L i t‖ ≤ b := fun i => by
    obtain ⟨b, hb⟩ := isBounded_iff_forall_norm_le.1
      ((L.periodic i).isBounded_of_continuous (by positivity) (L.contDiff i).continuous)
    exact ⟨b, fun t => hb _ ⟨t, rfl⟩⟩
  choose b hb using hbd
  set R : ℝ := ∑ i, |b i| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hLR : ∀ i t, ‖L i t‖ ≤ R := fun i t =>
    (hb i t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  have hz : ∀ i t, |L i t 2| ≤ R := fun i t => by
    have h2 := PiLp.norm_apply_le (L i t) 2
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (hLR i t)
  -- the centres of the balls, one above the other
  let v : Fin n → EuclideanSpace ℝ (Fin 3) := fun i =>
    EuclideanSpace.single 2 (-((i : ℕ) : ℝ) * (2 * R + 1))
  have hv2 : ∀ i, v i 2 = -((i : ℕ) : ℝ) * (2 * R + 1) := fun i => by simp [v]
  have hgap : ∀ i j : Fin n, i < j → v j 2 + (2 * R + 1) ≤ v i 2 := fun i j hij => by
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Fin.lt_def.1 hij)
    rw [hv2, hv2]
    nlinarith
  have hfar : ∀ i j, i ≠ j → R + R < dist (v i) (v j) := fun i j hij => by
    have h2 := PiLp.norm_apply_le (v i - v j) 2
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ h2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · linarith [hgap i j hlt, le_abs_self (v i 2 - v j 2)]
    · linarith [hgap j i hlt, neg_abs_le (v i 2 - v j 2)]
  have hdisj : Pairwise fun i j => Disjoint (closedBall (v i) R) (closedBall (v j) R) :=
    fun i j hij => closedBall_disjoint_closedBall (hfar i j hij)
  have hmem : ∀ i t, L i t + v i ∈ closedBall (v i) R := fun i t => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hLR i t
  let M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    Knot.Link.ofContDiff (fun i t => L i t + v i) (fun i => (L.contDiff i).add contDiff_const)
      (fun i t => by
        show L i (t + 2 * Real.pi) + v i = L i t + v i
        rw [L.periodic i t])
      (fun i t => by
        have hd : deriv (fun t => L i t + v i) t = deriv (L i) t := deriv_add_const (v i)
        rw [hd]
        exact L.deriv_ne_zero i t)
      (fun i j s t hst => by
        obtain rfl : i = j := by
          by_contra hij
          exact Set.disjoint_left.1 (hdisj hij) (hmem i s) (hst ▸ hmem j t)
        exact L.injective (add_right_cancel hst))
  have hproj : ∀ x i, vertProj (x + v i) = vertProj x := fun x i => by
    ext k
    fin_cases k <;> simp [vertProj, v]
  refine ⟨M, v, fun _ => R, ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩, hdisj,
    fun i => ⟨?_, hmem i⟩⟩
  · show D i t = vertProj (L i t + v i)
    rw [hproj, h.1 i t]
  · show D.IsOver i s ↔ (L j t + v j) 2 < (L i s + v i) 2
    rw [PiLp.add_apply, PiLp.add_apply]
    by_cases hij : i = j
    · subst hij
      rw [h.2 i i s t hst hne]
      exact (add_lt_add_iff_right _).symm
    · rw [hlay i j s t hij hst]
      have h1 := abs_le.1 (hz i s)
      have h2 := abs_le.1 (hz j t)
      refine ⟨fun hlt => by linarith [hgap i j hlt, h1.1, h2.2], fun hlt => ?_⟩
      by_contra hji
      linarith [hgap j i (lt_of_le_of_ne (not_lt.1 hji) (Ne.symm hij)), h1.2, h2.1]
  · have e : M.component i = (L.component i).translate (v i) := by
      ext a t
      rfl
    rw [e]
    exact (L.component i).translate_isotopic (v i)

end PlaneDiagram

namespace PD

variable {n : ℕ}

/-- A crossing change exchanges the components over and under at the changed crossing and keeps
them elsewhere. -/
theorem numbers_crossingChange {P : PD} (e : P.Component ≃ Fin n) (c x : P.Crossing) :
    (e : (P.crossingChange c).Component ≃ Fin n) ((P.crossingChange c).overComponent x) =
        (if x = c then e (P.underComponent x) else e (P.overComponent x)) ∧
      (e : (P.crossingChange c).Component ≃ Fin n) ((P.crossingChange c).underComponent x) =
        (if x = c then e (P.overComponent x) else e (P.underComponent x)) := by
  have h : (P.crossingChange c).oddOver x = if x = c then !P.oddOver x else P.oddOver x := rfl
  show e (P.componentOf (x, if (P.crossingChange c).oddOver x then 1 else 0)) = _ ∧
    e (P.componentOf (x, if (P.crossingChange c).oddOver x then 0 else 1)) = _
  unfold overComponent underComponent
  rw [h]
  by_cases hx : x = c <;> cases P.oddOver x <;> simp (config := { decide := true }) [hx]

/-- An inverted crossing of a numbered code, one at which the component with the larger number
passes over, is no longer inverted after its change, and no other crossing becomes inverted. -/
theorem card_inverted_crossingChange {P : PD} (e : P.Component ≃ Fin n) {c : P.Crossing}
    (hc : e (P.underComponent c) < e (P.overComponent c)) :
    (Finset.univ.filter fun x : (P.crossingChange c).Crossing =>
        (e : (P.crossingChange c).Component ≃ Fin n) ((P.crossingChange c).underComponent x) <
          (e : (P.crossingChange c).Component ≃ Fin n)
            ((P.crossingChange c).overComponent x)).card <
      (Finset.univ.filter fun x : P.Crossing =>
        e (P.underComponent x) < e (P.overComponent x)).card := by
  classical
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨c, ?_, ?_⟩)
  · have key : ∀ y : P.Crossing,
        (e : (P.crossingChange c).Component ≃ Fin n) ((P.crossingChange c).underComponent y) <
          (e : (P.crossingChange c).Component ≃ Fin n)
            ((P.crossingChange c).overComponent y) →
        e (P.underComponent y) < e (P.overComponent y) := by
      intro y h1
      rw [(numbers_crossingChange e c y).1, (numbers_crossingChange e c y).2] at h1
      by_cases hy : y = c
      · subst hy
        exact hc
      · rwa [if_neg hy, if_neg hy] at h1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, key x (Finset.mem_filter.1 hx).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
  · intro hx
    have h1 := (Finset.mem_filter.1 hx).2
    rw [(numbers_crossingChange e c c).1, (numbers_crossingChange e c c).2, if_pos rfl,
      if_pos rfl] at h1
    exact lt_asymm h1 hc

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- An overcrossing of the diagram of a numbered code is the over strand at some crossing of the
code. -/
theorem IsMarking.exists_numbers_of_isOver (hm : P.IsMarking o D comp par)
    {e : P.Component ≃ Fin n} (he : ∀ d, e (P.componentOf d) = comp d) {i j : Fin n} {s t : ℝ}
    (hst : D i s = D j t) (hne : ¬ SameParam i j s t) (hi : D.IsOver i s) :
    ∃ c, e (P.overComponent c) = i ∧ e (P.underComponent c) = j := by
  obtain ⟨c, -, hcp⟩ := hm.bijOn.surjOn (D.mem_crossings hst hne)
  change D (comp (c, 0)) (par (c, 0)) = D i s at hcp
  have heq := hm.apply_eq c
  have hns := hm.not_sameParam c
  have hodd := hm.oddOver_iff c
  have hx := D.isOver_xor heq hns
  refine ⟨c, ?_⟩
  unfold overComponent underComponent
  rw [he, he]
  rcases D.sameParam_or_sameParam heq hcp.symm hns with hi0 | hi1 <;>
    rcases D.sameParam_or_sameParam heq ((hcp.trans hst).symm) hns with hj0 | hj1
  · exact absurd (hi0.trans hj0.symm) hne
  · have ho : P.oddOver c = false := by
      rw [← Bool.not_eq_true, hodd]
      exact hx.1 ((D.over_iff_of_sameParam hi0).1 hi)
    simp only [ho, Bool.false_eq_true, if_false]
    exact ⟨hi0.1.symm, hj1.1.symm⟩
  · have ho : P.oddOver c = true := hodd.2 ((D.over_iff_of_sameParam hi1).1 hi)
    simp only [ho, if_true]
    exact ⟨hi1.1.symm, hj0.1.symm⟩
  · exact absurd (hi1.trans hj1.symm) hne

/-- **Induction by changes of mixed crossings.**  A property of numbered codes of links of the
3-sphere holds for all of them if it holds for those of split links and passes to a code from the
code with one crossing of two different components changed; the latter is a numbered code of a
link with isotopic components. -/
theorem induction_mixed_crossingChange
    {motive : ∀ P : PD, P.Orientation → (P.Component ≃ Fin n) →
      Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → Prop}
    (layered : ∀ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
        K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
          ∀ d, e (P.componentOf d) = comp d) →
      (∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ), K.IsotopicB L.toSphere ∧
        Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
        ∀ i, (L.component i).toSphere.IsotopicB (K.component i) ∧
          ∀ t, L i t ∈ closedBall (p i) (r i)) →
      motive P o e K)
    (step : ∀ (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n)
      (K K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (c : P.Crossing),
      P.overComponent c ≠ P.underComponent c →
      e (P.underComponent c) < e (P.overComponent c) →
      (∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
        K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
          ∀ d, e (P.componentOf d) = comp d) →
      (∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
        K₁.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧
          (P.crossingChange c).IsMarking (o.crossingChange c) D comp par ∧
          ∀ d : P.Dart, (e : (P.crossingChange c).Component ≃ Fin n)
            ((P.crossingChange c).componentOf d) = comp d) →
      (∀ i, (K₁.component i).IsotopicB (K.component i)) →
      motive (P.crossingChange c) (o.crossingChange c) e K₁ → motive P o e K)
    (P : PD) (o : P.Orientation) (e : P.Component ≃ Fin n)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hP : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d) :
    motive P o e K := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, (Finset.univ.filter fun x : P.Crossing =>
      e (P.underComponent x) < e (P.overComponent x)).card = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing P K with
  | _ N ih =>
  obtain ⟨L, D, comp, par, hK, ⟨L', hLL', hproj⟩, hm, he⟩ := hP
  have hKL : ∀ i, (L'.component i).toSphere.IsotopicB (K.component i) := fun i =>
    ((hK.trans (Knot.Link.IsotopicB.toSphere hLL')).component i).symm
  rcases (Finset.univ.filter fun x : P.Crossing =>
      e (P.underComponent x) < e (P.overComponent x)).eq_empty_or_nonempty with hS | ⟨c, hc⟩
  · -- nothing left to change: the diagram is layered
    have hle : ∀ x, e (P.overComponent x) ≤ e (P.underComponent x) := fun x => by
      by_contra hx
      exact Finset.eq_empty_iff_forall_notMem.1 hS x
        (Finset.mem_filter.2 ⟨Finset.mem_univ x, not_le.1 hx⟩)
    have hlay : ∀ i j s t, i ≠ j → D i s = D j t → (D.IsOver i s ↔ i < j) := by
      intro i j s t hij hst
      have hne : ¬ SameParam i j s t := fun h => hij h.1
      constructor
      · intro hi
        obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst hne hi
        exact lt_of_le_of_ne (h1 ▸ h2 ▸ hle x) hij
      · intro hlt
        by_contra hi
        have hj : D.IsOver j t := by
          by_contra hj
          exact hi ((D.isOver_xor hst hne).2 hj)
        obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst.symm (fun h => hne h.symm) hj
        exact absurd hlt (not_lt.2 (h1 ▸ h2 ▸ hle x))
    obtain ⟨M, p, r, hM, hdisj, hMi⟩ := hproj.exists_layered hlay
    exact layered P o e K ⟨L, D, comp, par, hK, ⟨L', hLL', hproj⟩, hm, he⟩
      ⟨M, p, r, hK.trans (Knot.Link.IsotopicB.toSphere (hLL'.trans (hproj.isotopic hM))), hdisj,
        fun i => ⟨(Knot.Link.IsotopicB.toSphere (hMi i).1).trans (hKL i), (hMi i).2⟩⟩
  · -- change the crossing `c`
    rw [Finset.mem_filter] at hc
    have hmix : P.overComponent c ≠ P.underComponent c := fun h => by
      have h1 := hc.2
      rw [h] at h1
      exact lt_irrefl _ h1
    obtain ⟨D', hcurve, hov, hm'⟩ := hm.exists_crossingChange c
    obtain ⟨L₁, hL₁⟩ := D'.exists_isProjectionOf
    have hcomp : ∀ i, (L₁.component i).IsotopicB (L'.component i) := fun i =>
      hproj.component_isotopic hL₁ hcurve i fun s t hst hne => by
        rw [hov]
        refine ⟨fun h' => h'.2 fun hp => ?_, fun h' => ⟨fun _ hp => ?_, fun _ => h'⟩⟩
        all_goals
          apply hmix
          have hns := hm.not_sameParam c
          have hp' : D i t = D (comp (c, 0)) (par (c, 0)) := hst.symm.trans hp
          have hcc : comp (c, 0) = comp (c, 1) := by
            rcases D.sameParam_or_sameParam (hm.apply_eq c) hp hns with h0 | h1 <;>
              rcases D.sameParam_or_sameParam (hm.apply_eq c) hp' hns with k0 | k1
            · exact absurd (h0.trans k0.symm) hne
            · exact h0.1.symm.trans k1.1
            · exact k0.1.symm.trans h1.1
            · exact absurd (h1.trans k1.symm) hne
          apply e.injective
          unfold overComponent underComponent
          cases P.oddOver c <;>
            simp only [Bool.false_eq_true, if_false, if_true, he, hcc]
    have hlt := (card_inverted_crossingChange e hc.2).trans_eq hN
    have hnum : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
        L₁.toSphere.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧
          (P.crossingChange c).IsMarking (o.crossingChange c) D comp par ∧
          ∀ d : P.Dart, (e : (P.crossingChange c).Component ≃ Fin n)
            ((P.crossingChange c).componentOf d) = comp d :=
      ⟨L₁, D', comp, par, Knot.Link.IsotopicB.refl _, hL₁.isDiagramOf, hm', fun d => he d⟩
    exact step P o e K L₁.toSphere c hmix hc.2 ⟨L, D, comp, par, hK, ⟨L', hLL', hproj⟩, hm, he⟩ hnum
      (fun i => (Knot.Link.IsotopicB.toSphere (hcomp i)).trans (hKL i))
      (ih _ hlt (P.crossingChange c) (o.crossingChange c) e L₁.toSphere hnum rfl)

/-- **A numbered code bounds the crossing changes that layer the link.**  A link with a numbered
code starts a sequence of at most as many changes of crossings of two different components as
the code has crossings at which the component with the larger number passes over, and it ends at
a link isotopic to one with components in disjoint balls, the `i`-th of them isotopic to that of
the first link. -/
theorem exists_mixed_crossingChange_sequence_le {e : P.Component ≃ Fin n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hP : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d) :
    ∃ (b : ℕ) (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      b ≤ (Finset.univ.filter fun x : P.Crossing =>
          e (P.underComponent x) < e (P.overComponent x)).card ∧ f 0 = K ∧
      (∀ i : Fin b, ∃ (Q : PD) (q : Q.Orientation) (c : Q.Crossing),
        Q.overComponent c ≠ Q.underComponent c ∧ Q.IsDiagramOfSphere q (f i.castSucc) ∧
          (Q.crossingChange c).IsDiagramOfSphere (q.crossingChange c) (f i.succ)) ∧
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
        (f (Fin.last b)).IsotopicB L.toSphere ∧
        Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
        ∀ i, (L.component i).toSphere.IsotopicB (K.component i) ∧
          ∀ t, L i t ∈ closedBall (p i) (r i) := by
  refine induction_mixed_crossingChange (motive := fun Q _ e' K =>
    ∃ (b : ℕ) (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      b ≤ (Finset.univ.filter fun x : Q.Crossing =>
          e' (Q.underComponent x) < e' (Q.overComponent x)).card ∧ f 0 = K ∧
      (∀ i : Fin b, ∃ (Q : PD) (q : Q.Orientation) (c : Q.Crossing),
        Q.overComponent c ≠ Q.underComponent c ∧ Q.IsDiagramOfSphere q (f i.castSucc) ∧
          (Q.crossingChange c).IsDiagramOfSphere (q.crossingChange c) (f i.succ)) ∧
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
        (f (Fin.last b)).IsotopicB L.toSphere ∧
        Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
        ∀ i, (L.component i).toSphere.IsotopicB (K.component i) ∧
          ∀ t, L i t ∈ closedBall (p i) (r i))
    ?_ ?_ P o e K hP
  · intro _ _ _ K _ hsplit
    exact ⟨0, fun _ => K, Nat.zero_le _, rfl, fun i => i.elim0, hsplit⟩
  · rintro Q q e' K K₁ c hmix hinv ⟨L, D, comp, par, hK, hD, hm, -⟩
      ⟨L₁, D₁, comp₁, par₁, hK₁, hD₁, hm₁, -⟩ hcomp
      ⟨b, f, hb, hf0, hf, L', p, r, hlast, hdisj, hL'⟩
    refine ⟨b + 1, Fin.cons K f,
      Nat.succ_le_of_lt (lt_of_le_of_lt hb (card_inverted_crossingChange e' hinv)), rfl, fun i => ?_, L', p, r, ?_, hdisj,
      fun i => ⟨(hL' i).1.trans (hcomp i), (hL' i).2⟩⟩
    · induction i using Fin.cases with
      | zero =>
        refine ⟨Q, q, c, hmix, ⟨L, hK, D, ⟨comp, par, hm⟩, hD⟩, ?_⟩
        rw [Fin.cons_succ, hf0]
        exact ⟨L₁, hK₁, D₁, ⟨comp₁, par₁, hm₁⟩, hD₁⟩
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hf j
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hlast

/-- **Every link becomes a split union of its components by changing mixed crossings.**  A link
with a numbered code starts a finite sequence of links, each obtained from the one before by
changing a crossing of two different components in a diagram, that ends at a link isotopic to one
with components in disjoint balls, the `i`-th of them isotopic to that of the first link. -/
theorem exists_mixed_crossingChange_sequence {e : P.Component ≃ Fin n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hP : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d) :
    ∃ (b : ℕ) (f : Fin (b + 1) → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      f 0 = K ∧
      (∀ i : Fin b, ∃ (Q : PD) (q : Q.Orientation) (c : Q.Crossing),
        Q.overComponent c ≠ Q.underComponent c ∧ Q.IsDiagramOfSphere q (f i.castSucc) ∧
          (Q.crossingChange c).IsDiagramOfSphere (q.crossingChange c) (f i.succ)) ∧
      ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (p : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
        (f (Fin.last b)).IsotopicB L.toSphere ∧
        Pairwise (fun i j => Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))) ∧
        ∀ i, (L.component i).toSphere.IsotopicB (K.component i) ∧
          ∀ t, L i t ∈ closedBall (p i) (r i) := by
  obtain ⟨b, f, -, h⟩ := exists_mixed_crossingChange_sequence_le hP
  exact ⟨b, f, h⟩

end PD

end Diagram
