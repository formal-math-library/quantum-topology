/-
Changing several mixed crossings of one diagram bounds the splitting number.
-/
import Canon.Knot.SplittingNumber
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Diagram.LayeredCrossingChange

/-!
# Splitting a link in one diagram

If changing a set of crossings between different components of one diagram makes a link completely
split, then the splitting number is at most the number of these crossings: they can be changed one
after the other.

## Main results

* `Checks.SplittingNumber.exists_crossingChange`: the link of a diagram with a mixed crossing
  changed has the same components.
* `Checks.SplittingNumber.isMixedCrossingChange_reindex_iff`: the numbering of the components does
  not matter.
* `Checks.SplittingNumber.exists_sequence`: several changes in one diagram are a sequence of
  single changes.
* `Checks.SplittingNumber.le_card_of_crossingChanges`: the bound.
-/

open scoped Manifold
open Metric Diagram Knot Knot.Link

namespace Checks.SplittingNumber

variable {n : ℕ} {P : PD} {o : P.Orientation}
  {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A crossing is mixed exactly when its strands lie on different components, whichever of them
passes over. -/
theorem isMixedCrossing_iff {c : P.Crossing} :
    P.IsMixedCrossing c ↔ P.componentOf (c, 0) ≠ P.componentOf (c, 1) := by
  unfold PD.IsMixedCrossing PD.overComponent PD.underComponent
  cases P.oddOver c
  · exact Iff.rfl
  · exact ne_comm

/-- Changing a crossing between two components gives a diagram of a link whose components are
isotopic to those of the first link. -/
theorem exists_crossingChange (h : P.IsDiagramOfSphere o K) {c : P.Crossing}
    (hc : P.IsMixedCrossing c) :
    ∃ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (P.crossingChange c).IsDiagramOfSphere (o.crossingChange c) K₁ ∧
        ∀ i, (K₁.component i).IsotopicB (K.component i) := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, L', hLL', hproj⟩ := h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨D', hcurve, hov, hm'⟩ := hm.exists_crossingChange c
  obtain ⟨L₁, hL₁⟩ := D'.exists_isProjectionOf
  have hcomp : ∀ i, (L₁.component i).IsotopicB (L'.component i) := fun i =>
    hproj.component_isotopic hL₁ hcurve i fun s t hst hne => by
      rw [hov]
      refine ⟨fun h' => h'.2 fun hp => ?_, fun h' => ⟨fun _ hp => ?_, fun _ => h'⟩⟩
      all_goals
        apply hc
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
        unfold PD.overComponent PD.underComponent
        cases P.oddOver c <;>
          simp only [Bool.false_eq_true, if_false, if_true, he, hcc]
  exact ⟨L₁.toSphere, ⟨L₁, IsotopicB.refl _, D', ⟨comp, par, hm'⟩, hL₁.isDiagramOf⟩, fun i =>
    (IsotopicB.toSphere (hcomp i)).trans
      ((hK.trans (IsotopicB.toSphere hLL')).component i).symm⟩

/-- Two links of the sphere with one oriented diagram differ by the numbering of the
components. -/
theorem exists_reindex (h : P.IsDiagramOfSphere o K) (h' : P.IsDiagramOfSphere o K') :
    ∃ σ : Equiv.Perm (Fin n), (K.reindex σ).IsotopicB K' := by
  obtain ⟨L, hK, hL⟩ := h
  obtain ⟨L', hK', hL'⟩ := h'
  obtain ⟨σ, hσ⟩ := hL.equivalent hL'
  exact ⟨σ, (hK.reindex σ).trans ((IsotopicB.toSphere hσ).trans hK'.symm)⟩

/-- **The numbering of the components does not matter** for a crossing change between two of them,
neither for the link before it nor for the link after it. -/
theorem isMixedCrossingChange_reindex_iff (σ τ : Equiv.Perm (Fin n)) :
    (K.reindex σ).IsMixedCrossingChange (K'.reindex τ) ↔ K.IsMixedCrossingChange K' := by
  have key : ∀ {J J' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
      (σ τ : Equiv.Perm (Fin n)), J.IsMixedCrossingChange J' →
        (J.reindex σ).IsMixedCrossingChange (J'.reindex τ) :=
    fun σ τ ⟨D, o, c, hc, ⟨L, hL, h⟩, L', hL', h'⟩ => ⟨D, o, c, hc,
      ⟨L.reindex σ, hL.reindex σ, h.reindex σ⟩, L'.reindex τ, hL'.reindex τ, h'.reindex τ⟩
  refine ⟨fun h => ?_, key σ τ⟩
  have h' := key σ⁻¹ τ⁻¹ h
  rwa [reindex_reindex, reindex_reindex, mul_inv_cancel, mul_inv_cancel, reindex_one,
    reindex_one] at h'

/-- **Changes in one diagram, one after the other.**  If changing the crossings of a set `S`, all
between different components, in a diagram of `K` gives a diagram of `K'`, then `card S` single
changes lead from `K` to a link that is `K'` up to isotopy and the numbering of the components,
and its components are those of `K`. -/
theorem exists_sequence (S : Finset P.Crossing) (hS : ∀ c ∈ S, P.IsMixedCrossing c)
    (h : P.IsDiagramOfSphere o K)
    (h' : (P.crossingChanges S).IsDiagramOfSphere (o.crossingChanges S) K') :
    ∃ f : Fin (S.card + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      f 0 = K ∧ (∀ i : Fin S.card, IsMixedCrossingChange (f i.castSucc) (f i.succ)) ∧
        (∃ σ : Equiv.Perm (Fin n), ((f (Fin.last _)).reindex σ).IsotopicB K') ∧
        ∀ i, ((f (Fin.last _)).component i).IsotopicB (K.component i) := by
  classical
  induction hm : S.card generalizing P K with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hm
    have h0 : (⟨P.crossingChanges ∅, o.crossingChanges ∅⟩ : Σ D : PD, D.Orientation) = ⟨P, o⟩ :=
      PD.sigma_ext rfl (fun _ => rfl) (fun d => by simp) rfl (fun _ => rfl) fun _ _ _ => rfl
    have h1 := (congrArg (fun X : Σ D : PD, D.Orientation => X.1.IsDiagramOfSphere X.2 K') h0).mp h'
    exact ⟨fun _ => K, rfl, fun i => i.elim0, exists_reindex h h1, fun i => IsotopicB.refl _⟩
  | succ m ih =>
    obtain ⟨c, S', hc, rfl, hcard⟩ := Finset.card_eq_succ.1 hm
    have hmix := hS c (Finset.mem_insert_self c S')
    obtain ⟨K₁, hK₁, hcomp⟩ := exists_crossingChange h hmix
    have h1 := (congrArg (fun X : Σ D : PD, D.Orientation => X.1.IsDiagramOfSphere X.2 K')
      (P.crossingChange_crossingChanges o S' hc)).mpr h'
    obtain ⟨f, hf0, hf, hlast, hfc⟩ := ih (P := P.crossingChange c) (o := o.crossingChange c) S'
      (fun x hx => (isMixedCrossing_iff (P := P.crossingChange c)).2
        ((isMixedCrossing_iff (P := P)).1 (hS x (Finset.mem_insert_of_mem hx)))) hK₁ h1 hcard
    refine ⟨Fin.cons K f, rfl, fun i => ?_, hlast, fun i => (hfc i).trans (hcomp i)⟩
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_succ, hf0]
      exact ⟨P, o, c, hmix, h, hK₁⟩
    | succ j =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact hf j

/-- A link is split as soon as it is after another numbering of its components. -/
theorem isSplitUnionOfKnots_of_reindex {σ : Equiv.Perm (Fin n)} (hK : (K.reindex σ).IsotopicB K')
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K'.IsSplitUnionOfKnots k) : K.IsSplitUnionOfKnots fun i => K.component i := by
  obtain ⟨L, p, r, hL, hd, hb⟩ := h
  have h1 := (hK.trans hL).reindex σ⁻¹
  rw [reindex_reindex, mul_inv_cancel, reindex_one, ← toSphere_reindex] at h1
  exact ⟨L.reindex σ⁻¹, fun i => p (σ⁻¹ i), fun i => r (σ⁻¹ i), h1,
    fun i j hij => hd (σ⁻¹.injective.ne hij), fun i => ⟨(h1.component i).symm, (hb _).2⟩⟩

/-- **The splitting number and one diagram.**  If changing the crossings of a set `S`, all between
different components, in a diagram of `K` gives a diagram of a completely split link, then the
splitting number of `K` is at most the number of these crossings. -/
theorem le_card_of_crossingChanges (S : Finset P.Crossing) (hS : ∀ c ∈ S, P.IsMixedCrossing c)
    (h : P.IsDiagramOfSphere o K)
    (h' : (P.crossingChanges S).IsDiagramOfSphere (o.crossingChanges S) K')
    {k : Fin n → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hk : K'.IsSplitUnionOfKnots k) : K.splittingNumber ≤ (S.card : ℕ∞) := by
  obtain ⟨f, h0, hf, ⟨σ, hσ⟩, hcomp⟩ := exists_sequence S hS h h'
  obtain ⟨L, p, r, hL, hd, hb⟩ := isSplitUnionOfKnots_of_reindex hσ hk
  exact iInf₂_le (f := fun (b : ℕ) _ => (b : ℕ∞)) S.card ⟨f, h0, hf, 1, L, p, r, hL, hd,
    fun i => ⟨(hb i).1.trans (hcomp i), (hb i).2⟩⟩

end Checks.SplittingNumber
