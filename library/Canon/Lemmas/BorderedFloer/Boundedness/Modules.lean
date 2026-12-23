/-
The invariants of an admissible diagram are bounded.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.Boundedness.Curves

/-!
# Boundedness

In an admissible diagram the sequences of chords that count are bounded in length, so `CFA` is
bounded; and a chain of coefficients of `δ¹` gives a positive domain whose weight is at least its
length, so `CFD` is bounded.

## Main results

* `BorderedFloer.Boundedness.isBounded_typeA`, `BorderedFloer.Boundedness.isBounded_typeD`.
* `BorderedFloer.Boundedness.holdsForGenericStructure_bounded_typeA`,
  `BorderedFloer.Boundedness.holdsForGenericStructure_bounded_typeD`: for generic structures.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Boundedness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily}

/-- **`CFA` of an admissible diagram is bounded.** -/
theorem isBounded_typeA (hadm : H.IsAdmissible) {M : AInfinityModule (borderedDGA Z)}
    (hM : H.IsTypeAModule J M) : M.IsBounded := by
  classical
  obtain ⟨⟨V, hV, hJ⟩, e, -, hop⟩ := hM
  obtain ⟨N, hN⟩ := exists_bound_length H hadm
  refine ⟨N + 2, fun as has => ?_⟩
  ext a b
  rw [hop]
  unfold AnalyticBorderedDiagram.typeAOperation
  rw [dif_neg (by omega), zero_add]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  by_contra hne
  have := hN V hV J hJ (e a) (e b) (List.ofFn ρ)
    (fun σ hσ => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' ρ σ).1 hσ
      exact (Finset.mem_filter.1 hρ).2 i)
    (left_ne_zero_of_mul hne)
  rw [List.length_ofFn] at this
  omega

/-- **`CFD` of an admissible diagram is bounded.** -/
theorem isBounded_typeD (hadm : H.IsAdmissible) {N : TypeDStructure (borderedDGA Z.reverse)}
    (hN : H.IsTypeDStructure J N) : N.IsBounded := by
  classical
  obtain ⟨⟨V, hV, hJ⟩, e, -, hδ⟩ := hN
  obtain ⟨B, hBfin, hBoff, hB⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  have hBn : ∀ a ∈ hBfin.toFinset, a ∉ H.alphaSet ∪ H.betaSet := fun a ha h =>
    disjoint_left.1 hBoff (hBfin.mem_toFinset.1 ha) h
  -- each step carries a domain of positive weight
  have hstep : ∀ a b, N.δ a b ≠ 0 → ∃ n, IsPositiveDomain H (e a) (e b) n ∧
      1 ≤ ∑ c ∈ hBfin.toFinset, n c := by
    intro a b hab
    rw [hδ] at hab
    unfold AnalyticBorderedDiagram.typeDCoefficient at hab
    obtain ⟨cs, hne⟩ : ∃ cs : List (Fin (4 * k) × Fin (4 * k)),
        H.curveCount J (e a) (e b) (cs.map fun c => {c}) ≠ 0 := by
      by_contra! h
      refine right_ne_zero_of_mul (left_ne_zero_of_mul hab) (finsum_eq_zero_of_forall_eq_zero ?_)
      exact fun cs => by rw [h cs, zero_smul]
    obtain ⟨X, _, _, Pm, Pp, E, u, v, n, hc, hn, hindex⟩ :=
      exists_curve_of_curveCount_ne_zero hne
    have hpos := isPositiveDomain_of_isCurve hc hJ hn
    obtain ⟨c, hc', hc0⟩ := exists_ne_zero hc hV hJ hn hindex (fun ρ hρ => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hρ
      exact Finset.singleton_nonempty d)
    obtain ⟨z, hzB, hz⟩ := hB c hc'
    refine ⟨n, hpos, le_trans ?_ (Finset.single_le_sum
      (fun d hd => hpos.nonneg d (hBn d hd)) (hBfin.mem_toFinset.2 hzB))⟩
    rw [hpos.eq_on_regions c hc' z hz]
    have := hpos.nonneg c hc'
    omega
  -- the weights between two generators are bounded
  intro x
  choose K hK using fun (y : N.Gen) (c : hBfin.toFinset) =>
    exists_bound hadm (e x) (e y) (hBn c.1 c.2)
  refine ⟨∑ y, (∑ c, K y c).toNat + 1, fun m hm y => ?_⟩
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hw0, hwm⟩
  by_contra hne
  have hall : ∀ i : Fin m, N.δ (w i.castSucc) (w i.succ) ≠ 0 := fun i hi =>
    hne (MultilinearMap.map_coord_zero _ i hi)
  have hchain : ∀ j : Fin (m + 1), ∃ n, IsPositiveDomain H (e x) (e (w j)) n ∧
      (j : ℤ) ≤ ∑ c ∈ hBfin.toFinset, n c := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨0, ⟨fun a _ b _ => rfl, fun a _ => le_rfl, fun a _ => rfl, fun p hp => ?_⟩, by simp⟩
      obtain ⟨Ψ, hΨ, hax⟩ := DomainCorners.exists_straightening hp
      exact ⟨Ψ, hΨ, hax, by simp [CornerChart.alternatingSum, hw0]⟩
    | succ i ih =>
      obtain ⟨n, hn, hle⟩ := ih
      obtain ⟨n', hn', hle'⟩ := hstep _ _ (hall i)
      refine ⟨n + n', hn.add hn', ?_⟩
      simp only [Fin.val_succ, Fin.val_castSucc, Pi.add_apply, Finset.sum_add_distrib] at hle ⊢
      push_cast
      omega
  obtain ⟨n, hn, hle⟩ := hchain (Fin.last m)
  have h1 : ∑ c ∈ hBfin.toFinset, n c ≤ ∑ c : hBfin.toFinset, K y c := by
    rw [← Finset.sum_coe_sort hBfin.toFinset]
    exact Finset.sum_le_sum fun c _ => hK y c n (hwm ▸ hn)
  have h2 := Finset.single_le_sum (f := fun y => (∑ c, K y c).toNat) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ y)
  simp only [Fin.val_last] at hle
  omega

/-- For generic structures on an admissible diagram the type A modules are bounded. -/
theorem holdsForGenericStructure_bounded_typeA (hadm : H.IsAdmissible)
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M) :
    H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M ∧ M.IsBounded := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := hA V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ =>
    let ⟨M, hM⟩ := hP J hJ
    ⟨M, hM, isBounded_typeA hadm hM⟩⟩

/-- For generic structures on an admissible diagram the type D structures are bounded. -/
theorem holdsForGenericStructure_bounded_typeD (hadm : H.IsAdmissible)
    (hD : H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N) :
    H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N ∧ N.IsBounded := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := hD V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ =>
    let ⟨N, hN⟩ := hP J hJ
    ⟨N, hN, isBounded_typeD hadm hN⟩⟩

end BorderedFloer.Boundedness
