/-
A bordered diagram is admissible if and only if the periodic domains have area zero for some areas.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerAnalysis.Diag.BalancedArea

/-!
# Admissible diagrams and areas

The complement of the curves of a bordered Heegaard diagram has finitely many regions. The diagram
is admissible if and only if the regions have positive areas for which every periodic domain has the
total area zero; it is provincially admissible if and only if there are such areas for the
periodic domains that vanish next to the boundary.

## Main results

* `FloerAnalysis.forall_eq_zero_iff_exists_area`: the equivalence for groups of domains.
* `BorderedFloer.AnalyticBorderedDiagram.isAdmissible_iff_exists_area`
* `BorderedFloer.AnalyticBorderedDiagram.isProvinciallyAdmissible_iff_exists_area`
-/

open Set

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] {C : Set S}

/-- A function that is constant on the regions gives every region a multiplicity. -/
theorem exists_multiplicity {n : S → ℤ}
    (hn : ∀ x ∉ C, ∀ y ∈ connectedComponentIn Cᶜ x, n y = n x) :
    ∃ μ : ConnectedComponents ↥Cᶜ → ℤ, ∀ x : ↥Cᶜ, μ x = n x :=
  ⟨Quotient.lift (fun x : ↥Cᶜ => n x) fun x y h => hn y y.2 x (by
    rw [connectedComponentIn_eq_image y.2]
    exact mem_image_of_mem _ (connectedComponent_eq_iff_mem.1 h)), fun _ => rfl⟩

/-- **Admissible groups of domains and areas.**  In a group of functions that are constant on the
finitely many regions only zero is non-negative if and only if the regions have positive areas for
which every function of the group has total area zero. -/
theorem forall_eq_zero_iff_exists_area [Finite (ConnectedComponents ↥Cᶜ)] (P : AddSubgroup (S → ℤ))
    (hP : ∀ n ∈ P, ∀ x ∉ C, ∀ y ∈ connectedComponentIn Cᶜ x, n y = n x) :
    (∀ n ∈ P, (∀ y ∉ C, 0 ≤ n y) → ∀ y ∉ C, n y = 0) ↔
      ∃ A : ConnectedComponents ↥Cᶜ → ℝ, (∀ R, 0 < A R) ∧
        ∀ n ∈ P, ∀ μ : ConnectedComponents ↥Cᶜ → ℤ, (∀ x : ↥Cᶜ, μ x = n x) →
          ∑ᶠ R, A R * μ R = 0 := by
  have := Fintype.ofFinite (ConnectedComponents ↥Cᶜ)
  simp only [finsum_eq_sum_of_fintype]
  refine ⟨fun h => ?_, fun ⟨A, hA, hA0⟩ n hn h0 y hy => ?_⟩
  · let Q : AddSubgroup (ConnectedComponents ↥Cᶜ → ℤ) := (P.map
      (AddMonoidHom.mk' (fun (n : S → ℤ) (x : ↥Cᶜ) => n x) fun _ _ => rfl)).comap
      (AddMonoidHom.mk' (fun (μ : ConnectedComponents ↥Cᶜ → ℤ) (x : ↥Cᶜ) => μ x) fun _ _ => rfl)
    obtain ⟨A, hA, hA0⟩ := Diag.exists_pos_real_area Q (by
      rintro μ ⟨n, hn, hμ⟩ h0
      funext R
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
      exact (congrFun hμ x).symm.trans
        (h n hn (fun y hy => (h0 _).trans_eq (congrFun hμ ⟨y, hy⟩).symm) x x.2))
    exact ⟨A, hA, fun n hn μ hμ => hA0 μ ⟨n, hn, funext fun x => (hμ x).symm⟩⟩
  · obtain ⟨μ, hμ⟩ := exists_multiplicity (hP n hn)
    rw [← hμ ⟨y, hy⟩, Diag.eq_zero_of_pos_area hA (fun R => ?_) (hA0 n hn μ hμ), Pi.zero_apply]
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
    exact (h0 x x.2).trans_eq (hμ x).symm

end FloerAnalysis

namespace BorderedFloer.AnalyticBorderedDiagram

open FloerAnalysis

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A bordered diagram has finitely many regions. -/
instance finite_regions : Finite (ConnectedComponents ↥(H.alphaSet ∪ H.betaSet)ᶜ) := by
  obtain ⟨B, hB, hoff, hmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  have := hB.to_subtype
  refine Finite.of_surjective (fun z : B => (ConnectedComponents.mk
    (⟨z, disjoint_left.1 hoff z.2⟩ : ↥(H.alphaSet ∪ H.betaSet)ᶜ))) fun R => ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe R
  obtain ⟨z, hz, hzx⟩ := hmeet x x.2
  rw [connectedComponentIn_eq_image x.2] at hzx
  obtain ⟨z', hz', rfl⟩ := hzx
  exact ⟨⟨z', hz⟩, ConnectedComponents.coe_eq_coe'.2 hz'⟩

variable {H}

/-- **A bordered diagram is admissible** if and only if the regions have positive areas for which
every periodic domain has the total area zero. -/
theorem isAdmissible_iff_exists_area : H.IsAdmissible ↔
    ∃ A : ConnectedComponents ↥(H.alphaSet ∪ H.betaSet)ᶜ → ℝ, (∀ R, 0 < A R) ∧
      ∀ n, H.IsPeriodicDomain n → ∀ μ : ConnectedComponents ↥(H.alphaSet ∪ H.betaSet)ᶜ → ℤ,
        (∀ x : ↥(H.alphaSet ∪ H.betaSet)ᶜ, μ x = n x) → ∑ᶠ R, A R * μ R = 0 :=
  forall_eq_zero_iff_exists_area (periodicDomains univ H.alphaSet H.betaSet H.baseRay)
    fun n hn x hx y hy => hn.1 x ⟨mem_univ _, hx⟩ y (by rwa [← compl_eq_univ_sdiff])

/-- **A bordered diagram is provincially admissible** if and only if the regions have positive areas
for which every periodic domain that vanishes next to the boundary has the total area zero. -/
theorem isProvinciallyAdmissible_iff_exists_area : H.IsProvinciallyAdmissible ↔
    ∃ A : ConnectedComponents ↥(H.alphaSet ∪ H.betaSet)ᶜ → ℝ, (∀ R, 0 < A R) ∧
      ∀ n, H.IsPeriodicDomain n → (∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0) →
        ∀ μ : ConnectedComponents ↥(H.alphaSet ∪ H.betaSet)ᶜ → ℤ,
          (∀ x : ↥(H.alphaSet ∪ H.betaSet)ᶜ, μ x = n x) → ∑ᶠ R, A R * μ R = 0 := by
  have h {n : H.Surface → ℤ} : n ∈ periodicDomains univ H.alphaSet H.betaSet
      (H.endChart.source \ H.alphaSet) ↔
        H.IsPeriodicDomain n ∧ ∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0 :=
    ⟨fun hn => ⟨⟨hn.1, fun y hy => hn.2.1 y (DomainFiniteness.baseRay_subset H hy), hn.2.2⟩,
      hn.2.1⟩, fun hn => ⟨hn.1.1, hn.2, hn.1.2.2⟩⟩
  have := forall_eq_zero_iff_exists_area (periodicDomains univ H.alphaSet H.betaSet
    (H.endChart.source \ H.alphaSet)) (C := H.alphaSet ∪ H.betaSet)
    fun n hn x hx y hy => hn.1 x ⟨mem_univ _, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  simpa only [h, and_imp, IsProvinciallyAdmissible] using this

end BorderedFloer.AnalyticBorderedDiagram
