/-
The generalized Dehn surgery coefficient is infinite exactly at the cusps: proof.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.Forms
import Canon.Lemmas.DehnSurgeryCompleteness.Proofs.SwapEnds
import Canon.FurtherNotions.CompleteEnd.Statements

/-!
# Complete ends are cusps: proof

## Main result

* `ComparisonTheorems.DehnSurgery.isCompleteNear_iff_hasCuspForm_proved`
-/

open Hyperbolic

namespace ComparisonTheorems.DehnSurgery

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X}

/-- In the orbit space of a parabolic group of rank two some homeomorphism moves a neighbourhood of
the cusp off itself. -/
theorem TorusEnd.exists_disjoint_image (E : TorusEnd S)
    (hE : @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤) :
    ∃ (f : X ≃ₜ X) (V : Set X), E.IsNeighbourhood V ∧ Disjoint (f '' V) V := by
  obtain ⟨f, g, hm, hl, hf⟩ := CompleteEnd.exists_homeomorph_disjoint E.isCuspGenerators hE
  exact ⟨f, _, ⟨_, ⟨hm, hl, g, g, le_rfl, le_rfl⟩, le_rfl⟩, hf⟩

/-- In the orbit space of a parabolic group of rank two, a homeomorphism that moves a neighbourhood
of the cusp off itself pulls the structure back to one that is complete near the cusp and has
neither of the two forms there. -/
theorem TorusEnd.exists_isCompleteNear (E : TorusEnd S)
    (hE : @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤) {f : X ≃ₜ X}
    (hf : ∃ V, E.IsNeighbourhood V ∧ Disjoint (f '' V) V) :
    ∃ P : DevelopingPair S.universalCovering.homeomorph,
      (∀ x y, P.hyperbolicEDist x y = S.developingPair.hyperbolicEDist (f x) (f y)) ∧
      E.IsCompleteNear P ∧ ¬ E.HasCuspForm P ∧ ¬ E.HasTubeForm P := by
  obtain ⟨V, ⟨N₀, ⟨hm, hl, g₁, g₂, h2, h1⟩, hN₀⟩, hV⟩ := hf
  obtain ⟨P, hP, hc, hdev⟩ := CompleteEnd.exists_developingPair_of_disjoint E.isCuspGenerators hE
    h2 h1 hm (hV.mono (Set.image_mono hN₀) hN₀)
  refine ⟨P, hP, ⟨N₀, ⟨hm, hl, g₁, g₂, h2, h1⟩, fun x _ hx =>
    CompleteEnd.exists_tendsto_of_isComplete hc hx⟩, ?_, ?_⟩
  · rintro ⟨k₁, k₂, k, N, h2, h1, hm, -, -, hN⟩
    exact (hdev N k₁ k₂ h2 h1 hm).1 k hN.le
  · rintro ⟨-, N, A, r, ⟨hm, -, k₁, k₂, h2, h1⟩, hA, -, -, hN, -⟩
    exact (hdev N k₁ k₂ h2 h1 hm).2 A hA r (hN.le.trans Set.sdiff_subset)

/-- Near an end that has the form of a cusp or of a tube, a hyperbolic structure is complete as a
metric space exactly when the end is a cusp; for ends of other forms this fails.

Route: Thurston's definition takes both halves of the equivalence for granted.
* For a cusp, `TorusEnd.HasCuspForm.isCompleteNear`: above some height the developing map has a
  section over each ball of radius one, so that Cauchy sequences stay in compact sets.
* For a tube, `TorusEnd.HasTubeForm.not_isCompleteNear`. Thurston's section 4.4 completes the tube
  by the geodesic or a quotient of it. Departure: no completion is constructed. If the structure
  were complete near the end, the section of the developing map over the universal cover of the
  deleted neighbourhood would have limits at the points of the geodesic
  (`CompleteEnd.exists_tendsto_of_seq`), and the squares of the two generators would move the curve
  of these limits along itself (`CompleteEnd.IsTubeSection.apply_axis`), which two independent
  translations cannot do (`CompleteEnd.false_of_apply_apply_eq`).
* For the ends of other forms, which Thurston does not discuss: the inversion of the height moves a
  neighbourhood of the cusp off itself (`CompleteEnd.exists_homeomorph_disjoint`), every such
  homeomorphism exchanges the two ends (`CompleteEnd.exists_forall_inv_smul_t_lt`) and pulls back a
  structure with the stated properties (`CompleteEnd.exists_developingPair_of_disjoint`), and the
  quotient by the translations by Gaussian integers is an example
  (`CompleteEnd.exists_isCuspGenerators_closure_eq_top`). -/
theorem isCompleteNear_iff_hasCuspForm_proved :
    (∀ {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} (E : TorusEnd S)
      (P : DevelopingPair S.universalCovering.homeomorph), E.HasCuspForm P ∨ E.HasTubeForm P →
        (E.IsCompleteNear P ↔ E.HasCuspForm P) ∧
        (E.HasSurgeryCoefficient P OnePoint.infty ↔ E.HasCuspForm P) ∧
        ¬ (E.HasCuspForm P ∧ E.HasTubeForm P)) ∧
    (∀ {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} (E : TorusEnd S),
      @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤ →
        (∃ f : X ≃ₜ X, ∃ V, E.IsNeighbourhood V ∧ Disjoint (f '' V) V) ∧
        ∀ f : X ≃ₜ X, (∃ V, E.IsNeighbourhood V ∧ Disjoint (f '' V) V) →
          ∃ P : DevelopingPair S.universalCovering.homeomorph,
            (∀ x y, P.hyperbolicEDist x y = S.developingPair.hyperbolicEDist (f x) (f y)) ∧
            E.IsCompleteNear P ∧ ¬ E.HasCuspForm P ∧ ¬ E.HasTubeForm P) ∧
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X) (E : TorusEnd S)
      (P : DevelopingPair S.universalCovering.homeomorph),
      @Subgroup.closure _ S.universalCovering.group {E.m, E.l} = ⊤ ∧
        E.IsCompleteNear P ∧ ¬ E.HasCuspForm P ∧ ¬ E.HasTubeForm P := by
  refine ⟨fun E P h => ?_, fun E hE => ⟨E.exists_disjoint_image hE, fun f hf =>
    E.exists_isCompleteNear hE hf⟩, ?_⟩
  · have h1 : E.IsCompleteNear P ↔ E.HasCuspForm P :=
      ⟨fun hc => h.resolve_right fun ht => ht.not_isCompleteNear hc, fun h => h.isCompleteNear⟩
    refine ⟨h1, ⟨?_, fun hc => Or.inl ⟨h1.2 hc, rfl⟩⟩,
      fun hh => hh.2.not_isCompleteNear hh.1.isCompleteNear⟩
    rintro (⟨hc, -⟩ | ⟨-, a, b, u, v, hd, -⟩)
    exacts [h1.1 hc, absurd hd (OnePoint.infty_ne_coe _)]
  · obtain ⟨X, _, S, m, l, hml, hcl⟩ := CompleteEnd.exists_isCuspGenerators_closure_eq_top
    obtain ⟨f, hf⟩ := TorusEnd.exists_disjoint_image ⟨m, l, hml⟩ hcl
    obtain ⟨P, -, hP⟩ := TorusEnd.exists_isCompleteNear ⟨m, l, hml⟩ hcl hf
    exact ⟨X, _, S, ⟨m, l, hml⟩, P, hcl, hP⟩

end ComparisonTheorems.DehnSurgery
