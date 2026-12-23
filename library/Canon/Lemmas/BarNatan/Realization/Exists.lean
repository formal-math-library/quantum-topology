/-
Every record of a link diagram is that of a plane diagram.
-/
import Canon.Lemmas.BarNatan.Realization.Move
import Canon.Lemmas.BarNatan.Realization.OfSides
import Canon.Lemmas.Knot.FrameExists

/-!
# Every record of a link diagram is drawn

The regions of a record without ends are only numbers with incidences.  But every such record is the
record of a plane diagram: its parts are put into the plane one after another, each into the right
region.

## Main results

* `AdditionalLemmas.exists_isPlaneRecord`.
-/

open BarNatan OrientedTangleDiagram Set

noncomputable section

namespace AdditionalLemmas

variable {X : OrientedTangleDiagram []}

/-- Sides of parts in `S` with the same region are not separated by a part in `S`. -/
private def IsGood (S : Set (Part X)) (F : Knot.Frame X.toCode) : Prop :=
  ∀ σ τ, IsSideOf S σ → IsSideOf S τ → region σ = region τ → ∀ i ∈ S,
    sideValue F σ i = sideValue F τ i

/-- One part more can be put into its region. -/
private theorem exists_isGood_insert {S : Set (Part X)} (hS : IsAttached S)
    {F : Knot.Frame X.toCode} (hF : IsGood S F) {a : X.toCode.1.Dart ⊕ Fin X.arcs.loops × Bool}
    (ha : part a ∉ S) {τ : Side X} (hτ : IsSideOf S τ) (h : region (some a) = region τ) :
    ∃ F' : Knot.Frame X.toCode, IsGood (insert (part a) S) F' := by
  obtain ⟨c, hc, hcτ⟩ := (eventually_near (F := F) τ).exists
  obtain ⟨F', h1, h2, h3, h4⟩ := exists_move a hc
  have hne : ∀ {i}, i ∈ S → i ≠ part a := fun hi e => ha (e ▸ hi)
  have hside : ∀ {σ}, IsSideOf S σ → IsSideOf {part a}ᶜ σ := fun hσ => hσ.mono fun i => hne
  -- a side of the new part and one of the others
  have key : ∀ b, part b = part a → ∀ σ, IsSideOf S σ → region (some b) = region σ →
      ∀ i ∈ insert (part a) S, sideValue F' (some b) i = sideValue F' σ i := by
    intro b hb σ hσ hbσ i hi
    have hab := hS.region_eq hb.symm ha hτ hσ h hbσ
    rw [sideValue_eq_of_region_eq hb hab.symm]
    rcases hi with rfl | hi
    · exact h3.trans (h2 σ (hside hσ)).symm
    · exact (h4 τ (hside hτ) i (hne hi) (congrFun hcτ i).symm).trans
        (h1 τ σ (hside hτ) (hside hσ) i (hne hi)
          (hF τ σ hτ hσ (h.symm.trans (hab.trans hbσ)) i hi))
  have hcases : ∀ σ, IsSideOf (insert (part a) S) σ →
      IsSideOf S σ ∨ ∃ b, σ = some b ∧ part b = part a := by
    rintro (_ | b) hσ
    · exact .inl (isSideOf_none S)
    · rcases isSideOf_some.1 hσ with hb | hb
      · exact .inr ⟨b, rfl, hb⟩
      · exact .inl (isSideOf_some.2 hb)
  refine ⟨F', fun σ σ' hσ hσ' e i hi => ?_⟩
  rcases hcases σ hσ with hσ | ⟨b, rfl, hb⟩ <;> rcases hcases σ' hσ' with hσ' | ⟨b', rfl, hb'⟩
  · rcases hi with rfl | hi
    · exact (h2 σ (hside hσ)).trans (h2 σ' (hside hσ')).symm
    · exact h1 σ σ' (hside hσ) (hside hσ') i (hne hi) (hF σ σ' hσ hσ' e i hi)
  · exact (key b' hb' σ hσ e.symm i hi).symm
  · exact key b hb σ' hσ' e i hi
  · rw [sideValue_eq_of_region_eq (hb.trans hb'.symm) e]

/-- **Every record of a link diagram is that of a plane diagram.** -/
theorem exists_isPlaneRecord (X : OrientedTangleDiagram []) :
    ∃ F : Knot.Frame X.toCode, X.IsPlaneRecord F := by
  classical
  have : Finite (Part X) := inferInstance
  obtain ⟨F₀⟩ := Knot.nonempty_frame X.toCode
  obtain ⟨S, ⟨hS, F, hF⟩, hmax⟩ := (toFinite {S : Set (Part X) | IsAttached S ∧
    ∃ F, IsGood S F}).exists_maximal ⟨∅, isAttached_empty, F₀, fun _ _ _ _ _ _ hi => nomatch hi⟩
  have huniv : S = univ := by
    by_contra hne
    obtain ⟨a, τ, ha, hτ, h⟩ := exists_attached hne
    exact ha (hmax ⟨hS.insert hτ h, exists_isGood_insert hS hF ha hτ h⟩
      (subset_insert _ _) (mem_insert _ _))
  subst huniv
  exact ⟨F, isPlaneRecord_of_sideValue fun σ τ h => funext fun i =>
    hF σ τ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) h i (mem_univ i)⟩

end AdditionalLemmas

end
