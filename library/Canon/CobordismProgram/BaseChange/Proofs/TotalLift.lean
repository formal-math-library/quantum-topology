import Canon.CobordismLow.Structured.Proofs.Continuous.Retraction
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.CobordismProgram.BaseChange.Proofs.RetractLift

/-!
# Lifting values over the total space of a family of bordisms

A map with cube lifts lifts maps of the total space of a family of bordisms over a simplex,
extending a lift given over the boundary of the simplex: the total space is a retract, over the
parameters, of an open subset of a Euclidean space times the simplex, and the simplex is a cube.

## Main definitions

* `CobordismProgram.BaseChange.side fam`: the points of a family over the boundary of the simplex.

## Main results

* `CobordismProgram.BaseChange.exists_value_lift`: the lift.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open scoped Topology unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

variable {n m l : ℕ} {k : Fin n → ℕ}

/-- The points of a family over the boundary of the simplex. -/
def side (fam : BordismFamily n m k l) : Set fam.total :=
  {q | q.1.2 ∈ WeakEquivalence.simplexBoundary l}

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- **Lifting values.** A map with cube lifts lifts maps of the total space of a family of
bordisms, extending a lift given over the boundary of the simplex. -/
theorem exists_value_lift {p : C(A, B)} (hp : HasCubeLifts p) (fam : BordismFamily n m k l)
    (g : C(fam.total, B)) (g₀ : C(side fam, A)) (h₀ : ∀ q, p (g₀ q) = g q.1) :
    ∃ c : C(fam.total, A), (∀ q : side fam, c q.1 = g₀ q) ∧ ∀ q, p (c q) = g q := by
  -- all parts as one part
  let T := BordismFamily.reindex (b := ⦋l⦌) fam (fun _ : Fin m => some (0 : Fin 1))
    (fun _ => OrderHom.id) (𝟙 ⦋l⦌)
  have hT : T.part 0 = fam.total := by
    ext q
    constructor
    · rintro ⟨-, β, -, hβ⟩
      rw [TopologicalSimplex.map_id] at hβ
      exact mem_iUnion.2 ⟨β, hβ⟩
    · intro hq
      obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
      refine ⟨?_, β, rfl, by rwa [TopologicalSimplex.map_id]⟩
      have hb : timeParam q ∈ fam.intervals.box := (fam.isBordismFamily β).mem_box q hβ
      show timeParam q ∈ (IntervalGrid.reindex (a := ⦋l⦌) (b := ⦋l⦌) fam.intervals
        (fun _ => OrderHom.id) (𝟙 ⦋l⦌)).box
      rw [IntervalGrid.reindex_id]
      exact hb
  obtain ⟨N, hN, hfam⟩ := (T.isBordismFamily 0).exists_chart
  rw [hT] at hN hfam
  have hcl : ∀ q ∈ closure fam.total, timeParam q ∈ T.intervals.box → q ∈ fam.total :=
    hT ▸ (T.isBordismFamily 0).isClosed
  have hbox : ∀ q ∈ fam.total, timeParam q ∈ T.intervals.box :=
    hT ▸ (T.isBordismFamily 0).mem_box
  have hin : Continuous (inclPoint (n := n) (l := l) N) := continuous_inclPoint N
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  obtain ⟨U, r, hU, hSU, hrc, hrS, hrid⟩ := CobordismLow.exists_retraction_nhds hfam
    (T.intervals.isOpen_box.preimage (continuous_timeParam.comp hin)) (fun q hq => hbox _ hq)
    fun q hq hqb => hcl _ (hin.closure_preimage_subset _ hq) hqb
  let f : C(inclPoint (n := n) (l := l) N ⁻¹' fam.total, fam.total) :=
    ⟨fun q => ⟨inclPoint N q.1, q.2⟩, by fun_prop⟩
  obtain ⟨c, hc, hpc⟩ := hp.exists_lift_retract hU hSU hrc hrS hrid (g.comp f)
    (g₀.comp ⟨fun q => ⟨f q.1, q.2⟩, by fun_prop⟩) fun q => h₀ _
  let u : fam.total → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l := fun q =>
    ((fun i => q.1.1.1 i, q.1.1.2), q.1.2)
  have hu : ∀ q, inclPoint N (u q) = q.1 := fun q => by
    obtain ⟨w, hw⟩ := exists_inclPoint (hN q.1 q.2)
    have : u q = w := by
      refine Prod.ext (Prod.ext (funext fun i => ?_) ?_) ?_
      · simp only [u, ← hw, inclPoint, dif_pos i.2]
      · simp only [u, ← hw, inclPoint]
      · simp only [u, ← hw, inclPoint]
    rw [this, hw]
  have hf : ∀ q, f ⟨u q, show inclPoint N (u q) ∈ fam.total from (hu q).symm ▸ q.2⟩ = q :=
    fun q => Subtype.ext (hu q)
  exact ⟨c.comp ⟨fun q => ⟨u q, show inclPoint N (u q) ∈ fam.total from (hu q).symm ▸ q.2⟩,
    by fun_prop⟩, fun q => (hc ⟨⟨u q.1, _⟩, q.2⟩).trans (congrArg g₀ (Subtype.ext (hf q.1))),
    fun q => (hpc _).trans (congrArg g (hf q))⟩

end CobordismProgram.BaseChange
