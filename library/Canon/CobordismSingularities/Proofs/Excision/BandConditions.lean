import Canon.CobordismProgram.Wall.Proofs.Collar.Decided
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.AppendVertex
import Canon.CobordismSingularities.Proofs.Excision.Bands

/-!
# Conditions with bands, glued over parts of the parameters

A condition on a member, a time and a width which passes to smaller widths gives a condition on
families: every point of the box has a width with which the condition holds at all nearby points,
each read in the member at its parameter.  This condition is kept by pullbacks, is decided near
each parameter and is glued from finitely many embedded parts of the parameters, so in particular
over the faces of a horn.  A germ of a product near a stratum is such a condition.

## Main definitions

* `CobordismSingularities.Excision.BandCondition D`, `HasBands Φ σ`.

## Main results

* `CobordismSingularities.Excision.HasBands.pull`, `HasBands.of_cover`.
* `CobordismSingularities.Excision.HasBands.of_horn`, `HasBands.of_nhds`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.Generic (atParam)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.DimensionOne (pullField)

variable {n m : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- A condition on a member, a time and a width. -/
abbrev BandCondition (D : FieldType n) : Type :=
  ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄, StructuredFamily (fieldStructure D) m k ⦋0⦌ → (Fin n → ℝ) → ℝ → Prop

variable (Φ : BandCondition D)

/-- Every point of the box of a family has a width with which the condition holds nearby. -/
def HasBands (σ : StructuredFamily (fieldStructure D) m k a) : Prop :=
  ∀ q ∈ σ.family.intervals.box, ∃ c > 0, ∀ᶠ z in 𝓝 q, Φ (atParam σ z.2) z.1 c

variable {Φ} {σ : StructuredFamily (fieldStructure D) m k a}

/-- Pullbacks keep bands. -/
theorem HasBands.pull (h : HasBands Φ σ)
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) :
    HasBands Φ (pullField u σ) := fun q hq ↦ by
  obtain ⟨c, hc, hev⟩ := h (q.1, u q.2) hq
  refine ⟨c, hc, ?_⟩
  have hu : Continuous fun z : (Fin n → ℝ) × TopologicalSimplex b.len ↦
      ((z.1, u z.2) : (Fin n → ℝ) × TopologicalSimplex a.len) :=
    continuous_fst.prodMk (u.continuous.comp continuous_snd)
  exact ((hu.tendsto q).eventually hev).mono fun _ hz ↦ hz

/-- **Bands from embedded parts.** A pullback has bands when, over a neighbourhood of each
parameter in its range, finitely many embedded parts of the parameters whose pullbacks have bands
cover it. -/
theorem HasBands.of_cover
    (hmono : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) t c c',
      c' ≤ c → Φ y t c → Φ y t c')
    (u : C(TopologicalSimplex b.len, TopologicalSimplex a.len)) {ι : Type}
    {e : ι → SimplexCategory}
    (v : ∀ j, C(TopologicalSimplex (e j).len, TopologicalSimplex a.len))
    (hv : ∀ j, Function.Injective (v j)) (hbands : ∀ j, HasBands Φ (pullField (v j) σ))
    (hcov : ∀ s, ∃ J : Finset ι, ∀ᶠ t in 𝓝 (u s), t ∈ range u → ∃ j ∈ J, t ∈ range (v j)) :
    HasBands Φ (pullField u σ) := fun q hq ↦ by
  obtain ⟨J, hJ⟩ := hcov q.2
  have hF : ∀ j, Topology.IsClosedEmbedding
      fun z : (Fin n → ℝ) × TopologicalSimplex (e j).len ↦
        ((z.1, v j z.2) : (Fin n → ℝ) × TopologicalSimplex a.len) := fun j ↦
    Topology.IsClosedEmbedding.id.prodMap ((v j).continuous.isClosedEmbedding (hv j))
  obtain ⟨c, hc, hev⟩ := exists_band_of_closed_cover
    (Φ := fun (z : (Fin n → ℝ) × TopologicalSimplex a.len) c ↦ Φ (atParam σ z.2) z.1 c) J
    (fun z c c' hle h ↦ hmono _ _ c c' hle h)
    (C := fun j ↦ range fun z : (Fin n → ℝ) × TopologicalSimplex (e j).len ↦
      ((z.1, v j z.2) : (Fin n → ℝ) × TopologicalSimplex a.len))
    (fun j _ ↦ (hF j).isClosed_range) (S := {z | z.2 ∈ range u})
    (q := ((q.1, u q.2) : (Fin n → ℝ) × TopologicalSimplex a.len)) (by
      filter_upwards [(continuous_snd.tendsto _).eventually hJ] with z hz hzu
      obtain ⟨j, hj, t, ht⟩ := hz hzu
      exact ⟨j, hj, (z.1, t), Prod.ext rfl ht⟩)
    fun j _ ⟨w, hw⟩ ↦ by
      have hwbox : w ∈ (pullField (v j) σ).family.intervals.box := by
        show ((w.1, v j w.2) : (Fin n → ℝ) × TopologicalSimplex a.len) ∈ σ.family.intervals.box
        rw [show ((w.1, v j w.2) : (Fin n → ℝ) × TopologicalSimplex a.len) = (q.1, u q.2) from hw]
        exact hq
      rw [← hw]
      exact exists_band_range (hF j).isInducing (hbands j w hwbox)
  refine ⟨c, hc, ?_⟩
  have hu : Continuous fun z : (Fin n → ℝ) × TopologicalSimplex b.len ↦
      ((z.1, u z.2) : (Fin n → ℝ) × TopologicalSimplex a.len) :=
    continuous_fst.prodMk (u.continuous.comp continuous_snd)
  exact ((hu.tendsto q).eventually hev).mono fun z hz ↦ hz ⟨z.2, rfl⟩

/-- **Bands over horns.** A pullback along a map into faces with bands has bands. -/
theorem HasBands.of_horn
    (hmono : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) t c c',
      c' ≤ c → Φ y t c → Φ y t c')
    {l : ℕ} {σ : StructuredFamily (fieldStructure D) m k ⦋l + 1⦌}
    (ρ : C(TopologicalSimplex (l + 1), TopologicalSimplex (l + 1)))
    (h : ∀ s, ∃ j, HasBands Φ (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌)
        (TopologicalSimplex.map (SimplexCategory.δ j)) σ) ∧
      ∃ t, ρ s = TopologicalSimplex.map (SimplexCategory.δ j) t) :
    HasBands Φ (pullField (a := ⦋l + 1⦌) (b := ⦋l + 1⦌) ρ σ) := by
  classical
  let ι : Type := {j : Fin (l + 2) // HasBands Φ (pullField (a := ⦋l⦌) (b := ⦋l + 1⦌)
    (TopologicalSimplex.map (SimplexCategory.δ j)) σ)}
  refine HasBands.of_cover hmono ρ (ι := ι) (e := fun _ ↦ ⦋l⦌)
    (fun j ↦ TopologicalSimplex.map (SimplexCategory.δ j.1))
    (fun j ↦ (TopologicalSimplex.isClosedEmbedding_map (f := SimplexCategory.δ j.1)
      (Fin.succAbove_right_injective (p := j.1))).injective)
    (fun j ↦ j.2) fun s ↦ ⟨Finset.univ, Eventually.of_forall ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨j, hj, t, ht⟩ := h w
  exact ⟨⟨j, hj⟩, Finset.mem_univ _, t, ht.symm⟩

/-- **Bands near each parameter.** A family whose small pullbacks around each parameter have
bands has bands. -/
theorem HasBands.of_nhds
    (hmono : ∀ {m : ℕ} {k : Fin n → ℕ} (y : StructuredFamily (fieldStructure D) m k ⦋0⦌) t c c',
      c' ≤ c → Φ y t c → Φ y t c')
    {l : ℕ} {σ : StructuredFamily (fieldStructure D) m k ⦋l⦌}
    (h : ∀ s : TopologicalSimplex l, ∃ O, IsOpen O ∧ s ∈ O ∧
      ∀ {l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O →
        HasBands Φ (pullField (a := ⦋l'⦌) (b := ⦋l⦌) u σ)) :
    HasBands Φ σ := by
  have h' : HasBands Φ (pullField (a := ⦋l⦌) (b := ⦋l⦌) (ContinuousMap.id _) σ) := by
    choose O hO hs hu using h
    choose ε h₀ h₁ hsub using fun s ↦ Local.exists_shrinkTo_subset s ((hO s).mem_nhds (hs s))
    refine HasBands.of_cover hmono _ (ι := TopologicalSimplex l) (e := fun _ ↦ ⦋l⦌)
      (fun s ↦ Local.shrinkTo s (ε s) (h₀ s).le (h₁ s))
      (fun s ↦ CobordismProgram.Collar.injective_shrinkTo s (h₀ s) (h₁ s))
      (fun s ↦ hu s _ (hsub s)) fun s ↦ ⟨{s}, ?_⟩
    filter_upwards [(CobordismProgram.Collar.range_shrinkTo_mem_nhds s (h₀ s) (h₁ s)).1]
      with t ht _
    exact ⟨s, Finset.mem_singleton_self _, ht⟩
  exact h'

end CobordismSingularities.Excision
