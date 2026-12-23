/-
The tetrahedra at a point of the open cone.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.LocalPotential
import Canon.Lemmas.Hyperbolic.SiteCells.Linked
import Canon.Lemmas.Hyperbolic.SiteCells.Orientation

/-!
# The tetrahedra at a point

The tetrahedra whose cones contain a point of the open cone are those whose chains contain the
chain of the point. They are finitely many, joined through faces, and only fewer nearby.

## Main results

* `FiniteTypeFoundations.SpinLift.starAt_eq`
* `FiniteTypeFoundations.SpinLift.isStepConnected_starAt`
-/

noncomputable section

open Filter Topology Set
open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites

namespace FiniteTypeFoundations.SpinLift

variable {ι : Type*} {S : Sites ι} (C : S.Centres)

/-- The tetrahedra whose cones contain a point. -/
def starAt (x : Space) : Set S.Tetrahedron := {T | x ∈ C.coneOn T.cells}

variable {C}

/-- The tetrahedra at a point are those at its chain. -/
theorem starAt_eq {σ : Finset (Finset ι)} {w : Finset ι → ℝ} {x : Space} (hr : C.IsRep σ w x)
    (hx : x ∈ future) : starAt C x = {T | σ ⊆ T.cells} := by
  classical
  ext T
  refine ⟨fun h => Tetrahedron.subset_cells_of_mem_coneOn hr hx h, fun h => ?_⟩
  refine ⟨fun A => if A ∈ σ then w A else 0, fun A _ => ?_, ?_⟩
  · dsimp only
    split_ifs with hA
    exacts [(hr.pos A hA).le, le_rfl]
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h]
    exact hr.sum_eq

variable (C)

/-- Some tetrahedron is at every point. -/
theorem starAt_nonempty {x : Space} (hx : x ∈ future) : (starAt C x).Nonempty := by
  obtain ⟨σ, w, hr⟩ := C.exists_isRep hx
  obtain ⟨T, hT⟩ := exists_tetrahedron_range_supset C hr.isChainOfCells
  exact ⟨T, (starAt_eq hr hx).symm ▸ hT⟩

/-- Finitely many tetrahedra are near a point. -/
theorem exists_finite_eventually_starAt {x : Space} (hx : x ∈ future) :
    ∃ F : Set S.Tetrahedron, F.Finite ∧ ∀ᶠ y in 𝓝 x, starAt C y ⊆ F := by
  classical
  obtain ⟨𝒮, h𝒮, hev⟩ := Centres.exists_finite_eventually_mem C hx
  refine ⟨{T | T.cells ∈ 𝒮}, Finite.of_finite_image (f := Tetrahedron.cells)
    (h𝒮.subset (image_subset_iff.2 fun _ h => h))
    fun _ _ _ _ => Tetrahedron.eq_of_cells_eq C, ?_⟩
  filter_upwards [eventually_mem_nhds_iff.2 hev] with y hy T hT
  obtain ⟨z, hz, u, hu, rfl⟩ := T.exists_positive_mem C hT hy
  exact hz _ _ (T.isRep_positive C hu).2.choose_spec

/-- Finitely many tetrahedra are at a point. -/
theorem finite_starAt {x : Space} (hx : x ∈ future) : (starAt C x).Finite := by
  obtain ⟨F, hF, hev⟩ := exists_finite_eventually_starAt C hx
  exact hF.subset hev.self_of_nhds

/-- Near a point there are only tetrahedra at it. -/
theorem eventually_starAt_subset {x : Space} (hx : x ∈ future) :
    ∀ᶠ y in 𝓝 x, starAt C y ⊆ starAt C x := by
  obtain ⟨F, hF, hev⟩ := exists_finite_eventually_starAt C hx
  have hclosed : IsClosed (⋃ T ∈ F \ starAt C x, C.coneOn T.cells) :=
    hF.sdiff.isClosed_biUnion fun T _ => Centres.isClosed_coneOn C T.isChainOfCells_cells
  have hxn : x ∉ ⋃ T ∈ F \ starAt C x, C.coneOn T.cells := fun h => by
    obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 h
    exact hT.2 hxT
  filter_upwards [hev, hclosed.isOpen_compl.mem_nhds hxn] with y hy hy' T hT
  by_contra hn
  exact hy' (mem_biUnion ⟨hy hT, hn⟩ hT)

/-- Tetrahedra that agree away from a vertex are equal or neighbours. -/
theorem eq_or_eq_neighbour {T T' : S.Tetrahedron} {i : Fin 4}
    (h : ∀ j, j ≠ i → T'.vertex j = T.vertex j) :
    T' = T ∨ T' = Tetrahedron.neighbour C T i :=
  (eq_or_ne T' T).imp_right fun hne => Tetrahedron.eq_neighbour C hne h

/-- **The tetrahedra at a point are joined by neighbours.** -/
theorem isStepConnected_starAt {x : Space} (hx : x ∈ future) :
    IsStepConnected (Tetrahedron.neighbour C) (starAt C x) := by
  obtain ⟨σ, w, hr⟩ := C.exists_isRep hx
  rw [starAt_eq hr hx]
  intro T hT T' hT'
  induction Tetrahedron.linked_of_isRep C hr hx hT hT' with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, i, hi⟩ := hab
    rcases eq_or_eq_neighbour C hi with rfl | rfl
    exacts [ih ha, (ih ha).tail ⟨hb, i, rfl⟩]

/-- The cone of a chain is convex. -/
theorem convex_coneOn (σ : Finset (Finset ι)) : Convex ℝ (C.coneOn σ) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ p q hp hq -
  exact ⟨fun A => p * u A + q * v A, fun A hA =>
    add_nonneg (mul_nonneg hp (hu A hA)) (mul_nonneg hq (hv A hA)),
    by simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩

/-- The open cone is convex. -/
theorem convex_future : Convex ℝ future := by
  intro x hx y hy p q hp hq hpq
  rcases hp.lt_or_eq with hp' | rfl
  · exact add_mem_future (smul_mem_future hp' hx) (smul_mem_causal hq (future_subset_causal hy))
  · simpa [show q = 1 by linarith] using hy

end FiniteTypeFoundations.SpinLift

end
