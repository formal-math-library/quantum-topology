/-
Domains bounded by bicollared tori are manifolds with boundary, filled along whole boundary
components.
-/
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.TopManifold.FlatSide

/-!
# Domains bounded by tori

A closed set of a 3-manifold without boundary whose frontier consists of bicollared tori, each
with the set on one side, is a 3-manifold with boundary, its boundary is the union of the tori and
each torus is a component of it. A map that exhibits a space as a Dehn filling of it along the
tori therefore makes that space a Dehn filling.

## Main results

* `Manifold3.CompressibleTorus.isTopologicalManifold_of_collars`
* `Manifold3.CompressibleTorus.boundary_of_collars`
* `Manifold3.CompressibleTorus.isDehnFilling_of_collars`
-/

noncomputable section

open Set Topology Function

namespace Manifold3.CompressibleTorus

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {C : Set X}
  {e : ι → Circle × Circle × ℝ → X}

/-- A domain is flat at every point of a collared torus that it lies on one side of. -/
theorem isFlatSideAt_level (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0) (i : ι) (q : Circle × Circle) :
    TopManifold.IsFlatSideAt 2 C (e i (q.1, q.2, 0)) := by
  obtain ⟨ψ, hψ⟩ := TopManifold.exists_chart_circle_prod_circle q
  refine TopManifold.IsFlatSideAt.of_isOpenEmbedding (f := e i ∘ Homeomorph.prodAssoc _ _ _)
    ((he i).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding) (x := (q, (0 : ℝ))) ?_
  refine ⟨ψ.prod (Homeomorph.neg ℝ).toOpenPartialHomeomorph, ⟨hψ, trivial⟩, neg_zero, ?_⟩
  rintro ⟨r, t⟩ -
  show 0 ≤ -t ↔ e i (r.1, r.2, t) ∈ C
  rw [hside]
  exact neg_nonneg

/-- The frontier of the domain consists of exactly the tori. -/
theorem frontier_eq_levels (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0)) :
    frontier C = ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0) :=
  hfr.antisymm (iUnion_subset fun i => range_subset_iff.2 fun q =>
    (isFlatSideAt_level he hside i q).mem_frontier)

/-- The domain is flat at its whole frontier. -/
theorem isFlatSideAt_of_collars (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0)) :
    ∀ z ∈ frontier C, TopManifold.IsFlatSideAt 2 C z := fun z hz => by
  obtain ⟨i, q, rfl⟩ := mem_iUnion.1 (hfr hz)
  exact isFlatSideAt_level he hside i q

variable (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source)

include hX in
/-- A domain bounded by tori in a 3-manifold is a 3-manifold with boundary. -/
theorem isTopologicalManifold_of_collars [SecondCountableTopology X] [T2Space X]
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0)) :
    TopManifold.IsTopologicalManifold 3 C :=
  TopManifold.isTopologicalManifold_of_flatSide (n := 2) hX
    (isFlatSideAt_of_collars he hside hfr)

include hX in
/-- The boundary of a domain bounded by tori is the union of the tori. -/
theorem boundary_of_collars (he : ∀ i, IsOpenEmbedding (e i))
    (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0)) :
    TopManifold.boundary 3 C =
      Subtype.val ⁻¹' ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0) :=
  (TopManifold.boundary_of_flatSide (n := 2) hX (isFlatSideAt_of_collars he hside hfr)).trans
    (by rw [frontier_eq_levels he hside hfr])

include hX in
/-- A space exhibited as the result of attaching solid tori to a domain bounded by tori along
these tori is a Dehn filling of the domain. -/
theorem isDehnFilling_of_collars [Finite ι] [SecondCountableTopology X] [T2Space X]
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2.2 ≤ 0)
    (hfr : frontier C ⊆ ⋃ i, range fun q : Circle × Circle => e i (q.1, q.2, 0))
    {M : Type*} [TopologicalSpace M] {j : C → M} {c : ι → Circle → C}
    (h : Manifold3.IsDehnFillingVia j
      (fun i => Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) c) :
    Manifold3.IsDehnFilling C
      (fun i => Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0)) c M := by
  refine h.isDehnFilling (isTopologicalManifold_of_collars hX he hside hfr) fun i => ?_
  have hC : ∀ q : Circle × Circle, e i (q.1, q.2, 0) ∈ C := fun q => (hside i _).2 le_rfl
  let φ : Circle × Circle → C := fun q => ⟨e i (q.1, q.2, 0), hC q⟩
  have hr : range φ = Subtype.val ⁻¹' range fun q : Circle × Circle => e i (q.1, q.2, 0) :=
    Set.ext fun z => ⟨fun ⟨q, hq⟩ => ⟨q, congrArg Subtype.val hq⟩,
      fun ⟨q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  rw [← hr]
  refine exists_eq_component_of_torus (((he i).continuous.comp (by fun_prop)).subtype_mk _)
    (fun p q hpq => ?_) ?_
  · have := (he i).injective (congrArg Subtype.val hpq)
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 this.2.1
  · rw [boundary_of_collars hX he hside hfr, hr]
    exact preimage_mono (subset_iUnion (fun i => range fun q : Circle × Circle =>
      e i (q.1, q.2, 0)) i)

end Manifold3.CompressibleTorus
