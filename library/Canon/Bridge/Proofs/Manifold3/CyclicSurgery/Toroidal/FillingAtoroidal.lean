/-
Almost all fillings of a hyperbolic piece along all tori but one are atoroidal and not Seifert.
-/
import Canon.Bridge.Proofs.Hyperbolic.Filling.Slopes
import Canon.Bridge.Proofs.Hyperbolic.FillingVolumes
import Canon.Bridge.Proofs.Hyperbolic.MarkedTruncation
import Canon.Bridge.Proofs.JSJ.Seifert
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Hyperbolic
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Manifold3.FillingInterior
import Canon.Lemmas.Manifold3.IrreducibleInterior
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NotSeifert

/-!
# Almost all fillings of a hyperbolic piece

Let the interior of `P` have a complete structure of finite volume.  By the theorem on hyperbolic
Dehn surgery almost all fillings of the tori of `P` other than torus `0` again have interiors
with such structures.  A manifold like this is irreducible and has no Seifert fibration, so it is
no solid torus and its boundary torus is injective on fundamental groups; by hyperbolicity each
inner torus is then parallel to the boundary.

## Main results

* `Manifold3.CyclicSurgery.exists_finite_slopes_atoroidal`
-/

open Set Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsGeomAtoroidal isGeomAtoroidal_of_isAtoroidal)

namespace Manifold3.CyclicSurgery

variable {P : Type} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [CompactSpace P]
  [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P] {k : ℕ}

/-- A compact orientable manifold bounded by tori whose interior has a complete structure of
finite volume is irreducible, geometrically atoroidal and not Seifert fibred. -/
theorem isGeomAtoroidal_of_completeStructure_interior {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) X) {n : ℕ} [NeZero n] (T : BoundaryTori X n)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) (hS : S.volume < ⊤) :
    IsIrreducible X ∧ IsEmpty (SeifertFibration X) ∧ IsGeomAtoroidal X := by
  have ho := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have hclosed : IsClosed (TopManifold.boundary 3 X) :=
    TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have : Nonempty ↥(TopManifold.boundary 3 X)ᶜ :=
    ⟨S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)⟩
  have hirr : IsIrreducible X := isIrreducible_of_compl_boundary S.isIrreducible
  have hsf : IsEmpty (SeifertFibration X) := ⟨fun F => by
    obtain ⟨F'⟩ := nonempty_seifertFibration_compl_boundary F hclosed
    exact (S.hasHyperbolicVolume hS).not_isSeifertFibred
      (F'.isSeifertFibred (ho.of_isOpenEmbedding hclosed.isOpen_compl.isOpenEmbedding_subtypeVal))⟩
  have htori : HasToroidalBoundary X :=
    hasToroidalBoundary_of_forall_component TopManifold.IsTopologicalManifold.of_chartedSpace
      fun y hy => nonempty_component_homeomorph_torus T hy
  have ha : T.torus 0 (1, 1) ∈ TopManifold.boundary 3 X := by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact mem_iUnion.2 ⟨0, mem_range_self _⟩
  exact ⟨hirr, hsf, isGeomAtoroidal_of_isAtoroidal
    (isToralPiece_of_hasToroidalBoundary hor hirr htori ⟨_, ha⟩
      (isPi1Injective_boundary hirr hsf T))
    (isAtoroidal_of_isOrientableManifold ho S)⟩

/-- **Almost all fillings of a hyperbolic piece are atoroidal.** Outside finitely many slopes on
each torus other than torus `0`, the fillings of these tori are irreducible, geometrically
atoroidal and not Seifert fibred. -/
theorem exists_finite_slopes_atoroidal (hor : Manifold.IsOrientableB (𝓡∂ 3) P)
    (T : BoundaryTori P (k + 1)) (S : Hyperbolic.CompleteStructure ((𝓡∂ 3).interior P))
    (hvol : S.volume < ⊤) :
    ∃ E : Fin k → Finset (ℤ × ℤ), ∀ d : Fin k → ℤ × ℤ,
      (∀ i, IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i) →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
        [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X],
        Manifold.IsOrientableB (𝓡∂ 3) X → BoundaryTori X 1 →
        IsDehnFilling P (fun i : Fin k => range (T.torus i.succ))
          (fun i => T.curve i.succ (d i).1 (d i).2) X →
        IsIrreducible X ∧ IsEmpty (SeifertFibration X) ∧ IsGeomAtoroidal X := by
  obtain ⟨c, g, a, b, M₀, e, H, hlift, hm, hl, hslope⟩ := S.exists_markedTruncation T hor hvol
  obtain ⟨E, hE⟩ := Hyperbolic.CompleteStructure.exists_finset_filling H hlift one_pos
  refine ⟨fun i => E i.succ, fun d hd X _ _ _ _ _ _ _ horX TX hX => ?_⟩
  let d₀ : Fin (k + 1) → ℤ × ℤ := Fin.cons (1, 0) d
  let σ : Fin k ≃ range (Fin.succ : Fin k → Fin (k + 1)) :=
    Equiv.ofInjective _ (Fin.succ_injective k)
  have hfill : IsDehnFilling P (fun i : range (Fin.succ : Fin k → Fin (k + 1)) =>
      range (T.torus i)) (fun i => T.curve i (d₀ i).1 (d₀ i).2) X :=
    (isDehnFilling_comp_equiv_iff (N := P) σ).1 (by simpa [σ, d₀] using hX)
  obtain ⟨d', N, _, -, hd', hN, ⟨φ⟩⟩ :=
    Hyperbolic.CompleteStructure.exists_filling_homeomorph_boundaryTori T c H hm hl
      IsEmbedding.subtypeVal Subtype.range_coe hslope (range Fin.succ) d₀
      (forall_mem_range.2 fun i => by simpa [d₀] using (hd i).1) X hfill
  obtain ⟨⟨S'⟩, hall⟩ := hE d' (fun i pq hi => by
    obtain ⟨⟨l, rfl⟩, hpq⟩ := hd' i pq hi
    simpa [hpq, d₀] using (hd l).2) N hN φ
  exact isGeomAtoroidal_of_completeStructure_interior horX TX S' (hall S').1

end Manifold3.CyclicSurgery
