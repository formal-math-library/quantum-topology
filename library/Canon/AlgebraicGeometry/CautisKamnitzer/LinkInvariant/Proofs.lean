/-
The bigraded space of a link in the construction of Cautis and Kamnitzer: the proof.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.LinkInvariant.Statements
import Canon.Lemmas.StatementNotions.CautisKamnitzer.LinkPoint

/-!
# The invariant of a link is a bigraded vector space: the proof

`Y_0 × Y_0` is a point, whose bounded derived category of coherent sheaves is classified by bigraded
dimensions.

## Main results

* `CautisKamnitzer.linkKernel_isBigradedVectorSpace_proved`
-/

open CategoryTheory Limits AlgebraicGeometry FurtherTheory EquivariantSheaf TangleKernel

open GradedRingDiagram (BoundedCoherentDerived isBoundedCoherent exists_finite_pointLike)

namespace CautisKamnitzer

/-- **Theorem (Cautis–Kamnitzer): the invariant of a link is a bigraded vector space.**

Route: the page prints no proof; it uses that `Y_0 × Y_0` is a point, so that its modules are graded
vector spaces.  Their cohomology is finite-dimensional
(`FurtherTheory.TangleKernel.finite_cohomology`), the objects are sums of lines
(`FurtherTheory.TangleKernel.exists_nonempty_iso_biproduct_line`), and so the dimensions classify
them (`FurtherTheory.TangleKernel.nonempty_iso_iff_finrank_cohomology`,
`FurtherTheory.TangleKernel.exists_finrank_cohomology_eq`).  Every complex of modules with bounded
coherent cohomology is one of them
(`FurtherTheory.TangleKernel.nonempty_toModules_biproduct_line_iso`); the transform of a line is a
twist and a shift (`FurtherTheory.TangleKernel.nonempty_transform_line_iso`). -/
theorem linkKernel_isBigradedVectorSpace_proved (s : ℤ) (w : Fin 2 → ℤ) (N : ℕ) :
    let Y := chartDiagram (Nat.zero_le N) (-2 * s) w
    let Kernel : Type 1 := BoundedDerived (Y.prod Y)
    let Δ : Kernel := TangleKernel.diagonalKernel s w (Nat.zero_le N)
    let H (K : Kernel) (i j : ℤ) : ModuleCat.{0} ℂ := TangleKernel.cohomology s w K i j
    let Φ (K : Kernel) : BoundedDerived Y ⥤ BoundedDerived Y := transform K
    let σ (j : ℤ) : Kernel ⥤ Kernel := twist (-j)
    let τ (j : ℤ) : BoundedDerived Y ⥤ BoundedDerived Y := twist (-j)
    (∀ (D : TangleDiagram [] []) (hD : D.width ≤ N),
      let K : Kernel := TangleKernel.tangleKernel s w D hD
      (∀ i j, Module.Finite ℂ (H K i j)) ∧
      ∃ T : Finset (ℤ × ℤ), (∀ i j, (i, j) ∉ T → Module.finrank ℂ (H K i j) = 0) ∧
        let Copy : Type := (p : {p // p ∈ T}) × Fin (Module.finrank ℂ (H K p.1.1 p.1.2))
        Nonempty (K ≅ ⨁ fun c : Copy => (σ c.1.1.2).obj (Δ⟦-c.1.1.1⟧)) ∧
        Nonempty (Φ K ≅ ∐ fun c : Copy =>
          shiftFunctor (BoundedDerived Y) (-c.1.1.1) ⋙ τ c.1.1.2)) ∧
    (∀ K, (∀ i j, Module.Finite ℂ (H K i j)) ∧
      ∃ T : Finset (ℤ × ℤ), ∀ i j, (i, j) ∉ T → Module.finrank ℂ (H K i j) = 0) ∧
    (∀ K K' : Kernel, Nonempty (K ≅ K') ↔
      ∀ i j, Module.finrank ℂ (H K i j) = Module.finrank ℂ (H K' i j)) ∧
    (∀ f : ℤ × ℤ →₀ ℕ, ∃ K, ∀ i j, Module.finrank ℂ (H K i j) = f (i, j)) ∧
    Nonempty (Kernel ≌ BoundedCoherentDerived (Y.prod Y)) := by
  intro Y Kernel Δ H Φ σ τ
  refine ⟨fun D hD => ⟨finite_cohomology _, ?_⟩, fun K => ⟨finite_cohomology K,
    (exists_nonempty_iso_biproduct_line K).imp fun _ h => h.1⟩,
    nonempty_iso_iff_finrank_cohomology, exists_finrank_cohomology_eq, ?_⟩
  · obtain ⟨T, hT, ⟨e⟩⟩ := exists_nonempty_iso_biproduct_line (TangleKernel.tangleKernel s w D hD)
    let := wordOrder 0
    have : HasFiniteBiproducts (BoundedDerived Y ⥤ BoundedDerived Y) :=
      HasFiniteBiproducts.of_hasFiniteProducts
    obtain ⟨u⟩ := nonempty_transform_iso_biproduct e
    exact ⟨T, hT, ⟨e⟩, ⟨u ≪≫ biproduct.mapIso (fun _ => (nonempty_transform_line_iso _ _).some) ≪≫
      biproduct.isoCoproduct _⟩⟩
  · let F := (isBoundedCoherent (Y.prod Y)).lift (toModules _) isBoundedCoherent_toModules
    have : F.IsEquivalence :=
      { essSurj := ⟨fun A => by
          obtain ⟨hfin, S, T, hS, hT⟩ := exists_finite_pointLike _ A.2
          obtain ⟨u⟩ := nonempty_toModules_biproduct_line_iso A.1 S T hfin hS hT
          exact ⟨_, ⟨(isBoundedCoherent _).isoMk u⟩⟩⟩ }
    exact ⟨F.asEquivalence⟩

end CautisKamnitzer
