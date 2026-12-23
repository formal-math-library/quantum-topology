/-
The comparison with Khovanov homology from the layers on the varieties of Cautis and Kamnitzer.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.HCube
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerExchanges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerGrading
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstanceModels

/-!
# The comparison with Khovanov homology from the layers

The functors and dots of the layers in the ambient spaces give the whole comparison once their
kernels exchange the dots, their models have bubbles and dots of square zero, and for each diagram
and line of weights the cohomology of the unoriented kernel is that of a complex on the values of
the states at the point with edges from maps between the resolutions of the crossings.

## Main definitions

* `CautisKamnitzer.boundedRows`: the objects with bounded coherent components.
* `CautisKamnitzer.HasLayerCube`: what is asked of a diagram.

## Main results

* `CautisKamnitzer.exists_regrading_and_invariance_of_layers`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram Diagram Diagram.Sliced

open scoped Manifold

noncomputable section

namespace CautisKamnitzer

open StateLayers KhovanovB FoamCat
open Function (update)

/-- The objects of the rows with bounded coherent components. -/
abbrev boundedRows (w : Fin 2 → ℤ) (N n : ℕ) (Y : RowCategory w N n) : Prop :=
  ∀ h, isBoundedCoherent _ (Y h)

/-- The point as an object of the empty row. -/
abbrev pointRow (w : Fin 2 → ℤ) (N : ℕ) : RowCategory w N 0 := fun _ => pointUnit w N

/-- A complex on the values of the states at the point with the cohomology of the unoriented
kernel on the line `q`, its edges multiples of maps between the resolutions by units. -/
def HasLayerCube {N : ℕ} (hN : 0 < N) (D : TangleDiagram [] []) (q : ℤ) : Prop :=
  ∃ (e : ∀ (B : List LayerStep) (k i : ℕ) (b : Bool),
      (layerFunctors ![2, 0] hN).along (.inr ((b, false), i) :: B) k ⟶
        (layerFunctors ![2, 0] hN).along (.inr ((!b, true), i) :: B) k)
    (d : ∀ st st', stateSpace (layerFunctors ![2, 0] hN) D (pointRow ![2, 0] N) st →ₗ[ℂ]
      stateSpace (layerFunctors ![2, 0] hN) D (pointRow ![2, 0] N) st')
    (Cx : CochainComplex (ModuleCat.{0} ℂ) ℕ)
    (iso : ∀ i : ℕ, Cx.X i ≃ₗ[ℂ]
      cubePiece (stateDegreePart ![2, 0] hN D (pointRow ![2, 0] N)) i q),
    IsLayerEdges (layerFunctors ![2, 0] hN) (boundedRows ![2, 0] N) e ∧
    (∀ st c, st c = false → ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
      (hW' : stateWord D.1 (stateBit (update st c true)) = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k) (r : ℂˣ),
      d st (update st c true) =
        (r : ℂ) • StepFunctors.liftMap (e B k i b) A hW hW' hA (pointRow ![2, 0] N)) ∧
    (∀ st st', d st st' ≠ 0 → ∃ c, st c = false ∧ st' = update st c true) ∧
    (∀ st st' k, ∀ v ∈ stateDegreePart ![2, 0] hN D (pointRow ![2, 0] N) st k,
      d st st' v ∈ stateDegreePart ![2, 0] hN D (pointRow ![2, 0] N) st' k) ∧
    (∀ st u, ∑ t, d t u ∘ₗ d st t = 0) ∧
    (∀ (i : ℕ) (v : Cx.X i) t, (iso (i + 1) ((Cx.d i (i + 1)).hom v) :
        ∀ st, stateSpace (layerFunctors ![2, 0] hN) D (pointRow ![2, 0] N) st) t =
      ∑ st, d st t ((iso i v : ∀ st,
        stateSpace (layerFunctors ![2, 0] hN) D (pointRow ![2, 0] N) st) st)) ∧
    ∀ a : ℕ, Nonempty (bigradedCohomology ![2, 0]
      (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) (a - q) (-q) ≃ₗ[ℂ]
        Cx.homology a)

/-- **The whole comparison with Khovanov homology from the layers.** -/
theorem exists_regrading_and_invariance_of_layers
    (hE : ∀ N, HasDotExchanges ![2, 0] N)
    (hM : ∀ (N : ℕ) (hN : 0 < N),
      (layerFunctors ![2, 0] hN).HasModels (pointBase ![2, 0] hN))
    (hcube : ∀ (D : TangleDiagram [] []) (N : ℕ) (hN : 0 < N), D.width < N → ∀ q : ℤ,
      HasLayerCube hN D q) :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      ∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
            Nonempty (bigradedCohomology ![2, 0]
              (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ), D.width ≤ N → D'.width ≤ N' →
          ∀ i j : ℤ, Nonempty (bigradedCohomology ![2, 0]
            (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
              bigradedCohomology ![2, 0]
                (tangleKernel ![2, 0] D' N' (Nat.zero_le N') (Nat.zero_le N')) i j) := by
  refine exists_regrading_and_invariance_of_maps fun D N hD q => ?_
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hD
  obtain ⟨e, d, Cx, iso, he, hd, hsupp, hkeep, hsq, hiso, hC⟩ := hcube D N hN hD q
  let X := pointRow ![2, 0] N
  have hX : (layerFunctors ![2, 0] hN).IsModel (pointBase ![2, 0] hN) 0 X :=
    .base ⟨0, 0, ⟨((shiftTwistZeroIso _).app _).symm⟩⟩ ⟨Iso.refl _⟩
  have hgood : boundedRows ![2, 0] N 0 X := fun h =>
    isBoundedCoherent_of_isModel ![2, 0] hN hX h.down
  have hR : HasRelations (layerFunctors ![2, 0] hN) (pointBase ![2, 0] hN) :=
    layerFunctors_hasRelations hN (hE N)
  exact exists_markedCube_of_layers D N q (layerFunctors_isCompatible ![2, 0] hN) (hM N hN) hR hX
    (stateDegreePart ![2, 0] hN D X)
    (fun st => (stateDegreePart_properties hN hD (Iso.refl _) st).1)
    (fun st => (stateDegreePart_properties hN hD (Iso.refl _) st).2.1)
    (fun st k => ((stateDegreePart_properties hN hD (Iso.refl _) st).2.2 k).1)
    (fun st k => ((stateDegreePart_properties hN hD (Iso.refl _) st).2.2 k).2)
    (fun st g _ k u hu => endDot_mem_stateDegreePart hN st _ k u hu)
    (fun st => finrank_stateSpace hN hD (Iso.refl _) st)
    he hgood d hd hsupp hkeep hsq Cx iso hiso hC

end CautisKamnitzer

end
