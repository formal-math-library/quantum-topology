/-
The input of the comparison with Khovanov homology from layers and a cube complex.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.FromMaps
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Glue

/-!
# The marked cube of a diagram from its layers and a cube complex

Let functors and dots on the layers of a diagram with graded values and maps between the
resolutions of its crossings be given, and on a line of weights a complex on the values of the
states with edges multiples of the lifted maps by units and the cohomology of the unoriented kernel
of the diagram.  This is all that the comparison with Khovanov homology asks of the diagram.

## Main results

* `CautisKamnitzer.exists_markedCube_of_layers`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram

open scoped Manifold

noncomputable section

namespace CautisKamnitzer

open Diagram Diagram.Sliced FoamCat StateLayers KhovanovB
open Function (update)

universe v u

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {F : LayerFunctors.{0, v, 0} ℂ C}
  {Base : C 0 → Prop}

/-- **The marked cube of a diagram from its layers and a cube complex.** -/
theorem exists_markedCube_of_layers (D : TangleDiagram [] []) (N : ℕ) (q : ℤ)
    (hc : F.IsCompatible) (hM : F.HasModels Base) (hR : HasRelations F Base) {X : C 0}
    (hX : F.IsModel Base 0 X)
    (P : ∀ st : (toPD D.toSliced).State, ℤ → Submodule ℂ (stateSpace F D X st))
    (hP : ∀ st, iSupIndep (P st)) (htop : ∀ st, iSup (P st) = ⊤)
    (hfin : ∀ st k, Module.Finite ℂ (P st k))
    (hrank : ∀ st k, Module.finrank ℂ (P st k) = Fintype.card {ℓ : (toPD D.toSliced).Circle st →
      Bool // (⟨st, ℓ⟩ : EnhancedState (toPD D.toSliced)).qDegree = k})
    (hdeg : ∀ st g, IsEnd D.toSliced g → ∀ k, ∀ u ∈ P st k,
      endDot F D (stateBit st) X (linePoint g) u ∈ P st (k - 2))
    (hdim : ∀ st : (toPD D.toSliced).State, Module.finrank ℂ (stateSpace F D X st) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st))
    {e : ∀ (B : List LayerStep) (k i : ℕ) (b : Bool),
      F.along (.inr ((b, false), i) :: B) k ⟶ F.along (.inr ((!b, true), i) :: B) k}
    {Good : ∀ n, C n → Prop} (he : IsLayerEdges F Good e) (hgood : Good 0 X)
    (d : ∀ st st', stateSpace F D X st →ₗ[ℂ] stateSpace F D X st')
    (hd : ∀ st c, st c = false → ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hW : stateWord D.1 (stateBit st) = A ++ .inr ((b, false), i) :: B)
      (hW' : stateWord D.1 (stateBit (update st c true)) = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k) (r : ℂˣ),
      d st (update st c true) = (r : ℂ) • StepFunctors.liftMap (e B k i b) A hW hW' hA X)
    (hsupp : ∀ st st', d st st' ≠ 0 → ∃ c, st c = false ∧ st' = update st c true)
    (hkeep : ∀ st st' k, ∀ v ∈ P st k, d st st' v ∈ P st' k)
    (hsq : ∀ st u, ∑ t, d t u ∘ₗ d st t = 0)
    (Cx : CochainComplex (ModuleCat.{0} ℂ) ℕ)
    (iso : ∀ i : ℕ, Cx.X i ≃ₗ[ℂ] cubePiece P i q)
    (hiso : ∀ (i : ℕ) (v : Cx.X i) t,
      (iso (i + 1) ((Cx.d i (i + 1)).hom v) : ∀ st, stateSpace F D X st) t =
        ∑ st, d st t ((iso i v : ∀ st, stateSpace F D X st) st))
    (hC : ∀ a : ℕ, Nonempty (bigradedCohomology ![2, 0]
      (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) (a - q) (-q) ≃ₗ[ℂ]
        Cx.homology a)) :
    ∃ (V : (toPD D.toSliced).State → Type) (_ : ∀ s, AddCommGroup (V s))
        (_ : ∀ s, Module ℂ (V s))
        (y : ∀ s, (toPD D.toSliced).Edge → Module.End ℂ (V s))
        (b : ∀ s, Module.Basis ((toPD D.toSliced).Circle s → Bool) ℂ (V s))
        (P : ∀ s, ℤ → Submodule ℂ (V s)) (d : ∀ s t, V s →ₗ[ℂ] V t)
        (C : CochainComplex (ModuleCat.{0} ℂ) ℕ) (e : ∀ i : ℕ, C.X i ≃ₗ[ℂ] cubePiece P i q),
        (∀ s, CubeCommutes.ActsByMarking ((toPD D.toSliced).circleOf s) (y s) (b s)) ∧
        (∀ s, iSupIndep (P s)) ∧
        (∀ s ℓ, b s ℓ ∈ P s (⟨s, ℓ⟩ : EnhancedState (toPD D.toSliced)).qDegree) ∧
        (∀ s t, d s t ≠ 0 → ∃ c, s c = false ∧ t = update s c true) ∧
        (∀ s t k, ∀ v ∈ P s k, d s t v ∈ P t k) ∧
        (∀ s c, s c = false → ∀ p v, d s (update s c true) (y s p v) =
          y (update s c true) p (d s (update s c true) v)) ∧
        (∀ s c, s c = false → d s (update s c true) ≠ 0) ∧
        (∀ s u, ∑ t, d t u ∘ₗ d s t = 0) ∧
        (∀ (i : ℕ) (v : C.X i) t, (e (i + 1) ((C.d i (i + 1)).hom v) : ∀ s, V s) t =
          ∑ s, d s t ((e i v : ∀ s, V s) s)) ∧
        ∀ a : ℕ, Nonempty (bigradedCohomology ![2, 0]
          (unorientedKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) (a - q) (-q) ≃ₗ[ℂ]
            C.homology a) := by
  obtain ⟨y, b, hact, hb, hmark, hne⟩ :=
    exists_marking_of_layerEdges hc hM hR hX P hP htop hfin hrank hdeg hdim he hgood d hd
  exact ⟨fun st => stateSpace F D X st, fun st => inferInstance, fun st => inferInstance, y, b, P,
    d, Cx, iso, hact, hP, hb, hsupp, hkeep, hmark, hne, hsq, hiso, hC⟩

end CautisKamnitzer

end
