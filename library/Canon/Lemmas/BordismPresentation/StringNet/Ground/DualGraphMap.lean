/-
The map that colours the dual graph of a cell decomposition.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Invariant
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realisation
import Canon.Lemmas.StringNet.LabelSum
import Canon.Lemmas.StringNet.Weights

/-!
# The map of the dual graphs

A cell decomposition of a surface has exactly one map of the dual graphs, from its state space to
the string nets of the surface without the vertices, and this map is an isomorphism: Lemma 5.3 of
Kirillov's paper.

## Main results

* `BordismPresentation.StringNet.exists_isDualGraphMap_iff`: **the map of the dual graphs.**
-/

namespace BordismPresentation.StringNet

open CategoryTheory MonoidalCategory Set TensorCat BordismPresentation.StringNets
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **There is exactly one map of the dual graphs, and it is an isomorphism.** -/
theorem exists_isDualGraphMap_iff (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ e : _root_.StringNet.stateSpace k C M o base ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ,
      ∀ π, IsDualGraphMap k Δ o r π ↔ π = e := by
  have hC := isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective
  obtain ⟨χ, hχ⟩ := exists_invariant (k := k) hC Δ o
  obtain ⟨Φ, hΦ⟩ := exists_isRealisation_equiv hC χ hχ
  have hr := _root_.StringNet.bijective_weightedDualGraphMap k M o base.1 base.2 r.1 fun i =>
    _root_.StringNet.ne_zero_of_sq_smul_id_eq_dim k (r.2.1 i)
  refine ⟨(LinearEquiv.ofBijective _ hr).trans Φ, fun π => ⟨fun h => ?_, ?_⟩⟩
  · exact hΦ.eq_of_isDualGraphMap h
  · rintro rfl
    exact hΦ.isDualGraphMap (r := r)

end BordismPresentation.StringNet
