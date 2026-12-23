import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.TensorCat.SphericalFusion

/-!
# Adding small loops to all graphs

## Main results

* `BordismPresentation.StringNets.existsUnique_isLoopAddition`: one operator adds a small loop round
  a puncture to every coloured graph.
* `BordismPresentation.StringNets.existsUnique_isPlaquette`: this is the operator of the puncture.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSphericalFusion k C] {S : Type s} [TopologicalSpace S] [T2Space S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The operator that adds a small loop round a puncture to every coloured graph**, coloured as in
Figure 6, exists and is unique. -/
theorem existsUnique_isLoopAddition {P : Set S} (hP : P.Finite) {p : S} (hp : p ∈ P) :
    ∃! B : Module.End k (NetSpace k C σ Pᶜ), ∀ G, IsLoopAddition k P p B G := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨B, hB⟩ := exists_isPlaquette (k := k) (σ := σ)
    (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective) hP hp
  refine ⟨B, hB, fun B' hB' => Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G =>
    LinearMap.ext_ring ?_)⟩
  choose G' hG' using (hB G).1
  exact ((hB' G).2 G' hG').trans ((hB G).2 G' hG').symm

/-- **The operator `B_p` of a puncture** exists and is unique. -/
theorem existsUnique_isPlaquette {P : Set S} (hP : P.Finite) {p : S} (hp : p ∈ P) :
    ∃! B : Module.End k (NetSpace k C σ Pᶜ), IsPlaquette k P p B :=
  existsUnique_isLoopAddition hP hp

end BordismPresentation.StringNets
