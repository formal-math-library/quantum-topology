import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.Knot.SphereLinkProjection
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.ReshetikhinTuraev.Refined

/-!
# Every framed link has graded evaluations

By Alexander's theorem every framed link of the three-sphere is the framed closure of a braid word,
so it has an evaluation in colours of given degrees.

## Main results

* `Canon.SpinModular.exists_isGradedEvaluation`
-/

noncomputable section

open CategoryTheory MonoidalCategory Function
open scoped Manifold ContDiff

namespace Canon.SpinModular

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Finite (SimpleClass C)] {m : ℕ}

/-- **Every framed link has an evaluation in given degrees.** -/
theorem exists_isGradedEvaluation {G : Type*} [Nonempty G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → G) : ∃ F : k, ReshetikhinTuraev.IsGradedEvaluation k θ deg L d F := by
  classical
  obtain ⟨g, V, -, -, hV, -, -, hlink⟩ := Knot.Link.exists_projection_sphere
    L.toLink.isCompact_carrier fun h => by
      have h' := L.toLink.interior_carrier_sphere
      rw [h, interior_univ] at h'
      exact (h' ▸ Set.mem_univ Knot.spherePole : Knot.spherePole ∈ ∅)
  obtain ⟨K, -, hK⟩ := hlink m L.toLink hV
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne L.framing
  obtain ⟨n, β, c, hc⟩ := Canon.BraidGroup.exists_isLabelledClosure ⟨K.toPeriodOne, v, hv⟩
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective β
  have hK' : L.toLink.IsotopicB
      (Knot.Link.ofPeriodOne K.toPeriodOne (Equiv.refl (Fin m))).toSphere :=
    (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne K)).symm ▸ hK
  obtain ⟨e, he, -⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure (L := L) hc
    (Equiv.refl (Fin m)) hK' fun i => (hn i).symm
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Fintype (TensorCat.SimpleClass C) := Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
  have := Abelian.hasFiniteBiproducts (C := C)
  exact ⟨_, n, w, e, extend e d (fun _ => Classical.arbitrary G), he,
    he.bijective.1.extend_apply _ _, inferInstance, inferInstance, rfl⟩

end Canon.SpinModular

end
