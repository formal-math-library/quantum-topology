/-
Lifting families of torsors on a two-chart curve along thickenings of the parameters.
-/
import Canon.Lemmas.AffineGroup.TorsorLifting.Thickening
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Deformations of torsors on a curve are unobstructed

A square-zero surjection of parameter rings stays one on each chart of a two-chart curve.  As
there are no triple overlaps, a family of torsors under a smooth linearly reductive group lifts
along it.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_thickening`: families lift.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R' →ₐ[k] R}

/-- A surjection of parameter rings stays surjective on a chart. -/
theorem surjective_map_id (hf : Function.Surjective f) (A : Type u) [CommRing A] [Algebra k A] :
    Function.Surjective (Algebra.TensorProduct.map f (AlgHom.id k A)) :=
  TensorProduct.map_surjective hf Function.surjective_id

/-- A square-zero surjection of parameter rings stays square-zero on a chart. -/
theorem ker_map_id_sq (hf : Function.Surjective f) (sq : RingHom.ker f.toRingHom ^ 2 = ⊥)
    (A : Type u) [CommRing A] [Algebra k A] :
    RingHom.ker (Algebra.TensorProduct.map f (AlgHom.id k A)).toRingHom ^ 2 = ⊥ := by
  show RingHom.ker (Algebra.TensorProduct.map f (AlgHom.id k A)) ^ 2 = ⊥
  rw [Algebra.TensorProduct.rTensor_ker f hf, ← Ideal.map_pow, show RingHom.ker f ^ 2 = ⊥ from sq,
    Ideal.map_bot]

namespace Hom

variable {T : TwoChartTorsor H C R'} {T' : TwoChartTorsor H C R} (q : Hom f T T')

/-- A map of families commutes with restriction from the first chart. -/
theorem map_ι₀ (a : T.P₀) : q.map (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (q.map₀ a) :=
  DFunLike.congr_fun q.comm₀ a

/-- A map of families commutes with restriction from the second chart. -/
theorem map_ι₁ (a : T.P₁) : q.map (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (q.map₁ a) :=
  DFunLike.congr_fun q.comm₁ a

end Hom

/-- A family of torsors lifts along a square-zero surjection of the parameters: deformations of
torsors under a smooth linearly reductive group on a curve are unobstructed. -/
theorem exists_thickening [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (T : TwoChartTorsor H C R)
    (hf : Function.Surjective f) (sq : RingHom.ker f.toRingHom ^ 2 = ⊥) :
    ∃ T' : TwoChartTorsor H C R', Nonempty (Hom f T' T) := by
  obtain ⟨Q₀, ⟨g₀⟩⟩ := AffineTorsor.exists_hom_of_thickening hμ T.P₀
    (surjective_map_id hf C.A₀) (ker_map_id_sq hf sq C.A₀)
  obtain ⟨Q₁, ⟨g₁⟩⟩ := AffineTorsor.exists_hom_of_thickening hμ T.P₁
    (surjective_map_id hf C.A₁) (ker_map_id_sq hf sq C.A₁)
  let j := (C.res₀ R').restrictScalars k
  let g := (Q₀.baseChangeHom j).extend
    (χ := Algebra.TensorProduct.map f (AlgHom.id k C.A))
    (χ' := ((C.res₀ R).restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)))
    (fun b ↦ (map_res C.i₀ f b).symm) (T.ι₀.comp g₀ fun _ ↦ rfl)
  obtain ⟨j₁, hj₁⟩ := g.exists_lift hμ (surjective_map_id hf C.A) (ker_map_id_sq hf sq C.A)
    (χ := (C.res₁ R').restrictScalars k)
    (χ₀ := ((C.res₁ R).restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)))
    (fun b ↦ (map_res C.i₁ f b).symm) (T.ι₁.comp g₁ fun _ ↦ rfl)
  exact ⟨⟨Q₀, Q₁, Q₀.baseChange j, Q₀.baseChangeHom j, j₁⟩, ⟨⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom,
    g₀.map_algebraMap, g₁.map_algebraMap, g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant,
    g.isEquivariant, AlgHom.ext fun a ↦ AffineTorsor.Hom.extend_apply _ _ _ a,
    AlgHom.ext hj₁⟩⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
