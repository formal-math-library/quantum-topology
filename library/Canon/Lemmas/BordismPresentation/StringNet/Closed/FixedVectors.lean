import Canon.Lemmas.BordismPresentation.StringNet.Closed.FilledIn
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Projectors

/-!
# The projectors of finitely many points of a surface

For every finite set of points of a surface the operators of small weighted loops round them
exist, are commuting projectors, and the inclusion maps their common fixed vectors bijectively to
the string nets of the surface.

## Main results

* `BordismPresentation.StringNets.exists_projectors`: the projectors of finitely many points.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat
open Set hiding inclusion
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C] {S : Type s} [TopologicalSpace S]
  [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- **The projectors of finitely many points.** -/
theorem exists_projectors {P : Set S} (hP : P.Finite) :
    ∃ B : P → Module.End k (NetSpace k C σ Pᶜ),
      (∀ p : P, IsPlaquette k P (p : S) (B p)) ∧ (∀ p, IsIdempotentElem (B p)) ∧
      (∀ p q, Commute (B p) (B q)) ∧
      Function.Bijective (inclusion k σ (subset_univ Pᶜ) ∘ₗ
        (⨅ p : P, LinearMap.ker (B p - 1)).subtype) := by
  have hC : IsUnitCentral C :=
    isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite P := hP.to_subtype
  choose B hB using fun p : P => exists_isPlaquette (k := k) (σ := σ) hC hP p.2
  have hidem : ∀ p, IsIdempotentElem (B p) := fun p =>
    isIdempotentElem_plaquette hP p.2 (hB p)
  have hcomm : ∀ p q, Commute (B p) (B q) := fun p q =>
    commute_plaquette hP p.2 q.2 (hB p) (hB q)
  exact ⟨B, hB, hidem, hcomm, bijective_inclusion_comp_fixed hP Subtype.val
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) Subtype.property B hB hidem hcomm⟩

end BordismPresentation.StringNets
