/-
Functions with the coboundary of the core are not zero on the Johnson kernel.
-/
import Canon.FurtherTheorems.CassonCore.Proofs.SignatureBridge
import Canon.FurtherTheorems.CassonCore.Proofs.TwistRelation

/-!
# The core does not vanish on the Johnson kernel

A rational function on the mapping class group of a closed surface whose coboundary is an invariant
form in the values of a crossed homomorphism plus a multiple of Meyer's signature, not zero, is not
zero on the separating twists: in the word model its values at two of them satisfy a linear relation
whose constant term is not zero.

## Main results

* `FurtherTheorems.CassonCore.exists_apply_sub_eq`: the relation on the surface.
* `FurtherTheorems.CassonCore.exists_apply_ne_zero`
-/

open AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CassonCore

open FiniteTypeFoundations (rationalTripleModule)
open FiniteTypeFoundations.MoritaCore

variable {g : ℕ} {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- **The values at two twists.**  On a closed surface there are two elements of the Johnson kernel
at which the functions with the coboundary of the core satisfy one linear relation: its constant
term is a fixed multiple, not zero, of the factor of Meyer's signature in the coboundary. -/
theorem exists_apply_sub_eq (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b) :
    ∃ a₁ ∈ Surface.separatingTwistSubgroup o, ∃ a₂ ∈ Surface.separatingTwistSubgroup o,
      ∃ c : ℚ, c ≠ 0 ∧ ∀ (k : groupCohomology.cocycles₁ (rationalTripleModule o))
        (B : LinearMap.BilinForm ℚ (rationalTripleModule o)) (r : ℚ)
        (D : Surface.Mod o (∅ : Set S) → ℚ),
        (∀ φ u v, B ((rationalTripleModule o).ρ φ u) ((rationalTripleModule o).ρ φ v) = B u v) →
        (∀ φ ψ, D φ + D ψ - D (φ * ψ) = B (k φ⁻¹) (k ψ) +
          r * (Surface.HomeoMod.homologySignature o b
            (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ)) →
        10 * D a₁ - 3 * D a₂ = r * c := by
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  obtain ⟨η, Φ, hηs, -, -, hind, -, hK⟩ := exists_marking o hg hS (Classical.arbitrary S)
  obtain ⟨c, hc, hsig, -⟩ := exists_homologySignature_eq (by omega) hηs hind hb
  have hmem : ∀ (n : ℕ) (hn : 0 + n ≤ g),
      Φ (blockTwist 0 n hn) ∈ Surface.separatingTwistSubgroup o := fun n hn => by
    rw [hK]
    exact Subgroup.mem_map_of_mem Φ (blockTwist_mem_normalClosure hn)
  refine ⟨_, hmem 1 (by omega), _, hmem 2 (by omega), 8 * c, ?_, fun k B r D hB hD => ?_⟩
  · rcases hc with rfl | rfl <;> norm_num
  refine (apply_blockTwist_sub (R := ℚ) hg
    ((rationalTripleModule o).ρ.comp Φ) (fun α => ⟨fun hα => ?_, fun hα => ?_⟩) B
    (fun x u v => hB (Φ x) u v) (k := fun α => k (Φ α)) (fun x y => ?_) (r := r * c)
    (f := fun α => D (Φ α)) (fun α β => ?_)).trans (by ring)
  · change exteriorPower.map 3 (LinearMap.baseChange ℚ _) = _
    rw [(homologyAction_eq hind hηs).1 hα, LinearMap.baseChange_id, exteriorPower.map_id]
    rfl
  · change exteriorPower.map 3 (LinearMap.baseChange ℚ _) = _
    rw [(homologyAction_eq hind hηs).2 hα, LinearMap.baseChange_neg, LinearMap.baseChange_id,
      exteriorPower_map_three_neg]
    rfl
  · rw [map_mul, (groupCohomology.mem_cocycles₁_iff k).1 k.2, add_comm]
    rfl
  · rw [map_mul, hD, hsig, map_inv Φ]
    push_cast
    ring

/-- **A function with the coboundary of the core is not zero on the Johnson kernel** of a closed
surface, if the multiple of Meyer's signature in the coboundary is not zero. -/
theorem exists_apply_ne_zero (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (rationalTripleModule o))
    {B : LinearMap.BilinForm ℚ (rationalTripleModule o)}
    (hB : ∀ φ u v, B ((rationalTripleModule o).ρ φ u) ((rationalTripleModule o).ρ φ v) = B u v)
    {r : ℚ} (hr : r ≠ 0) {D : Surface.Mod o (∅ : Set S) → ℚ}
    (hD : ∀ φ ψ, D φ + D ψ - D (φ * ψ) = B (k φ⁻¹) (k ψ) +
      r * (Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ)) :
    ∃ a ∈ Surface.separatingTwistSubgroup o, D a ≠ 0 := by
  obtain ⟨a₁, h₁, a₂, h₂, c, hc, h⟩ := exists_apply_sub_eq hg hS hb
  by_contra! h0
  have := h k B r D hB hD
  simp [h0 _ h₁, h0 _ h₂, hr, hc] at this

end FurtherTheorems.CassonCore
