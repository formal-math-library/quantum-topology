/-
Two cobordisms with singular bundle data that are not equivalent.
-/
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Cylinder
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Equiv
import Canon.Lemmas.InstantonFloer.TorusBundleSingular
import Canon.Lemmas.InstantonFloer.TorusFlipGluing
import Canon.Lemmas.InstantonFloer.TorusManifold

/-!
# The flipped cylinder on the three-torus

The flat three-torus with its flat bundle has the automorphism that turns the first two circles
round.  The cylinder whose outgoing end is identified through it is not equivalent to the cylinder
with its standard ends, and it is not glued from two cylinders with standard ends.
-/

open Set Topology MulOpposite InstantonFloer
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.SingularCobordism

/-- The flat three-torus with its flat bundle and the empty link. -/
def torus : SingularLink where
  toOrientedThreeManifold := TorusAxis.manifold
  link := ∅
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  bundleData := TorusBundle.singularData
  isStandard := fun _ hx => hx.elim
  nonIntegral := TorusBundle.nonIntegralCondition_singularData

/-- The bundle map over the flip of the torus. -/
def flipBundle (r : Unit × TorusBundle.Total) : Unit × TorusBundle.Total :=
  (r.1, TorusBundle.flipMap r.2)

/-- The bundle is identified with itself over the flip. -/
theorem isBundleIdentification_flip :
    IsBundleIdentification torus.bundleData.bundle torus.bundleData.bundle
      torus.bundleData.reduction torus.bundleData.reduction TorusAxis.flip ∅ flipBundle := by
  refine ⟨?_, fun r _ r' _ h => ?_, fun r _ => ⟨?_, fun g => ?_, fun h => h.elim⟩⟩
  · exact (continuous_fst.prodMk
      (TorusBundle.continuous_flipMap.comp continuous_snd)).continuousOn
  · have h1 : ∀ p, TorusBundle.flipMap (TorusBundle.flipMap p) = p := fun p =>
      Subtype.ext (Prod.ext (TorusAxis.flip_flip _) (by
        ext i j
        exact Complex.conj_conj _))
    have h2 := congrArg TorusBundle.flipMap (congrArg Prod.snd h)
    exact Prod.ext rfl ((h1 _).symm.trans (h2.trans (h1 _)))
  · exact (TorusBundle.proj_proj_singularData _).trans
      (congrArg TorusAxis.flip (TorusBundle.proj_proj_singularData r).symm)
  · exact Prod.ext rfl (TorusBundle.flipMap_smul (op g) _)

/-- The cylinder whose outgoing end is flipped. -/
def flippedCylinder : SingularLinkCobordism torus torus where
  toOrientedCobordism := TorusAxis.flipCylinder
  surface := (cylinder torus).surface
  isSmoothSubmanifold := (cylinder torus).isSmoothSubmanifold
  preimage_incl := by
    have h : (Sum.inl '' torus.link ∪ Sum.inr '' torus.link : Set (torus.Y ⊕ torus.Y)) = ∅ := by
      change Sum.inl '' (∅ : Set torus.Y) ∪ Sum.inr '' (∅ : Set torus.Y) = ∅
      rw [image_empty, image_empty, union_empty]
    refine (eq_empty_of_forall_notMem fun y hy => ?_).trans h.symm
    have h1 : Sum.map id TorusAxis.flip y ∈ (cylinder torus).incl ⁻¹' (cylinder torus).surface := hy
    rw [(cylinder torus).preimage_incl, h] at h1
    exact h1
  bundleData :=
    { Δ := (cylinderData torus).Δ
      cover := (cylinderData torus).cover
      isDoubleCover := (cylinderData torus).isDoubleCover
      bundle := (cylinderData torus).bundle
      reduction := (cylinderData torus).reduction
      locallyTrivial_reduction := (cylinderData torus).locallyTrivial_reduction
      isStandard := (cylinderData torus).isStandard
      Φ := Sum.elim (fun r => (cylinderData torus).Φ (.inl r))
        fun r => (cylinderData torus).Φ (.inr (flipBundle r))
      isIdentification_inl := (cylinderData torus).isIdentification_inl
      isIdentification_inr := by
        have h := isBundleIdentification_comp torus.bundleData.isDoubleCover
          (fun y hy => hy.elim) isClosed_empty isBundleIdentification_flip
            (cylinderData torus).isIdentification_inr
        have h0 : ∅ ∪ (TorusAxis.flip : torus.Y → torus.Y) ⁻¹' ∅ = ∅ := by
          rw [preimage_empty, union_empty]
        exact (congrArg (IsBundleIdentification _ _ _ _ _ · _) h0).mp h }

/-- The flipped cylinder is not equivalent to the cylinder. -/
theorem not_equiv_flippedCylinder : ¬ (cylinder torus).Equiv flippedCylinder := fun ⟨ψ, _⟩ =>
  TorusAxis.not_nonempty_iso_cylinder_flipCylinder ⟨ψ⟩

/-- The cylinder followed by the flipped cylinder is the flipped cylinder. -/
theorem isGluing_flippedCylinder :
    (cylinder torus).IsGluing flippedCylinder flippedCylinder := by
  obtain ⟨j₁, j₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hi, ho⟩, hs₁, hs₂, J₁, J₂, hJ₁, hJ₂,
    hi', ho', hm'⟩ := isGluing_cylinder torus
  exact ⟨j₁, j₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hi, fun y => ho (TorusAxis.flip y)⟩,
    hs₁, hs₂, J₁, J₂, hJ₁, hJ₂, hi', fun q => ho' (flipBundle q), hm'⟩

/-- The flipped cylinder is not glued from two cylinders. -/
theorem not_isGluing_flippedCylinder :
    ¬ (cylinder torus).IsGluing (cylinder torus) flippedCylinder := fun ⟨j₁, j₂, h, _⟩ =>
  TorusAxis.not_isGluing_cylinder_cylinder_flipCylinder j₁ j₂ h

end AdditionalLemmas.SingularCobordism
