import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-!
# The Zariski topology on affine schemes

The affine schemes, as the opposite of the category of commutative rings, with the Zariski topology.
The spectrum of a local ring has no covering sieve but the maximal one.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComplementaryLemmas

/-- Every scheme has a cover by affine schemes. -/
instance : Scheme.Spec.{u}.IsCoverDense Scheme.zariskiTopology where
  is_cover X := by
    refine Scheme.mem_grothendieckTopology_iff.2 ⟨X.affineCover, fun Y f ⟨i⟩ ↦ ?_⟩
    exact ⟨⟨op _, 𝟙 _, X.affineCover.f i, Category.id_comp _⟩⟩

/-- The Zariski topology on affine schemes. -/
noncomputable def affineZariskiTopology : GrothendieckTopology CommRingCat.{u}ᵒᵖ :=
  Scheme.Spec.inducedTopology Scheme.zariskiTopology

/-- A covering sieve of the spectrum of a local ring is maximal. -/
theorem eq_top_of_mem_affineZariskiTopology (R : CommRingCat.{u}) [IsLocalRing R]
    {S : Sieve (op R)} (hS : S ∈ affineZariskiTopology (op R)) : S = ⊤ := by
  obtain ⟨𝒰, h𝒰⟩ := Scheme.mem_grothendieckTopology_iff.1
    ((Scheme.Spec.mem_inducedTopology_iff_of_isCoverDense _ S).1 hS)
  obtain ⟨i, x, hx⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint R)
  have hx' : IsLocalRing.closedPoint R ∈ (𝒰.f i).opensRange := ⟨x, hx⟩
  have : IsIso (𝒰.f i) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (IsLocalRing.closed_point_mem_iff.1 hx')
  obtain ⟨Y, f, g, hf, h⟩ := h𝒰 _ _ (.mk i)
  rw [← Sieve.id_mem_iff_eq_top]
  have h' : Scheme.Spec.preimage (inv (𝒰.f i) ≫ g) ≫ f = 𝟙 _ := by
    apply Scheme.Spec.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Category.assoc, ← h, IsIso.inv_hom_id]
    exact (Scheme.Spec.map_id _).symm
  rw [← h']
  exact S.downward_closed hf _

end ComplementaryLemmas
