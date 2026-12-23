/-
Tests for the dual of a class of bordisms.
-/
import Canon.Bordism.Dual
import Canon.Bordism.Monoidal
import Canon.Bordism.OfDiffeo
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.ReverseCylinder

/-!
# Tests for `Canon.Bordism.Dual`

The dual turns composites around and fixes identities, so it is a contravariant functor of the
bordism category which is the identity on objects; it is an involution; it commutes with the
disjoint union; the dual of the morphism of a diffeomorphism is the morphism of the inverse
diffeomorphism, so the dual of an associator, a unitor or a braiding is its inverse.

Values: in dimension two the dual of the disc from the empty manifold to the circle is the disc
from the circle to the empty manifold, and the dual of the pair of pants from two circles to one
is the pair of pants from one circle to two; in dimension one the interval is its own dual,
although the reversed interval is another bordism than the interval.
-/

namespace BordismB.HomReverseSanity

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

/-! ### Functoriality -/

/-- The dual of a composite is the composite of the duals in the other order. -/
theorem reverse_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).reverse = g.reverse.comp f.reverse := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  rw [Hom.mk_comp_mk_eq_of_isGluing h]
  exact (Hom.mk_comp_mk_eq_of_isGluing h.reverse).symm

/-- The dual of an identity is the identity: the flip of the interval identifies the reversed
cylinder with the cylinder. -/
theorem reverse_id (M : ClosedOrientedManifold m) : (Hom.id M).reverse = Hom.id M :=
  Hom.mk_eq_mk_iff.2 (cylinder_reverse_equiv M)

/-- In the notation of the bordism category: the dual is contravariant. -/
theorem reverse_comp_eq (f : M ⟶ N) (g : N ⟶ P) :
    (Hom.reverse (f ≫ g) : P ⟶ M) =
      ((Hom.reverse g : P ⟶ N) ≫ (Hom.reverse f : N ⟶ M) : P ⟶ M) :=
  reverse_comp f g

/-- In the notation of the bordism category: the dual of `𝟙 M` is `𝟙 M`. -/
theorem reverse_id_eq (M : ClosedOrientedManifold m) : Hom.reverse (𝟙 M) = 𝟙 M :=
  reverse_id M

/-! ### Involution -/

/-- The dual of the dual of a morphism is the morphism. -/
theorem reverse_reverse (f : Hom M N) : f.reverse.reverse = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact congrArg Hom.mk (BordismB.reverse_reverse W)

/-- Taking duals is a bijection from the morphisms `M ⟶ N` to the morphisms `N ⟶ M`. -/
theorem reverse_bijective : Function.Bijective (Hom.reverse : Hom M N → Hom N M) :=
  Function.bijective_iff_has_inverse.2 ⟨Hom.reverse, reverse_reverse, reverse_reverse⟩

/-! ### Representatives, disjoint unions and diffeomorphisms -/

/-- The dual of the class of a bordism `W` is the class of `W` with the opposite orientation. -/
theorem reverse_mk (W : BordismB M N) : (Hom.mk W).reverse = Hom.mk W.reverse :=
  rfl

/-- Every bordism in the dual of the class of `W` is equivalent to the reverse of `W`. -/
theorem equiv_reverse_of_mk_eq {W : BordismB M N} {X : BordismB N M}
    (h : Hom.mk X = (Hom.mk W).reverse) : X.Equiv W.reverse :=
  Hom.mk_eq_mk_iff.1 h

/-- The dual of a disjoint union is the disjoint union of the duals. -/
theorem reverse_tensor (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).reverse = f.reverse.tensor g.reverse := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact congrArg Hom.mk (BordismB.reverse_sum W W')

/-- The dual of the morphism of an orientation-preserving diffeomorphism is the morphism of the
inverse diffeomorphism. -/
theorem reverse_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (Hom.ofDiffeo f hf).reverse = Hom.ofDiffeo f.symm hf.diffeomorph_symm :=
  Hom.mk_eq_mk_iff.2 (ofDiffeo_reverse_equiv f hf)

/-- The dual of the isomorphism of a diffeomorphism is its inverse. -/
theorem reverse_isoOfDiffeo_hom (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    Hom.reverse (ClosedOrientedManifold.isoOfDiffeo f hf).hom =
      (ClosedOrientedManifold.isoOfDiffeo f hf).inv :=
  reverse_ofDiffeo f hf

/-- The dual of the braiding of the bordism category is its inverse. -/
theorem reverse_braiding_hom (X Y : ClosedOrientedManifold m) :
    Hom.reverse (β_ X Y).hom = (β_ X Y).inv :=
  reverse_isoOfDiffeo_hom _ _

/-- The dual of the associator of the bordism category is its inverse. -/
theorem reverse_associator_hom (X Y Z : ClosedOrientedManifold m) :
    Hom.reverse (α_ X Y Z).hom = (α_ X Y Z).inv :=
  reverse_isoOfDiffeo_hom _ _

/-! ### Values -/

/-- Dimension two: the dual of the disc from the empty manifold to the circle is the disc from
the circle to the empty manifold. -/
theorem reverse_mk_disc : (Hom.mk disc).reverse = Hom.mk cap :=
  rfl

/-- Dimension two: the dual of the disc from the circle to the empty manifold is the disc from
the empty manifold to the circle. -/
theorem reverse_mk_cap : (Hom.mk cap).reverse = Hom.mk disc :=
  reverse_reverse (Hom.mk disc)

/-- Dimension two: the dual of the pair of pants from two circles to one circle is the pair of
pants from one circle to two circles. -/
theorem reverse_mk_pants : (Hom.mk pants).reverse = Hom.mk copants :=
  rfl

/-- Dimension two: the dual of the pair of pants from one circle to two circles is the pair of
pants from two circles to one circle. -/
theorem reverse_mk_copants : (Hom.mk copants).reverse = Hom.mk pants :=
  reverse_reverse (Hom.mk pants)

/-- Dimension one: the interval from the positive point to itself is its own dual, by the flip
`s ↦ 1 - s` of the segment; but the reversed interval is not the interval, its orientation being
the opposite one. -/
theorem reverse_mk_interval :
    (Hom.mk interval).reverse = Hom.mk interval ∧
      interval.reverse.orientation ≠ interval.orientation := by
  refine ⟨Hom.mk_eq_mk_iff.2 ⟨intervalFlip,
    Manifold.Orientation.neg_preserves_iff.2 reverses_intervalFlip,
    ⟨1, one_pos, fun p _ => intervalFlip_outCollar p⟩,
    ⟨1, one_pos, fun p _ => intervalFlip_inCollar p⟩⟩, fun h => ?_⟩
  have x : interval.carrier := (show Set.Icc (0 : ℝ) 1 from ⟨0, by simp⟩)
  have h1 : interval.orientation.Reverses interval.reverse.orientation
      (id : interval.carrier → interval.carrier) :=
    Manifold.Orientation.reverses_neg_iff.2
      ((Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
        Manifold.Orientation.preservesAt_id _ x)
  have h2 : interval.orientation.Preserves interval.reverse.orientation
      (id : interval.carrier → interval.carrier) := by
    rw [h]
    exact (Manifold.Orientation.preserves_iff_forall_preservesAt).2 fun x =>
      Manifold.Orientation.preservesAt_id _ x
  exact (h2 x).not_neg (h1 x)

end BordismB.HomReverseSanity
