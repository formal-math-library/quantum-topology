import Canon.Lemmas.ComplementaryLemmas.RepComodule
import Canon.Lemmas.ComplementaryLemmas.UnitCopies
import Canon.Lemmas.ComplementaryLemmas.VectorSpaceExact

/-!
# The trivial fibre functor of an affine group

A representation `V` of an affine group gives the sum of `dim V` copies of the unit object of a
linear tensor category `C`. This is the fibre functor of the trivial torsor: it is faithful and
exact, and it respects tensor products and the exchange of their factors. The scalars may act
through a map `φ` of rings. Then the functor sends `c • f` to `φ c • F f`; so it is linear for the
identity, and for no other map of a field to itself.

## Main results

* `ComplementaryLemmas.TrivialFibre.fibre`: the functor.
* `ComplementaryLemmas.TrivialFibre.braided_fibre`: it respects tensor products and their exchange.
* `ComplementaryLemmas.TrivialFibre.map_smul`: its values on multiples of a map.
* `ComplementaryLemmas.TrivialFibre.exists_map_smul_ne`: it is not linear if `φ` is not the identity.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

universe w v u t

noncomputable section

namespace ComplementaryLemmas.TrivialFibre

section Scalars

variable {k : Type w} [CommRing k] {K : Type t} [CommRing K] (φ : k →+* K) (C : Type u)
  [Category.{v} C] [Preadditive C] [Linear K C]

/-- A category that is linear over a ring is linear over each ring that maps to it. -/
abbrev linear : Linear k C where
  homModule X Y := Module.compHom (X ⟶ Y) φ
  smul_comp _ _ _ r f g := Linear.smul_comp _ _ _ (φ r) f g
  comp_smul _ _ _ f r g := Linear.comp_smul _ _ _ f (φ r) g

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The tensor product is linear over each ring that maps to the ring of scalars. -/
theorem monoidalLinear :
    letI := linear φ C
    MonoidalLinear k C :=
  letI := linear φ C
  { whiskerLeft_smul := fun X _ _ r f => MonoidalLinear.whiskerLeft_smul X (φ r) f
    smul_whiskerRight := fun r _ _ f X => MonoidalLinear.smul_whiskerRight (φ r) f X }

end Scalars

section Fibre

variable {k : Type w} [Field k] (A : Type w) [CommRing A] [HopfAlgebra k A] {K : Type t}
  [CommRing K] (φ : k →+* K) (C : Type u) [Category.{v} C] [Preadditive C] [Linear K C]
  [HasFiniteBiproducts C] [MonoidalCategory C]

/-- The sum of `dim V` copies of the unit object, as a functor of the representation `V`. The
scalars act through `φ`. -/
def fibre : AffineGroupScheme.Rep k A ⥤ C :=
  letI := linear φ C
  RepComodule.forgetRep k A ⋙ UnitCopies.functor k C

instance additive_fibre : (fibre A φ C).Additive :=
  letI := linear φ C
  inferInstanceAs (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C).Additive

/-- The functor on multiples of a map. -/
theorem map_smul {V W : AffineGroupScheme.Rep k A} (c : k) (f : V ⟶ W) :
    (fibre A φ C).map (c • f) = φ c • (fibre A φ C).map f :=
  letI := linear φ C
  (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C).map_smul c f

/-- The functor is faithful if the unit object is not zero. -/
theorem faithful_fibre (h : 𝟙 (𝟙_ C) ≠ 0) : (fibre A φ C).Faithful :=
  letI := linear φ C
  have := UnitCopies.faithful_functor (k := k) h
  inferInstanceAs (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C).Faithful

/-- The functor is left exact. -/
instance preservesFiniteLimits_fibre : PreservesFiniteLimits (fibre A φ C) :=
  letI := linear φ C
  have := VectorSpaceExact.preservesFiniteLimits (UnitCopies.functor k C)
  inferInstanceAs (PreservesFiniteLimits (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C))

/-- The functor is right exact. -/
instance preservesFiniteColimits_fibre : PreservesFiniteColimits (fibre A φ C) :=
  letI := linear φ C
  have := VectorSpaceExact.preservesFiniteColimits (UnitCopies.functor k C)
  inferInstanceAs (PreservesFiniteColimits (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C))

/-- Each map `f` that the functor gives has a map `g` with `f g f = f`. -/
theorem exists_comp_comp {V W : AffineGroupScheme.Rep k A} (f : V ⟶ W) :
    ∃ g : (fibre A φ C).obj W ⟶ (fibre A φ C).obj V,
      (fibre A φ C).map f ≫ g ≫ (fibre A φ C).map f = (fibre A φ C).map f := by
  let := linear φ C
  obtain ⟨g, hg⟩ := VectorSpaceExact.exists_comp_comp ((RepComodule.forgetRep k A).map f)
  refine ⟨(UnitCopies.functor k C).map g, ?_⟩
  change (UnitCopies.functor k C).map _ ≫ _ ≫ (UnitCopies.functor k C).map _ =
    (UnitCopies.functor k C).map _
  rw [← Functor.map_comp, ← Functor.map_comp, hg]

variable [MonoidalPreadditive C] [MonoidalLinear K C]

/-- The functor respects tensor products. -/
instance monoidal_fibre : (fibre A φ C).Monoidal :=
  letI := linear φ C
  have := monoidalLinear φ C
  inferInstanceAs (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C).Monoidal

/-- The functor respects the exchange of factors. -/
instance braided_fibre [BraidedCategory C] : (fibre A φ C).Braided :=
  letI := linear φ C
  have := monoidalLinear φ C
  inferInstanceAs (RepComodule.forgetRep k A ⋙ UnitCopies.functor k C).Braided

end Fibre

section Twist

variable {k : Type w} [Field k] (A : Type w) [CommRing A] [HopfAlgebra k A] {φ : k →+* k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalCategory C]

/-- If the scalars act through a map that is not the identity, then the functor is not linear. -/
theorem exists_map_smul_ne (hφ : φ ≠ RingHom.id k) (h : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ c : k, (fibre A φ C).map (c • 𝟙 (𝟙_ (AffineGroupScheme.Rep k A))) ≠
      c • (fibre A φ C).map (𝟙 (𝟙_ (AffineGroupScheme.Rep k A))) := by
  obtain ⟨c, hc⟩ := not_forall.1 fun hc => hφ (RingHom.ext hc)
  refine ⟨c, fun hmap => ?_⟩
  rw [map_smul, ← sub_eq_zero, ← sub_smul] at hmap
  have := faithful_fibre A φ C h
  have h1 := (fibre A φ C).map_injective
    (((smul_eq_zero.1 hmap).resolve_left (sub_ne_zero.2 hc)).trans (Functor.map_zero _ _ _).symm)
  exact one_ne_zero (LinearMap.congr_fun (congrArg AffineGroupScheme.Rep.Hom.hom h1) (1 : k))

end Twist

end ComplementaryLemmas.TrivialFibre
