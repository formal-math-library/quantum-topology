import Canon.Algebra.Homology.MatrixFactorization.Duality

universe v u

open CategoryTheory IsLocalRing

namespace MatrixFactorization

variable {R : Type u} [CommRing R] [IsLocalRing R] {w : R} (hw : w ∈ maximalIdeal R)

/-- The homotopy relation on MF_w: two homomorphisms of factorizations with finite-dimensional
cohomology are related when their difference is null-homotopic (the relation `homotopic` of
MF^all_w, read on the underlying homomorphisms).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
def finiteCohomologyHomotopic : HomRel (FiniteCohomologyCategory.{v} hw) :=
  fun _ _ f g => homotopic f.hom g.hom

/-- The comparison functor MF_w ⥤ HMF_w: the identity on objects, and a homomorphism goes to its
homotopy class.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
def finiteCohomologyToHomotopy :
    FiniteCohomologyCategory.{v} hw ⥤ FiniteCohomologyHomotopyCategory.{v} hw :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ CategoryTheory.Quotient.functor (homotopic.{v} (R := R) (w := w)))
    fun M => M.property

/-- The comparison functor identifies two homomorphisms of MF_w exactly when they are homotopic:
the kernel of MF_w ⥤ HMF_w is the ideal of null-homotopic morphisms.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
theorem finiteCohomologyToHomotopy_map_eq_iff {M N : FiniteCohomologyCategory.{v} hw}
    (f g : M ⟶ N) :
    (finiteCohomologyToHomotopy hw).map f = (finiteCohomologyToHomotopy hw).map g ↔
      finiteCohomologyHomotopic hw f g := by
  constructor
  · intro h
    have h' := congrArg InducedCategory.Hom.hom h
    exact (CategoryTheory.Quotient.functor_map_eq_iff _ f.hom g.hom).mp h'
  · intro h
    exact InducedCategory.Hom.ext
      ((CategoryTheory.Quotient.functor_map_eq_iff _ f.hom g.hom).mpr h)

/-- The comparison functor MF_w ⥤ HMF_w is full: every morphism of HMF_w is the class of a
homomorphism of factorizations.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
theorem finiteCohomologyToHomotopy_full : (finiteCohomologyToHomotopy.{v} hw).Full := by
  unfold finiteCohomologyToHomotopy
  infer_instance

/-- The comparison functor MF_w ⥤ HMF_w is essentially surjective (indeed every object of HMF_w
is the image of one of MF_w on the nose).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
theorem finiteCohomologyToHomotopy_essSurj : (finiteCohomologyToHomotopy.{v} hw).EssSurj :=
  ⟨fun Y => ⟨⟨Y.obj.as, Y.property⟩, ⟨Iso.refl _⟩⟩⟩

/-- HMF_w agrees with the source's definition: the quotient of MF_w by the ideal of
null-homotopic morphisms is equivalent to `FiniteCohomologyHomotopyCategory`, by the functor
induced by MF_w ⥤ HMF_w (identity on objects, a homomorphism to its class).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 26, prose).
-/
theorem finiteCohomologyHomotopyCategory_equiv_quotient :
    Nonempty (CategoryTheory.Quotient (finiteCohomologyHomotopic.{v} hw) ≌
      FiniteCohomologyHomotopyCategory.{v} hw) := by
  have hrel : finiteCohomologyHomotopic.{v} hw = (finiteCohomologyToHomotopy.{v} hw).homRel := by
    funext M N f g
    exact propext (finiteCohomologyToHomotopy_map_eq_iff hw f g).symm
  have := finiteCohomologyToHomotopy_full.{v} hw
  have := finiteCohomologyToHomotopy_essSurj.{v} hw
  rw [hrel]
  exact ⟨(CategoryTheory.Quotient.lift (finiteCohomologyToHomotopy.{v} hw).homRel
    (finiteCohomologyToHomotopy.{v} hw) fun _ _ _ _ h => h).asEquivalence⟩

end MatrixFactorization
