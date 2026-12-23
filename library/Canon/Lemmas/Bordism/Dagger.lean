import Canon.Bordism.Monoidal
import Canon.Bordism.Dual
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.Bordism.ReverseCylinder
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.Bordism.PantsComm

section

/-
Reversal of bordism classes: the reverse of a composite, of a disjoint union, of a cylinder and
of the bordism attached to a diffeomorphism.
-/

/-!
# Reversal of bordism classes

Reversing the orientation of a bordism from `M` to `N` gives a bordism from `N` to `M`
(`BordismB.reverse`).  On classes (`BordismB.Hom.reverse`) this is an involution of the bordism
category which fixes the objects and turns the morphisms around.

## Main results

* `BordismB.Hom.reverse_comp`, `BordismB.Hom.reverse_id`, `BordismB.Hom.reverse_tensor`,
  `BordismB.Hom.reverse_ofDiffeo`: reversal turns composites around, fixes identities, commutes
  with the disjoint union and inverts the classes attached to diffeomorphisms; so the reverse
  of an associator, a unitor or a braiding is its inverse.
* `BordismB.Hom.reverse_comp_whiskerLeft_reverse`, `BordismB.Hom.reverse_comp_reverse_whiskerRight`,
  `BordismB.Hom.reverse_comp_whiskerLeft_reverse_unit`, `BordismB.Hom.reverse_comp_braiding`,
  `BordismB.Hom.comp_reverse_eq_of_comp_reverse_eq`: the reverse of an associative, unital or
  commutative product is a coassociative, counital or cocommutative coproduct, and one Frobenius
  relation between a product and its reverse gives the other.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

section Classes

open scoped Manifold ContDiff

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

namespace Hom

/-- The reverse of the class of a bordism is the class of the reversed bordism. -/
theorem reverse_mk (W : BordismB M N) : (mk W).reverse = mk W.reverse :=
  rfl

/-- Reversing a class of bordisms twice gives it back. -/
theorem reverse_reverse (f : Hom M N) : f.reverse.reverse = f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  rw [reverse_mk, reverse_mk, BordismB.reverse_reverse]

/-- Reversal of classes of bordisms is injective. -/
theorem reverse_injective : Function.Injective (reverse : Hom M N → Hom N M) :=
  fun f g h => by rw [← reverse_reverse f, h, reverse_reverse]

/-- The reverse of a composite is the composite of the reverses, in the other order. -/
theorem reverse_comp (f : Hom M N) (g : Hom N P) :
    (f.comp g).reverse = g.reverse.comp f.reverse := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  rw [mk_comp_mk_eq_of_isGluing h, reverse_mk, reverse_mk, reverse_mk]
  exact (mk_comp_mk_eq_of_isGluing h.reverse).symm

/-- The reverse of the identity is the identity. -/
theorem reverse_id (M : ClosedOrientedManifold m) : (Hom.id M).reverse = Hom.id M :=
  mk_eq_mk_iff.2 (cylinder_reverse_equiv M)

/-- The reverse of a disjoint union is the disjoint union of the reverses. -/
theorem reverse_tensor (f : Hom M N) (g : Hom M' N') :
    (f.tensor g).reverse = f.reverse.tensor g.reverse := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  rw [mk_tensor_mk, reverse_mk, reverse_mk, reverse_mk, mk_tensor_mk, BordismB.reverse_sum]

/-- The reverse of the class attached to a diffeomorphism is the class attached to its
inverse. -/
theorem reverse_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    (ofDiffeo f hf).reverse = ofDiffeo f.symm (preserves_symm f hf) :=
  mk_eq_mk_iff.2 (ofDiffeo_reverse_equiv f hf)

/-! ### Reversal and the symmetric monoidal structure -/

open ClosedOrientedManifold

/-- The reverse of the isomorphism attached to a diffeomorphism is its inverse. -/
theorem reverse_isoOfDiffeo_hom (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    reverse (isoOfDiffeo f hf).hom = (isoOfDiffeo f hf).inv :=
  reverse_ofDiffeo f hf

/-- The reverse of the inverse of the isomorphism attached to a diffeomorphism is the
isomorphism. -/
theorem reverse_isoOfDiffeo_inv (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    reverse (isoOfDiffeo f hf).inv = (isoOfDiffeo f hf).hom := by
  rw [← reverse_isoOfDiffeo_hom, reverse_reverse]

/-- The reverse of the associator of the bordism category is its inverse. -/
theorem reverse_associator_hom (X Y Z : ClosedOrientedManifold m) :
    reverse (α_ X Y Z).hom = (α_ X Y Z).inv :=
  reverse_isoOfDiffeo_hom _ _

/-- The reverse of the inverse of the associator of the bordism category is the associator. -/
theorem reverse_associator_inv (X Y Z : ClosedOrientedManifold m) :
    reverse (α_ X Y Z).inv = (α_ X Y Z).hom :=
  reverse_isoOfDiffeo_inv _ _

/-- The reverse of the left unitor of the bordism category is its inverse. -/
theorem reverse_leftUnitor_hom (X : ClosedOrientedManifold m) :
    reverse (λ_ X).hom = (λ_ X).inv :=
  reverse_isoOfDiffeo_hom _ _

/-- The reverse of the inverse of the left unitor of the bordism category is the left unitor. -/
theorem reverse_leftUnitor_inv (X : ClosedOrientedManifold m) :
    reverse (λ_ X).inv = (λ_ X).hom :=
  reverse_isoOfDiffeo_inv _ _

/-- The reverse of the right unitor of the bordism category is its inverse. -/
theorem reverse_rightUnitor_hom (X : ClosedOrientedManifold m) :
    reverse (ρ_ X).hom = (ρ_ X).inv :=
  reverse_isoOfDiffeo_hom _ _

/-- The reverse of the inverse of the right unitor of the bordism category is the right
unitor. -/
theorem reverse_rightUnitor_inv (X : ClosedOrientedManifold m) :
    reverse (ρ_ X).inv = (ρ_ X).hom :=
  reverse_isoOfDiffeo_inv _ _

/-- The reverse of the braiding of the bordism category is its inverse. -/
theorem reverse_braiding_hom (X Y : ClosedOrientedManifold m) :
    reverse (β_ X Y).hom = (β_ X Y).inv :=
  reverse_isoOfDiffeo_hom _ _

end Hom

end Classes

section Relations

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m}

namespace Hom

/-- The reverse of a composite of morphisms of the bordism category. -/
theorem reverse_comp_eq (f : M ⟶ N) (g : N ⟶ P) :
    (reverse (f ≫ g) : P ⟶ M) = ((reverse g : P ⟶ N) ≫ (reverse f : N ⟶ M) : P ⟶ M) :=
  reverse_comp f g

/-- The reverse of an identity morphism of the bordism category. -/
theorem reverse_id_eq (M : ClosedOrientedManifold m) : reverse (𝟙 M) = 𝟙 M :=
  reverse_id M

/-- The reverse of a tensor product of morphisms of the bordism category. -/
theorem reverse_tensorHom (f : M ⟶ N) (g : M' ⟶ N') :
    (reverse (f ⊗ₘ g) : N ⊗ N' ⟶ M ⊗ M') =
      ((reverse f : N ⟶ M) ⊗ₘ (reverse g : N' ⟶ M') : N ⊗ N' ⟶ M ⊗ M') :=
  reverse_tensor f g

/-- The reverse of a morphism whiskered on the left. -/
theorem reverse_whiskerLeft (X : ClosedOrientedManifold m) (f : M ⟶ N) :
    reverse (X ◁ f) = X ◁ (reverse f : N ⟶ M) :=
  (reverse_tensor (𝟙 X) f).trans (congrArg (fun g => Hom.tensor g (reverse f)) (reverse_id X))

/-- The reverse of a morphism whiskered on the right. -/
theorem reverse_whiskerRight (f : M ⟶ N) (X : ClosedOrientedManifold m) :
    reverse (f ▷ X) = (reverse f : N ⟶ M) ▷ X :=
  (reverse_tensor f (𝟙 X)).trans (congrArg (fun g => Hom.tensor (reverse f) g) (reverse_id X))

/-! ### Reversed relations

A relation between a product `μ : S ⊗ S ⟶ S` and a unit `η : 𝟙_ ⟶ S` in the bordism category
gives, on reversal, the dual relation between the coproduct `reverse μ` and the counit
`reverse η`. -/

variable {S : ClosedOrientedManifold m}

/-- The reverse of an associative product is a coassociative coproduct. -/
theorem reverse_comp_whiskerLeft_reverse {μ : S ⊗ S ⟶ S}
    (h : μ ▷ S ≫ μ = (α_ S S S).hom ≫ S ◁ μ ≫ μ) :
    (reverse μ : S ⟶ S ⊗ S) ≫ S ◁ (reverse μ : S ⟶ S ⊗ S) =
      (reverse μ : S ⟶ S ⊗ S) ≫ (reverse μ : S ⟶ S ⊗ S) ▷ S ≫ (α_ S S S).hom := by
  have h' := congrArg reverse h
  rw [reverse_comp_eq, reverse_comp_eq, reverse_comp_eq, reverse_whiskerRight,
    reverse_whiskerLeft, reverse_associator_hom] at h'
  rw [← Category.assoc, h', Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The reverse of a left unit of a product is a left counit of the reversed product. -/
theorem reverse_comp_reverse_whiskerRight {μ : S ⊗ S ⟶ S}
    {η : 𝟙_ (ClosedOrientedManifold m) ⟶ S} (h : η ▷ S ≫ μ = (λ_ S).hom) :
    (reverse μ : S ⟶ S ⊗ S) ≫ (reverse η : S ⟶ 𝟙_ (ClosedOrientedManifold m)) ▷ S =
      (λ_ S).inv := by
  have h' := congrArg reverse h
  rw [reverse_comp_eq, reverse_whiskerRight, reverse_leftUnitor_hom] at h'
  exact h'

/-- The reverse of a right unit of a product is a right counit of the reversed product. -/
theorem reverse_comp_whiskerLeft_reverse_unit {μ : S ⊗ S ⟶ S}
    {η : 𝟙_ (ClosedOrientedManifold m) ⟶ S} (h : S ◁ η ≫ μ = (ρ_ S).hom) :
    (reverse μ : S ⟶ S ⊗ S) ≫ S ◁ (reverse η : S ⟶ 𝟙_ (ClosedOrientedManifold m)) =
      (ρ_ S).inv := by
  have h' := congrArg reverse h
  rw [reverse_comp_eq, reverse_whiskerLeft, reverse_rightUnitor_hom] at h'
  exact h'

/-- The reverse of a commutative product is a cocommutative coproduct. -/
theorem reverse_comp_braiding {μ : S ⊗ S ⟶ S} (h : (β_ S S).hom ≫ μ = μ) :
    (reverse μ : S ⟶ S ⊗ S) ≫ (β_ S S).hom = reverse μ := by
  have h' := congrArg reverse h
  rw [reverse_comp_eq, reverse_braiding_hom] at h'
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding] at h'
  exact h'

/-- One Frobenius relation between a product and its reverse gives the other. -/
theorem comp_reverse_eq_of_comp_reverse_eq {μ : S ⊗ S ⟶ S}
    (h : μ ≫ (reverse μ : S ⟶ S ⊗ S) =
      S ◁ (reverse μ : S ⟶ S ⊗ S) ≫ (α_ S S S).inv ≫ μ ▷ S) :
    μ ≫ (reverse μ : S ⟶ S ⊗ S) =
      (reverse μ : S ⟶ S ⊗ S) ▷ S ≫ (α_ S S S).hom ≫ S ◁ μ := by
  have h' := congrArg reverse h
  rw [reverse_comp_eq, reverse_comp_eq, reverse_comp_eq, reverse_whiskerRight,
    reverse_whiskerLeft, reverse_associator_inv, reverse_reverse, Category.assoc] at h'
  exact h'

end Hom

end Relations

end BordismB

end

end

section

/-
The counit laws and the cocommutativity of the reversed pair of pants.
-/

/-!
# The reversed pair of pants

The relations between the disc and the pair of pants give, by reversal of bordism classes, the
dual relations between the reversed disc and the reversed pair of pants: in the bordism
category the reversed disc is a counit on both sides for the reversed pair of pants, and
exchanging the two outgoing circles of the reversed pair of pants changes nothing.  A field
theory therefore sends the reversed disc to a counit for the comultiplication that it attaches
to the reversed pair of pants, and this comultiplication is cocommutative.

## Main results

* `BordismB.mk_copants_comp_mk_cap_whiskerRight`, `BordismB.mk_copants_comp_whiskerLeft_mk_cap`:
  the counit laws.
* `BordismB.mk_copants_comp_braiding_hom`: cocommutativity.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

/-- The class of the reversed pair of pants is the reverse of the class of the pair of pants. -/
theorem reverse_mk_pants : (Hom.mk pants).reverse = Hom.mk copants :=
  rfl

/-- The class of the reversed disc is the reverse of the class of the disc. -/
theorem reverse_mk_disc : (Hom.mk disc).reverse = Hom.mk cap :=
  rfl

/-- **Left counit law.**  The reversed pair of pants followed by the reversed disc on its first
outgoing circle is the inverse of the left unitor of the circle. -/
theorem mk_copants_comp_mk_cap_whiskerRight :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) ▷ circle :
      circle ⟶ 𝟙_ (ClosedOrientedManifold 1) ⊗ circle) = (λ_ circle).inv :=
  Hom.reverse_comp_reverse_whiskerRight mk_disc_whiskerRight_comp_mk_pants

/-- **Right counit law.**  The reversed pair of pants followed by the reversed disc on its
second outgoing circle is the inverse of the right unitor of the circle. -/
theorem mk_copants_comp_whiskerLeft_mk_cap :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        circle ◁ (Hom.mk cap : circle ⟶ 𝟙_ (ClosedOrientedManifold 1)) :
      circle ⟶ circle ⊗ 𝟙_ (ClosedOrientedManifold 1)) = (ρ_ circle).inv :=
  Hom.reverse_comp_whiskerLeft_reverse_unit whiskerLeft_mk_disc_comp_mk_pants

/-- **Cocommutativity.**  Exchanging the two outgoing circles of the reversed pair of pants
changes nothing. -/
theorem mk_copants_comp_braiding_hom :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫ (β_ circle circle).hom :
      circle ⟶ circle ⊗ circle) = Hom.mk copants :=
  Hom.reverse_comp_braiding braiding_hom_comp_mk_pants

end BordismB

end

end
