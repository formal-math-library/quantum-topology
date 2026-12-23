import Canon.AlgebraicGeometry.IndCoh.DerivedFiberProduct
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice
import Mathlib.Data.Set.Lattice.Image

/-!
# Simple formalisms of sheaves

Three formalisms of sheaves in which everything can be computed: one symmetric monoidal category over
every space, the subsets of a set, and the subsets ordered by reversed inclusion, for which convolution
is the composition of relations.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace ComplementaryLemmas

/-- The same symmetric monoidal category over every space, with identities as pull-back and
push-forward. -/
abbrev constantFormalism (C : Type u) [Category.{v} C] (M : Type u₁) [Category.{v₁} M]
    [MonoidalCategory M] [SymmetricCategory M] : SheafFormalism.{v, u, v₁, u₁} C where
  D _ := M
  pull _ := 𝟭 M
  push _ := 𝟭 M
  adj _ := Adjunction.id
  pullId _ := Iso.refl _
  pullComp _ := (Functor.leftUnitor _).symm
  isMonoidal_pullId _ := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 M)))
  isMonoidal_pullComp _ := by constructor <;> simp
  pullComp_id_comp _ _ := by simp
  pullComp_comp_id _ _ := by simp
  pullComp_assoc _ _ _ _ _ := by simp

/-- A commutative monoid is a discrete symmetric monoidal category. -/
@[implicit_reducible]
def monoidSymmetric (M : Type u) [CommMonoid M] : SymmetricCategory (Discrete M) where
  symmetry _ _ := Subsingleton.elim _ _

/-- The same commutative monoid of sheaves over every space. -/
abbrev formalismOfMonoid (C : Type u) [Category.{v} C] (M : Type u₁) [CommMonoid M] :
    SheafFormalism.{v, u, u₁, u₁} C :=
  letI := monoidSymmetric M
  constantFormalism C (Discrete M)

section Thin

/-- A join-semilattice with a least element is a monoidal category under the join. -/
@[implicit_reducible]
def joinMonoidal (P : Type u) [SemilatticeSup P] [OrderBot P] : MonoidalCategory P where
  tensorObj a b := a ⊔ b
  whiskerLeft a _ _ f := homOfLE (sup_le_sup_left (leOfHom f) a)
  whiskerRight f b := homOfLE (sup_le_sup_right (leOfHom f) b)
  tensorUnit := ⊥
  associator a b c := eqToIso (sup_assoc a b c)
  leftUnitor a := eqToIso (bot_sup_eq a)
  rightUnitor a := eqToIso (sup_bot_eq a)
  tensorHom f g := homOfLE (sup_le_sup (leOfHom f) (leOfHom g))

/-- This monoidal category is symmetric. -/
@[implicit_reducible]
def joinSymmetricCategory (P : Type u) [SemilatticeSup P] [OrderBot P] :
    letI := joinMonoidal P
    SymmetricCategory P :=
  letI := joinMonoidal P
  { braiding := fun a b => eqToIso (sup_comm a b) }

variable {P Q : Type*} [Category* P] [Category* Q] [MonoidalCategory P] [MonoidalCategory Q]
  [BraidedCategory P] [BraidedCategory Q]

/-- A functor to a preorder that preserves the unit and tensor products is braided. -/
@[implicit_reducible]
def braidedOfIsThin [Quiver.IsThin Q] (F : P ⥤ Q) (ε : 𝟙_ Q ≅ F.obj (𝟙_ P))
    (μ : ∀ a b, F.obj a ⊗ F.obj b ≅ F.obj (a ⊗ b)) : F.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := ε
      μIso := μ
      μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
      μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
      associativity := fun _ _ _ => Subsingleton.elim _ _
      left_unitality := fun _ => Subsingleton.elim _ _
      right_unitality := fun _ => Subsingleton.elim _ _ }
  braided _ _ := Subsingleton.elim _ _

section Relations

attribute [local instance] joinMonoidal joinSymmetricCategory

/-- The preimage preserves intersections, for subsets ordered by reversed inclusion. -/
@[implicit_reducible]
def relationPullBraided {X Y : Type u} (f : X → Y) :
    (Set.image_preimage (f := f)).dual.monotone_l.functor.Braided :=
  braidedOfIsThin _ (Iso.refl _) fun _ _ => Iso.refl _

attribute [local instance] relationPullBraided

/-- The subsets of a set, ordered by reversed inclusion, with intersection as tensor product, the
preimage as pull-back and the image as push-forward. -/
abbrev formalismOfRelations : SheafFormalism.{u, u + 1, u, u} (Type u) where
  D Z := (Set Z)ᵒᵈ
  pull f := (Set.image_preimage (f := ⇑f)).dual.monotone_l.functor
  push f := (Set.image_preimage (f := ⇑f)).dual.monotone_u.functor
  adj f := GaloisConnection.adjunction (Set.image_preimage (f := ⇑f)).dual
  pullId _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pullComp w := NatIso.ofComponents (fun _ => eqToIso (by subst w; rfl)) fun _ =>
    Subsingleton.elim _ _
  isMonoidal_pullId _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  isMonoidal_pullComp _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  pullComp_id_comp _ _ := Subsingleton.elim _ _
  pullComp_comp_id _ _ := Subsingleton.elim _ _
  pullComp_assoc _ _ _ _ _ := Subsingleton.elim _ _

end Relations

section Subsets

open CategoryTheory.SemilatticeInf

/-- The preimage preserves intersections. -/
@[implicit_reducible]
noncomputable def subsetPullBraided {X Y : Type u} (f : X → Y) :
    (Set.preimage_kernImage (f := f)).monotone_l.functor.Braided :=
  braidedOfIsThin _ (Iso.refl _) fun _ _ => Iso.refl _

attribute [local instance] subsetPullBraided

/-- The subsets of a set, with intersection as tensor product, the preimage as pull-back and its right
adjoint as push-forward: a point lies in the push-forward of `A` when its whole fibre lies in `A`. -/
noncomputable abbrev formalismOfSubsets : SheafFormalism.{u, u + 1, u, u} (Type u) where
  D Z := Set Z
  pull f := (Set.preimage_kernImage (f := ⇑f)).monotone_l.functor
  push f := (Set.preimage_kernImage (f := ⇑f)).monotone_u.functor
  adj f := (Set.preimage_kernImage (f := ⇑f)).adjunction
  pullId _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pullComp w := NatIso.ofComponents (fun _ => eqToIso (by subst w; rfl)) fun _ =>
    Subsingleton.elim _ _
  isMonoidal_pullId _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  isMonoidal_pullComp _ := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  pullComp_id_comp _ _ := Subsingleton.elim _ _
  pullComp_comp_id _ _ := Subsingleton.elim _ _
  pullComp_assoc _ _ _ _ _ := Subsingleton.elim _ _

end Subsets

end Thin

end ComplementaryLemmas
