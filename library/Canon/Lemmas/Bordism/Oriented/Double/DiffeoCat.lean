/-
The symmetric monoidal category of closed oriented manifolds and orientation-preserving
diffeomorphisms.
-/
import Canon.Bordism.DiffeoCategory
import Canon.Bordism.Monoidal

/-!
# Closed oriented manifolds and orientation-preserving diffeomorphisms

The closed oriented manifolds of dimension `m` and their orientation-preserving diffeomorphisms
form the category `BordismB.ClosedOrientedManifold.manCategory m`, in which every morphism is
invertible.  The disjoint union makes it a symmetric monoidal category, with the empty manifold
as unit.  It is the category of objects and vertical arrows of the double category of oriented
bordisms.

## Main definitions

* `BordismB.ClosedOrientedManifold.OrientedDiffeo.refl`, `.comp`, `.symm`, `.sum`: the
  identity, the composite, the inverse and the disjoint union of orientation-preserving
  diffeomorphisms; `.sumAssoc`, `.sumComm`, `.emptySum`, `.sumEmpty`: the canonical
  diffeomorphisms of disjoint unions, which preserve orientation.
* `Oriented.DiffeoCat m`: the type of objects, a copy of the closed oriented manifolds of
  dimension `m`.
* `Oriented.DiffeoCat.category`: the morphisms are the orientation-preserving diffeomorphisms.
* `Oriented.DiffeoCat.monoidalCategory`, `Oriented.DiffeoCat.symmetricCategory`: the symmetric
  monoidal structure by disjoint union.

## Implementation notes

The type `BordismB.ClosedOrientedManifold m` carries the bordism category, whose morphisms are
classes of bordisms; so the category of diffeomorphisms lives on a copy of it.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB.ClosedOrientedManifold.OrientedDiffeo

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The identity of a closed oriented manifold, the identity of the category
`BordismB.ClosedOrientedManifold.manCategory`. -/
def refl (M : ClosedOrientedManifold m) : OrientedDiffeo M M :=
  ⟨Diffeomorph.refl (𝓡 m) M.carrier ∞, M.orientation.preserves_diffeomorph_refl⟩

/-- The composite of two orientation-preserving diffeomorphisms, `f` first: the composition of
the category `BordismB.ClosedOrientedManifold.manCategory`. -/
def comp (f : OrientedDiffeo M N) (g : OrientedDiffeo N P) : OrientedDiffeo M P :=
  ⟨f.1.trans g.1, f.2.diffeomorph_trans g.2⟩

/-- The inverse of an orientation-preserving diffeomorphism. -/
def symm (f : OrientedDiffeo M N) : OrientedDiffeo N M :=
  ⟨f.1.symm, f.2.diffeomorph_symm⟩

/-- The identity of a closed oriented manifold fixes every point. -/
@[simp]
theorem refl_apply (M : ClosedOrientedManifold m) (x : M.carrier) : (refl M).1 x = x :=
  rfl

/-- The composite `f.comp g` sends a point `x` to `g (f x)`. -/
@[simp]
theorem comp_apply (f : OrientedDiffeo M N) (g : OrientedDiffeo N P) (x : M.carrier) :
    (f.comp g).1 x = g.1 (f.1 x) :=
  rfl

/-- The inverse of an orientation-preserving diffeomorphism undoes it: `f.symm (f x) = x`. -/
@[simp]
theorem symm_apply_apply (f : OrientedDiffeo M N) (x : M.carrier) : f.symm.1 (f.1 x) = x :=
  f.1.symm_apply_apply x

/-- An orientation-preserving diffeomorphism undoes its inverse: `f (f.symm x) = x`. -/
@[simp]
theorem apply_symm_apply (f : OrientedDiffeo M N) (x : N.carrier) : f.1 (f.symm.1 x) = x :=
  f.1.apply_symm_apply x

/-- An orientation-preserving diffeomorphism followed by its inverse is the identity of its source.
-/
theorem comp_symm (f : OrientedDiffeo M N) : f.comp f.symm = refl M :=
  OrientedDiffeo.ext fun x => f.1.symm_apply_apply x

/-- The inverse of an orientation-preserving diffeomorphism followed by the diffeomorphism is the
identity of its target. -/
theorem symm_comp (f : OrientedDiffeo M N) : f.symm.comp f = refl N :=
  OrientedDiffeo.ext fun x => f.1.apply_symm_apply x

/-- The disjoint union of two orientation-preserving diffeomorphisms. -/
def sum {M' N' : ClosedOrientedManifold m} (f : OrientedDiffeo M N)
    (f' : OrientedDiffeo M' N') : OrientedDiffeo (M.sum M') (N.sum N') :=
  ⟨sumCongr f.1 f'.1, preserves_sumCongr f.2 f'.2⟩

/-- The associativity diffeomorphism `(M ⊔ N) ⊔ P ≃ M ⊔ (N ⊔ P)`, which preserves
orientation. -/
def sumAssoc (M N P : ClosedOrientedManifold m) :
    OrientedDiffeo ((M.sum N).sum P) (M.sum (N.sum P)) :=
  ⟨ClosedOrientedManifold.sumAssoc M N P, preserves_sumAssoc M N P⟩

/-- The exchange `M ⊔ N ≃ N ⊔ M` of the two summands, which preserves orientation. -/
def sumComm (M N : ClosedOrientedManifold m) : OrientedDiffeo (M.sum N) (N.sum M) :=
  ⟨ClosedOrientedManifold.sumComm M N, preserves_sumComm M N⟩

/-- The diffeomorphism `∅ ⊔ M ≃ M`, which preserves orientation. -/
def emptySum (M : ClosedOrientedManifold m) : OrientedDiffeo ((empty m).sum M) M :=
  ⟨ClosedOrientedManifold.emptySum M, preserves_emptySum M⟩

/-- The diffeomorphism `M ⊔ ∅ ≃ M`, which preserves orientation. -/
def sumEmpty (M : ClosedOrientedManifold m) : OrientedDiffeo (M.sum (empty m)) M :=
  ⟨ClosedOrientedManifold.sumEmpty M, preserves_sumEmpty M⟩

end BordismB.ClosedOrientedManifold.OrientedDiffeo

end

namespace Oriented

noncomputable section

open BordismB BordismB.ClosedOrientedManifold

/-- The objects of the category of closed oriented manifolds of dimension `m` and
orientation-preserving diffeomorphisms: a copy of the type of closed oriented manifolds. -/
def DiffeoCat (m : ℕ) : Type 1 :=
  ClosedOrientedManifold m

namespace DiffeoCat

variable {m : ℕ}

/-- The closed oriented manifold of an object. -/
@[reducible]
def as (M : DiffeoCat m) : ClosedOrientedManifold m :=
  M

/-- The object of a closed oriented manifold. -/
@[reducible]
def of (M : ClosedOrientedManifold m) : DiffeoCat m :=
  M

/-- The morphisms are the orientation-preserving diffeomorphisms; the composite `f ≫ g` is `g`
after `f`. -/
instance category : Category.{0} (DiffeoCat m) :=
  ClosedOrientedManifold.manCategory m

/-- The identity morphism of an object of `DiffeoCat m` is the identity diffeomorphism of the
manifold. -/
theorem id_eq (M : DiffeoCat m) : 𝟙 M = OrientedDiffeo.refl M.as :=
  rfl

/-- The composition of `DiffeoCat m` is the composition of orientation-preserving diffeomorphisms,
`f` first. -/
theorem comp_eq {M N P : DiffeoCat m} (f : M ⟶ N) (g : N ⟶ P) :
    f ≫ g = OrientedDiffeo.comp (M := M.as) (N := N.as) (P := P.as) f g :=
  rfl

/-- Two morphisms with the same values are equal. -/
theorem hom_ext {M N : DiffeoCat m} {f g : M ⟶ N}
    (h : ∀ x : M.as.carrier, (show OrientedDiffeo M.as N.as from f).1 x =
      (show OrientedDiffeo M.as N.as from g).1 x) : f = g :=
  OrientedDiffeo.ext h

/-- The isomorphism of an orientation-preserving diffeomorphism. -/
def isoOfDiffeo {M N : DiffeoCat m} (f : OrientedDiffeo M.as N.as) : M ≅ N where
  hom := f
  inv := f.symm
  hom_inv_id := f.comp_symm
  inv_hom_id := f.symm_comp

/-- The monoidal structure by disjoint union: the unit is the empty manifold, and the
associativity and unit isomorphisms are the canonical diffeomorphisms of disjoint unions. -/
instance monoidalCategory : MonoidalCategory (DiffeoCat m) where
  tensorObj M N := of (M.as.sum N.as)
  whiskerLeft M _ _ f := (OrientedDiffeo.refl M.as).sum f
  whiskerRight f N := OrientedDiffeo.sum f (OrientedDiffeo.refl N.as)
  tensorHom f g := OrientedDiffeo.sum f g
  tensorUnit := of (empty m)
  associator M N P := isoOfDiffeo (OrientedDiffeo.sumAssoc M.as N.as P.as)
  leftUnitor M := isoOfDiffeo (OrientedDiffeo.emptySum M.as)
  rightUnitor M := isoOfDiffeo (OrientedDiffeo.sumEmpty M.as)
  tensorHom_def _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  id_tensorHom_id _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  whiskerLeft_id _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  id_whiskerRight _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  associator_naturality _ _ _ :=
    OrientedDiffeo.ext fun x => by rcases x with (x | x) | x <;> rfl
  leftUnitor_naturality _ := OrientedDiffeo.ext fun x => by
    rcases x with x | x
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl
  rightUnitor_naturality _ := OrientedDiffeo.ext fun x => by
    rcases x with x | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
  pentagon _ _ _ _ := OrientedDiffeo.ext fun x => by rcases x with ((x | x) | x) | x <;> rfl
  triangle _ _ := OrientedDiffeo.ext fun x => by
    rcases x with (x | x) | x
    · rfl
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty m).carrier) x
    · rfl

/-- The symmetry of the disjoint union: the exchange of the two summands. -/
instance symmetricCategory : SymmetricCategory (DiffeoCat m) where
  braiding M N := isoOfDiffeo (OrientedDiffeo.sumComm M.as N.as)
  braiding_naturality_right _ _ _ _ :=
    OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  braiding_naturality_left _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl
  hexagon_forward _ _ _ := OrientedDiffeo.ext fun x => by rcases x with (x | x) | x <;> rfl
  hexagon_reverse _ _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x | x <;> rfl
  symmetry _ _ := OrientedDiffeo.ext fun x => by rcases x with x | x <;> rfl

end DiffeoCat

end

end Oriented
