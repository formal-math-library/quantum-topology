import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.AlgebraicTopology.Chromatic.OrientedDeformation
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Double
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic

noncomputable section

universe u w

open CategoryTheory Limits Opposite TopPair AlgebraicGeometry Simplicial ZeroObject

namespace MultiplicativeCohomologyTheory

variable (E : MultiplicativeCohomologyTheory.{u})

/-- The abelian group `E⁰(X)`, degree `0` of `E` at the space `X`.
See more: hopkins-lurie-ambidexterity, Notation 3.4.4.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
abbrev Zeroth (X : TopCat.{u}) : Type u := (incl.op ⋙ E.A 0).obj (op X)

/-- `E⁰(X)` is a commutative ring under the product `E⁰(X) × E⁰(X) → E⁰(X)` of `E`,
commutative since the sign `(-1)^{0·0}` is `1`.
See more: hopkins-lurie-ambidexterity, Notation 3.4.4.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
instance commRing (X : TopCat.{u}) : CommRing (E.Zeroth X) :=
  { (inferInstance : AddCommGroup (E.Zeroth X)) with
    mul := fun x y => E.mul X (zero_add 0) x y
    one := E.one X
    mul_assoc := fun x y z => E.mul_assoc X (zero_add 0) (zero_add 0) (zero_add 0) (zero_add 0)
      x y z
    one_mul := E.one_mul X (zero_add 0)
    mul_one := E.mul_one X (add_zero 0)
    left_distrib := fun x y z => map_add (E.mul X (zero_add 0) x) y z
    right_distrib := fun x y z => by
      change E.mul X _ (x + y) z = E.mul X _ x z + E.mul X _ y z
      rw [map_add, AddMonoidHom.add_apply]
    zero_mul := fun x => by
      change E.mul X _ 0 x = 0
      rw [map_zero, AddMonoidHom.zero_apply]
    mul_zero := fun x => map_zero (E.mul X (zero_add 0) x)
    mul_comm := fun x y => by
      change E.mul X _ x y = E.mul X _ y x
      rw [E.mul_comm X (zero_add 0) (zero_add 0)]
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul] }

/-- `X ↦ E⁰(X)`, a functor from spaces to commutative rings, `f ↦ f^*`.
See more: hopkins-lurie-ambidexterity, Notation 3.4.4.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
def zerothRing : TopCat.{u}ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (E.Zeroth X.unop)
  map {X Y} f := CommRingCat.ofHom
    { toFun := ((incl.op ⋙ E.A 0).map f).hom
      map_one' := E.map_one f.unop
      map_mul' := E.map_mul f.unop (zero_add 0)
      map_zero' := map_zero _
      map_add' := map_add _ }
  map_id X := by ext x; exact congrArg (fun g => g.hom x) ((incl.op ⋙ E.A 0).map_id X)
  map_comp f g := by ext x; exact congrArg (fun h => h.hom x) ((incl.op ⋙ E.A 0).map_comp f g)

/-- `ESpec(X) = Spec E⁰(X)`, the `π₀E`-scheme of a space `X` (`π₀E = E⁰(pt)`), with structure
map `Spec` of `E⁰(pt) → E⁰(X)`; a functor of `X`.
See more: hopkins-lurie-ambidexterity, Notation 3.4.4.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
def espec : TopCat.{u} ⥤ Over (Spec (E.zerothRing.obj (op (TopCat.of PUnit.{u + 1})))) :=
  (Over.equivalenceOfIsTerminal TopCat.isTerminalPUnit).inverse ⋙
    Over.post (E.zerothRing.rightOp ⋙ Scheme.Spec)

/-- The group law `ESpec X ×_{π₀E} ESpec X → ESpec X` of a multiplication `m : X × X → X`:
`ESpec(m)` after the inverse of the Künneth comparison `ESpec(X × X) → ESpec X × ESpec X`.
See more: hopkins-lurie-ambidexterity, Remark 3.4.5.
Catalogue: ht-con-espec-of-a-group-like-space-is-a-finite-flat-commutative-gro. -/
def especMul (X : TopCat.{u}) (m : X ⨯ X ⟶ X) [IsIso (prodComparison E.espec X X)] :
    E.espec.obj X ⨯ E.espec.obj X ⟶ E.espec.obj X :=
  inv (prodComparison E.espec X X) ≫ E.espec.map m

end MultiplicativeCohomologyTheory

/-- A map `f : X → Y` is good for `C` (the source: `C = Sp_{K(n)}`) if the pullback
`f^* : Fun(Y, C) → Fun(X, C)` is fully faithful: `g ↦ g ≫ f^*` is fully faithful on homotopy
classes of functors `A → Fun(Y, C)`, for every ∞-category `A`.
See more: hopkins-lurie-ambidexterity, proof of Corollary 5.4.5.
Catalogue: ht-def-good-map-of-kan-complexes-relative-to-k-n-local-cochains. -/
def SSet.IsGoodMap {X Y : SSet.{u}} (f : X ⟶ Y) (C : QCat.{u}) : Prop :=
  ∀ A : QCat.{u}, ((Bicategory.postcomposing A _ _).obj (localSystemPullback f C)).Full ∧
    ((Bicategory.postcomposing A _ _).obj (localSystemPullback f C)).Faithful

namespace AlgebraicGeometry.Spectral.CochainAlgebras

open EilenbergMacLaneSpaces

variable {C : AlgebrasOver.{0}} (Ch : CochainAlgebras C) [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- The space `Z(A) = Map_{CAlg_A}(C*(K(ℤ/p, n); A), A)`.
See more: hopkins-lurie-ambidexterity, Remark 5.4.11.
Catalogue: ht-con-the-space-z-a-classifying-maps-out-of-the-cochain-algebra-of. -/
def emMappingSpace (p n : ℕ) : C.spaces _⦋0⦌ :=
  C.mappingSpaceToBase (Ch.cochainsObj (em (AddCommGrpCat.of (ZMod p)) n))

/-- The base point `η` of `Z(A)`: the base point `Ω^∞ 0 → K(ℤ/p, n)` followed by the evident
map `K(ℤ/p, n) → Z(A)`, the unit of `C*(-; A)`.
See more: hopkins-lurie-ambidexterity, Remark 5.4.11.
Catalogue: ht-con-the-space-z-a-classifying-maps-out-of-the-cochain-algebra-of. -/
def emMappingSpaceBasepoint (p n : ℕ) :
    SSet.hoObj (omegaInfinity 0) ⟶ SSet.hoObj (Ch.emMappingSpace p n) :=
  omegaInfinityMap 0 ≫ Ch.unit (em (AddCommGrpCat.of (ZMod p)) n)

end AlgebraicGeometry.Spectral.CochainAlgebras

namespace AddCommGrpCat

/-- `M ∈ Lat(p)`: `M` is free abelian of finite rank or a finite abelian `p`-group.
See more: lurie-ec2, Notation 4.6.17.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
def IsLat (p : ℕ) : ObjectProperty AddCommGrpCat.{0} :=
  fun M ↦ AddCommGroup.IsLattice M ∨ IsFinitePGroup p M

/-- The category `Lat(p)`, full in `Ab`.
See more: lurie-ec2, Notation 4.6.17.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
abbrev Lat (p : ℕ) : Type 1 := (IsLat p).FullSubcategory

end AddCommGrpCat

namespace ComplementaryLemmas.LatDualizing

/-- The complex `ℚ → ℚ/ℤ` in degrees `-2` and `-1`, an injective resolution of `Σ²ℤ`. -/
def resolution : CochainComplex AddCommGrpCat.{0} ℤ :=
  HomologicalComplex.double
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))))
    (show (ComplexShape.up ℤ).Rel (-2) (-1) from rfl)

/-- The functor `M ↦ Σ²M^∨`, for the dual `M^∨` of `M` in the derived category of abelian groups:
the complex `Hom(M, ℚ) → Hom(M, ℚ/ℤ)` in degrees `-2` and `-1`. -/
def dualComplex : AddCommGrpCat.{0}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{0} ℤ where
  obj M := ((preadditiveCoyoneda.obj M).mapHomologicalComplex (.up ℤ)).obj resolution
  map f := (NatTrans.mapHomologicalComplex (preadditiveCoyoneda.map f) (.up ℤ)).app resolution

end ComplementaryLemmas.LatDualizing

namespace AlgebraicGeometry.Spectral.LatDualizing

/-- The dualizing functor `M ↦ Ω^{∞-2}M^∨` from `Lat(p)^op` to spaces. It is `K(M^∨, 2)`,
`M^∨ = Hom(M, ℤ)`, for a lattice `M`, and `BM^*`, `M^* = Hom(M, ℚ/ℤ)`, for a finite `p`-group `M`.
See more: lurie-ec2, Notation 4.6.17.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
def toMap (p : ℕ) : nerve (AddCommGrpCat.Lat p)ᵒᵖ ⟶ SSet.infinityCategoryOfSpaces.{0} :=
  nerveMap ((AddCommGrpCat.IsLat p).ι.op ⋙ ComplementaryLemmas.LatDualizing.dualComplex ⋙
    ComplementaryLemmas.EilenbergMacLane.kanFunctor) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{0}

/-- The `E∞`-algebras `O_M = C*(Ω^{∞-2}M^∨; A)` over `A`, as a functor `N(Lat(p)) → CAlg_A`.
See more: lurie-ec2, Construction 4.6.18.
Catalogue: ht-con-the-formal-spectra-o-m-and-the-functor-x-on-lat-p. -/
def cochains (p : ℕ) {C : AlgebrasOver.{0}} (Ch : CochainAlgebras C) :
    SSet.op (nerve (AddCommGrpCat.Lat p)ᵒᵖ) ⟶ C.algebras :=
  SSet.opFunctor.map (toMap p) ≫ Ch.cochains

end AlgebraicGeometry.Spectral.LatDualizing
