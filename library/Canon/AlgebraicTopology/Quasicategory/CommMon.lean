import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.LinearAlgebra.Dual.Lemmas
/-!
# Commutative monoids and abelian groups in an ∞-category

Commutative monoid objects of an ∞-category in the form of functors on finite pointed sets, abelian
group objects in the form of functors on lattices, and the functor from the latter to the former.
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial TypeCat

noncomputable section

namespace SSet

/-- The canonical functor `C ⥤ h(N C)`: an object is a vertex, a morphism its edge.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
Catalogue: ht-def-e-monoid. -/
def nerveToHomotopyCategory (C : Type u) [Category.{w} C] : C ⥤ hoFunctor.obj (nerve C) where
  obj x := Truncated.HomotopyCategory.mk (nerveEquiv.symm x)
  map f := Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated
  map_id x := by rw [nerve.edgeMk_id]; exact Truncated.HomotopyCategory.homMk_id _
  map_comp f g := (Truncated.HomotopyCategory.homMk_comp_homMk
    (Classical.choice ((nerve.nonempty_compStruct_iff f g _).2 rfl)).toTruncated).symm

/-- A cone in `hX` over a finite discrete diagram is a *product cone*: for every `K` its image
under the constant-diagram map `X ⟶ X^K` is a limit cone in `h(X^K)`.
Not claimed: `X` is meant to be a quasi-category but is not asked to be one, and `ι` is not asked
to be finite: wider than the print. Only a necessary consequence
is proved (`CommMonSanity.IsProductCone.nonempty_isLimit`): a product cone is a limit cone in `hX`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Higher Algebra, Remark 2.4.2.2.
Catalogue: ht-def-e-monoid. -/
def IsProductCone {X : SSet.{w}} {ι : Type} {D : Discrete ι ⥤ hoFunctor.obj X} (c : Cone D) :
    Prop :=
  ∀ K : SSet.{w}, Nonempty (IsLimit ((hoFunctor.map (curry (snd K X))).toFunctor.mapCone c))

end SSet

/-- The inert map `ρⁱ : ⟨n⟩ → ⟨1⟩` of `Fin_*`, sending `i` to `1` and every other point to `∗`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Lurie, Higher Algebra, Remark 2.4.2.2.
Catalogue: ht-def-e-monoid. -/
def FinBasedSet.rho (n : ℕ) (i : Fin n) : (show Skel from n) ⟶ (show Skel from (1 : ℕ)) :=
  InducedCategory.homMk (ObjectProperty.homMk
    ⟨fun x => x.bind fun j => if j = i then some 0 else none, rfl⟩)

namespace SSet

variable {X : SSet.{w}} (M : nerve (AsSmall.{w} FinBasedSet.Skel) ⟶ X)

/-- The shadow `Fin_* ⥤ hX` of a functor `M : N(Fin_*) ⟶ X`.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
Catalogue: ht-def-e-monoid. -/
def segalDiagram : FinBasedSet.Skel ⥤ hoFunctor.obj X :=
  AsSmall.up ⋙ nerveToHomotopyCategory _ ⋙ (hoFunctor.map M).toFunctor

/-- `M : N(Fin_*) ⟶ X` is a *commutative monoid object* (Segal): for every `n ≥ 0` the maps
`M(ρⁱ) : M⟨n⟩ → M⟨1⟩` exhibit `M⟨n⟩` as a product of `n` copies of `M⟨1⟩` (`M⟨0⟩` terminal). Not claimed: the printed
regime, `X` a quasi-category admitting finite products, is not assumed, here or in
`commMonoidObjects` and `segalHomFunctor`; a statement that needs it must assume it.
See more: Lurie, Elliptic Cohomology I, Definition 1.3.2.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §1.
See more: Groth, A short course on ∞-categories, Perspective 4.34(ii).
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.1.2.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §0.5.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.3.3.
See more: Lurie, Higher Algebra, Remark 2.4.2.2.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.3.7.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.1.2, unnumbered.
Catalogue: ht-def-e-monoid. -/
def IsSegalCommMonoid : Prop :=
  ∀ n : ℕ, IsProductCone ((segalDiagram M).mapCone
    (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))

/-- The object `M⟨1⟩` with which a commutative monoid object `M` is identified.
See more: Lurie, Elliptic Cohomology I, Remark 1.3.6.
Catalogue: ht-not-abuse-of-notation-identifying-a-commutative-monoid-object-wi. -/
def segalUnderlying : X _⦋0⦌ :=
  M.app _ (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))

/-- `e_c ∘ M : Fin_* → Set`, `⟨n⟩ ↦ π₀ Map(c, M⟨n⟩) = Hom_{hX}(c, M⟨n⟩)` (a commutative monoid
object of `Set` when `M` is one).
See more: Lurie, Elliptic Cohomology I, Example 1.3.7.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
def segalHomFunctor (c : hoFunctor.obj X) : FinBasedSet.Skel ⥤ Type w :=
  segalDiagram M ⋙ coyoneda.obj (op c)

variable (X) in
/-- `CMon(X)`: for an ∞-category `X` with finite products, the full subcategory of the functor
∞-category `Fun(N(Fin_*), X)` whose vertices are the commutative monoid objects, the functors `M`
for which the maps `M(ρⁱ)` make every `M⟨n⟩` the product of `n` copies of `M⟨1⟩`
(`SSet.IsSegalCommMonoid`).  `Fin_*` is its skeleton `FinBasedSet.Skel`, lifted by `AsSmall.{w}`.

See more: lurie-ec1 p.13
See more: gepner-groth-nikolaus-universality p.4
See more: groth-short-course p.58
Convention: written for any simplicial set `X`, a default outside the source's domain; for `X` an ∞-category with finite products it is the source's `CMon(X)`, a product being tested in the homotopy category of every `Fun(K, X)`. -/
def commMonoidObjects : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj X).Subcomplex :=
  fullSubcomplex _ fun F => IsSegalCommMonoid (homOfVertex F)

end SSet

/-- A *lattice*: an abelian group isomorphic to `ℤⁿ` for some `n ≥ 0` (free of finite rank).
See more: Lurie, Elliptic Cohomology I, Definition 1.2.1.
Catalogue: ht-def-lattice-free-abelian-group-of-finite-rank. -/
def AddCommGroup.IsLattice (A : Type u) [AddCommGroup A] : Prop :=
  ∃ n : ℕ, Nonempty (A ≃+ (Fin n → ℤ))

/-- The category `Lat` of lattices, full in the category of abelian groups.
See more: Lurie, Higher Algebra, Example 1.2.3.27.
See more: Lurie, Elliptic Cohomology I, Definition 1.2.1.
Catalogue: ht-not-the-categories-ab-and-lat. -/
abbrev AbLattice : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun A : AddCommGrpCat.{u} => AddCommGroup.IsLattice A

/-- The duality `Λ ↦ Λ^∨ = Hom(Λ, ℤ)`, `Lat^op → Lat`, acting on maps by transposition.
See more: Lurie, Elliptic Cohomology I, Remark 1.2.6.
Catalogue: ht-con-dual-of-an-abelian-group-object-duality-construction. -/
def AbLattice.dual : AbLattice.{u}ᵒᵖ ⥤ AbLattice.{u} where
  obj L := ⟨AddCommGrpCat.of (Module.Dual ℤ L.unop.obj), by
    obtain ⟨n, ⟨e⟩⟩ := L.unop.property
    exact ⟨n, ⟨(e.toIntLinearEquiv.symm.dualMap.trans
      (Pi.basisFun ℤ (Fin n)).dualBasis.equivFun).toAddEquiv⟩⟩⟩
  map f := ObjectProperty.homMk
    (AddCommGrpCat.ofHom f.unop.hom.hom.toIntLinearMap.dualMap.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Hom_*(⟨n⟩, ℤ)`: the maps `e : ⟨n⟩ → ℤ` with `e(∗) = 0`, a subgroup of `ℤ^⟨n⟩`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
abbrev AbLattice.pointedIntMaps (n : ℕ) : AddSubgroup (Option (Fin n) → ULift.{u} ℤ) :=
  (Pi.evalAddMonoidHom (fun _ => ULift.{u} ℤ) none).ker

/-- `λ : Fin_* → Lat^op`, `⟨n⟩ ↦ Hom_*(⟨n⟩, ℤ)` (pointed maps), `f` acting by `e ↦ e ∘ f`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def AbLattice.pointedHom : AsSmall.{u + 1} FinBasedSet.Skel ⥤ AbLattice.{u}ᵒᵖ where
  obj n := op ⟨AddCommGrpCat.of (pointedIntMaps.{u} (ULift.down n)), ULift.down n, ⟨({
      toFun e j := (e.1 (some j)).down
      invFun v := ⟨fun o => o.elim 0 fun j => ⟨v j⟩, rfl⟩
      left_inv e := Subtype.ext (funext fun o => by
        cases o; exacts [(AddMonoidHom.mem_ker.1 e.2).symm, rfl])
      right_inv _ := rfl
      map_add' _ _ := rfl } : pointedIntMaps.{u} (ULift.down n) ≃+ (Fin (ULift.down n) → ℤ))⟩⟩
  map {m n} f := (ObjectProperty.homMk (AddCommGrpCat.ofHom
    (X := pointedIntMaps.{u} (ULift.down n)) (Y := pointedIntMaps.{u} (ULift.down m))
    { toFun e := ⟨e.1 ∘ (AsSmall.down.map f).hom.hom.toFun, AddMonoidHom.mem_ker.2 (by
        change e.1 ((AsSmall.down.map f).hom.hom.toFun none) = 0
        rw [(AsSmall.down.map f).hom.hom.map_point]; exact AddMonoidHom.mem_ker.1 e.2)⟩
      map_zero' := rfl
      map_add' _ _ := rfl })).op
  map_id _ := rfl
  map_comp _ _ := rfl

namespace SSet

/-- An *abelian group object* of `X`: a functor `Lat^op → X` preserving finite products.
See more: Gepner–Meier, On equivariant topological modular forms, Definition 3.1.
See more: Lurie, Elliptic Cohomology I, Definition 1.2.4.
Catalogue: ht-def-abelian-group-object-internal-abelian-group. -/
structure AbelianGroupObject (X : SSet.{u + 1}) where
  /-- The underlying functor `Lat^op → X`. -/
  toMap : nerve AbLattice.{u}ᵒᵖ ⟶ X
  /-- It preserves finite products. -/
  isProduct : PreservesFiniteProducts toMap

/-- `Ab(X) = Fun^Π(Lat^op, X)`: the full subcategory of `Fun(Lat^op, X)` on the functors
preserving finite products.
See more: Gepner–Meier, On equivariant topological modular forms, Definition 3.1.
See more: Lurie, Elliptic Cohomology I, Definition 1.2.4.
Catalogue: ht-def-abelian-group-object-internal-abelian-group. -/
def abelianGroupObjects (X : SSet.{u + 1}) :
    ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj X).Subcomplex :=
  fullSubcomplex _ fun F => PreservesFiniteProducts (homOfVertex F)

namespace AbelianGroupObject

variable {X Y : SSet.{u + 1}}

/-- The dual `A^∨ : Λ ↦ A(Λ^∨)`, a functor `Lat → X`, i.e. `Lat^op → X^op`.
See more: Lurie, Elliptic Cohomology I, Remark 1.2.6.
Catalogue: ht-con-dual-of-an-abelian-group-object-duality-construction. -/
def dual (A : AbelianGroupObject X) : nerve AbLattice.{u} ⟶ X :=
  nerveMap AbLattice.dual.rightOp ≫ A.toMap

/-- Composition with a finite-product-preserving `F : X ⟶ Y`,
sending an abelian group object of `X` to one of `Y`. Not claimed: `X`, `Y` are any simplicial sets; the
printed regime (quasi-categories admitting finite products) is not asked; users carry it.
See more: Lurie, Elliptic Cohomology I, Remark 1.2.15.
Catalogue: ht-con-functoriality-of-abelian-group-objects-passage-to-the-homoto. -/
def map (F : X ⟶ Y) (hF : PreservesFiniteProducts F) (A : AbelianGroupObject X) :
    AbelianGroupObject Y where
  toMap := A.toMap ≫ F
  isProduct K _ _ p c hc := by
    obtain ⟨c₁, a₁, l₁, h₁⟩ := A.isProduct K p c hc
    obtain ⟨c₂, a₂, l₂, h₂⟩ := hF K _ c₁ h₁
    rw [Functor.map_comp, MapsToColimit, ← Category.assoc]
    exact ⟨c₂, by rw [a₂, a₁]; rfl,
      by rw [l₂, l₁]; simp only [Functor.map_comp, NatTrans.comp_app]; rfl, h₂⟩

/-- `N(λ) : N(Fin_*) ⟶ N(Lat^op)`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def pointedHomNerve : nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ nerve AbLattice.{u}ᵒᵖ where
  app _ := ↾fun x ↦ (AbLattice.pointedHom.mapComposableArrows _).obj x

/-- `θ(A) = A ∘ λ`, the underlying commutative (grouplike) monoid object of `A`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def toSegal (A : AbelianGroupObject X) : nerve (AsSmall.{u + 1} FinBasedSet.Skel) ⟶ X :=
  pointedHomNerve ≫ A.toMap

/-- Precomposition with `λ`, `Fun(Lat^op, X) → Fun(Fin_*, X)`, whose restriction to `Ab(X)` is `θ`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def forgetful (X : SSet.{u + 1}) :
    (ihom (nerve AbLattice.{u}ᵒᵖ)).obj X ⟶
      (ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj X :=
  (pre pointedHomNerve).app X

/-- `θ : Ab(X) → Fun(Fin_*, X)`, `A ↦ A ∘ λ`: the inclusion of `Ab(X)` followed by `forgetful X`.
See more: Lurie, Elliptic Cohomology I, Construction 1.3.9.
Catalogue: ht-con-forgetful-functor-from-abelian-group-objects-to-grouplike-co. -/
def forgetfulAb (X : SSet.{u + 1}) :
    (abelianGroupObjects X : SSet.{u + 1}) ⟶
      (ihom (nerve (AsSmall.{u + 1} FinBasedSet.Skel))).obj X :=
  (abelianGroupObjects X).ι ≫ forgetful X

end AbelianGroupObject

end SSet
