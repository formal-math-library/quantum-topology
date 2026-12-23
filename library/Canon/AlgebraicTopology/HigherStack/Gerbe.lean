import Canon.AlgebraicTopology.HigherStack.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact

universe w v u

open CategoryTheory Limits Opposite Simplicial Topology TopologicalSpace AlgebraicTopology.DoldKan
  MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A `G`-torsor for a sheaf of groups `G` on a site `(C, J)`: a sheaf of sets `F` with an action
`G(U) × F(U) → F(U)` natural in `U` that is simply transitive on each `F(U)` and locally
nonempty (every `U` is covered by `V` with `F(V) ≠ ∅`), i.e. `F` is locally `G`-equivariantly
isomorphic to `G` acting on itself by translation.
See more: Lurie, Higher topos theory, Preface, prose (p. viii).
Catalogue: ht-def-g-torsor. -/
structure Torsor (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of sets `F`. -/
  sheaf : Sheaf J (Type w)
  /-- The action `G(U) × F(U) → F(U)`. -/
  smul (U : Cᵒᵖ) : G.obj.obj U → sheaf.obj.obj U → sheaf.obj.obj U
  one_smul (U : Cᵒᵖ) (s : sheaf.obj.obj U) : smul U 1 s = s
  mul_smul (U : Cᵒᵖ) (g h : G.obj.obj U) (s : sheaf.obj.obj U) :
    smul U (g * h) s = smul U g (smul U h s)
  map_smul {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj.obj U) (s : sheaf.obj.obj U) :
    sheaf.obj.map f (smul U g s) = smul V (G.obj.map f g) (sheaf.obj.map f s)
  existsUnique_smul_eq (U : Cᵒᵖ) (s t : sheaf.obj.obj U) : ∃! g : G.obj.obj U, smul U g s = t
  locallyNonempty (U : C) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S.arrows f → Nonempty (sheaf.obj.obj (op V))

namespace Torsor

variable {G : Sheaf J GrpCat.{w}}

/-- A morphism of `G`-torsors: a morphism of the underlying sheaves of sets that is
`G`-equivariant on sections over every object.
See more: Lurie, Higher topos theory, Preface, prose (p. viii).
Catalogue: ht-def-g-torsor. -/
@[ext]
structure Hom (P Q : Torsor G) where
  /-- The underlying morphism of sheaves of sets. -/
  hom : P.sheaf ⟶ Q.sheaf
  map_smul (U : Cᵒᵖ) (g : G.obj.obj U) (s : P.sheaf.obj.obj U) :
    hom.hom.app U (P.smul U g s) = Q.smul U g (hom.hom.app U s)

/-- The category of `G`-torsors and `G`-equivariant morphisms. Its isomorphisms are the
`G`-equivariant isomorphisms of torsors.
See more: Lurie, Higher topos theory, Preface, prose (p. viii).
Catalogue: ht-def-g-torsor. -/
instance : Category (Torsor G) where
  Hom := Hom
  id P := ⟨𝟙 P.sheaf, fun _ _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun U a s => by
    change g.hom.hom.app U (f.hom.hom.app U _) = _
    rw [f.map_smul, g.map_smul]
    rfl⟩

variable (G) in
/-- The trivial `G`-torsor: `G` acting on its own underlying sheaf of sets by left translation,
`g • s = g * s`.
See more: Lurie, Higher topos theory, Preface, prose (p. viii).
Catalogue: ht-def-g-torsor. -/
noncomputable def trivial [J.HasSheafCompose (forget GrpCat.{w})] : Torsor G where
  sheaf := (sheafCompose J (forget GrpCat.{w})).obj G
  smul U g s := g * (id s : G.obj.obj U)
  one_smul U s := one_mul (id s : G.obj.obj U)
  mul_smul U g h s := mul_assoc g h (id s : G.obj.obj U)
  map_smul f g s := map_mul (G.obj.map f).hom g (id s)
  existsUnique_smul_eq U s t := ⟨(id t : G.obj.obj U) * (id s : G.obj.obj U)⁻¹,
    inv_mul_cancel_right (id t : G.obj.obj U) (id s : G.obj.obj U),
    fun g hg => @eq_mul_inv_of_mul_eq (G.obj.obj U) _ g (id t) (id s) hg⟩
  locallyNonempty U := ⟨⊤, J.top_mem U, fun _ _ _ => ⟨(1 : G.obj.obj _)⟩⟩

end Torsor

end CategoryTheory.Sheaf

namespace SSet

/-- The Eilenberg–MacLane simplicial set `K(A, n)`: the simplicial set underlying the Dold–Kan
simplicial abelian group `Γ₀(A[n])` of the chain complex with `A` in degree `n` and `0`
elsewhere.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
noncomputable def eilenbergMacLane (A : AddCommGrpCat.{u}) (n : ℕ) : SSet.{u} :=
  Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj A) ⋙
    forget AddCommGrpCat.{u}

end SSet

namespace CategoryTheory.SimplicialPresheaf

section EilenbergMacLane

variable {C : Type u} [SmallCategory C]

/-- The presheaf of Eilenberg–MacLane simplicial sets `K(G, n)`: `U ↦ K(G(U), n)`, with the
restriction maps of the presheaf of abelian groups `G`. Its value at `U` is
`SSet.eilenbergMacLane (G(U)) n`.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
noncomputable def eilenbergMacLane (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialPresheaf C :=
  G ⋙ HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n ⋙ Γ₀ ⋙
    (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{u})

/-- An action of the presheaf of simplicial abelian groups `K(G, n)` on a simplicial presheaf
`F`: a morphism `K(G, n) × F ⟶ F` of simplicial presheaves (so natural along the restriction
maps of `G`) that is, in each simplicial degree, an action of the abelian group `K(G(U), n)_m`
on `F(U)_m`.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
structure EilenbergMacLaneAction (G : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (F : SimplicialPresheaf C) where
  /-- The action map `K(G, n) × F ⟶ F`. -/
  act : eilenbergMacLane G n ⊗ F ⟶ F
  zero_act (U : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) (s : (F.obj U).obj m) :
    (act.app U).app m
      ((0 : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj
        (G.obj U))).obj m), s) = s
  add_act (U : Cᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (a b : (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj
      (G.obj U))).obj m) (s : (F.obj U).obj m) :
    (act.app U).app m (a + b, s) = (act.app U).app m (a, (act.app U).app m (b, s))

/-- The shear map `K(G, n) × F ⟶ F × F`, `(a, s) ↦ (a • s, s)`, of an action.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
noncomputable def EilenbergMacLaneAction.shear {G : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {n : ℕ}
    {F : SimplicialPresheaf C} (a : EilenbergMacLaneAction G n F) :
    eilenbergMacLane G n ⊗ F ⟶ F ⊗ F :=
  lift a.act (snd _ _)

end EilenbergMacLane

variable {X : TopCat.{u}}

/-- An `n`-gerbe on `X` banded by a sheaf of abelian groups `G`: an `n`-stack `F` on `X` that is
a torsor for the presheaf `K(G, n) = (U ↦ K(G(U), n))`. There is an action
`K(G, n) × F ⟶ F` whose shear map `(a, s) ↦ (a • s, s)` is a weak equivalence on every stalk,
and every stalk `F_x` is nonempty and `(n - 1)`-connected (`π_i` trivial for `i < n`). Then
`F_x ≃ K(G_x, n)`, and the band uses the restriction maps of `G`. For `n = 0` this is a
`G`-torsor (`K(G, 0) = G`) up to band-preserving weak equivalence; for `n = 1` and constant `G`
it is a gerbe banded by `G`.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
def IsNGerbe (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (F : SimplicialPresheaf (Opens X)) : Prop :=
  IsNStack n (Opens.grothendieckTopology X) F ∧
    (∃ a : EilenbergMacLaneAction G.presheaf n F,
      ∀ x : X, SSet.IsWeakEquivalence ((TopCat.Presheaf.stalkFunctor SSet.{u} x).map a.shear)) ∧
    ∀ x : X, Nonempty ((TopCat.Presheaf.stalk F x) _⦋0⦌) ∧
      ∀ i : ℕ, i < n → ∀ s : SSet.toTop.obj (TopCat.Presheaf.stalk F x),
        Subsingleton (π_ i (SSet.toTop.obj (TopCat.Presheaf.stalk F x)) s)

/-- An `n`-gerbe on `X` banded by a sheaf of abelian groups `G`, with its band as data: a
simplicial presheaf `F` on `X` together with an action `K(G, n) × F ⟶ F` (the band), such that
`F` is an `n`-stack, the shear map `(a, s) ↦ (a • s, s)` of the band is a weak equivalence on
every stalk, and every stalk `F_x` is nonempty and `(n - 1)`-connected. `IsNGerbe n G F` says
that `F` admits such a band. Twisting the band by an automorphism of `G` gives another
`n`-gerbe on the same `F`, so the classification by `H^{n+1}(X; G)` keeps the band. It is up to
band-preserving weak equivalence, the equivalence relation generated by `NGerbe.Hom`, not up to
isomorphism in the category `NGerbe n G`: with `E` the constant presheaf on the nerve of the
indiscrete groupoid on two objects, `P × E` (the band acting on `P`) is an `n`-gerbe joined to
`P` by a band-preserving map, but not isomorphic to `P`.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
structure NGerbe (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X) where
  /-- The underlying simplicial presheaf `F`. -/
  presheaf : SimplicialPresheaf (Opens X)
  /-- The band: the action of `K(G, n)` on `F`. -/
  band : EilenbergMacLaneAction G.presheaf n presheaf
  isNStack : IsNStack n (Opens.grothendieckTopology X) presheaf
  isWeakEquivalence_shear (x : X) :
    SSet.IsWeakEquivalence ((TopCat.Presheaf.stalkFunctor SSet.{u} x).map band.shear)
  nonempty_stalk (x : X) : Nonempty ((TopCat.Presheaf.stalk presheaf x) _⦋0⦌)
  subsingleton_homotopyGroup (x : X) (i : ℕ) (hi : i < n)
    (s : SSet.toTop.obj (TopCat.Presheaf.stalk presheaf x)) :
    Subsingleton (π_ i (SSet.toTop.obj (TopCat.Presheaf.stalk presheaf x)) s)

namespace NGerbe

variable {n : ℕ} {G : TopCat.Sheaf AddCommGrpCat.{u} X}

/-- A morphism of `n`-gerbes banded by `G`: a morphism `f : F ⟶ F'` of the underlying simplicial
presheaves that preserves the band, `act ≫ f = (K(G, n) ◁ f) ≫ act'`, i.e.
`f (a • s) = a • f s`.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
@[ext]
structure Hom (P Q : NGerbe n G) where
  /-- The underlying morphism of simplicial presheaves. -/
  hom : P.presheaf ⟶ Q.presheaf
  comm : P.band.act ≫ hom = (eilenbergMacLane G.presheaf n ◁ hom) ≫ Q.band.act

/-- The category of `n`-gerbes banded by `G` and band-preserving morphisms. Its isomorphisms are
the band-preserving isomorphisms. They are not the relation of the classification by
`H^{n+1}(X; G)`, which is the coarser equivalence relation generated by the morphisms
(band-preserving weak equivalence): `P × E`, with `E` the constant presheaf on the nerve of the
indiscrete groupoid on two objects, is joined to `P` by a morphism but not isomorphic to it.
See more: Lurie, Higher topos theory, Preface, prose (p. ix).
Catalogue: ht-def-n-gerbe. -/
instance : Category (NGerbe n G) where
  Hom := Hom
  id P := ⟨𝟙 P.presheaf, by rw [Category.comp_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [← Category.assoc, f.comm, Category.assoc, g.comm, ← Category.assoc,
      MonoidalCategory.whiskerLeft_comp]⟩

end NGerbe

variable (X) in
/-- A gerbe on `X` banded by an abelian group `G`, with its band as data: an `n`-gerbe for
`n = 1` banded by the constant sheaf of abelian groups `G`. `IsGerbe G F` says that `F` admits
such a band; morphisms of gerbes are the band-preserving ones (`NGerbe.Hom`). Gerbes banded by
`G` are classified by `H^2(X; G)` up to band-preserving weak equivalence, the equivalence
relation generated by `NGerbe.Hom`, not up to isomorphism in the category `Gerbe X G`.
See more: Lurie, Higher topos theory, Preface, Remark, prose (p. ix).
Catalogue: ht-def-gerbe-2. -/
abbrev Gerbe (G : Type u) [CommGroup G] : Type (u + 1) :=
  NGerbe 1 ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (Additive G)))

/-- A gerbe on `X` banded by an abelian group `G`, more precisely banded by the constant sheaf
`G`: a `1`-gerbe banded by the constant sheaf of abelian groups `G`. It is a stack (`1`-stack)
with a global action of `K(G, 1)` whose shear map is a stalkwise weak equivalence, with connected
nonempty stalks; so every stalk is equivalent to `K(G, 1) ≃ BG`.
See more: Lurie, Higher topos theory, Preface, Remark, prose (p. ix).
Catalogue: ht-def-gerbe-2. -/
def IsGerbe (G : Type u) [CommGroup G] (F : SimplicialPresheaf (Opens X)) :
    Prop :=
  IsNGerbe 1 ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (Additive G))) F

end CategoryTheory.SimplicialPresheaf
