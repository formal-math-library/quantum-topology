import Canon.AlgebraicGeometry.Sites.TorsorSheaf
import Canon.AlgebraicGeometry.Stack.HomotopyOrbit
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

universe w' w v u v' u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite MonObj

noncomputable section

namespace CategoryTheory.PresheafOfGroups.RightAction

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{w}} {T : Cᵒᵖ ⥤ Type w}
  {a : RightAction G T}

/-- The section `s = τ⁻¹(1) ∈ T(U)` attached to a trivialization `τ : T|_U ≅ G|_U`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Stacks Project, Tag 0497; Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059; Wikipedia, Principal homogeneous space.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
def Trivialization.unitSection {X : C} (τ : a.Trivialization X) : T.obj (op X) :=
  τ.iso.inv.app (op (Over.mk (𝟙 X))) (1 : G.obj (op X))

variable (a) {I : Type w'} {U : I → C}

/-- The cocycle of trivializations `τᵢ` over `Uᵢ`: `g_ij = τᵢ(sⱼ|) ∈ G(Uᵢ ×_X Uⱼ)`, the unique
element with `sᵢ| g_ij = sⱼ|`, where `sᵢ = τᵢ⁻¹(1)`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Stacks Project, Tag 0497; Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059; Wikipedia, Principal homogeneous space.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
def cocycle (τ : ∀ i, a.Trivialization (U i)) : OneCocycle G U where
  ev i j _ x y := (τ i).iso.hom.app (op (Over.mk x)) (T.map y.op (τ j).unitSection)
  ev_precomp i j T₁ T₂ φ x y := by
    have h := NatTrans.naturality_apply (τ i).iso.hom
      (Over.homMk φ : Over.mk (φ ≫ x) ⟶ Over.mk x).op (T.map y.op (τ j).unitSection)
    rw [op_comp, Functor.map_comp_apply]
    exact h.symm
  ev_trans i j k T' x y z := by
    have hs : T.map y.op (τ j).unitSection =
        (τ j).iso.inv.app (op (Over.mk y)) (1 : G.obj (op T')) := by
      have h := NatTrans.naturality_apply (τ j).iso.inv
        (Over.homMk y : Over.mk y ⟶ Over.mk (𝟙 (U j))).op (1 : G.obj (op (U j)))
      exact h.symm.trans (congrArg _ (map_one (G.map y.op).hom))
    have h1 : (show G.obj (op T') from
        (τ j).iso.hom.app (op (Over.mk y)) (T.map y.op (τ j).unitSection)) = 1 := by
      rw [hs]; exact Iso.inv_hom_id_app_apply _ _ _
    set g : G.obj (op T') :=
      (τ j).iso.hom.app (op (Over.mk y)) (T.map z.op (τ k).unitSection) with hg
    have h2 : a.act (T.map y.op (τ j).unitSection) g = T.map z.op (τ k).unitSection := by
      have h := (τ j).iso_act (op (Over.mk y)) (T.map y.op (τ j).unitSection) g
      rw [h1, _root_.one_mul] at h
      have h' := congrArg ((τ j).iso.inv.app (op (Over.mk y))) (h.trans hg)
      rw [Iso.hom_inv_id_app_apply] at h'; exact h'.trans (Iso.hom_inv_id_app_apply _ _ _)
    rw [← h2]
    exact ((τ i).iso_act (op (Over.mk x)) (T.map y.op (τ j).unitSection) g).symm

/-- The class `c(S) ∈ Ȟ¹(𝒰, G)` of a torsor `S` split by the covering `𝒰 = {Uᵢ}`: the class of
the cocycle of a choice of trivializations over the `Uᵢ`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Stacks Project, Tag 0497; Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059; Wikipedia, Principal homogeneous space.
Catalogue: nt-con-cohomology-class-of-a-torsor. -/
def cohomologyClass (J : GrothendieckTopology C) (hU : a.IsTrivializingCovering J U) :
    H1 G U :=
  (a.cocycle fun i => (hU.2 i).some).class

end CategoryTheory.PresheafOfGroups.RightAction

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} (G Z T : Over S) [GrpObj G] [RightActObj G Z] [RightActObj G T]

attribute [local instance] RightActObj.toModObjInv

/-- The subtraction `Z - T := Z ×^G T⁻¹` of right `G`-torsors, a right `G^τ`-scheme for
`τ = [T]`: the contracted product with the inverse torsor (`g · t = t g⁻¹`) and the right action
`[z, t] h = [z, h⁻¹ t]` of `G^τ`, through its tautological left action on `T`.
Original citation: Poonen, Rational Points on Varieties, §6.5.6.4.
See more: Gille, Introduction to reductive group schemes over rings, §14.6 and §15.2.
Catalogue: nt-con-subtraction-of-torsors. -/
structure TorsorSubtraction (c : InnerTwist G T) where
  /-- The contracted product `Z ×^G T⁻¹`. -/
  contractedProduct : ContractedProduct G Z T
  /-- The right action of `G^τ` on `Z ×^G T⁻¹`. -/
  [rightActObj : RightActObj c.obj contractedProduct.obj]
  /-- `[z, t] h = [z, h⁻¹ t]` on `U`-points. -/
  π_act {U : Over S} (z : U ⟶ Z) (t : U ⟶ T) (h : U ⟶ c.obj) :
    letI := c.modObj
    (contractedProduct.π.app (op U) (Quot.mk _ (z, h⁻¹ • t)) : U ⟶ contractedProduct.obj) =
      lift (contractedProduct.π.app (op U) (Quot.mk _ (z, t))) h ≫ RightActObj.act

attribute [instance] TorsorSubtraction.rightActObj

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- A binding of a fibred category `F` by the band of `G` (Giraud's binding by `lien(G)`): each
object `x` over `U` is identified with `G` only `J`-locally, by isomorphisms
`G(W) ≃ Aut(x|_W)` natural in `W ⟶ V` over each member `V ⟶ U` of a covering sieve; any two
local identifications over a common `W`, of the same or of different objects, compared through
any isomorphism `x|_W ≅ y|_W`, differ `J`-locally by inner automorphisms of `G`. The local
identifications need not glue, so `Aut x` need only be an inner form of `G|_U`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
structure Binding where
  /-- The covering sieve of `U` on whose members `x` is identified with `G`. -/
  sieve {U : C} (x : F.obj (.mk (op U))) : Sieve U
  sieve_mem {U : C} (x : F.obj (.mk (op U))) : sieve x ∈ J U
  /-- The local identification `G(W) ≃ Aut(x|_W)`, for `k : W ⟶ V` and `f : V ⟶ U` in the
  sieve. -/
  bind {U V : C} (x : F.obj (.mk (op U))) (f : V ⟶ U) (hf : sieve x f) {W : C} (k : W ⟶ V) :
    G.obj (op W) ≃* Aut ((F.map k.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
  map_bind {U V W W' : C} (x : F.obj (.mk (op U))) (f : V ⟶ U) (hf : sieve x f) (k : W ⟶ V)
    (l : W' ⟶ W) (g : G.obj (op W)) :
    (F.map l.op.toLoc).toFunctor.map (bind x f hf k g).hom =
      ((Cat.Hom.toNatIso (F.mapComp k.op.toLoc l.op.toLoc)).app _).inv ≫
        (bind x f hf (l ≫ k) (G.map l.op g)).hom ≫
          ((Cat.Hom.toNatIso (F.mapComp k.op.toLoc l.op.toLoc)).app _).hom
  locallyInner {U U' V V' W : C} {x : F.obj (.mk (op U))} {y : F.obj (.mk (op U'))}
    (f : V ⟶ U) (hf : sieve x f) (f' : V' ⟶ U') (hf' : sieve y f') (a : W ⟶ V) (a' : W ⟶ V')
    (ψ : (F.map a.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x) ≅
      (F.map a'.op.toLoc).toFunctor.obj ((F.map f'.op.toLoc).toFunctor.obj y)) :
    ∃ R ∈ J W, ∀ ⦃V'' : C⦄ (b : V'' ⟶ W), R b → ∃ h : G.obj (op V''), ∀ ⦃W' : C⦄
      (k : W' ⟶ V'') (g : G.obj (op W')),
        ((Cat.Hom.toNatIso (F.mapComp a'.op.toLoc (k ≫ b).op.toLoc)).app _).hom ≫
          (F.map (k ≫ b).op.toLoc).toFunctor.map ψ.inv ≫
            ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc (k ≫ b).op.toLoc)).app _).inv ≫
              (bind x f hf ((k ≫ b) ≫ a) g).hom ≫
                ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc (k ≫ b).op.toLoc)).app _).hom ≫
                  (F.map (k ≫ b).op.toLoc).toFunctor.map ψ.hom ≫
                    ((Cat.Hom.toNatIso (F.mapComp a'.op.toLoc (k ≫ b).op.toLoc)).app _).inv =
          (bind y f' hf' ((k ≫ b) ≫ a') (G.map k.op h * g * (G.map k.op h)⁻¹)).hom

variable {J F G} in
/-- A strong transformation `e : F ⟶ F'` of fibred categories bound by the band of `G` respects
the bindings `b` of `F` and `b'` of `F'` (a morphism of fibred categories bound by the band of
`G`): a local identification of `x` with `G` in `F`, carried by `e`, and one of `y` with `G` in
`F'` over a common `W`, compared through any `ψ : e(x|_W) ≅ y|_W`, differ `J`-locally by inner
automorphisms of `G`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def RespectsBinding {F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (b : F.Binding J G)
    (b' : F'.Binding J G) (e : StrongTrans F F') : Prop :=
  ∀ {U U' V V' W : C} {x : F.obj (.mk (op U))} {y : F'.obj (.mk (op U'))}
    (f : V ⟶ U) (hf : b.sieve x f) (f' : V' ⟶ U') (hf' : b'.sieve y f')
    (a : W ⟶ V) (a' : W ⟶ V')
    (ψ : (e.app _).toFunctor.obj
        ((F.map a.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) ≅
      (F'.map a'.op.toLoc).toFunctor.obj ((F'.map f'.op.toLoc).toFunctor.obj y)),
    ∃ R ∈ J W, ∀ ⦃V'' : C⦄ (d : V'' ⟶ W), R d →
      ∃ h : G.obj (op V''), ∀ ⦃W' : C⦄ (k : W' ⟶ V'') (g : G.obj (op W')),
        ((Cat.Hom.toNatIso (F'.mapComp a'.op.toLoc (k ≫ d).op.toLoc)).app _).hom ≫
          (F'.map (k ≫ d).op.toLoc).toFunctor.map ψ.inv ≫
            ((Cat.Hom.toNatIso (e.naturality (k ≫ d).op.toLoc)).app _).inv ≫
              (e.app _).toFunctor.map
                (((Cat.Hom.toNatIso (F.mapComp a.op.toLoc (k ≫ d).op.toLoc)).app _).inv ≫
                  (b.bind x f hf ((k ≫ d) ≫ a) g).hom ≫
                    ((Cat.Hom.toNatIso (F.mapComp a.op.toLoc (k ≫ d).op.toLoc)).app _).hom) ≫
              ((Cat.Hom.toNatIso (e.naturality (k ≫ d).op.toLoc)).app _).hom ≫
            (F'.map (k ≫ d).op.toLoc).toFunctor.map ψ.hom ≫
          ((Cat.Hom.toNatIso (F'.mapComp a'.op.toLoc (k ≫ d).op.toLoc)).app _).inv =
          (b'.bind y f' hf' ((k ≫ d) ≫ a') (G.map k.op h * g * (G.map k.op h)⁻¹)).hom

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry.Scheme

open Bicategory

variable (X : Scheme.{u}) (G : Sheaf (fpqcTopology.over X) GrpCat.{w})

/-- A gerbe over `X` bound by the sheaf of groups `G`: an fpqc gerbe with a binding by the band
of `G`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
structure BoundGerbe where
  /-- The underlying stack in groupoids over `X`. -/
  F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}
  [isGerbe : F.IsGerbe]
  /-- The binding by `G`. -/
  binding : F.Binding (fpqcTopology.over X) G.obj

variable {X G}

/-- A morphism `e : 𝒳 ⟶ 𝒴` of `G`-gerbes respects the bindings (a morphism of gerbes bound by the
band of `G`): the special case of `Pseudofunctor.RespectsBinding` for the bindings of `𝒳` and `𝒴`
over the fpqc site of `X`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def BoundGerbe.RespectsBinding (𝒳 𝒴 : BoundGerbe X G) (e : Pseudofunctor.StrongTrans 𝒳.F 𝒴.F) :
    Prop :=
  Pseudofunctor.RespectsBinding 𝒳.binding 𝒴.binding e

/-- An equivalence of `G`-gerbes: pseudonatural transformations `e : 𝒳 ⟶ 𝒴` and `e' : 𝒴 ⟶ 𝒳`,
quasi-inverse on every fibre, both respecting the bindings by the band of `G`
(`Pseudofunctor.RespectsBinding`).
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def BoundGerbe.IsEquivalent (𝒳 𝒴 : BoundGerbe X G) : Prop :=
  ∃ (e : Pseudofunctor.StrongTrans 𝒳.F 𝒴.F) (e' : Pseudofunctor.StrongTrans 𝒴.F 𝒳.F),
    (∀ U, Nonempty ((e.app U).toFunctor ⋙ (e'.app U).toFunctor ≅ 𝟭 _) ∧
      Nonempty ((e'.app U).toFunctor ⋙ (e.app U).toFunctor ≅ 𝟭 _)) ∧
    Pseudofunctor.RespectsBinding 𝒳.binding 𝒴.binding e ∧
      Pseudofunctor.RespectsBinding 𝒴.binding 𝒳.binding e'

variable (X G)

/-- Nonabelian `H²(X, G)`: equivalence classes of gerbes over `X` bound by `G`.
Original citation: Milne, Lectures on Étale Cohomology, §11.
See more: Calmès and Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.5.5.
Catalogue: nt-con-nonabelian-h-2-gerbes. -/
def NonabelianH2 : Type _ :=
  Quot (BoundGerbe.IsEquivalent (X := X) (G := G))

end AlgebraicGeometry.Scheme
