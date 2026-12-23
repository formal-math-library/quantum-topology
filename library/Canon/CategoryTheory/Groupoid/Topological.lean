import Canon.CategoryTheory.Groupoid.Basic
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.CompactOpen

universe u v u' v' u'' v''

open CategoryTheory Topology Manifold ContDiff Simplicial Opposite

namespace CategoryTheory

/-- A *topological groupoid* (a groupoid object in `Top`): a groupoid with topologies on its
objects `X₀ = C` and morphisms `X₁ = Arrow C` making source, target, identities, inverses and
composition `X₁ ×_{X₀} X₁ → X₁` continuous.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid.

See more: gepner-meier-equivariant-tmf p.6
Convention: arbitrary topological spaces are allowed, where the source works with compactly generated weak Hausdorff ones. -/
class IsTopologicalGroupoid (C : Type u) [Groupoid.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Arrow C)] : Prop where
  continuous_left : Continuous fun f : Arrow C ↦ f.left
  continuous_right : Continuous fun f : Arrow C ↦ f.right
  continuous_id : Continuous fun x : C ↦ Arrow.mk (𝟙 x)
  continuous_inv : Continuous fun f : Arrow C ↦ Arrow.mk (Groupoid.inv f.hom)
  continuous_comp : Continuous fun p : {p : Arrow C × Arrow C // p.1.right = p.2.left} ↦
    Arrow.mk (p.1.1.hom ≫ eqToHom p.2 ≫ p.1.2.hom)

/-- The topology on the `n`-simplices `x₀ → ⋯ → xₙ` of the nerve, induced by all the composites
`xᵢ → xⱼ`, `i ≤ j`, in `Arrow C`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
abbrev nerveTopology (C : Type u) [Category.{v} C] [TopologicalSpace (Arrow C)] (n : ℕ) :
    TopologicalSpace (ComposableArrows C n) :=
  .induced (fun σ (p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) ↦
    Arrow.mk (σ.map (homOfLE p.2))) inferInstance

attribute [local instance] nerveTopology

/-- A topological groupoid `C` viewed as a simplicial space `X•`: its nerve, topologised by
`nerveTopology`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def nerveSpace (C : Type u) [Category.{v} C] [TopologicalSpace (Arrow C)] :
    SimplicialObject TopCat.{max u v} where
  obj n := TopCat.of (ComposableArrows C n.unop.len)
  map {m n} θ :=
    let Φ : Fin (n.unop.len + 1) ⥤ Fin (m.unop.len + 1) :=
      (SimplexCategory.toCat.map θ.unop).toFunctor
    TopCat.ofHom ⟨fun σ ↦ σ.whiskerLeft Φ, by
      have hm : Continuous fun (σ : ComposableArrows C m.unop.len)
          (q : {q : Fin (m.unop.len + 1) × Fin (m.unop.len + 1) // q.1 ≤ q.2}) ↦
          Arrow.mk (σ.map (homOfLE q.2)) := continuous_induced_dom
      exact continuous_induced_rng.2 <| continuous_pi fun p ↦ (continuous_apply
        (⟨(Φ.obj p.1.1, Φ.obj p.1.2), leOfHom (Φ.map (homOfLE p.2))⟩ :
          {q : Fin (m.unop.len + 1) × Fin (m.unop.len + 1) // q.1 ≤ q.2})).comp hm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (Y : Type u) [Groupoid.{v} Y] [TopologicalSpace Y] [TopologicalSpace (Arrow Y)]
  (X : Type u') [Groupoid.{v'} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]

/-- The objects of the mapping groupoid `Map(Y, X)`: the continuous (enriched) functors,
continuous on objects `Y₀ → X₀` and on morphisms `Y₁ → X₁`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
structure MappingGroupoid where
  /-- The underlying functor. -/
  toFunctor : Y ⥤ X
  continuous_obj : Continuous toFunctor.obj
  continuous_mapArrow : Continuous toFunctor.mapArrow.obj

namespace MappingGroupoid

variable {Y X}

/-- A morphism of `Map(Y, X)`: a natural transformation with continuous components
`Y₀ → X₁`, `y ↦ α_y` (an enriched natural transformation).
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
@[ext]
structure Hom (F G : MappingGroupoid Y X) where
  /-- The underlying natural transformation. -/
  natTrans : F.toFunctor ⟶ G.toFunctor
  continuous_app : Continuous fun y : Y ↦ Arrow.mk (natTrans.app y)

/-- The groupoid `Map(Y, X)`; composites and inverses are taken componentwise in `X`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
instance instGroupoid [IsTopologicalGroupoid X] : Groupoid (MappingGroupoid Y X) where
  Hom := Hom
  id F := ⟨𝟙 F.toFunctor, IsTopologicalGroupoid.continuous_id.comp F.continuous_obj⟩
  comp α β := ⟨Hom.natTrans α ≫ Hom.natTrans β, (IsTopologicalGroupoid.continuous_comp.comp
    (((Hom.continuous_app α).prodMk (Hom.continuous_app β)).subtype_mk fun _ ↦ rfl)).congr
      fun y ↦ by
        simp only [Function.comp_apply, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom,
          eqToHom_refl, Category.id_comp, NatTrans.comp_app]⟩
  id_comp α := Hom.ext (Category.id_comp (Hom.natTrans α))
  comp_id α := Hom.ext (Category.comp_id (Hom.natTrans α))
  assoc α β γ := Hom.ext (Category.assoc (Hom.natTrans α) (Hom.natTrans β) (Hom.natTrans γ))
  inv α := ⟨{ app y := Groupoid.inv ((Hom.natTrans α).app y)
              naturality a b f := by
                rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.eq_inv_comp, ← Category.assoc,
                  ← (Hom.natTrans α).naturality, Category.assoc, IsIso.hom_inv_id,
                  Category.comp_id] },
    IsTopologicalGroupoid.continuous_inv.comp (Hom.continuous_app α)⟩
  inv_comp α := Hom.ext (NatTrans.ext (funext fun y ↦ Groupoid.inv_comp ((Hom.natTrans α).app y)))
  comp_inv α := Hom.ext (NatTrans.ext (funext fun y ↦ Groupoid.comp_inv ((Hom.natTrans α).app y)))

/-- The object space of `Map(Y, X)`: a subspace of `Map_Top(Y₀, X₀) × Map_Top(Y₁, X₁)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
instance : TopologicalSpace (MappingGroupoid Y X) :=
  .induced (fun F ↦ ((⟨F.toFunctor.obj, F.continuous_obj⟩ : C(Y, X)),
    (⟨F.toFunctor.mapArrow.obj, F.continuous_mapArrow⟩ : C(Arrow Y, Arrow X)))) inferInstance

/-- The morphism space of `Map(Y, X)`: `α : F ⟶ G` is recorded by
`(F, G, y ↦ α_y) ∈ Map × Map × Map_Top(Y₀, X₁)`, compact-open topology.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
instance [IsTopologicalGroupoid X] : TopologicalSpace (Arrow (MappingGroupoid Y X)) :=
  .induced (fun a ↦ (a.left, a.right, (⟨fun y ↦ Arrow.mk ((Hom.natTrans a.hom).app y),
    Hom.continuous_app a.hom⟩ : C(Y, Arrow X)))) inferInstance

variable {Z : Type u''} [Groupoid.{v''} Z] [TopologicalSpace Z] [TopologicalSpace (Arrow Z)]

variable (X) in
/-- The identity 1-morphism of `X` in `TopGpd`: the identity functor, an object of
`Map(X, X)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
protected def id : MappingGroupoid X X :=
  ⟨𝟭 X, continuous_id, continuous_id⟩

/-- The composite `F ⋙ G` of continuous functors: composition of
1-morphisms in `TopGpd`, on the objects of `Map(Y, X) × Map(X, Z) → Map(Y, Z)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def comp (F : MappingGroupoid Y X) (G : MappingGroupoid X Z) : MappingGroupoid Y Z :=
  ⟨F.toFunctor ⋙ G.toFunctor, G.continuous_obj.comp F.continuous_obj,
    G.continuous_mapArrow.comp F.continuous_mapArrow⟩

/-- Left whiskering `F ◁ β` in `TopGpd`: the components `y ↦ β_(F y)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def whiskerLeft (F : MappingGroupoid Y X) {G G' : MappingGroupoid X Z} (β : Hom G G') :
    Hom (F.comp G) (F.comp G') :=
  ⟨Functor.whiskerLeft F.toFunctor β.natTrans, β.continuous_app.comp F.continuous_obj⟩

/-- Right whiskering `α ▷ G` in `TopGpd`: the components `y ↦ G(α_y)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def whiskerRight {F F' : MappingGroupoid Y X} (α : Hom F F') (G : MappingGroupoid X Z) :
    Hom (F.comp G) (F'.comp G) :=
  ⟨Functor.whiskerRight α.natTrans G.toFunctor, G.continuous_mapArrow.comp α.continuous_app⟩

/-- Horizontal composition `α ◫ β : F ⋙ G ⟶ F' ⋙ G'` in `TopGpd`, with components
`y ↦ G(α_y) ≫ β_(F' y)`.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def hcomp [IsTopologicalGroupoid Z] {F F' : MappingGroupoid Y X} {G G' : MappingGroupoid X Z}
    (α : Hom F F') (β : Hom G G') : F.comp G ⟶ F'.comp G' :=
  (whiskerRight α G : F.comp G ⟶ F'.comp G) ≫ whiskerLeft F' β

/-- Composition in `TopGpd` as a functor
`Map(Y, X) × Map(X, Z) ⥤ Map(Y, Z)`: `comp` on objects, `hcomp` on morphisms.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
def compFunctor [IsTopologicalGroupoid X] [IsTopologicalGroupoid Z] :
    MappingGroupoid Y X × MappingGroupoid X Z ⥤ MappingGroupoid Y Z where
  obj p := p.1.comp p.2
  map a := hcomp a.1 a.2
  map_id p := Hom.ext (NatTrans.ext (funext fun _ ↦
    (Category.comp_id _).trans (p.2.toFunctor.map_id _)))
  map_comp {p q r} a b := Hom.ext (NatTrans.ext (funext fun y ↦ by
    change p.2.toFunctor.map (a.1.natTrans.app y ≫ b.1.natTrans.app y) ≫
        (a.2.natTrans.app (r.1.toFunctor.obj y) ≫ b.2.natTrans.app (r.1.toFunctor.obj y)) =
      (p.2.toFunctor.map (a.1.natTrans.app y) ≫ a.2.natTrans.app (q.1.toFunctor.obj y)) ≫
        (q.2.toFunctor.map (b.1.natTrans.app y) ≫ b.2.natTrans.app (r.1.toFunctor.obj y))
    simp only [Functor.map_comp, Category.assoc, NatTrans.naturality_assoc]))

end MappingGroupoid

set_option linter.checkUnivs false in
/-- A topological groupoid as one object: a groupoid together with its spaces of objects and of
morphisms.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
structure TopologicalGroupoid : Type (max (u + 1) (v + 1)) where
  /-- The object space `X₀`. -/
  carrier : Type u
  [groupoid : Groupoid.{v} carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [topologicalSpaceArrow : TopologicalSpace (Arrow carrier)]
  [isTopologicalGroupoid : IsTopologicalGroupoid carrier]

instance (A : TopologicalGroupoid.{u, v}) : Groupoid.{v} A.carrier := A.groupoid

instance (A : TopologicalGroupoid.{u, v}) : TopologicalSpace A.carrier := A.topologicalSpace

instance (A : TopologicalGroupoid.{u, v}) : TopologicalSpace (Arrow A.carrier) :=
  A.topologicalSpaceArrow

instance (A : TopologicalGroupoid.{u, v}) : IsTopologicalGroupoid A.carrier :=
  A.isTopologicalGroupoid

open MappingGroupoid in
/-- Topological groupoids form a 2-category: the hom-categories are the mapping groupoids
`Map(Y, X)`, 1-morphisms compose as functors, 2-morphisms by whiskering.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
instance TopologicalGroupoid.bicategory : Bicategory TopologicalGroupoid.{u, v} where
  Hom A B := MappingGroupoid A.carrier B.carrier
  id A := MappingGroupoid.id A.carrier
  comp F G := F.comp G
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ β := MappingGroupoid.whiskerLeft F β
  whiskerRight α G := MappingGroupoid.whiskerRight α G
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ := by intros; rfl
  id_whiskerLeft := by
    intros; exact Hom.ext (NatTrans.ext (funext fun _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  comp_whiskerLeft := by
    intros; exact Hom.ext (NatTrans.ext (funext fun _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  id_whiskerRight _ g := Hom.ext (NatTrans.ext (funext fun _ ↦ g.toFunctor.map_id _))
  comp_whiskerRight _ _ i := Hom.ext (NatTrans.ext (funext fun _ ↦ i.toFunctor.map_comp _ _))
  whiskerRight_id := by
    intros; exact Hom.ext (NatTrans.ext (funext fun _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whiskerRight_comp := by
    intros; exact Hom.ext (NatTrans.ext (funext fun _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whisker_assoc := by
    intros; exact Hom.ext (NatTrans.ext (funext fun _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
  whisker_exchange η θ := Hom.ext (NatTrans.ext (funext fun y ↦
    (θ.natTrans.naturality (η.natTrans.app y)).symm))
  pentagon _ _ _ i := Hom.ext (NatTrans.ext (funext fun _ ↦ by
    change CategoryStruct.comp (i.toFunctor.map (𝟙 _)) (CategoryStruct.comp (𝟙 _) (𝟙 _)) =
      CategoryStruct.comp (𝟙 _) (𝟙 _)
    simp only [Functor.map_id, Category.id_comp]))
  triangle _ g := Hom.ext (NatTrans.ext (funext fun _ ↦
    (Category.id_comp _).trans (g.toFunctor.map_id _).symm))

set_option linter.checkUnivs false in
/-- The 2-category `TopGpd` of topological groupoids. Its 1-morphisms are the functors that are
continuous on objects and on morphisms, its 2-morphisms the natural transformations whose
components depend continuously on the object.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid.

See more: gepner-meier-equivariant-tmf p.6
Convention: arbitrary topological spaces are allowed, where the source works with compactly generated weak Hausdorff ones. -/
abbrev TopGpd : Bundled Bicategory.{max u v, max u v, max (u + 1) (v + 1)} :=
  ⟨TopologicalGroupoid.{u, v}, TopologicalGroupoid.bicategory⟩

/-- `TopGpd` is a strict 2-category: composition of continuous functors is strictly unital and
associative, and the unitors and associators are identities.
See more: Gepner–Meier, On equivariant topological modular forms, §2, p. 6, prose, footnote 2.
Catalogue: ht-def-topological-groupoid. -/
instance TopologicalGroupoid.strict : Bicategory.Strict TopologicalGroupoid.{u, v} where
  id_comp f := by change MappingGroupoid _ _ at f; cases f; rfl
  comp_id f := by change MappingGroupoid _ _ at f; cases f; rfl
  assoc f g h := by
    change MappingGroupoid _ _ at f g h; cases f; cases g; cases h; rfl
  leftUnitor_eqToIso f := by change MappingGroupoid _ _ at f; cases f; rfl
  rightUnitor_eqToIso f := by change MappingGroupoid _ _ at f; cases f; rfl
  associator_eqToIso f g h := by
    change MappingGroupoid _ _ at f g h; cases f; cases g; cases h; rfl

/-- `G ⇉ *` for a topological group `G`: the object space is a point.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
@[instance_reducible]
def SingleObj.topologicalSpace (G : Type u) : TopologicalSpace (SingleObj G) := ⊤

attribute [local instance] SingleObj.topologicalSpace

/-- `G ⇉ *` for a topological group `G`: the morphism space is `G`.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
@[instance_reducible]
def SingleObj.topologicalSpaceArrow (G : Type u) [Monoid G] [TopologicalSpace G] :
    TopologicalSpace (Arrow (SingleObj G)) := .induced (fun f ↦ (f.hom : G)) inferInstance

attribute [local instance] SingleObj.topologicalSpaceArrow

/-- A topological group `G` gives the topological groupoid `G ⇉ *`.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
instance SingleObj.isTopologicalGroupoid (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsTopologicalGroupoid (SingleObj G) where
  continuous_left := continuous_top
  continuous_right := continuous_top
  continuous_id := continuous_induced_rng.2 (by
    exact (continuous_const : Continuous fun _ : SingleObj G ↦ (1 : G)))
  continuous_inv := continuous_induced_rng.2 <| by
    have hc : Continuous fun f : Arrow (SingleObj G) ↦ (f.hom : G) := continuous_induced_dom
    exact hc.inv
  continuous_comp := continuous_induced_rng.2 <| by
    have hc : Continuous fun f : Arrow (SingleObj G) ↦ (f.hom : G) := continuous_induced_dom
    refine ((hc.comp (continuous_snd.comp continuous_subtype_val)).mul
      (hc.comp (continuous_fst.comp continuous_subtype_val))).congr fun p ↦ ?_
    obtain ⟨⟨⟨⟨⟩, ⟨⟩, f⟩, ⟨⟨⟩, ⟨⟩, g⟩⟩, h⟩ := p
    simp only [Pi.mul_apply, Function.comp_apply, eqToHom_refl, Category.id_comp,
      SingleObj.comp_as_mul, Arrow.mk_hom]

/-- The objects of `OrbGpd`: compact Lie groups `G` (compact Hausdorff topological groups with
a `C^∞` Lie group structure modelled on some `ℝⁿ`), standing for `G ⇉ *`.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
structure OrbGpd : Type (u + 1) where
  /-- The underlying group. -/
  carrier : Type u
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalGroup : IsTopologicalGroup carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  exists_lieGroup : ∃ (n : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) carrier),
    letI := cs; LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ carrier

attribute [instance] OrbGpd.group OrbGpd.topologicalSpace OrbGpd.isTopologicalGroup
  OrbGpd.compactSpace OrbGpd.t2Space

/-- The hom-groupoid `Map(H ⇉ *, G ⇉ *)` of `OrbGpd`.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
abbrev OrbGpd.Map (H G : OrbGpd.{u}) : Type u :=
  MappingGroupoid (SingleObj H.carrier) (SingleObj G.carrier)

/-- The enriched identity of `OrbGpd` at `G`: the identity of `G ⇉ *`, an object of `Map(G, G)`.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
def OrbGpd.id (G : OrbGpd.{u}) : OrbGpd.Map G G :=
  MappingGroupoid.id (SingleObj G.carrier)

/-- The enriched composition `Map(K, H) × Map(H, G) ⥤ Map(K, G)` of `OrbGpd`: the composition
functor of the mapping groupoids of `TopGpd` (first `K → H`, then `H → G`).
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-orbgpd-the-topological-groupoid-model-for-compact-lie-groups. -/
def OrbGpd.comp (K H G : OrbGpd.{u}) : OrbGpd.Map K H × OrbGpd.Map H G ⥤ OrbGpd.Map K G :=
  MappingGroupoid.compFunctor

/-- The Gepner–Henriques global orbit category `Orb' = ‖OrbGpd‖`; objects: compact Lie groups.
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-gepner-henriques-global-orbit-category. -/
abbrev GepnerHenriquesOrbitCategory : Type (u + 1) := OrbGpd.{u}

/-- The mapping space `Map_{Orb'}(H, G) = ‖Map(H ⇉ *, G ⇉ *)‖` (fat realization).
See more: Gepner–Meier, On equivariant topological modular forms, Definition B.1.
Catalogue: ht-def-gepner-henriques-global-orbit-category. -/
noncomputable def GepnerHenriquesOrbitCategory.mappingSpace
    (H G : GepnerHenriquesOrbitCategory.{u}) : TopCat.{u} :=
  SimplicialObject.fatGeometricRealization.obj (nerveSpace (OrbGpd.Map H G))

/-- Lurie's coset model `Orbit'(G)` of the orbit category, with left cosets: the objects are the
subgroups `H ≤ G` (standing for `G ⧸ H`).
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.9.
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
def CosetOrbitCategory (G : Type u) [Group G] : Type u := Subgroup G

/-- The subgroup `H ≤ G` for which an object of `Orbit'(G)` stands.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.9.
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
def CosetOrbitCategory.subgroup {G : Type u} [Group G] (H : CosetOrbitCategory G) :
    Subgroup G := H

/-- `Orbit'(G)`: a morphism `H ⟶ K` is a coset `uK` fixed by `H` (i.e. `u⁻¹Hu ⊆ K`), `𝟙 H` is the
coset `H`, and `uK : H ⟶ K` followed by `vL : K ⟶ L` is `uvL`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Remark 3.2.9.
Catalogue: ht-con-coset-model-orbit-g-of-the-orbit-category. -/
noncomputable instance CosetOrbitCategory.instCategory {G : Type u} [Group G] :
    Category (CosetOrbitCategory G) where
  Hom H K := {x : G ⧸ K.subgroup // ∀ h ∈ H.subgroup, h • x = x}
  id H := ⟨((1 : G) : G ⧸ H.subgroup), fun h hh ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one]
    exact inv_mem hh⟩
  comp {H K L} x y := ⟨x.1.out • y.1, fun h hh ↦ by
    obtain ⟨k, hk, e⟩ : ∃ k ∈ K.subgroup, h * x.1.out = x.1.out * k := by
      refine ⟨x.1.out⁻¹ * (h * x.1.out), ?_, by group⟩
      have := x.2 h hh
      rw [← QuotientGroup.out_eq' x.1, MulAction.Quotient.smul_mk, smul_eq_mul,
        QuotientGroup.eq] at this
      convert inv_mem this using 1
      group
    rw [smul_smul, e, mul_smul, y.2 k hk]⟩
  id_comp {H K} y := Subtype.ext <| by
    have hc := inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : G) : G ⧸ H.subgroup)))
    rw [mul_one, inv_inv] at hc
    exact y.2 _ hc
  comp_id {H K} x := Subtype.ext <| by
    show x.1.out • ((1 : G) : G ⧸ K.subgroup) = x.1
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  assoc {H K L M} x y z := Subtype.ext <| by
    show (x.1.out • y.1).out • z.1 = x.1.out • y.1.out • z.1
    obtain ⟨l, hl, e⟩ : ∃ l ∈ L.subgroup, (x.1.out • y.1).out = x.1.out * y.1.out * l := by
      refine ⟨(x.1.out * y.1.out)⁻¹ * (x.1.out • y.1).out, QuotientGroup.eq.1 ?_, by group⟩
      rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
        QuotientGroup.out_eq']
    rw [e, mul_smul, mul_smul, z.2 l hl]

end CategoryTheory

/-- A functor `q : D → C` of ∞-categories is a quotient functor if it is essentially surjective
and every morphism `q s → q t` lifts up to homotopy to some `s → t` (`π₀`-surjectivity on
mapping spaces).
See more: Gepner–Meier, On equivariant topological modular forms, Definition A.2.
See more: Simpson, Moduli of representations of the fundamental group I, p. 60, prose.
Catalogue: ht-def-quotient-functor. -/
def SSet.Quasicategory.IsQuotientFunctor {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) : Prop :=
  IsEssentiallySurjective f ∧
    ∀ (s t : X _⦋0⦌) (e : Edge (f.app _ s) (f.app _ t)), ∃ d : Edge s t, (d.map f).Homotopic e
