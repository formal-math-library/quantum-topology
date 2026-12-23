import Canon.Geometry.Manifold.Bordism.Structured.Embedding
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Bordisms with geometric structure

For a fiberwise geometric structure `F`, a simplicial presheaf on `FEmb_d`, the bordisms with
`F`-structure over `(U, ⟨l⟩, m)` form a category internal to simplicial sets with objects the
pairs of a compact bordism and a simplex of `F` on its family, and morphisms the pairs of an
embedding and a simplex of `F` on the family of its target. In degree `k` of its nerve, an
`n`-simplex is a chain of `k` embeddings with an `n`-simplex of `F` on the family of the last
bordism, the structures on the earlier ones being the pullbacks. So the diagonal has as
`n`-simplices the chains of `n` embeddings with an `n`-simplex of `F` on the last family.

## Main definitions

* `Manifold.StructuredSite.upleStructuredBordism`: `F ↦ Bord_{d,uple}^F`
* `Manifold.StructuredSite.structuredBordism`: `F ↦ Bord_d^F`, the part of the chains of
  globular bordisms
-/

open CategoryTheory Limits Opposite Set Simplicial

noncomputable section

namespace Manifold

namespace StructuredSite

variable {S : StructuredSite} {d : ℕ}

namespace CompactBordism

variable {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- The base change of the families of bordisms is natural in the embeddings. -/
theorem baseChange_naturality {A B : CompactBordism S U l m} (φ : A ⟶ B) (g : U' ⟶ U)
    (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    (transformHom g F f φ).map ≫
        FEmb.trivialBaseChange B.bordism.manifold B.bordism.dim_eq g =
      FEmb.trivialBaseChange A.bordism.manifold A.bordism.dim_eq g ≫ φ.map :=
  FEmb.hom_ext (baseTotal_totalMap φ g)
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg _ φ.base_eq.symm)))

variable (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0})

variable (U l m) in
/-- A simplex of degree `n` of the bordisms with structure: a chain of `n` embeddings and an
`n`-simplex of the structure on the family of the last bordism. -/
abbrev StructuredSimplex (n : SimplexCategory) : Type :=
  Σ c : ComposableArrows (CompactBordism S U l m) n.len,
    (F.obj (op (c.obj (Fin.last _)).bordism.family)).obj (op n)

variable {F}

/-- The chain is reindexed and the structure is moved by the operator and pulled back to the
new last bordism. -/
def StructuredSimplex.map {n n' : SimplexCategory} (θ : n' ⟶ n)
    (s : StructuredSimplex U l m F n) : StructuredSimplex U l m F n' :=
  ⟨s.1.whiskerLeft (SimplexCategory.toCat.map θ).toFunctor,
    (F.map (s.1.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))).map.op).app _
      ((F.obj (op (s.1.obj (Fin.last _)).bordism.family)).map θ.op s.2)⟩

/-- The identity operator does nothing. -/
theorem StructuredSimplex.map_id {n : SimplexCategory} (s : StructuredSimplex U l m F n) :
    s.map (𝟙 n) = s := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  have key : ∀ h : Fin.last n.len ⟶ Fin.last n.len,
      (F.map (s.1.map h).map.op).app (op n) s.2 = s.2 := fun h => by
    rw [Subsingleton.elim h (𝟙 _), s.1.map_id]
    change (F.map (𝟙 _)).app _ _ = _
    simp
  change (F.map (s.1.map (homOfLE _)).map.op).app _ ((F.obj _).map (𝟙 n).op s.2) = s.2
  rw [op_id, CategoryTheory.Functor.map_id]
  exact key _

/-- Operators compose. -/
theorem StructuredSimplex.map_comp {n n' n'' : SimplexCategory} (θ : n' ⟶ n) (θ' : n'' ⟶ n')
    (s : StructuredSimplex U l m F n) : s.map (θ' ≫ θ) = (s.map θ).map θ' := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  let a : θ.toOrderHom (θ'.toOrderHom (Fin.last _)) ≤ θ.toOrderHom (Fin.last _) :=
    θ.toOrderHom.monotone (Fin.le_last _)
  let b : θ.toOrderHom (Fin.last _) ≤ Fin.last _ := Fin.le_last _
  change (F.map (s.1.map (homOfLE (a.trans b))).map.op).app _ ((F.obj _).map (θ' ≫ θ).op s.2) =
    (F.map (s.1.map (homOfLE a)).map.op).app _ ((F.obj _).map θ'.op
      ((F.map (s.1.map (homOfLE b)).map.op).app _ ((F.obj _).map θ.op s.2)))
  rw [show (s.1.map (homOfLE (a.trans b))).map =
      (s.1.map (homOfLE a)).map ≫ (s.1.map (homOfLE b)).map from
    congrArg Hom.map (s.1.map_comp (homOfLE a) (homOfLE b))]
  simp only [op_comp, Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact congrArg _ (NatTrans.naturality_apply (F.map (s.1.map (homOfLE b)).map.op) θ'.op _)

variable (U l m F) in
/-- The simplicial set of bordisms with structure: the diagonal of the nerve of the internal
category. -/
def structuredSimplices : SSet.{0} where
  obj n := StructuredSimplex U l m F n.unop
  map θ := ↾StructuredSimplex.map θ.unop
  map_id _ := ConcreteCategory.hom_ext _ _ StructuredSimplex.map_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ (StructuredSimplex.map_comp θ.unop θ'.unop)

/-- A change of base, labels and multisimplices on one simplex: the bordisms are carried along and
the structure is pulled back along the base change of the last family. -/
def StructuredSimplex.transform (g : U' ⟶ U) (φ : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    {n : SimplexCategory} (s : StructuredSimplex U l m F n) : StructuredSimplex U' l' m' F n :=
  ⟨s.1 ⋙ transformFunctor g φ f,
    (F.map (FEmb.trivialBaseChange (s.1.obj (Fin.last _)).bordism.manifold
      (s.1.obj (Fin.last _)).bordism.dim_eq g).op).app _ s.2⟩

/-- Changes of base, labels and multisimplices commute with the simplicial operators. -/
theorem StructuredSimplex.transform_map (g : U' ⟶ U) (φ : FinPointed.of l ⟶ FinPointed.of l')
    (f : m' ⟶ m) {n n' : SimplexCategory} (θ : n' ⟶ n) (s : StructuredSimplex U l m F n) :
    (s.map θ).transform g φ f = (s.transform g φ f).map θ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  let φ' := s.1.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))
  change (F.map (FEmb.trivialBaseChange _ _ g).op).app (op n') ((F.map φ'.map.op).app (op n')
      ((F.obj _).map θ.op s.2)) =
    (F.map (transformHom g φ f φ').map.op).app (op n') ((F.obj _).map θ.op
      ((F.map (FEmb.trivialBaseChange _ _ g).op).app (op n) s.2))
  rw [← NatTrans.naturality_apply (F.map (FEmb.trivialBaseChange _ _ g).op) θ.op]
  have e := congrArg (fun k => (F.map k.op).app (op n'))
    (baseChange_naturality φ' g φ f)
  simp only [op_comp, Functor.map_comp, NatTrans.comp_app] at e
  exact (ConcreteCategory.congr_hom e _).symm

variable (F) in
/-- A change of base, labels and multisimplices on structured simplices. -/
def structuredTransform (g : U' ⟶ U) (φ : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    structuredSimplices U l m F ⟶ structuredSimplices U' l' m' F where
  app n := ↾fun s => StructuredSimplex.transform g φ f s
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    StructuredSimplex.transform_map g φ f θ.unop s

/-- The change by identities is the identity. -/
theorem structuredTransform_id (U : S.StCart) (l : ℕ) (m : Multisimplex d)
    (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    structuredTransform F (𝟙 U) (𝟙 (FinPointed.of l)) (𝟙 m) = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine Sigma.ext ((congrArg (s.1 ⋙ ·) (transformFunctor_id U l m)).trans (Functor.comp_id _))
    (heq_of_eq ?_)
  change (F.map (FEmb.trivialBaseChange _ _ (𝟙 U)).op).app n s.2 = s.2
  rw [show FEmb.trivialBaseChange (s.1.obj (Fin.last _)).bordism.manifold
    (s.1.obj (Fin.last _)).bordism.dim_eq (𝟙 U) = 𝟙 _ from FEmb.hom_ext prod.map_id_id rfl]
  simp

/-- Successive changes compose. -/
theorem structuredTransform_comp {U'' : S.StCart} {l'' : ℕ} {m'' : Multisimplex d}
    (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (g : U' ⟶ U) (g' : U'' ⟶ U')
    (φ : FinPointed.of l ⟶ FinPointed.of l') (φ' : FinPointed.of l' ⟶ FinPointed.of l'')
    (f : m' ⟶ m) (f' : m'' ⟶ m') :
    structuredTransform F (g' ≫ g) (φ ≫ φ') (f' ≫ f) =
      structuredTransform F g φ f ≫ structuredTransform F g' φ' f' := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine Sigma.ext (congrArg (s.1 ⋙ ·) (transformFunctor_comp g g' φ φ' f f')) (heq_of_eq ?_)
  change (F.map (FEmb.trivialBaseChange _ _ (g' ≫ g)).op).app n s.2 =
    (F.map (FEmb.trivialBaseChange _ _ g').op).app n
      ((F.map (FEmb.trivialBaseChange _ _ g).op).app n s.2)
  rw [show FEmb.trivialBaseChange (s.1.obj (Fin.last _)).bordism.manifold
    (s.1.obj (Fin.last _)).bordism.dim_eq (g' ≫ g) =
      FEmb.trivialBaseChange _ (s.1.obj (Fin.last _)).bordism.dim_eq g' ≫
        FEmb.trivialBaseChange _ (s.1.obj (Fin.last _)).bordism.dim_eq g from
    FEmb.hom_ext (prod.map_id_comp _ _) rfl]
  simp

/-- A map of structures acts on the structure of a simplex and keeps its chain. -/
def StructuredSimplex.mapStructure {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G)
    {n : SimplexCategory} (s : StructuredSimplex U l m F n) : StructuredSimplex U l m G n :=
  ⟨s.1, (α.app _).app _ s.2⟩

/-- Maps of structures commute with the simplicial operators. -/
theorem StructuredSimplex.mapStructure_map {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G)
    {n n' : SimplexCategory} (θ : n' ⟶ n) (s : StructuredSimplex U l m F n) :
    (s.map θ).mapStructure α = (s.mapStructure α).map θ := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  let c' := s.1.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last _))))
  change (α.app _).app (op n') ((F.map c'.map.op).app (op n') ((F.obj _).map θ.op s.2)) =
    (G.map c'.map.op).app (op n') ((G.obj _).map θ.op ((α.app _).app (op n) s.2))
  rw [← NatTrans.naturality_apply (α.app _) θ.op]
  exact ConcreteCategory.congr_hom
    (congrFun (congrArg NatTrans.app (α.naturality c'.map.op)) (op n')) _

/-- A map of structures acts on the structures of the simplices. -/
def structuredMap {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G) (U : S.StCart) (l : ℕ)
    (m : Multisimplex d) : structuredSimplices U l m F ⟶ structuredSimplices U l m G where
  app n := ↾fun s => StructuredSimplex.mapStructure α s
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s =>
    StructuredSimplex.mapStructure_map α θ.unop s

/-- Maps of structures commute with changes of base, labels and multisimplices. -/
theorem structuredMap_naturality {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G) (g : U' ⟶ U)
    (φ : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    structuredTransform F g φ f ≫ structuredMap α U' l' m' =
      structuredMap α U l m ≫ structuredTransform G g φ f := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  change (⟨s.1 ⋙ transformFunctor g φ f, _⟩ : StructuredSimplex U' l' m' G n.unop) =
    ⟨s.1 ⋙ transformFunctor g φ f, _⟩
  exact Sigma.ext rfl (heq_of_eq
    (ConcreteCategory.congr_hom (congrFun (congrArg NatTrans.app (α.naturality _)) n) s.2))

/-- The simplices all whose bordisms are globular. -/
def globularSimplices (U : S.StCart) (l : ℕ) (m : Multisimplex d)
    (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) : (structuredSimplices U l m F).Subcomplex where
  obj _ := {s | ∀ i, (s.1.obj i).bordism.grid.IsGlobular}
  map _ _ hs i := hs _

/-- Changes of base, labels and multisimplices preserve the simplices of globular bordisms. -/
theorem structuredTransform_globular (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (g : U' ⟶ U)
    (φ : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) {n} {s}
    (hs : s ∈ (globularSimplices U l m F).obj n) :
    (structuredTransform F g φ f).app n s ∈ (globularSimplices U' l' m' F).obj n :=
  fun i => ((hs i).comap (FEmb.trivialBaseChange _ (s.1.obj i).bordism.dim_eq g)).reindex f

end CompactBordism

variable (S d) in
/-- The `d`-uple bordism category with geometric structure, as a functor of the structure: it
sends a simplicial presheaf `F` on `FEmb_d` to the simplicial presheaf whose value at
`(U, ⟨l⟩, m)` is the diagonal of the nerve of the category internal to simplicial sets formed by
compact bordisms, embeddings and simplices of `F` on their families. An `n`-simplex of it is a
chain of `n` embeddings with an `n`-simplex of `F` on the family of the last bordism. A map of
bases pulls bordisms, embeddings and structures back.

See more: grady-pavlov-extended-field-theories-local p.30 -/
def upleStructuredBordism : ((S.FEmb d)ᵒᵖ ⥤ SSet.{0}) ⥤ (BordismIndex S d ⥤ SSet.{0}) where
  obj F :=
    { obj := fun x => CompactBordism.structuredSimplices x.1.1.unop x.1.2 x.2.unop F
      map := fun φ => CompactBordism.structuredTransform F φ.1.1.unop φ.1.2 φ.2.unop
      map_id := fun _ => CompactBordism.structuredTransform_id _ _ _ F
      map_comp := fun φ ψ => CompactBordism.structuredTransform_comp F φ.1.1.unop ψ.1.1.unop
        φ.1.2 ψ.1.2 φ.2.unop ψ.2.unop }
  map α :=
    { app := fun x => CompactBordism.structuredMap α x.1.1.unop x.1.2 x.2.unop
      naturality := fun _ _ φ =>
        CompactBordism.structuredMap_naturality α φ.1.1.unop φ.1.2 φ.2.unop }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (S d) in
/-- The bordism category with geometric structure `Bord_d^F`, as a functor of `F`: the part of
`Bord_{d,uple}^F` of the chains of bordisms with globular grid, the diagonal of the nerve of the
internal category built on compact globular bordisms.

See more: grady-pavlov-extended-field-theories-local p.30 -/
def structuredBordism : ((S.FEmb d)ᵒᵖ ⥤ SSet.{0}) ⥤ (BordismIndex S d ⥤ SSet.{0}) where
  obj F :=
    { obj := fun x => (CompactBordism.globularSimplices x.1.1.unop x.1.2 x.2.unop F).toSSet
      map := fun φ =>
        { app := fun n => ↾fun s => ⟨(CompactBordism.structuredTransform F φ.1.1.unop φ.1.2 φ.2.unop).app n s.1,
            CompactBordism.structuredTransform_globular F _ _ _ s.2⟩
          naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
            (NatTrans.naturality_apply
              (CompactBordism.structuredTransform F φ.1.1.unop φ.1.2 φ.2.unop) θ s.1) }
      map_id := fun x => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s =>
        Subtype.ext (ConcreteCategory.congr_hom (congrFun (congrArg NatTrans.app
          (CompactBordism.structuredTransform_id x.1.1.unop x.1.2 x.2.unop F)) n) s.1))
      map_comp := fun φ ψ => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s =>
        Subtype.ext (ConcreteCategory.congr_hom (congrFun (congrArg NatTrans.app
          (CompactBordism.structuredTransform_comp F φ.1.1.unop ψ.1.1.unop φ.1.2 ψ.1.2 φ.2.unop
            ψ.2.unop)) n) s.1)) }
  map α :=
    { app := fun x =>
        { app := fun n => ↾fun s =>
            ⟨(CompactBordism.structuredMap α x.1.1.unop x.1.2 x.2.unop).app n s.1, fun i => s.2 i⟩
          naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext
            (NatTrans.naturality_apply
              (CompactBordism.structuredMap α x.1.1.unop x.1.2 x.2.unop) θ s.1) }
      naturality := fun x y φ => NatTrans.ext (funext fun n =>
        ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (ConcreteCategory.congr_hom
          (congrFun (congrArg NatTrans.app (CompactBordism.structuredMap_naturality α φ.1.1.unop
            φ.1.2 φ.2.unop)) n) s.1)) }
  map_id _ := rfl
  map_comp _ _ := rfl

end StructuredSite

end Manifold

end
