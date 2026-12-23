import Canon.Geometry.Manifold.Bordism.Local.Basic
import Canon.Geometry.Manifold.Bordism.Structured.Embedding

/-!
# Embedded bordisms

For a family `p : W → U` of `FEmb_d` the embedded bordisms over a structured cartesian space `V`,
with labels in `⟨l⟩` and of multisimplicial degree `m`, are the germs along their cores of compact
globular bordisms whose family over `V` is embedded in `p`. They form a presheaf of sets on
`StCart × Γ × Δ^{×d}`, functorial in `p`.

## Main definitions

* `StructuredManifoldSite.EmbeddedBordism`: the classes of embedded bordisms.
* `StructuredManifoldSite.embeddedBordisms`: the functor `p ↦ E_d^p` of Definition 5.2.1 of
  Grady–Pavlov, *Extended field theories are local*.
-/

open CategoryTheory Limits Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

/-- A morphism of `FEmb_d` in the other presentation of the site. -/
abbrev toFamilyHom {p q : S.FEmb d} (φ : p ⟶ q) : toFamily p.obj ⟶ toFamily q.obj where
  total := φ.hom.hom.left
  base := φ.hom.hom.right
  isFiberwiseOpenEmbedding := (openEmbeddingSquare_iff_toStructuredSite _).1 φ.property

namespace EmbeddedBordism

open Manifold StructuredSite

variable {p q : S.FEmb d} {U U' : S.toStructuredSite.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- A representative of an embedded bordism: a compact globular bordism over `U` and a morphism
of `FEmb_d` from its family to `p`, that is a map of `U` to the base of `p` and an open embedding
of the family into the base change of `p` along it. -/
@[ext]
structure Rep (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ) (m : Multisimplex d) :
    Type where
  /-- The bordism. -/
  bordism : CompactBordism S.toStructuredSite U l m
  isGlobular : bordism.bordism.grid.IsGlobular
  /-- The embedding into `p`. -/
  hom : bordism.bordism.family ⟶ toFamily p.obj

/-- Two representatives are related when some compact bordism maps by cut-respecting embeddings
to both, reaching both cores, with one and the same composite to `p`. -/
def Rep.Rel (a b : Rep p U l m) : Prop :=
  ∃ (c : CompactBordism S.toStructuredSite U l m) (φ : c ⟶ a.bordism) (ψ : c ⟶ b.bordism),
    φ.map ≫ a.hom = ψ.map ≫ b.hom

/-- A representative carried along a change of base, labels and multisimplices. -/
def Rep.transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (a : Rep p U l m) : Rep p U' l' m' where
  bordism := a.bordism.transform g F f
  isGlobular :=
    (a.isGlobular.comap (FEmb.trivialBaseChange _ a.bordism.bordism.dim_eq g)).reindex f
  hom := FEmb.trivialBaseChange a.bordism.bordism.manifold a.bordism.bordism.dim_eq g ≫ a.hom

/-- A representative in `p` pushed forward along `φ : p ⟶ q`. -/
def Rep.pushforward (φ : p ⟶ q) (a : Rep p U l m) : Rep q U l m where
  bordism := a.bordism
  isGlobular := a.isGlobular
  hom := a.hom ≫ toFamilyHom φ

/-- Related representatives stay related after a change of base, labels and multisimplices. -/
theorem Rep.Rel.transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    {a b : Rep p U l m} (h : a.Rel b) : (a.transform g F f).Rel (b.transform g F f) := by
  obtain ⟨c, φ, ψ, e⟩ := h
  refine ⟨c.transform g F f, CompactBordism.transformHom g F f φ,
    CompactBordism.transformHom g F f ψ, ?_⟩
  have key : ∀ {x y : CompactBordism S.toStructuredSite U l m} (χ : x ⟶ y),
      (CompactBordism.transformHom g F f χ).map ≫
          FEmb.trivialBaseChange y.bordism.manifold y.bordism.dim_eq g =
        FEmb.trivialBaseChange x.bordism.manifold x.bordism.dim_eq g ≫ χ.map := fun χ =>
    FEmb.hom_ext (CompactBordism.baseTotal_totalMap χ g)
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg _ χ.base_eq.symm)))
  calc (CompactBordism.transformHom g F f φ).map ≫
        FEmb.trivialBaseChange a.bordism.bordism.manifold a.bordism.bordism.dim_eq g ≫ a.hom
      = (FEmb.trivialBaseChange c.bordism.manifold c.bordism.dim_eq g ≫ φ.map) ≫ a.hom := by
        rw [← key φ, Category.assoc]
    _ = (FEmb.trivialBaseChange c.bordism.manifold c.bordism.dim_eq g ≫ ψ.map) ≫ b.hom := by
        rw [Category.assoc, Category.assoc, e]
    _ = (CompactBordism.transformHom g F f ψ).map ≫
        FEmb.trivialBaseChange b.bordism.bordism.manifold b.bordism.bordism.dim_eq g ≫ b.hom := by
        rw [← key ψ, Category.assoc]

/-- Related representatives stay related after pushing forward. -/
theorem Rep.Rel.pushforward (φ : p ⟶ q) {a b : Rep p U l m} (h : a.Rel b) :
    (a.pushforward φ).Rel (b.pushforward φ) := by
  obtain ⟨c, φ', ψ', e⟩ := h
  exact ⟨c, φ', ψ', (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toFamilyHom φ) e).trans
    (Category.assoc _ _ _))⟩

/-- The identity change does nothing. -/
theorem Rep.transform_id (a : Rep p U l m) : a.transform (𝟙 U) (𝟙 _) (𝟙 m) = a := by
  refine Rep.ext (CompactBordism.ext (Bordism.transform_id a.bordism.bordism)) (heq_of_eq ?_)
  change FEmb.trivialBaseChange _ _ (𝟙 U) ≫ a.hom = a.hom
  rw [show FEmb.trivialBaseChange (S := S.toStructuredSite) a.bordism.bordism.manifold
    a.bordism.bordism.dim_eq (𝟙 U) = 𝟙 _ from FEmb.hom_ext prod.map_id_id rfl, Category.id_comp]

/-- Successive changes compose. -/
theorem Rep.transform_comp {U'' : S.toStructuredSite.StCart} {l'' : ℕ} {m'' : Multisimplex d}
    (g : U' ⟶ U) (g' : U'' ⟶ U') (F : FinPointed.of l ⟶ FinPointed.of l')
    (F' : FinPointed.of l' ⟶ FinPointed.of l'') (f : m' ⟶ m) (f' : m'' ⟶ m') (a : Rep p U l m) :
    a.transform (g' ≫ g) (F ≫ F') (f' ≫ f) = (a.transform g F f).transform g' F' f' := by
  refine Rep.ext (CompactBordism.ext (Bordism.transform_comp g g' F F' f f' a.bordism.bordism))
    (heq_of_eq ?_)
  change FEmb.trivialBaseChange _ _ (g' ≫ g) ≫ a.hom =
    FEmb.trivialBaseChange _ _ g' ≫ FEmb.trivialBaseChange _ _ g ≫ a.hom
  rw [show FEmb.trivialBaseChange (S := S.toStructuredSite) a.bordism.bordism.manifold
      a.bordism.bordism.dim_eq (g' ≫ g) =
    FEmb.trivialBaseChange _ a.bordism.bordism.dim_eq g' ≫
      FEmb.trivialBaseChange _ a.bordism.bordism.dim_eq g from
    FEmb.hom_ext (prod.map_id_comp _ _) rfl, Category.assoc]

end EmbeddedBordism

open EmbeddedBordism

/-- The embedded bordisms in `p` over `U`, with labels in `⟨l⟩` and of degree `m`: compact globular
bordisms embedded in the base change of `p`, up to restriction to a neighbourhood of the core.

See more: grady-pavlov-extended-field-theories-local p.37
Convention: the bundle `N → V` is taken trivial, `N ≅ ι M × V`, as bundles over the cartesian spaces `V` used here are; the relation is the equivalence relation that common restrictions generate. -/
def EmbeddedBordism (p : S.FEmb d) (U : S.toStructuredSite.StCart) (l : ℕ) (m : Multisimplex d) :
    Type :=
  Quot (Rep.Rel (p := p) (U := U) (l := l) (m := m))

/-- The embedded bordism of a representative. -/
def EmbeddedBordism.mk {p : S.FEmb d} {U : S.toStructuredSite.StCart} {l : ℕ}
    {m : Multisimplex d} (a : Rep p U l m) : EmbeddedBordism p U l m :=
  Quot.mk _ a

variable (S d) in
/-- The embedded bordisms over every index `(U, ⟨l⟩, m)`: they are pulled back along maps of
bases, relabelled along pointed maps and reindexed along maps of multisimplices, and pushed
forward along the morphisms of `FEmb_d`. -/
def embeddedBordismPresheaf :
    S.FEmb d ⥤ (Manifold.StructuredSite.BordismIndex S.toStructuredSite d ⥤ Type) where
  obj p :=
    { obj := fun x => EmbeddedBordism p x.1.1.unop x.1.2 x.2.unop
      map := fun φ => ↾Quot.map (Rep.transform φ.1.1.unop φ.1.2 φ.2.unop)
        fun _ _ h => h.transform _ _ _
      map_id := fun x => ConcreteCategory.hom_ext _ _ fun e => by
        induction e using Quot.ind with | _ a => ?_
        exact congrArg (Quot.mk _) a.transform_id
      map_comp := fun φ ψ => ConcreteCategory.hom_ext _ _ fun e => by
        induction e using Quot.ind with | _ a => ?_
        exact congrArg (Quot.mk _) (a.transform_comp φ.1.1.unop ψ.1.1.unop φ.1.2 ψ.1.2 φ.2.unop
          ψ.2.unop) }
  map φ :=
    { app := fun _ => ↾Quot.map (Rep.pushforward φ) fun _ _ h => h.pushforward φ
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun e => by
        induction e using Quot.ind with | _ a => ?_
        exact congrArg (Quot.mk _) (Rep.ext rfl (heq_of_eq (Category.assoc _ _ _))) }
  map_id p := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun e => by
    induction e using Quot.ind with | _ a => ?_
    exact congrArg (Quot.mk _) (Rep.ext rfl (heq_of_eq (Category.comp_id _))))
  map_comp φ ψ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun e => by
    induction e using Quot.ind with | _ a => ?_
    exact congrArg (Quot.mk _) (Rep.ext rfl
      (heq_of_eq (Category.assoc a.hom (toFamilyHom φ) (toFamilyHom ψ)).symm)))

variable (S d) in
/-- The category of embedded bordisms `E_d : FEmb_d → C∞Cat⊗_{∞,d}`: it sends `p : W → U` to the
simplicial presheaf on `StCart × Γ × Δ^{×d}` whose value at `(V, ⟨l⟩, m)` is the discrete simplicial
set of embedded bordisms in `p` over `V`.

See more: grady-pavlov-extended-field-theories-local p.37 -/
def embeddedBordisms :
    S.FEmb d ⥤ (Manifold.StructuredSite.BordismIndex S.toStructuredSite d ⥤ SSet.{0}) :=
  embeddedBordismPresheaf S d ⋙
    (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

namespace CartesianEmbedding

/-- The image of a cartesian space under `j` is a structured cartesian space. -/
theorem cartesian_obj (j : S.CartesianEmbedding) (L : CartesianSpace) : S.cartesian (j.obj L) :=
  let ⟨e⟩ := L.diffeomorphic
  ⟨L.dim, ⟨(j.diffeo L).trans e⟩⟩

/-- `j` as a functor to structured cartesian spaces. -/
abbrev toStCart (j : S.CartesianEmbedding) : CartesianSpace ⥤ S.toStructuredSite.StCart :=
  S.toStructuredSite.cartesian.lift j.toFunctor j.cartesian_obj

variable (d) in
/-- The index `(V, ⟨l⟩, m)` of `C∞Cat⊗_{∞,d}` as an index of bordism presheaves, by `j`. -/
abbrev bordismIndex (j : S.CartesianEmbedding) : SmoothMultisimplicialIndex (Fin d) ⥤
    Manifold.StructuredSite.BordismIndex S.toStructuredSite d :=
  (j.toStCart.op.prod (𝟭 FinPointed)).prod (𝟭 (Multisimplex d)ᵒᵖ)

variable (d) in
/-- The functor `E_d` with its presheaves restricted along `j : Cart → StCart`. -/
abbrev embeddedBordisms (j : S.CartesianEmbedding) :
    S.FEmb d ⥤ SmoothMultisimplicialPresheaf (Fin d) :=
  StructuredManifoldSite.embeddedBordisms S d ⋙
    (Functor.whiskeringLeft _ _ _).obj (j.bordismIndex d)

end CartesianEmbedding

end StructuredManifoldSite

end
