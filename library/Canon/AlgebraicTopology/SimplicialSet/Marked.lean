import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Canon.CategoryTheory.Limits.Weighted.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

/-- A *marked simplicial set*: a simplicial set together with a set of marked edges that
contains the degenerate ones.
See more: Groth, A short course on ∞-categories, Perspective 2.9.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
See more: Lurie, Higher Algebra, p. 188, prose (recollection from HTT §3.1).
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-def-marked-simplicial-set. -/
structure Marked where
  /-- The underlying simplicial set. -/
  toSSet : SSet.{u}
  /-- The marked edges. -/
  marked : Set (toSSet _⦋1⦌)
  degenerate_subset : toSSet.degenerate 1 ⊆ marked

namespace Marked

/-- A map of marked simplicial sets: a simplicial map carrying marked edges to marked edges.
See more: Groth, A short course on ∞-categories, Perspective 2.9.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
See more: Lurie, Higher Algebra, p. 188, prose (recollection from HTT §3.1).
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-def-marked-simplicial-set. -/
@[ext]
structure Hom (X Y : Marked.{u}) where
  /-- The underlying simplicial map. -/
  hom : X.toSSet ⟶ Y.toSSet
  map_marked : ∀ e ∈ X.marked, hom.app _ e ∈ Y.marked

/-- The category `sSet⁺` of marked simplicial sets.
See more: Groth, A short course on ∞-categories, Perspective 2.9.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
See more: Lurie, Higher Algebra, p. 188, prose (recollection from HTT §3.1).
See more: Lurie, Higher Algebra, §2.1.4, p. 188, prose.
Catalogue: ht-def-marked-simplicial-set. -/
instance : Category Marked.{u} where
  Hom := Hom
  id X := ⟨𝟙 X.toSSet, fun _ h ↦ h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun e h ↦ g.map_marked _ (f.map_marked e h)⟩

/-- The forgetful functor `(−)₀ : sSet⁺ ⥤ sSet` to the underlying simplicial set.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 3.1.0.1 and the paragraph after
it.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def forget : Marked.{u} ⥤ SSet.{u} := { obj := toSSet, map := Hom.hom }

/-- The minimal marking `X♭`: only the degenerate edges are marked.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 3.1.0.1 and the paragraph after
it.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def flat (X : SSet.{u}) : Marked.{u} := ⟨X, X.degenerate 1, subset_rfl⟩

/-- The maximal marking `X♯`: every edge is marked.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.2.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 3.1.0.1 and the paragraph after
it.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 2.3.2;
Lurie, Higher Topos Theory, arXiv:math/0608040; Lurie, Higher Algebra.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def sharp (X : SSet.{u}) : Marked.{u} := ⟨X, Set.univ, Set.subset_univ _⟩

/-- `(−)♭ : sSet ⥤ sSet⁺`, left adjoint to the forgetful functor, for edge markings. Riehl–Verity's
`(−)♭`, marking in every positive dimension, is `SSet.Stratified.minimalFunctor`.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801; Riehl, Verity, The 2-category theory
of quasi-categories, arXiv:1306.5144, Definition 2.3.2; Riehl, Verity, Cartesian exponentiation and
monadicity, arXiv:2101.09853.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def flatFunctor : SSet.{u} ⥤ Marked.{u} where
  obj := flat
  map f := ⟨f, fun _ h ↦ degenerate_app_apply h f⟩

/-- `(−)♯ : sSet ⥤ sSet⁺`, right adjoint to the forgetful functor, for edge markings: every edge
is marked. Riehl–Verity's `(−)♯`, with all simplices marked, is
`SSet.Stratified.maximalFunctor`.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801; Riehl, Verity, The 2-category theory
of quasi-categories, arXiv:1306.5144, Definition 2.3.2; Riehl, Verity, Cartesian exponentiation and
monadicity, arXiv:2101.09853.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def sharpFunctor : SSet.{u} ⥤ Marked.{u} where
  obj := sharp
  map f := ⟨f, fun _ _ ↦ trivial⟩

/-- The core of `X`, right adjoint to `(−)♯`: the simplices all of whose edges are marked.
Edge markings only: Riehl's ι(X, Xe), the full simplicial subset spanned by the marked edges.
Riehl–Verity's core (D.1.2), the marked simplices whose faces are also marked, is
SSet.Stratified.coreFunctor.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168,
§4.1.2; Riehl, Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def core (X : Marked.{u}) : X.toSSet.Subcomplex where
  obj n := {x | ∀ f : ⦋1⦌ ⟶ n.unop, X.toSSet.map f.op x ∈ X.marked}
  map g x hx := by
    intro f
    simpa only [op_unop, op_comp, Quiver.Hom.op_unop, Functor.map_comp, comp_apply]
      using hx (f ≫ g.unop)

/-- The core functor `sSet⁺ ⥤ sSet`, right adjoint to `(−)♯`: a map restricts to the cores. It
takes `X` to `core X`, defined by edge markings only (`ι(X, Xe)` in Riehl).
Riehl–Verity's core, on the simplices all of whose faces are marked, is
`SSet.Stratified.coreFunctor`.
Original citation: Riehl, Categorical Homotopy Theory, §17.4.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168,
§4.1.2; Riehl, Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-def-flat-and-sharp-markings-of-a-simplicial-set. -/
def coreFunctor : Marked.{u} ⥤ SSet.{u} where
  obj X := X.core
  map {X _} f := Subcomplex.lift (X.core.ι ≫ f.hom) <| by
    rintro _ _ ⟨x, rfl⟩ g
    exact NatTrans.naturality_apply f.hom g.op x.1 ▸ f.map_marked _ (x.2 g)

/-- The product `X × Y` of marked simplicial sets: an edge is marked iff both components are.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.3.4.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
def prod (X Y : Marked.{u}) : Marked.{u} where
  toSSet := X.toSSet ⊗ Y.toSSet
  marked := {e | e.1 ∈ X.marked ∧ e.2 ∈ Y.marked}
  degenerate_subset _ h := ⟨X.degenerate_subset (degenerate_app_apply h (fst _ _)),
    Y.degenerate_subset (degenerate_app_apply h (snd _ _))⟩

/-- The functor `X × − : sSet⁺ ⥤ sSet⁺`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.3.4.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
def prodLeft (X : Marked.{u}) : Marked.{u} ⥤ Marked.{u} where
  obj A := prod X A
  map f := ⟨X.toSSet ◁ f.hom, fun _ h ↦ ⟨h.1, f.map_marked _ h.2⟩⟩
  map_id _ := Hom.ext (MonoidalCategory.whiskerLeft_id _ _)
  map_comp _ _ := Hom.ext (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The internal hom `Map(X, Y)`: its `n`-simplices are the maps `X × (Δⁿ)♭ ⟶ Y`, and an edge
`α : X × (Δ¹)♭ ⟶ Y` is marked iff it is a map `X × (Δ¹)♯ ⟶ Y`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.3.4.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
def map (X Y : Marked.{u}) : Marked.{u} where
  toSSet := (stdSimplex ⋙ flatFunctor ⋙ prodLeft X).op ⋙ yoneda.obj Y
  marked := {α | ∀ e : (X.toSSet ⊗ Δ[1]) _⦋1⦌, e.1 ∈ X.marked →
    (Hom.hom (X := prod X (flat Δ[1])) α).app _ e ∈ Y.marked}
  degenerate_subset := by
    rintro _ ⟨m, hm, f, β, rfl⟩ e he
    obtain rfl : m = 0 := by lia
    exact Hom.map_marked β _ ⟨he, Set.eq_univ_iff_forall.1
      ((Δ[0] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (0 + 1) 1) _⟩

/-- `Map♯(X, Y) = core Map(X, Y)`: the maps `X × Δⁿ ⟶ Y` all of whose edges are marked.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040; Riehl, Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144, Recall 2.3.4.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
def mapSharp (X Y : Marked.{u}) : SSet.{u} := ((map X Y).core : SSet.{u})

/-- `Map(−, −) : sSet⁺ᵒᵖ ⥤ sSet⁺ ⥤ sSet⁺`, acting by precomposition with `f × (Δⁿ)♭` in the first
variable and by postcomposition in the second; `mapFunctor.obj (op X)` is right adjoint to `X × −`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.3.4.
Catalogue: ht-con-the-internal-hom-map-x-y-in-sset-and-its-underlying-marked-s. -/
def mapFunctor : Marked.{u}ᵒᵖ ⥤ Marked.{u} ⥤ Marked.{u} where
  obj X :=
    { obj := map X.unop
      map g := ⟨Functor.whiskerLeft _ (yoneda.map g), fun _ h e he ↦ g.map_marked _ (h e he)⟩ }
  map {X X'} f :=
    { app Y := ⟨Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft (stdSimplex ⋙ flatFunctor)
        (show prodLeft X'.unop ⟶ prodLeft X.unop from
          { app _ := ⟨f.unop.hom ▷ _, fun _ h ↦ ⟨f.unop.map_marked _ h.1, h.2⟩⟩
            naturality _ _ g := Hom.ext (whisker_exchange f.unop.hom g.hom) }))) (yoneda.obj Y),
        fun _ h e he ↦ h (f.unop.hom.app _ e.1, e.2) (f.unop.map_marked _ he)⟩ }

/-- A homotopy `f ≃ g` for the sharp enrichment: a map `X × (Δ¹)♯ ⟶ Y` restricting to `f`, `g`.
Original citation: Riehl, Categorical Homotopy Theory, Remark 17.4.3.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Catalogue: ht-def-simplicial-homotopy-in-sset-for-the-preferred-sharp-enrichme. -/
structure Homotopy {X Y : Marked.{u}} (f g : X ⟶ Y) where
  /-- The homotopy `X × (Δ¹)♯ ⟶ Y`. -/
  h : prod X (sharp Δ[1]) ⟶ Y
  h₀ : ι₀ ≫ h.hom = f.hom
  h₁ : ι₁ ≫ h.hom = g.hom

end Marked

/-- `Δ⁺`, the category obtained from `Δ` by freely adjoining an object `e` through which
`s⁰` factors: the full subcategory of `sSet⁺` on `(Δⁿ)♭` (`some ⦋n⦌`) and `(Δ¹)♯` (`none`).
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
abbrev MarkedSimplexCategory : Type := InducedCategory Marked.{u} fun o : Option SimplexCategory ↦
  o.elim (Marked.sharp Δ[1]) fun n ↦ Marked.flat (stdSimplex.obj n)

namespace MarkedSimplexCategory

/-- The object `[n]` of `Δ⁺`, represented by `(Δⁿ)♭`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
def mk (n : ℕ) : MarkedSimplexCategory.{u} := some ⦋n⦌

/-- The adjoined object `e` of `Δ⁺`, represented by `(Δ¹)♯`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
def e : MarkedSimplexCategory.{u} := none

/-- The map `[1] ⟶ e` of `Δ⁺`: the identity of `Δ¹`, as a map `(Δ¹)♭ ⟶ (Δ¹)♯`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
def toE : mk.{u} 1 ⟶ e := InducedCategory.homMk ⟨𝟙 _, fun _ _ ↦ trivial⟩

/-- The map `e ⟶ [0]` of `Δ⁺`: `s⁰ : (Δ¹)♯ ⟶ (Δ⁰)♭`, so that `[1] ⟶ e ⟶ [0]` is `s⁰`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
def fromE : e.{u} ⟶ mk 0 := InducedCategory.homMk ⟨stdSimplex.map (SimplexCategory.σ 0),
  fun _ _ ↦ Marked.degenerate_subset _ <| Set.eq_univ_iff_forall.1
    ((Δ[0] : SSet.{u}).degenerate_eq_univ_of_hasDimensionLT (0 + 1) 1) _⟩

end MarkedSimplexCategory

/-- The embedding of `sSet⁺` into presheaves of sets on `Δ⁺`, `X ↦ Hom(−, X)` restricted to `Δ⁺`.
Original citation: Riehl, Categorical Homotopy Theory, Proposition 17.4.1.
See more: Sattler, Constructive homotopy theory of marked semisimplicial sets, arXiv:1809.11168, §4.8.
Catalogue: ht-con-the-category-obtained-by-freely-adjoining-an-object-e-to. -/
def Marked.toPresheaf : Marked.{u} ⥤ MarkedSimplexCategory.{u}ᵒᵖ ⥤ Type u :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (inducedFunctor _).op

/-- The canonical natural inclusion `Δⁿ ⟶ Δ̃ⁿ`.
Original citation: Riehl, Categorical Homotopy Theory, p. 242.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1, before Proposition
1.18 and before Proposition 1.20.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
def codiscreteSimplexι : stdSimplex.{u} ⟶ codiscreteSimplex.{u} where
  app n := codiscreteSimplex.incl n.len
  naturality m n g := by
    exact yonedaEquiv.injective <| Codiscrete.equivFun.injective <| funext fun _ ↦ rfl

/-- `M : Δ ⥤ sSet⁺`, `Mⁿ = (Δⁿ)♯`.
Original citation: Riehl, Categorical Homotopy Theory, p. 242.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Lurie, Higher Algebra; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, Definition 2.3.2.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
def Marked.sharpSimplex : CosimplicialObject Marked.{u} := stdSimplex ⋙ Marked.sharpFunctor

/-- `M̃ : Δ ⥤ sSet⁺`, `M̃ⁿ = (Δ̃ⁿ)♯`, the indiscrete groupoids with every edge marked.
Original citation: Riehl, Categorical Homotopy Theory, p. 242.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Lurie, Higher Algebra; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, Definition 2.3.2.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
def Marked.sharpCodiscreteSimplex : CosimplicialObject Marked.{u} :=
  codiscreteSimplex ⋙ Marked.sharpFunctor

/-- The natural transformation `i : M ⟶ M̃` induced by `Δⁿ ⟶ Δ̃ⁿ`.
Original citation: Riehl, Categorical Homotopy Theory, p. 242.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194;
Riehl, Algebraic model structures, arXiv:0910.2733.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.5.
See more: Lurie, Higher Algebra; Riehl, Verity, The 2-category theory of quasi-categories,
arXiv:1306.5144, Definition 2.3.2.
Catalogue: ht-con-the-cosimplicial-marked-simplicial-sets-m-m-and-the-canonica. -/
def Marked.sharpSimplexι : Marked.sharpSimplex.{u} ⟶ Marked.sharpCodiscreteSimplex.{u} where
  app n := ⟨codiscreteSimplexι.app n, fun _ _ ↦ trivial⟩
  naturality _ _ g := Marked.Hom.ext (codiscreteSimplexι.naturality g)

/-- `K̃ = colim_K Δ̃• = colim_{Δⁿ → K} Δ̃ⁿ`, the colimit over the category of simplices of `K`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1, prose before
Proposition 1.18; Riehl, Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, §5.1.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
noncomputable def codiscreteRealization (K : SSet.{u}) : SSet.{u} :=
  colimit (CategoryOfElements.πOp K ⋙ codiscreteSimplex.{u})

/-- `K ↦ K̃` as a functor `sSet ⥤ sSet`: a map `K ⟶ L` reindexes the simplices of `K` as simplices
of `L` (`colimit.pre` along the induced functor of categories of simplices).
Original citation: Riehl, Categorical Homotopy Theory.
See more: Joyal, Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §1, prose before
Proposition 1.18; Riehl, Verity, Homotopy coherent adjunctions and the formal theory of monads,
arXiv:1310.8279, §5.1.
Catalogue: ht-con-k-the-weighted-colimit-of-with-weight-a-simplicial-set-k. -/
noncomputable def codiscreteRealizationFunctor : SSet.{u} ⥤ SSet.{u} where
  obj := codiscreteRealization
  map {_ L} f :=
    colimit.pre (CategoryOfElements.πOp L ⋙ codiscreteSimplex.{u}) (CategoryOfElements.map f).op
  map_id _ := colimit.hom_ext fun _ ↦ (colimit.ι_pre _ _ _).trans (Category.comp_id _).symm
  map_comp {_ L M} f g := colimit.hom_ext fun j ↦ (colimit.ι_pre _ _ j).trans <|
    (colimit.ι_pre (CategoryOfElements.πOp M ⋙ codiscreteSimplex) (CategoryOfElements.map g).op
      _).symm.trans <| (congrArg (· ≫ _) (colimit.ι_pre (CategoryOfElements.πOp L ⋙
        codiscreteSimplex) (CategoryOfElements.map f).op j).symm).trans (Category.assoc _ _ _)

end SSet
