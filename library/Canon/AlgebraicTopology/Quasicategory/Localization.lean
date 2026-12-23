import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.AlgebraicTopology.ModelCategory.Enriched
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
/-!
# Localizations of ∞-categories

A functor of ∞-categories inverts a set of edges, and a localization is the universal functor that
does. The file also defines quasisaturated sets of edges, and two descriptions of the ∞-category
underlying a model category: the localization of its cofibrant objects at the weak equivalences, and
the simplicial category of objects that are cofibrant and fibrant.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace QCat

/-- A functor `G : C ⟶ E` of ∞-categories *inverts* a set `W` of edges of `C` if `hG` sends the
class of every edge of `W` to an isomorphism of `hE` (an equivalence of `E`).
See more: Lurie, Higher Algebra, Definition 1.3.4.1.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.5, unnumbered.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.3.12.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.1.2.
See more: Lurie, Kerodon, Notation 6.3.1.1 (Tag 01MF); Definition 6.3.1.9 (Tag 01MP); Riehl,
Homotopical categories, arXiv:1904.00886.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §B.1.1, unnumbered.
See more: Nikolaus–Scholze, On topological cyclic homology, footnote 12, p. 19.
See more: Lurie, Higher Algebra, Notation 4.1.7.3.
Catalogue: ht-def-localization-of-an-category-at-a-class-of-morphisms. -/
def Inverts {C E : QCat.{u}} (W : Set (C.obj _⦋1⦌)) (G : C ⟶ E) : Prop :=
  ∀ ⦃x y : C.obj _⦋0⦌⦄ (e : Edge x y), e.edge ∈ W →
    IsIso ((hoFunctor.map G.hom).toFunctor.map (Truncated.HomotopyCategory.homMk e.toTruncated))

/-- `f : C ⟶ D` exhibits `D` as the *localization* `C[W⁻¹]`: for every ∞-category `E`,
precomposition with `f`, as a functor between the homotopy categories of functors to `E`, is fully
faithful, and its essential image consists of the functors that invert `W`.
See more: Lurie, Higher Algebra, Definition 1.3.4.1.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.5, unnumbered.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 5.3.12.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.1.2.
See more: Lurie, Kerodon, Notation 6.3.1.1 (Tag 01MF); Definition 6.3.1.9 (Tag 01MP); Riehl,
Homotopical categories, arXiv:1904.00886.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §B.1.1, unnumbered.
See more: Nikolaus–Scholze, On topological cyclic homology, footnote 12, p. 19.
See more: Lurie, Higher Algebra, Notation 4.1.7.3.
Catalogue: ht-def-localization-of-an-category-at-a-class-of-morphisms. -/
def IsLocalization {C D : QCat.{u}} (f : C ⟶ D) (W : Set (C.obj _⦋1⦌)) : Prop :=
  ∀ E : QCat.{u}, ((Bicategory.precomposing C D E).obj f).Full ∧
    ((Bicategory.precomposing C D E).obj f).Faithful ∧
    ∀ G : C ⟶ E, ((Bicategory.precomposing C D E).obj f).essImage G ↔ Inverts W G

end QCat

/-- The span `x'' ⟵ x ⟶ y` of two edges with common source, as `Λ[2, 0] ⟶ X`: the edge `{0, 1}`
goes to `g : x ⟶ x''` and the edge `{0, 2}` to `f : x ⟶ y`.
See more: Lurie, Higher Algebra, Definition 1.2.1.14.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
noncomputable def cobaseChangeSpan {X : SSet.{u}} {x y x'' : X _⦋0⦌} (g : Edge x x'')
    (f : Edge x y) : (Λ[2, 0] : SSet.{u}) ⟶ X :=
  horn₂₀.isPushout.desc (yonedaEquiv.symm g.edge) (yonedaEquiv.symm f.edge) (by
    simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq])

/-- The leg `x'' ⟶ y''` of a cocone `c` under `cobaseChangeSpan g f`, with apex `y''`: for a
colimit cocone it is the cobase change `f''` of `f` along `g`.
See more: Lurie, Higher Algebra, Definition 1.2.1.14.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
noncomputable def cobaseChangeEdge {X : SSet.{u}} {x y x'' : X _⦋0⦌} {g : Edge x x''}
    {f : Edge x y} (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌) : X _⦋1⦌ :=
  yonedaEquiv (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
    uncurry (lift horn₂₀.ι₀₁ (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (yonedaEquiv.symm (coconeLegs c))))

/-- A set `S` of edges of an ∞-category `X` is *quasisaturated*: it contains every equivalence;
for every 2-simplex with edges `f`, `g` and long edge `h`, any two of `f, g, h` in `S` force the
third; and the cobase change `f''` of `f ∈ S` along any edge, by a pushout, lies in `S`.
See more: Lurie, Higher Algebra, Definition 1.2.1.14.
Catalogue: ht-def-quasisaturated-collection-of-morphisms. -/
def IsQuasisaturated (X : SSet.{u}) (S : Set (X _⦋1⦌)) : Prop :=
  (∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y),
    IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) → e.edge ∈ S) ∧
  (∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄,
    Nonempty (Edge.CompStruct f g h) → (f.edge ∈ S → g.edge ∈ S → h.edge ∈ S) ∧
      (f.edge ∈ S → h.edge ∈ S → g.edge ∈ S) ∧ (g.edge ∈ S → h.edge ∈ S → f.edge ∈ S)) ∧
  ∀ ⦃x y x'' : X _⦋0⦌⦄ (f : Edge x y) (g : Edge x x'')
    (c : (coconeSpace (cobaseChangeSpan g f)) _⦋0⦌),
    IsColimitCocone c → f.edge ∈ S → cobaseChangeEdge c ∈ S

/-- The *quasisaturated collection generated by* `S`: the intersection of all quasisaturated
collections of edges containing `S`.
See more: Lurie, Higher Algebra, §1.2.1, p. 41, prose, unnumbered.
Catalogue: ht-def-quasisaturated-collection-generated-by-s. -/
def quasisaturation (X : SSet.{u}) (S : Set (X _⦋1⦌)) : Set (X _⦋1⦌) :=
  ⋂₀ {T | S ⊆ T ∧ IsQuasisaturated X T}

/-- The *discrete part* of a simplicial set `K`: Mathlib's 0-skeleton `K.skeleton 1`, the
subcomplex generated by the vertices, whose simplices are the total degeneracies of vertices; a
copy of the constant simplicial set on `K₀`. For `K = Map_A(X, Y)` it is `Hom_A(X, Y)` regarded
as a discrete simplicial set.
See more: Lurie, Higher Algebra, Notation 1.3.4.17.
See more: Lurie, Higher Algebra, Construction 1.3.4.18.
Catalogue: ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate,
ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
abbrev vertexDegenerations (K : SSet.{u}) : K.Subcomplex :=
  K.skeleton 1

end SSet

namespace HomotopicalAlgebra

variable (A : Type u) [Category.{v} A] [ModelCategory A]

/-- The nerve `N(Ac)` of the full subcategory of cofibrant objects, an ∞-category; `Ac` is
regarded as a discrete simplicial category, so its nerve is the ordinary nerve.
See more: Lurie, Higher Algebra, Definition 1.3.4.15.
See more: Groth, A short course on ∞-categories, p. 27, prose.
See more: Lurie, Higher Algebra, Notation 1.3.4.17.
Catalogue: ht-def-underlying-category-of-a-model-category,
ht-not-convention-that-ac-is-regarded-as-a-discrete-simplicial-cate. -/
abbrev cofibrantNerve : SSet.QCat.{max u v} := ⟨nerve (CofibrantObject A), inferInstance⟩

/-- The edges of `N(Ac)` that are weak equivalences of `A`.
See more: Lurie, Higher Algebra, Definition 1.3.4.15.
See more: Groth, A short course on ∞-categories, p. 27, prose.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
def cofibrantWeakEquivalences : Set ((cofibrantNerve A).obj _⦋1⦌) :=
  {e | weakEquivalences A (CofibrantObject.ι.map e.hom)}

variable {A} in
/-- `f : N(Ac) ⟶ C` exhibits `C` as the ∞-category underlying the model category `A`: it
induces `N(Ac)[W⁻¹] ≃ C`, `W` the weak equivalences between cofibrant objects;
equivalently `f` is itself a localization at `W`.
See more: Lurie, Higher Algebra, Definition 1.3.4.15.
See more: Groth, A short course on ∞-categories, p. 27, prose.
Catalogue: ht-def-underlying-category-of-a-model-category. -/
def IsUnderlyingInfinityCategory {C : SSet.QCat.{max u v}} (f : cofibrantNerve A ⟶ C) : Prop :=
  SSet.QCat.IsLocalization f (cofibrantWeakEquivalences A)

variable [SimplicialCategory A]

/-- An object `(i, X)` of the simplicial category `M`: `i ∈ {0, 1}` and `X` cofibrant, also
fibrant when `i = 1`.
See more: Lurie, Higher Algebra, Construction 1.3.4.18.
Catalogue: ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
structure CofibrantFibrantCorrespondence where
  /-- The coordinate `i`, the image in `Δ¹` under `p : N(M) ⟶ Δ¹`. -/
  idx : Fin 2
  /-- The object `X` of `A`. -/
  obj : A
  isCofibrant : IsCofibrant obj
  isFibrant : idx = 1 → IsFibrant obj

namespace CofibrantFibrantCorrespondence

variable {A}

/-- `Map_M((i, X), (j, Y)) ⊆ Map_A(X, Y)`: all of it if `j = 1`, its discrete part `Hom_A(X, Y)`
if `i = j = 0`, and empty if `i = 1 > j = 0`.
See more: Lurie, Higher Algebra, Construction 1.3.4.18.
Catalogue: ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
def mapping (x y : CofibrantFibrantCorrespondence A) : (x.obj ⟶[SSet] y.obj).Subcomplex where
  obj m := {σ | y.idx = 1 ∨ x.idx = 0 ∧ σ ∈ (SSet.vertexDegenerations _).obj m}
  map {_ _} g _ h := h.imp id (And.imp_right fun h' => (SSet.vertexDegenerations _).map g h')

/-- The simplicial category `M` of HA, Construction 1.3.4.18: composition and identities are
those of `Map_A`, restricted to the subcomplexes `Map_M`.
See more: Lurie, Higher Algebra, Construction 1.3.4.18.
Catalogue: ht-con-correspondence-m-between-cofibrant-objects-and-fibrant-cofib. -/
noncomputable instance : EnrichedCategory SSet.{v} (CofibrantFibrantCorrespondence A) where
  Hom x y := (mapping x y : SSet.{v})
  id x := SSet.Subcomplex.lift (eId SSet x.obj) (by
    rintro m _ ⟨⟨⟩, rfl⟩
    by_cases h : x.idx = 1
    · exact Or.inl h
    refine Or.inr ⟨by revert h; generalize x.idx = i; revert i; decide, ?_⟩
    exact (congrArg (· ∈ (SSet.vertexDegenerations (x.obj ⟶[SSet] x.obj)).obj m)
      (NatTrans.naturality_apply (eId SSet x.obj) (SimplexCategory.const m.unop ⦋0⦌ 0).op
        PUnit.unit)).mpr ((SSet.vertexDegenerations _).map _
          (SSet.mem_skeleton _ ((eId SSet x.obj).app _ PUnit.unit))))
  comp x y z := SSet.Subcomplex.lift
    (((mapping x y).ι ⊗ₘ (mapping y z).ι) ≫ eComp SSet x.obj y.obj z.obj) (by
    have key {K : SSet.{v}} {m : SimplexCategoryᵒᵖ} {σ : K.obj m}
        (hσ : σ ∈ (SSet.vertexDegenerations K).obj m) :
        ∃ v : K _⦋0⦌, K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op v = σ := by
      change σ ∈ (⨆ (i : Fin 1) (y : K.nonDegenerate i), SSet.Subcomplex.ofSimplex y.1).obj m
        at hσ
      simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hσ
      obtain ⟨⟨i, hi⟩, y, hy⟩ := hσ
      obtain rfl : i = 0 := by omega
      obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
      exact ⟨y.1, congrArg (fun g => K.map g y.1) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩
    rintro m _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    rcases hb with hz | ⟨hy, hb⟩
    · exact Or.inl hz
    rcases ha with hy' | ⟨hx, ha⟩
    · exact absurd (hy.symm.trans hy') (by decide)
    obtain ⟨w, rfl⟩ := key hb
    obtain ⟨v, rfl⟩ := key ha
    refine Or.inr ⟨hx, ?_⟩
    let vw : ((x.obj ⟶[SSet] y.obj) ⊗ (y.obj ⟶[SSet] z.obj)) _⦋0⦌ := (v, w)
    exact (congrArg (· ∈ (SSet.vertexDegenerations (x.obj ⟶[SSet] z.obj)).obj m)
      (NatTrans.naturality_apply (eComp SSet x.obj y.obj z.obj)
        (SimplexCategory.const m.unop ⦋0⦌ 0).op vw)).mpr
      ((SSet.vertexDegenerations _).map _
        (SSet.mem_skeleton _ ((eComp SSet x.obj y.obj z.obj).app _ vw))))
  id_comp x y := by
    ext m t
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet x.obj y.obj) m)
      ((mapping x y).ι.app m t)
    exact Subtype.ext h
  comp_id x y := by
    ext m t
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet x.obj y.obj) m)
      ((mapping x y).ι.app m t)
    exact Subtype.ext h
  assoc w x y z := by
    ext m t
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (e_assoc SSet w.obj x.obj y.obj z.obj) m)
      (((mapping w x).ι ⊗ₘ ((mapping x y).ι ⊗ₘ (mapping y z).ι)).app m t)
    exact Subtype.ext h

end CofibrantFibrantCorrespondence

end HomotopicalAlgebra

namespace CategoryTheory.SimplicialCategory

/-- An *interval object* `Δ¹ ⊗ X` of an object `X` of a simplicial category `C`: an object with
`h : Δ¹ ⟶ Map_C(X, Δ¹ ⊗ X)` such that composition with `h` gives isomorphisms
`Map_C(Δ¹ ⊗ X, Y) ≅ Map_{Set_Δ}(Δ¹, Map_C(X, Y))`: the tensor of `X` with `Δ¹`.
See more: Lurie, Higher Algebra, Proposition 1.3.4.7(3), unnumbered.
Catalogue: ht-def-cylinder-object-4. -/
abbrev IntervalObject {C : Type u} [EnrichedCategory SSet.{v} C] (X : C) :=
  EnrichedTensor SSet.{v} Δ[1] X

end CategoryTheory.SimplicialCategory
