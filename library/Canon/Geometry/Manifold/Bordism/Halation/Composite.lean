import Canon.Geometry.Manifold.Bordism.Halation
import Canon.Geometry.Manifold.Bordism.Haloed
import Canon.Geometry.Manifold.Bordism.HalationStack
import Canon.AlgebraicTopology.SimplicialCategory.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Sites.Grothendieck

open Set CategoryTheory Opposite Module MonoidalCategory CartesianMonoidalCategory Simplicial
open scoped ContDiff

noncomputable section

open SmoothManifoldCat

/-- A haloed `(d - 1)`-manifold for codimension-one bordisms, `d = n + 1`: a closed (compact and
boundaryless) `n`-manifold `Y` with a cooriented halation `Y ⊆ Ŷ` of dimension `n + 1`, so of
codimension one. A coorientation trivialises the normal line, so this halation is the one induced by
the trivial line bundle (by the tubular neighbourhood theorem). Page 197 does not repeat that `Y` is
closed; the objects of the bordism category are closed manifolds by p. 177.
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
structure CodimOneHaloedManifold (n : ℕ) where
  /-- The underlying manifold `Y`. -/ X : SmoothManifoldCat
  finrank_eq : finrank ℝ X.E = n
  [compactSpace : CompactSpace X.M]
  boundaryless : BoundarylessManifold X.I X.M
  /-- The cooriented halation `Y ⊆ Ŷ`. -/ halo : X.CoorientedHalation (n + 1)

/-- A haloed bordism `(Y₀, Ŷ₀) → (Y₁, Ŷ₁)` in the motivating codimension-one case: a compact
`(n + 1)`-manifold `W` with a codimension-zero halation `W ⊆ Ŵ`, and `∂W = ι₀(Y₀) ⊔ ι₁(Y₁)`.
Germs `Ŷᵢ → Ŵ` over `ιᵢ` identify `Ŵ|_{∂W}` with `Ŷ₀ ⊔ Ŷ₁`. The coorientation of `Ŷ₀` points into
`W` (inward) and that of `Ŷ₁` out of `W` (outward).
Original citation: Schommer-Pries, The classification of two-dimensional extended topological field theories.
See more: Schommer-Pries, thesis (2D extended TQFT), p. 197, prose.
Catalogue: qt-def-haloed-bordism-motivating-codimension-one-case. -/
structure CodimOneHaloedBordism {n : ℕ} (Y₀ Y₁ : CodimOneHaloedManifold n) where
  /-- The total space `W`. -/ W : SmoothManifoldCat
  finrank_eq : finrank ℝ W.E = n + 1
  compactSpace : CompactSpace W.M
  /-- The ambient manifold `Ŵ` of the halation of `W`. -/ hatW : SmoothManifoldCat
  /-- The codimension-zero halation `W ⊆ Ŵ`. -/ halo : InteriorEmbedding W hatW
  halo_dim : halo.dim = n + 1
  /-- The incoming end `ι₀ : Y₀ → ∂W`. -/ inclIn : Y₀.X.M → W.M
  /-- The outgoing end `ι₁ : Y₁ → ∂W`. -/ inclOut : Y₁.X.M → W.M
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  range_union : range inclIn ∪ range inclOut = W.I.boundary W.M
  /-- The identification of `Ŷ₀` with `Ŵ` near `ι₀(Y₀)`. -/
  germIn : Y₀.halo.Germ hatW (halo.toFun ∘ inclIn)
  germIn_normal : germIn.IsNormalTo (range halo.toFun) 1
  /-- The identification of `Ŷ₁` with `Ŵ` near `ι₁(Y₁)`. -/
  germOut : Y₁.halo.Germ hatW (halo.toFun ∘ inclOut)
  germOut_normal : germOut.IsNormalTo (range halo.toFun) (-1)

namespace SSet

/-- Helper. A map of simplicial sets is a homotopy equivalence when
it underlies a simplicial homotopy equivalence `SimplicialCategory.HomotopyEquiv` of `SSet`: it has
a map back, with edges of the simplicial hom-objects from both composites to the identities.
Between Kan complexes these are the weak equivalences.
Original citation: Riehl, Categorical Homotopy Theory, p. 42; Schommer-Pries, Dualizability in low-dimensional higher category theory.
See more: Lurie, Kerodon, §3.1.6, Definition 3.1.6.1 (the simplicial homotopy equivalence, at the
simplicial category `SSet`); Schommer-Pries, Dualizability, §26.4, only names `⋔-Sh` and defines
none of these helpers.
Catalogue: qt-con-transversality-sheaves. -/
def IsHomotopyEquiv {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∃ e : SimplicialCategory.HomotopyEquiv X Y, e.hom = f

variable {J : Type} [SmallCategory J]

/-- Helper. The Bousfield–Kan homotopy limit
`holim G = hom(N(J/·), G)` of a diagram of simplicial sets. Its `k`-simplices are the families
`N(J/j) × Δ[k] → G j` that are natural in `j`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
(6.9); Lurie, Kerodon, Construction 7.5.1.1; Cordier, Porter, Homotopy coherent category theory (the
Bousfield–Kan limit weight `j ↦ N(J/j)`); Schommer-Pries, Dualizability, §26.4, only names `⋔-Sh`.
Catalogue: qt-con-transversality-sheaves. -/
def holim (G : J ⥤ SSet.{0}) : SSet.{0} where
  obj k := {η : ∀ j, nerve (Over j) ⊗ SSet.stdSimplex.obj k.unop ⟶ G.obj j //
    ∀ ⦃i j : J⦄ (f : i ⟶ j),
      nerveMap (Over.map f) ▷ SSet.stdSimplex.obj k.unop ≫ η j = η i ≫ G.map f}
  map θ := ↾fun η => ⟨fun j => nerve (Over j) ◁ SSet.stdSimplex.map θ.unop ≫ η.1 j, fun i j f => by
    rw [← whisker_exchange_assoc, η.2 f, Category.assoc]⟩
  map_id k := ConcreteCategory.hom_ext _ _ fun η => Subtype.ext (funext fun j => by
    show nerve (Over j) ◁ SSet.stdSimplex.map (𝟙 k).unop ≫ η.1 j = η.1 j
    rw [unop_id, CategoryTheory.Functor.map_id SSet.stdSimplex, MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun η => Subtype.ext (funext fun j => by
    show nerve (Over j) ◁ SSet.stdSimplex.map (θ ≫ θ').unop ≫ η.1 j =
      nerve (Over j) ◁ SSet.stdSimplex.map θ'.unop ≫ nerve (Over j) ◁ SSet.stdSimplex.map θ.unop ≫
        η.1 j
    rw [unop_comp, CategoryTheory.Functor.map_comp SSet.stdSimplex,
      MonoidalCategory.whiskerLeft_comp, Category.assoc])

/-- Helper. The map `Z ⟶ holim G` of a cone `c` over `G`: a
`k`-simplex `x` of `Z` goes to the family `N(J/j) × Δ[k] → Δ[k] → Z → G j`.
Original citation: Riehl, Categorical Homotopy Theory, §2.4.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194, §6,
(6.9) (the Bousfield–Kan limit weight); Schommer-Pries, Dualizability, §26.4, only names `⋔-Sh`.
Catalogue: qt-con-transversality-sheaves. -/
def holimLift {G : J ⥤ SSet.{0}} {Z : SSet.{0}} (c : ∀ j, Z ⟶ G.obj j)
    (hc : ∀ ⦃i j : J⦄ (f : i ⟶ j), c i ≫ G.map f = c j) : Z ⟶ holim G where
  app k := ↾fun x => ⟨fun j => snd _ _ ≫ yonedaEquiv.symm x ≫ c j, fun i j f => by
    simp only [whiskerRight_snd_assoc, Category.assoc, hc f]⟩
  naturality k k' θ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (funext fun j => by
    show snd _ _ ≫ yonedaEquiv.symm (Z.map θ x) ≫ c j =
      nerve (Over j) ◁ SSet.stdSimplex.map θ.unop ≫ snd _ _ ≫ yonedaEquiv.symm x ≫ c j
    rw [whiskerLeft_snd_assoc, yonedaEquiv_symm_naturality_left_assoc]
    rfl)

end SSet

/-- A site with a localising class of maps: a small category `Bun`, a Grothendieck topology
`closedCovers` and a class `univalence` of morphisms, with no further conditions. This is the
general notion. Every small site with any class of maps is one, so it is not Ayala–Rozenblyum's
`Bun`. The site of `⋔-Sh` is the instance at `Bun` (compact stratified spaces and constructible
bundles, for `(∞,n)`-categories those of dimension `≤ n`), with its closed covers and univalence
maps.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered
(names `⋔-Sh` only; the closed-cover and univalence shape is Ayala–Francis–Rozenblyum's).
Catalogue: qt-con-transversality-sheaves. -/
structure TransversalitySite where
  /-- The underlying small category (`Bun` in the instance of `⋔-Sh`). -/ Bun : Type
  [category : SmallCategory Bun]
  /-- The covers (closed covers in the instance of `⋔-Sh`). -/
  closedCovers : GrothendieckTopology Bun
  /-- The localising class (univalence maps in the instance of `⋔-Sh`). -/
  univalence : MorphismProperty Bun

attribute [instance] TransversalitySite.category

/-- A Kan-valued homotopy sheaf on a site `S` that is local for its class of maps: a presheaf `F`
of Kan complexes on `S.Bun` that satisfies descent for the covers, meaning
`F X → holim_{(Y → X) ∈ R} F Y` is a homotopy equivalence for every covering sieve `R`, and that
inverts every map of `S.univalence` up to homotopy. This is the general notion.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered
(names `⋔-Sh` only; the descent and univalence shape is Ayala–Francis–Rozenblyum's).
Catalogue: qt-con-transversality-sheaves. -/
structure TransversalitySheaf (S : TransversalitySite) where
  /-- The presheaf of spaces. -/ toPresheaf : S.Bunᵒᵖ ⥤ SSet.{0}
  kanComplex : ∀ X, (toPresheaf.obj X).KanComplex
  descent : ∀ ⦃X : S.Bun⦄ (R : Sieve X), R ∈ S.closedCovers X →
    SSet.IsHomotopyEquiv (SSet.holimLift (G := R.arrows.diagram.op ⋙ toPresheaf)
      (fun i => toPresheaf.map i.unop.obj.hom.op) fun _ _ f => (toPresheaf.map_comp _ _).symm.trans
        (congrArg (fun g => toPresheaf.map g.op) (Over.w f.unop.hom)))
  univalent : ∀ ⦃X Y : S.Bun⦄ (f : X ⟶ Y), S.univalence f →
    SSet.IsHomotopyEquiv (toPresheaf.map f.op)

end
