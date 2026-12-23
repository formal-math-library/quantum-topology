/-
The strings of right exact functors are labelled by functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeEquivalence
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EdgeTriangles
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Labelled

/-!
# Labelled strings

Between points over `⟨1⟩` that are labelled by categories the strings of right exact displayed
functors are labelled by right exact functors, with their composition.

## Main definitions

* `FurtherProofs.CatC.functorString a b`: right exact functors as edges.

## Main results

* `FurtherProofs.CatC.exists_composition_functorString`: their composition.
* `FurtherProofs.CatC.exists_restrict_iso`: the edges that a displayed functor gives.
-/

open CategoryTheory Bicategory HigherCat HigherFusion Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

noncomputable section

namespace FurtherProofs.CatC

open Displayed

variable {x y z : RexPoint (1 : ℕ)} {A B E : CatCObj} (a : Labelled x.val A) (b : Labelled y.val B)
  (c : Labelled z.val E)

/-- Right exact functors as edges. -/
abbrev functorString : (A ⟶ B) ⥤ Strings ![x, y] :=
  a.label b ⋙ edgeString x y

/-- Composition of functors is composition of edges. -/
theorem exists_composition_functorString :
    ∃ (T : (A ⟶ B) × (B ⟶ E) → Strings ![x, y, z])
      (α : ∀ p, (firstEdge _ _ _).obj (T p) ≅ (functorString a b).obj p.1)
      (β : ∀ p, (secondEdge _ _ _).obj (T p) ≅ (functorString b c).obj p.2)
      (γ : ∀ p, (longEdge _ _ _).obj (T p) ≅ (functorString a c).obj (p.1 ≫ p.2)),
      ∀ {p q : (A ⟶ B) × (B ⟶ E)} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2), ∃ u : T p ⟶ T q,
        (firstEdge _ _ _).map u ≫ (α q).hom = (α p).hom ≫ (functorString a b).map η ∧
          (secondEdge _ _ _).map u ≫ (β q).hom = (β p).hom ≫ (functorString b c).map θ ∧
            (longEdge _ _ _).map u ≫ (γ q).hom =
              (γ p).hom ≫ (functorString a c).map ((η ▷ p.2) ≫ (q.1 ◁ θ)) := by
  obtain ⟨T, α, β, γ, h⟩ := exists_triangle x y z
  refine ⟨fun p => T ((a.label b).obj p.1, (b.label c).obj p.2), fun p => α _, fun p => β _,
    fun p => γ _ ≪≫ (edgeString x z).mapIso (a.transIso b c p.1 p.2), fun {p q} η θ => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := h (p := ((a.label b).obj p.1, (b.label c).obj p.2))
    (q := ((a.label b).obj q.1, (b.label c).obj q.2)) ((a.label b).map η) ((b.label c).map θ)
  refine ⟨u, h₁, h₂, ?_⟩
  have h₄ := ((edgeString x z).map_comp _ _).symm.trans ((congrArg (edgeString x z).map
    (a.transIso_naturality b c η θ)).trans ((edgeString x z).map_comp _ _))
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h₃, h₄]
  rfl

/-- The identity functor labels the identity. -/
def labelIdIso : (a.label a).obj (𝟙 A) ≅ RexHom.refl x.val :=
  (a.isoLabel a (G := RexHom.refl x.val) (F := 𝟙 A)
    (Iso.refl (a.read.obj (RexHom.refl x.val)))).symm

/-- The identity functor labels a degenerate edge. -/
theorem nonempty_functorString_id_iso : Nonempty (((functorString a a).obj (𝟙 A)).obj ≅
    (restrictFunctor (column rexDiagram (1 : ℕ)) (SimplexCategory.σ 0)).obj x) := by
  obtain ⟨e⟩ := nonempty_edgeString_refl_iso x
  exact ⟨(ObjectProperty.ι _).mapIso ((edgeString x x).mapIso (labelIdIso a)) ≪≫ e⟩

/-- Points with the same label are joined by an invertible edge. -/
theorem exists_isInvertibleString (a : Labelled x.val A) (b : Labelled y.val A) :
    ∃ f : Strings ![x, y], IsInvertibleString (column rexDiagram (1 : ℕ)) f.obj :=
  ⟨(functorString a b).obj (𝟙 A), isInvertibleString_edgeString (G := (b.label a).obj (𝟙 A))
    ⟨a.transIso b a _ _ ≪≫ (a.label a).mapIso (λ_ _) ≪≫ labelIdIso a⟩
    ⟨b.transIso a b _ _ ≪≫ (b.label b).mapIso (λ_ _) ≪≫ labelIdIso b⟩⟩

/-- Displayed functors that are read over `f` as given functors restrict to their edges. -/
theorem exists_restrict_iso {m : SegalGamma} (f : m ⟶ (1 : ℕ)) {x y : RexPoint m}
    {x' y' : RexPoint (1 : ℕ)} (hx : x.val.restrict f OrderHom.id = x'.val)
    (hy : y.val.restrict f OrderHom.id = y'.val) (a : Labelled x'.val A) (b : Labelled y'.val B)
    {I : Type 1} (U : I → RexHom x.val y.val) (F : I → (A ⟶ B))
    (φ : ∀ i, (RexHom.fib 0 f).obj (U i) ⋙ Map.fib (eqToHom hy) 0 (𝟙 _) ⋙ b.functor ≅
      (Map.fib (eqToHom hx) 0 (𝟙 _) ⋙ a.functor) ⋙ (F i).functor) :
    ∃ α : ∀ i, (columnMap rexDiagram f _).obj ((edgeString x y).obj (U i)).obj ≅
        ((functorString a b).obj (F i)).obj,
      ∀ {i j} {s : U i ⟶ U j} {η : F i ⟶ F j},
        Functor.whiskerRight ((RexHom.fib 0 f).map s) (Map.fib (eqToHom hy) 0 (𝟙 _) ⋙ b.functor) ≫
            (φ j).hom = (φ i).hom ≫ Functor.whiskerLeft _ η →
          (columnMap rexDiagram f _).map ((edgeString x y).map s).hom ≫ (α j).hom =
            (α i).hom ≫ ((functorString a b).map η).hom := by
  obtain rfl : (columnMap rexDiagram f _).obj x = x' := Condition.Cell.ext_val hx
  obtain rfl : (columnMap rexDiagram f _).obj y = y' := Condition.Cell.ext_val hy
  obtain ⟨e⟩ := nonempty_edgeString_restrict_iso f x y
  let φ' (i : I) : b.read.obj ((RexHom.restrict f).obj (U i)) ≅ a.precomp.obj (F i) := φ i
  refine ⟨fun i => e.app (U i) ≪≫
    (ObjectProperty.ι _).mapIso ((edgeString _ _).mapIso (a.isoLabel b (φ' i))), ?_⟩
  intro i j s η h
  have h₁ := e.hom.naturality s
  have h₂ := ((edgeString _ _).map_comp _ _).symm.trans ((congrArg (edgeString _ _).map
    (a.isoLabel_naturality b (φ' i) (φ' j) (s := (RexHom.restrict f).map s) h)).trans
      ((edgeString _ _).map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (e.hom.app (U i) ≫ ·) (congrArg (fun t => t.hom) h₂)).trans
      (Category.assoc _ _ _).symm)))

end FurtherProofs.CatC
