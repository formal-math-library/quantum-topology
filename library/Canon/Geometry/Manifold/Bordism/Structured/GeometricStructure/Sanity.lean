import Canon.Geometry.Manifold.Bordism.Structured.GeometricStructure
import Canon.Geometry.Manifold.Bordism.Structured.Embedding.Sanity
import Canon.Geometry.Manifold.Bordism.Structured.Germy.Sanity

/-!
# Tests for bordisms with geometric structure

With the terminal structure the bordisms with structure are the nerves of the categories of compact
bordisms and embeddings, naturally in bases, labels and multisimplices, and with the empty
structure there are none. A vertex is a bordism with a structure on its family, an edge an
embedding with a structure on the target, whose source face is the pullback and whose target face
is the structure itself. For maps to the line as structures, one bordism gives different vertices.
The globular version has exactly the simplices all whose bordisms are globular; the plane cut
along coinciding lines gives one.
-/

namespace Manifold

namespace StructuredSite

namespace StructuredBordismTest

open CategoryTheory Limits Opposite Set Topology Simplicial
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb CutTest BordismTest
  EmbeddingTest

noncomputable section

variable {S : StructuredSite} {d : ℕ} {U : S.StCart} {l : ℕ} {m : Multisimplex d}

/-- The structure with one simplex in each degree on every family. -/
def pointStructure (S : StructuredSite) (d : ℕ) : (S.FEmb d)ᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj ((Functor.const _).obj PUnit)

/-- Example 4.4.3: with the terminal structure one gets the nerves of the categories of compact
bordisms and embeddings, naturally in all three variables. -/
theorem nonempty_iso_compact_nerve :
    Nonempty ((upleStructuredBordism S d).obj (pointStructure S d) ≅
      compactBordismFunctor S d ⋙ nerveFunctor) :=
  ⟨NatIso.ofComponents (fun x => NatIso.ofComponents (fun n =>
      { hom := ↾fun s => s.1
        inv := ↾fun c => ⟨c, PUnit.unit⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ => rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ => rfl }) fun _ => rfl) fun _ => rfl⟩

/-- Without structures there are no bordisms with structure. -/
theorem isEmpty_of_empty (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0})
    (hF : ∀ X n, IsEmpty ((F.obj X).obj n)) (x : BordismIndex S d) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((((upleStructuredBordism S d).obj F).obj x).obj n) :=
  ⟨fun s => (hF _ _).false s.2⟩

/-- A vertex is a compact bordism with a vertex of the structure on its family. -/
theorem nonempty_equiv_vertices (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    Nonempty ((CompactBordism.structuredSimplices U l m F).obj (op ⦋0⦌) ≃
      Σ A : CompactBordism S U l m, (F.obj (op A.bordism.family)).obj (op ⦋0⦌)) :=
  ⟨{ toFun := fun s => ⟨s.1.obj 0, s.2⟩
     invFun := fun p => ⟨ComposableArrows.mk₀ p.1, p.2⟩
     left_inv := fun _ => Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq rfl)
     right_inv := fun _ => rfl }⟩

/-- The faces of an edge, an embedding with a structure `σ` on its target: the source with the
pullback of `σ`, and the target with `σ`, each restricted to the face. -/
theorem edge_faces (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) {A B : CompactBordism S U l m} (φ : A ⟶ B)
    (σ : (F.obj (op B.bordism.family)).obj (op ⦋1⦌)) :
    (CompactBordism.structuredSimplices U l m F).map (SimplexCategory.δ (1 : Fin 2)).op
        ⟨ComposableArrows.mk₁ φ, σ⟩ =
      ⟨ComposableArrows.mk₀ A, (F.map φ.map.op).app (op ⦋0⦌)
        ((F.obj (op B.bordism.family)).map (SimplexCategory.δ (1 : Fin 2)).op σ)⟩ ∧
    (CompactBordism.structuredSimplices U l m F).map (SimplexCategory.δ (0 : Fin 2)).op
        ⟨ComposableArrows.mk₁ φ, σ⟩ =
      ⟨ComposableArrows.mk₀ B,
        (F.obj (op B.bordism.family)).map (SimplexCategory.δ (0 : Fin 2)).op σ⟩ := by
  refine ⟨Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq rfl),
    Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq ?_)⟩
  change (F.map (𝟙 (B.bordism.family)).op).app _ _ = _
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Value: in `Bord_{d,uple}^F` the source of an edge carries the structure pulled back along the
embedding and the target carries the structure itself. -/
theorem uple_edge_faces (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) {A B : CompactBordism S U l m} (φ : A ⟶ B)
    (σ : (F.obj (op B.bordism.family)).obj (op ⦋1⦌)) :
    (((upleStructuredBordism S d).obj F).obj ((op U, FinPointed.of l), op m)).map
        (SimplexCategory.δ (1 : Fin 2)).op ⟨ComposableArrows.mk₁ φ, σ⟩ =
      ⟨ComposableArrows.mk₀ A, (F.map φ.map.op).app (op ⦋0⦌)
        ((F.obj (op B.bordism.family)).map (SimplexCategory.δ (1 : Fin 2)).op σ)⟩ ∧
    (((upleStructuredBordism S d).obj F).obj ((op U, FinPointed.of l), op m)).map
        (SimplexCategory.δ (0 : Fin 2)).op ⟨ComposableArrows.mk₁ φ, σ⟩ =
      ⟨ComposableArrows.mk₀ B,
        (F.obj (op B.bordism.family)).map (SimplexCategory.δ (0 : Fin 2)).op σ⟩ :=
  edge_faces F φ σ

/-- Value: a change of base, labels and multisimplex carries the bordism of a vertex along and
pulls its structure back to the family over the new base. -/
theorem uple_map_vertex (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) {U' : S.StCart} {l' : ℕ}
    {m' : Multisimplex d} (g : U' ⟶ U) (ψ : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    (A : CompactBordism S U l m) (σ : (F.obj (op A.bordism.family)).obj (op ⦋0⦌)) :
    ((((upleStructuredBordism S d).obj F).map (X := ((op U, FinPointed.of l), op m))
        (Y := ((op U', FinPointed.of l'), op m')) ((g.op, ψ), f.op)).app (op ⦋0⦌))
        ⟨ComposableArrows.mk₀ A, σ⟩ =
      ⟨ComposableArrows.mk₀ (A.transform g ψ f),
        (F.map (FEmb.trivialBaseChange A.bordism.manifold A.bordism.dim_eq g).op).app _ σ⟩ :=
  Sigma.ext (ComposableArrows.ext₀ rfl) (heq_of_eq rfl)

/-- The simplicial direction of the structure is kept: with an interval as the constant structure, the identity of a bordism carrying the interval has two different faces. -/
theorem exists_edge_faces_ne :
    ∃ (X : SSet.{0}) (s : (((upleStructuredBordism manifolds 2).obj ((Functor.const _).obj X)).obj
        ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).obj (op ⦋1⦌)),
      ((((upleStructuredBordism manifolds 2).obj ((Functor.const _).obj X)).obj
          ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
            (SimplexCategory.δ (0 : Fin 2)).op s).1 =
        ((((upleStructuredBordism manifolds 2).obj ((Functor.const _).obj X)).obj
          ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
            (SimplexCategory.δ (1 : Fin 2)).op s).1 ∧
      (((upleStructuredBordism manifolds 2).obj ((Functor.const _).obj X)).obj
          ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
            (SimplexCategory.δ (0 : Fin 2)).op s ≠
        (((upleStructuredBordism manifolds 2).obj ((Functor.const _).obj X)).obj
          ((op pointCart, FinPointed.of 1), op fun _ => ⦋0⦌)).map
            (SimplexCategory.δ (1 : Fin 2)).op s := by
  let F : (manifolds.FEmb 2)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj (SSet.stdSimplex.obj ⦋1⦌)
  let A := boxCompact (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let σ : (F.obj (op A.bordism.family)).obj (op ⦋1⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine ⟨SSet.stdSimplex.obj ⦋1⦌, ⟨ComposableArrows.mk₁ (𝟙 A), σ⟩, ComposableArrows.ext₀ rfl,
    fun h => ?_⟩
  have e : (⟨ComposableArrows.mk₀ A, (F.obj _).map (SimplexCategory.δ (0 : Fin 2)).op σ⟩ :
      CompactBordism.StructuredSimplex pointCart 1 (fun _ : Fin 2 => ⦋0⦌) F ⦋0⦌) =
      ⟨ComposableArrows.mk₀ A, (F.obj _).map (SimplexCategory.δ (1 : Fin 2)).op σ⟩ :=
    (edge_faces F (𝟙 A) σ).2.symm.trans (h.trans (edge_faces F (𝟙 A) σ).1)
  have e' := congrArg SSet.stdSimplex.objEquiv (eq_of_heq (Sigma.ext_iff.1 e).2)
  exact absurd (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => θ.toOrderHom 0) e') (by decide)

/-- A map of structures acts on the structures and keeps the chains. -/
theorem map_apply {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G) (x : BordismIndex S d)
    (n : SimplexCategoryᵒᵖ) (s : (((upleStructuredBordism S d).obj F).obj x).obj n) :
    ((((upleStructuredBordism S d).map α).app x).app n s).1 = s.1 ∧
      ((((upleStructuredBordism S d).map α).app x).app n s) = ⟨s.1, (α.app _).app n s.2⟩ :=
  ⟨rfl, rfl⟩

/-- In the globular version too, a map of structures acts on the structures. -/
theorem globular_map_apply {F G : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G) (x : BordismIndex S d)
    (n : SimplexCategoryᵒᵖ) (s : (((structuredBordism S d).obj F).obj x).obj n) :
    ((((structuredBordism S d).map α).app x).app n s).1 = ⟨s.1.1, (α.app _).app n s.1.2⟩ :=
  rfl

/-- Smooth maps to the line as a structure, constant in the simplicial direction. -/
def lineStructure (d : ℕ) : (manifolds.FEmb d)ᵒᵖ ⥤ SSet.{0} where
  obj X := (Functor.const _).obj (manifolds.reduction.obj X.unop.total ⟶ line)
  map φ := { app := fun _ => ↾fun f => manifolds.reduction.map φ.unop.total ≫ f }
  map_id X := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => by
    change manifolds.reduction.map (𝟙 X.unop.total) ≫ f = f
    rw [CategoryTheory.Functor.map_id, Category.id_comp])
  map_comp φ ψ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => by
    change manifolds.reduction.map (ψ.unop.total ≫ φ.unop.total) ≫ f = _
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rfl)

/-- Example 4.4.4: with functions as structures one bordism gives different vertices. -/
theorem nontrivial_lineStructure_vertices :
    Nontrivial ((((upleStructuredBordism manifolds 2).obj (lineStructure 2)).obj
      ((op pointCart, FinPointed.of 1), op (fun _ => ⦋0⦌))).obj (op ⦋0⦌)) := by
  let A := boxCompact (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let v : ℝ → CompactBordism.StructuredSimplex pointCart 1 (fun _ : Fin 2 => ⦋0⦌)
      (lineStructure 2) ⦋0⦌ := fun t =>
    ⟨ComposableArrows.mk₀ A, ContMDiffMap.const (linePoint t)⟩
  refine ⟨v 0, v 1, fun h => ?_⟩
  have h' : (ContMDiffMap.const (linePoint 0) : manifolds.reduction.obj A.bordism.total ⟶ line) =
      ContMDiffMap.const (linePoint 1) := eq_of_heq (Sigma.ext_iff.1 h).2
  obtain ⟨x, -⟩ := planeOf_surjective (planePoint 0 0)
  have e := congrArg (fun k : manifolds.reduction.obj A.bordism.total ⟶ line => lineCoord (k x)) h'
  change lineCoord (linePoint 0) = lineCoord (linePoint 1) at e
  rw [lineCoord_linePoint, lineCoord_linePoint] at e
  exact zero_ne_one e

/-- A simplex of the globular version is a simplex of the multiple one all whose bordisms are
globular. -/
theorem nonempty_equiv_globular (F : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) (x : BordismIndex S d)
    (n : SimplexCategoryᵒᵖ) :
    Nonempty ((((structuredBordism S d).obj F).obj x).obj n ≃
      { s : (((upleStructuredBordism S d).obj F).obj x).obj n //
        ∀ i, (s.1.obj i).bordism.grid.IsGlobular }) :=
  ⟨Equiv.refl _⟩

/-- `Bord_d^F` sits in `Bord_{d,uple}^F` naturally in bases, labels, multisimplices and the
simplicial degree, and naturally in `F`, as the simplices of globular bordisms. -/
theorem exists_inclusion_globular :
    ∃ ι : structuredBordism S d ⟶ upleStructuredBordism S d, ∀ F x n,
      Function.Injective (((ι.app F).app x).app n) ∧
        range (((ι.app F).app x).app n) = {s | ∀ i, (s.1.obj i).bordism.grid.IsGlobular} :=
  ⟨{ app := fun _ => { app := fun _ => Subfunctor.ι _, naturality := fun _ _ _ => rfl },
      naturality := fun _ _ _ => rfl }, fun _ _ _ =>
    ⟨Subtype.val_injective, Subtype.range_coe⟩⟩

/-- Example 4.4.3, globular: with the terminal structure the simplices are the chains of globular
compact bordisms, naturally in the simplicial degree. -/
theorem nonempty_equiv_globular_chains (n : SimplexCategoryᵒᵖ) (x : BordismIndex S d) :
    ∃ e : (((structuredBordism S d).obj (pointStructure S d)).obj x).obj n ≃
      { c : ComposableArrows (CompactBordism S x.1.1.unop x.1.2 x.2.unop) n.unop.len //
        ∀ i, (c.obj i).bordism.grid.IsGlobular }, ∀ s, (e s).1 = s.1.1 :=
  ⟨{ toFun := fun s => ⟨s.1.1, s.2⟩
     invFun := fun c => ⟨⟨c.1, PUnit.unit⟩, c.2⟩ }, fun _ => rfl⟩

/-- Over the point, the multiple version has a vertex that the globular one lacks. -/
theorem exists_not_globular_vertex :
    ∃ s : (((upleStructuredBordism manifolds 2).obj (pointStructure manifolds 2)).obj
      ((op pointCart, FinPointed.of 1), op (fun _ => ⦋1⦌))).obj (op ⦋0⦌),
      ¬ (s.1.obj 0).bordism.grid.IsGlobular := by
  let c : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ) := fun _ =>
    ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  refine ⟨⟨ComposableArrows.mk₀ (boxCompact (fun _ => ⦋1⦌) c), PUnit.unit⟩, fun h => ?_⟩
  obtain ⟨N, -, hsub, hagree⟩ := h 0 0
  obtain ⟨x, hx⟩ := planeOf_surjective (planePoint 0 1)
  have hx0 : planeCoord 0 (planeOf x) = ((0 : ℕ) : ℝ) := by
    rw [hx, planeCoord_planePoint_zero, Nat.cast_zero]
  have hx1 : planeCoord 1 (planeOf x) = ((1 : ℕ) : ℝ) := by
    rw [hx, planeCoord_planePoint_one, Nat.cast_one]
  have hN : x ∈ N := hsub ⟨hx0, mem_iInter₂.2 fun k hk => by
    obtain rfl : k = 1 := by fin_cases k <;> simp_all
    exact ⟨Or.inl (lt_of_lt_of_eq (by norm_num : ((0 : ℕ) : ℝ) < ((1 : ℕ) : ℝ)) hx1.symm),
      Or.inr hx1⟩⟩
  have he : planeCoord 1 (planeOf x) = ((0 : ℕ) : ℝ) :=
    ((Set.ext_iff.1 (hagree 1 (by decide) (Fin.last _)).2.1 x).1 ⟨hx1, hN⟩).1
  rw [hx1] at he
  norm_num at he

/-- Example: over the point, the plane cut along coinciding lines, with a function to the line as
structure, is a vertex of the globular version. -/
theorem nonempty_globular_lineStructure :
    Nonempty ((((structuredBordism manifolds 2).obj (lineStructure 2)).obj
      ((op pointCart, FinPointed.of 1), op (fun _ => ⦋1⦌))).obj (op ⦋0⦌)) := by
  let c : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ) := fun _ =>
    ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  exact ⟨⟨⟨ComposableArrows.mk₀ (boxCompact (fun _ => ⦋1⦌) c), ContMDiffMap.const (linePoint 0)⟩,
    fun _ => ((GermyTest.boxBordism_germy_iff (fun _ => ⦋1⦌) c).2 fun _ => rfl).2⟩⟩

/-- The globular simplices are not all simplices. -/
theorem exists_not_mem_globular :
    ∃ s : (((upleStructuredBordism manifolds 2).obj
      ((Functor.const _).obj ((Functor.const _).obj PUnit))).obj
        ((op pointCart, FinPointed.of 1), op (fun _ => ⦋1⦌))).obj (op ⦋0⦌),
      s ∉ (CompactBordism.globularSimplices pointCart 1 (fun _ : Fin 2 => ⦋1⦌)
        ((Functor.const _).obj ((Functor.const _).obj PUnit))).obj (op ⦋0⦌) := by
  obtain ⟨s, hs⟩ := exists_not_globular_vertex
  exact ⟨s, fun h => hs (h 0)⟩

end

end StructuredBordismTest

end StructuredSite

end Manifold
