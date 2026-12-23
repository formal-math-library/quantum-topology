import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgeClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FullyFaithfulEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MorphismClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TriangleClass

/-!
# Edges between given objects as morphisms of the homotopy category

An edge of a Segal space with given ends gives a morphism of the homotopy category, triangles give
composites. In a discretely fibrant Segal space every morphism is
that of an edge, and two edges give one morphism exactly when a path joins them with constant
ends.

## Main definitions

* `HigherFusion.HomotopyCategory.homOf`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace HigherFusion

open PathGroupoid VertexFibreSimplex

namespace HomotopyCategory

open Canon.SimplicialSpace.HomotopyCategory

variable {X Y : SimplicialSpace} (hX : X.IsSegalSpace) {x y z : (X _⦋0⦌) _⦋0⦌}

/-- The morphism of an edge between two objects. -/
noncomputable def homOf (e : (X _⦋1⦌) _⦋0⦌) (h₀ : (X.vertexMap ⦋1⦌ 0).app _ e = x)
    (h₁ : (X.vertexMap ⦋1⦌ 1).app _ e = y) :
    (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩ :=
  SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋1⦌) e (Fin.forall_fin_two.2 ⟨h₀.symm, h₁.symm⟩))

/-- A triangle composes its short sides to its long one. -/
theorem homOf_triangle (T : (X _⦋2⦌) _⦋0⦌) {a b c : (X _⦋1⦌) _⦋0⦌}
    (ha : (X.δ 2).app _ T = a) (hb : (X.δ 0).app _ T = b) (hc : (X.δ 1).app _ T = c)
    (ha₀ : (X.vertexMap ⦋1⦌ 0).app _ a = x) (ha₁ : (X.vertexMap ⦋1⦌ 1).app _ a = y)
    (hb₀ : (X.vertexMap ⦋1⦌ 0).app _ b = y) (hb₁ : (X.vertexMap ⦋1⦌ 1).app _ b = z)
    (hc₀ : (X.vertexMap ⦋1⦌ 0).app _ c = x) (hc₁ : (X.vertexMap ⦋1⦌ 1).app _ c = z) :
    homOf hX a ha₀ ha₁ ≫ homOf hX b hb₀ hb₁ = homOf hX c hc₀ hc₁ := by
  subst ha hb hc
  have hv : ∀ i, ![x, y, z] i =
      (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op ⦋0⦌) T := fun i ↦ by
    fin_cases i
    · exact ha₀.symm.trans (vertexFibre.const_map_apply _ _ _ _)
    · exact ha₁.symm.trans (vertexFibre.const_map_apply _ _ _ _)
    · exact hb₁.symm.trans (vertexFibre.const_map_apply _ _ _ _)
  have h := HomClass.comp_triangle hX (x := x) (y := y) (z := z)
    (SSet.π₀.mk (vertexFibre.ofSimplex (b := ⦋2⦌) T hv)) (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg₂ (HomClass.comp hX)
      (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv _)).symm
      (congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv _)).symm
  · exact congrArg SSet.π₀.mk (vertexFibre.reindex_ofSimplex _ _ T hv _)

/-- An edge is invertible exactly when its morphism is an isomorphism. -/
theorem isInvertibleEdge_iff_isIso_homOf (e : (X _⦋1⦌) _⦋0⦌)
    (h₀ : (X.vertexMap ⦋1⦌ 0).app _ e = x) (h₁ : (X.vertexMap ⦋1⦌ 1).app _ e = y) :
    X.IsInvertibleEdge e ↔ IsIso (homOf hX e h₀ h₁) := by
  subst h₀ h₁
  exact isInvertibleEdge_iff_isIso hX e

/-- Maps of Segal spaces send morphisms of edges to those of their images. -/
theorem map_map_homOf (hY : Y.IsSegalSpace) (F : X ⟶ Y) (e : (X _⦋1⦌) _⦋0⦌)
    (h₀ : (X.vertexMap ⦋1⦌ 0).app _ e = x) (h₁ : (X.vertexMap ⦋1⦌ 1).app _ e = y) :
    (HomotopyCategory.map (hY := hY) F).map (homOf hX e h₀ h₁) =
      homOf hY ((F.app _).app _ e)
        ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) _) e).symm.trans
            (congrArg ((F.app _).app _) h₀))
        ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) _) e).symm.trans
            (congrArg ((F.app _).app _) h₁)) := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext rfl (funext fun i ↦ ?_))
  refine (Category.assoc _ _ _).trans ?_
  rw [SSet.const_comp]
  fin_cases i <;> rfl

variable (hF : X.IsDiscretelyFibrant)

include hF

/-- Every morphism is that of an edge. -/
theorem exists_homOf (f : (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩) :
    ∃ e h₀ h₁, homOf hX e h₀ h₁ = f := by
  have := hX.isKan
  have := hF.fibration_edgeEnds
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective f
  let b : (X _⦋0⦌ ⊗ X _⦋0⦌ : SSet.{0}) _⦋1⦌ :=
    ((VertexFibreSimplex.edge s 1).edge, (VertexFibreSimplex.edge s 0).edge)
  have hδ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∧
      SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hv : ∀ {l : SimplexCategoryᵒᵖ} (σ : (X _⦋1⦌).obj l), (edgeEnds X).app l σ =
      ((X.vertexMap ⦋1⦌ 1).app l σ, (X.vertexMap ⦋1⦌ 0).app l σ) := fun σ ↦ by
    rw [vertexMap, vertexMap, ← hδ.1, ← hδ.2]
    rfl
  obtain ⟨r, hr, hp⟩ := exists_lift_edge (edgeEnds X) s.simplex 0 b (by
    rw [hv]
    exact Prod.ext (VertexFibreSimplex.edge s 1).tgt_eq (VertexFibreSimplex.edge s 0).tgt_eq)
  have hb : (edgeEnds X).app _ ((X _⦋1⦌).δ 1 r) = (y, x) := by
    refine (SSet.δ_naturality_apply (edgeEnds X) 1 r).trans ?_
    rw [hp]
    exact Prod.ext (VertexFibreSimplex.edge s 1).src_eq (VertexFibreSimplex.edge s 0).src_eq
  rw [hv] at hb
  refine ⟨(X _⦋1⦌).δ 1 r, congrArg Prod.snd hb, congrArg Prod.fst hb, ?_⟩
  refine π₀_mk_eq_of_related ⟨SSet.Edge.mk r rfl hr, fun i ↦ ?_⟩
  refine triangle_congr (a := SSet.Edge.id _) (b := VertexFibreSimplex.edge s i)
    (c := VertexFibreSimplex.edge s i) (by rw [cls_id, Category.id_comp])
    (MultiSimplicialSpace.ofSimplex_edge _ _ i).symm ?_ rfl
  rw [hv] at hp
  fin_cases i
  · exact (congrArg Prod.snd hp).symm
  · exact (congrArg Prod.fst hp).symm

/-- Edges with one morphism are joined by a path with constant ends. -/
theorem exists_path_of_homOf_eq {e e' : (X _⦋1⦌) _⦋0⦌}
    {h₀ : (X.vertexMap ⦋1⦌ 0).app _ e = x} {h₁ : (X.vertexMap ⦋1⦌ 1).app _ e = y}
    {h₀' : (X.vertexMap ⦋1⦌ 0).app _ e' = x} {h₁' : (X.vertexMap ⦋1⦌ 1).app _ e' = y}
    (h : homOf hX e h₀ h₁ = homOf hX e' h₀' h₁') :
    ∃ r : SSet.Edge e e', (r.map (X.vertexMap ⦋1⦌ 0)).edge = (SSet.Edge.id x).edge ∧
      (r.map (X.vertexMap ⦋1⦌ 1)).edge = (SSet.Edge.id y).edge := by
  have := hX.isKan
  have := hF.fibration_edgeEnds
  obtain ⟨r, hr⟩ := π₀_mk_eq_iff_related.1 h
  have hδ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ∧
      SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  have hv : ∀ {l : SimplexCategoryᵒᵖ} (σ : (X _⦋1⦌).obj l), (edgeEnds X).app l σ =
      ((X.vertexMap ⦋1⦌ 1).app l σ, (X.vertexMap ⦋1⦌ 0).app l σ) := fun σ ↦ by
    rw [vertexMap, vertexMap, ← hδ.1, ← hδ.2]
    rfl
  have side₀ : cls ((r.map (X.vertexMap ⦋1⦌ 0)).ofEq h₀ h₀') = 𝟙 (PathGroupoid.vertex x) := by
    refine (Category.id_comp _).symm.trans ?_
    rw [← cls_id]
    exact triangle_congr (hr 0) (MultiSimplicialSpace.ofSimplex_edge _ _ _) rfl
      (MultiSimplicialSpace.ofSimplex_edge _ _ _)
  have side₁ : cls ((r.map (X.vertexMap ⦋1⦌ 1)).ofEq h₁ h₁') = 𝟙 (PathGroupoid.vertex y) := by
    refine (Category.id_comp _).symm.trans ?_
    rw [← cls_id]
    exact triangle_congr (hr 1) (MultiSimplicialSpace.ofSimplex_edge _ _ _) rfl
      (MultiSimplicialSpace.ofSimplex_edge _ _ _)
  obtain ⟨s₀⟩ := nonempty_compStruct (a := (r.map (X.vertexMap ⦋1⦌ 0)).ofEq h₀ h₀')
    (b := SSet.Edge.id x) (c := SSet.Edge.id x) (by rw [side₀, Category.id_comp])
  obtain ⟨s₁⟩ := nonempty_compStruct (a := (r.map (X.vertexMap ⦋1⦌ 1)).ofEq h₁ h₁')
    (b := SSet.Edge.id y) (c := SSet.Edge.id y) (by rw [side₁, Category.id_comp])
  obtain ⟨r', hr'⟩ := exists_edge_over_degenerate (edgeEnds X) r
    (z := ((y, x) : (X _⦋0⦌ ⊗ X _⦋0⦌ : SSet.{0}) _⦋0⦌))
    ((hv e).trans (Prod.ext h₁ h₀)) ((hv e').trans (Prod.ext h₁' h₀'))
    (SSet.Edge.CompStruct.mk (s₁.simplex, s₀.simplex)
      ((Prod.ext s₁.d₂ s₀.d₂).trans (hv r.edge).symm) (Prod.ext s₁.d₀ s₀.d₀)
      (Prod.ext s₁.d₁ s₀.d₁))
  rw [hv] at hr'
  exact ⟨r', congrArg Prod.snd hr', congrArg Prod.fst hr'⟩

end HomotopyCategory

end HigherFusion
