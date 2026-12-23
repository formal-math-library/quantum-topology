import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoSquare

/-!
# Edges between edges of a quasi-category

The edges of a quasi-category `Q` are the vertices of a quasi-category over `Q × Q`.  Its own edges
are commutative squares, and they are invertible if they are so at both ends.

## Main results

* `ComplementaryLemmas.CosmosLink.exists_edge_arrowEnd`: a commutative square of the homotopy category is
  an edge between edges.
* `ComplementaryLemmas.CosmosLink.isInvertibleEdge_of_isPullback_ends`: invertible edges of a pullback of
  the quasi-category of edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace ComplementaryLemmas.CosmosLink

variable (Q : SSet.{u}) [Quasicategory Q]

/-- The map from the edges of a quasi-category to their ends is an inner fibration. -/
instance innerFibration_arrowEnds :
    InnerFibration (CartesianMonoidalCategory.lift (arrowEnd Q 1) (arrowEnd Q 0)) := by
  refine ⟨fun A₀ B₀ f₀ hf₀ => ?_⟩
  obtain ⟨i, h0, hn⟩ := hf₀
  refine ⟨fun {a b} sq => ?_⟩
  have h₁ := congrArg (· ≫ fst Q Q) sq.w
  have h₀ := congrArg (· ≫ snd Q Q) sq.w
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₀
  obtain ⟨k, hk, -, hk₀, hk₁⟩ := exists_edges_of_innerAnodyne (p := Limits.terminal.from Q)
    Λ[_, i] (innerAnodyneExtensions.horn_ι h0 hn) (curry (Limits.terminal.from _))
    (b ≫ snd _ _) (b ≫ fst _ _) a (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (uncurry_injective (Subsingleton.elim _ _)) h₀ h₁
  exact ⟨⟨⟨k, hk, CartesianMonoidalCategory.hom_ext _ _ (by simp [hk₁]) (by simp [hk₀])⟩⟩⟩

variable {Q}

/-- **A commutative square of the homotopy category is one of the quasi-category**: two edges, and
edges between their starts and between their ends that commute with them, are joined by an edge. -/
theorem exists_edge_arrowEnd {v v' : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌} {a b c d : Q _⦋0⦌}
    (top : Edge a b) (bot : Edge c d) (left : Edge a c) (right : Edge b d)
    (hv : ihomEdge v = top.edge) (hv' : ihomEdge v' = bot.edge)
    (h : homMk top.toTruncated ≫ homMk right.toTruncated =
      homMk left.toTruncated ≫ homMk bot.toTruncated) :
    ∃ e : Edge v v', (arrowEnd Q 0).app _ e.edge = left.edge ∧
      (arrowEnd Q 1).app _ e.edge = right.edge := by
  obtain ⟨z, h₁, h₂, h₃, h₄⟩ := exists_square_of_homMk_eq top right left bot h
  have side (i : Fin 2) (t : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
      (ht : t = (stdSimplex.objEquiv.symm (𝟙 _), (SSet.const (yonedaEquiv (stdSimplex.δ i))).app _
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) :
      ihomEdge (((ihom (Δ[1] : SSet.{u})).obj Q).δ i (yonedaEquiv (curry z))) = z.app _ t := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_comp, ihomEdge_app, uncurry_curry, ht]
    rfl
  have value (i : Fin 2) (t : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
      (ht : t = ((SSet.const (stdSimplex.obj₀Equiv.symm i)).app _
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)), stdSimplex.objEquiv.symm (𝟙 _))) :
      (arrowEnd Q i).app _ (yonedaEquiv (curry z)) = z.app _ t := by
    rw [← yonedaEquiv_comp, curry_arrowEnd, ht]
    rfl
  refine ⟨Edge.mk (yonedaEquiv (curry z)) (ihomEdge_injective ?_) (ihomEdge_injective ?_), ?_, ?_⟩
  · refine (side 1 _ (Prod.ext ?_ ?_)).trans (h₁.trans hv.symm) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine (side 0 _ (Prod.ext ?_ ?_)).trans (h₄.trans hv'.symm) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine (value 0 _ (Prod.ext ?_ ?_)).trans h₃ <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine (value 1 _ (Prod.ext ?_ ?_)).trans h₂ <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- An edge between edges is invertible if it is so at both ends. -/
theorem isInvertibleEdge_of_arrowEnd {v v' : ((ihom (Δ[1] : SSet.{u})).obj Q) _⦋0⦌} (e : Edge v v')
    (h : ∀ i, Q.IsInvertibleEdge ((arrowEnd Q i).app _ e.edge)) :
    ((ihom (Δ[1] : SSet.{u})).obj Q).IsInvertibleEdge e.edge :=
  isInvertibleEdge_of_components e fun k => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    exact h i

/-- A pair of invertible edges is invertible. -/
theorem isInvertibleEdge_prod {X Y : SSet.{u}} {a : X _⦋1⦌} {b : Y _⦋1⦌} (ha : X.IsInvertibleEdge a)
    (hb : Y.IsInvertibleEdge b) :
    (X ⊗ Y : SSet.{u}).IsInvertibleEdge ((a, b) : X _⦋1⦌ × Y _⦋1⦌) := by
  obtain ⟨I⟩ := ha
  obtain ⟨J⟩ := hb
  exact ⟨{
    inv := Edge.mk ((I.inv.edge, J.inv.edge) : X _⦋1⦌ × Y _⦋1⦌)
      (Prod.ext I.inv.src_eq J.inv.src_eq) (Prod.ext I.inv.tgt_eq J.inv.tgt_eq)
    homInvId := Edge.CompStruct.mk ((I.homInvId.simplex, J.homInvId.simplex) : X _⦋2⦌ × Y _⦋2⦌)
      (Prod.ext I.homInvId.d₂ J.homInvId.d₂) (Prod.ext I.homInvId.d₀ J.homInvId.d₀)
      (Prod.ext I.homInvId.d₁ J.homInvId.d₁)
    invHomId := Edge.CompStruct.mk ((I.invHomId.simplex, J.invHomId.simplex) : X _⦋2⦌ × Y _⦋2⦌)
      (Prod.ext I.invHomId.d₂ J.invHomId.d₂) (Prod.ext I.invHomId.d₀ J.invHomId.d₀)
      (Prod.ext I.invHomId.d₁ J.invHomId.d₁) }⟩

/-- Given a simplicial set over the ends of the edges of a quasi-category, an edge of its pullback
is invertible if its image in that simplicial set is. -/
theorem isInvertibleEdge_of_isPullback_ends {E S : SSet.{u}} [Quasicategory S]
    {t : E ⟶ (ihom (Δ[1] : SSet.{u})).obj Q} {p : E ⟶ S} {g : S ⟶ Q ⊗ Q}
    (sq : IsPullback t p (CartesianMonoidalCategory.lift (arrowEnd Q 1) (arrowEnd Q 0)) g)
    {x y : E _⦋0⦌} (e : Edge x y) (he : S.IsInvertibleEdge (p.app _ e.edge)) :
    E.IsInvertibleEdge e.edge := by
  have hp : InnerFibration p := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  have := quasicategory_tensorObj Q Q
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp e (.of_isPullback sq
    (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_arrowEnds Q) (e.map t)
      (isInvertibleEdge_of_arrowEnd (e.map t) fun i => ?_))) he
  obtain ⟨I⟩ := he
  have h := congrArg (fun f => f.app _ e.edge) sq.w
  fin_cases i
  · exact ⟨(I.map (g ≫ snd Q Q)).ofEq (congrArg Prod.snd h).symm⟩
  · exact ⟨(I.map (g ≫ fst Q Q)).ofEq (congrArg Prod.fst h).symm⟩

end ComplementaryLemmas.CosmosLink

end
