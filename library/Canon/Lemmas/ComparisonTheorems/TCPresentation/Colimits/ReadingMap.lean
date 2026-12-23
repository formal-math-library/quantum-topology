/-
The reading map of the Duskin nerve on vertices and edges.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.NormalForms
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Reading
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# The reading map on vertices and edges

The map that reads maps to the Duskin nerve of a bicategory as diagrams is fully faithful, and every
transformation of diagrams is read from a homotopy between given maps.

* `ComparisonTheorems.TCPresentation.isFullyFaithful_read`: it is fully faithful.
* `ComparisonTheorems.TCPresentation.read_app_funSimplex`, `read_app_mapVertex`: its values.
* `ComparisonTheorems.TCPresentation.exists_edge_app_eq`: edges lift with given ends.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve
open CartesianMonoidalCategory InfinityCat
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K : SSet.{max v w w'}} {B : Type v} [Bicategory.{w, w'} B]

variable (K B) in
/-- The reading map is fully faithful. -/
theorem isFullyFaithful_read : InfinityCat.IsFullyFaithful (read K B) := by
  have hr := range_le_fullSubcomplex (read K B) (P := Set.univ) fun _ => Set.mem_univ _
  refine isFullyFaithful_of_lifting (Q := Set.univ) (Subcomplex.lift (read K B) hr)
    (Subcomplex.lift_ι _ _) fun i hi => ⟨fun {f g} sq => ?_⟩
  have := rlp_read K B i hi
  have sq' : CommSq f i (read K B) (g ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι) := ⟨by
    rw [← Category.assoc, ← sq.w, Category.assoc, Subcomplex.lift_ι]⟩
  exact ⟨⟨sq'.lift, sq'.fac_left, (cancel_mono (InfinityCat.fullSubcomplex _ Set.univ).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, sq'.fac_right])⟩⟩

/-- The map of the simplex of a map. -/
theorem yonedaEquiv_symm_funSimplex {n : ℕ} (c : tensorObj K Δ[n] ⟶ duskinNerve B) :
    SSet.yonedaEquiv.symm (TwoCells.funSimplex c) = MonoidalClosed.curry c :=
  MonoidalClosed.uncurry_injective
    ((uncurry_yonedaEquiv_symm_funSimplex c).trans (MonoidalClosed.uncurry_curry c).symm)

/-- The reading map sends the simplex of a map to its diagram of diagrams. -/
theorem read_app_funSimplex {n : ℕ} (c : tensorObj K Δ[n] ⟶ duskinNerve B) :
    (read K B).app _ (TwoCells.funSimplex c) = curry (Diagram.homEquiv.symm c) := by
  have h := prodEquiv_comp_read (Diagram.homEquiv.symm c)
  rw [prodEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  have h' := congrArg (fun φ => φ.app _ (SSet.yonedaEquiv (𝟙 Δ[n]))) h
  refine Eq.trans ?_ (h'.trans (toHom_app_id _))
  refine congrArg ((read K B).app _) ?_
  refine (SSet.yonedaEquiv.symm_apply_eq.1 (yonedaEquiv_symm_funSimplex c)).trans ?_
  exact (congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans (SSet.yonedaEquiv_comp _ _)

/-- The diagram at a vertex of a diagram of diagrams that does not depend on the vertex. -/
theorem curryObj_comap_fst {K L : SSet.{u}} (S : Diagram K B) (l : L _⦋0⦌) :
    Curry.obj (S.comap (fst K L)) l = ⟨S⟩ :=
  congrArg Diagrams.mk (Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl)

/-- The reading map sends the vertex of a map to its diagram. -/
theorem read_app_mapVertex (p : K ⟶ duskinNerve B) :
    (read K B).app _ (MapEdge.mapVertex p) = cellVertex ⟨Diagram.homEquiv.symm p⟩ :=
  (read_app_funSimplex _).trans (vertex_ext (by
    rw [homEquiv_symm_comp]
    exact curryObj_comap_fst _ _))

/-- An edge between the images of two vertices under a map that lifts against monomorphisms comes
from an edge. -/
theorem exists_edge_app_eq {S T : SSet.{u}} {p : S ⟶ T}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {x y : S _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ y)) : ∃ f : Edge x y, p.app _ f.edge = e.edge := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one x y
  have := hp ∂Δ[1].ι (inferInstanceAs (Mono ∂Δ[1].ι))
  have sq : CommSq σ ∂Δ[1].ι p (SSet.yonedaEquiv.symm e.edge) :=
    ⟨((boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      fin_cases i
      · exact e.tgt_eq.trans (congrArg (p.app _) h₁.symm)
      · exact e.src_eq.trans (congrArg (p.app _) h₀.symm)).symm⟩
  refine ⟨.mk (SSet.yonedaEquiv sq.lift) ((δ_one_yonedaEquiv _).trans (Eq.trans ?_ h₀))
    ((δ_zero_yonedaEquiv _).trans (Eq.trans ?_ h₁)), ?_⟩
  · exact congrArg (fun φ => φ.app _ (boundaryVertex 0 0)) sq.fac_left
  · exact congrArg (fun φ => φ.app _ (boundaryVertex 0 1)) sq.fac_left
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

end ComparisonTheorems.TCPresentation
