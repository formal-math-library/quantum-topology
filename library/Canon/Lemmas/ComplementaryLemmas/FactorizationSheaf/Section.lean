import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Single coCartesian sections

The vertices of the coCartesian sections of `q` over a map `f`, without parameters, are the maps
over `f` that send every edge to a coCartesian edge.

## Main definitions and results

* `ComplementaryLemmas.coCartesianSectionVertex`: the vertex of a map;
* `ComplementaryLemmas.homVertexEquiv_symm_comp`: the map of a vertex lies over `f`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {E B K : SSet.{u}} {q : E ⟶ B} {f : K ⟶ B}

/-- The map of a coCartesian section over `f` lies over `f`. -/
theorem homVertexEquiv_symm_comp
    (A : (coCartesianSections q (fst K Δ[0] ≫ f) : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K E).symm A.1.1 ≫ q = f := by
  have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (𝟙 _ ≫ (coCartesianSections q (fst K Δ[0] ≫ f)).ι ≫ fst _ _) A
  refine (congrArg (· ≫ q) h).trans ?_
  rw [Category.assoc, uncurry_coCartesianSections_comp, lift_whiskerLeft_assoc, lift_fst_assoc,
    Category.id_comp]

/-- A map over `f` that sends every edge to a coCartesian edge, as a coCartesian section. -/
def coCartesianSectionVertex (s : K ⟶ E) (hs : s ≫ q = f)
    (hc : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (s.app _ e)) :
    (coCartesianSections q (fst K Δ[0] ≫ f) : SSet.{u}) _⦋0⦌ :=
  ⟨(homVertexEquiv K E s, stdSimplex.obj₀Equiv.symm 0), by
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 hc⟩
    refine (homVertexEquiv K B).symm.injective (Eq.trans hs ?_)
    refine Eq.trans ?_ (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _).symm
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_fst_assoc,
      lift_fst_assoc, Category.id_comp]⟩

theorem homVertexEquiv_symm_coCartesianSectionVertex (s : K ⟶ E) (hs : s ≫ q = f)
    (hc : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (s.app _ e)) :
    (homVertexEquiv K E).symm (coCartesianSectionVertex s hs hc).1.1 = s :=
  (homVertexEquiv K E).symm_apply_apply s

end ComplementaryLemmas
