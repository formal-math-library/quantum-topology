/-
Being empty is constant on the path components of the spaces of structured bordisms.
-/
import Canon.Lemmas.Bordism.Higher.LabelTheory

/-!
# Empty bordisms along paths

A family of structured bordisms is empty as soon as one of its pullbacks is. So a bordism that is
joined by a path to an empty one is empty.

* `HigherBord.StableStrTuple.spatial_eq_empty_iff`: the statement about families.
* `HigherBord.PBordStrGamma.eq_empty_iff_of_π₀_mk_eq`: the statement about path components.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- A pullback of a family of structured bordisms along a map of vertex sets is empty exactly when
the family is. -/
theorem StableStrTuple.spatial_eq_empty_iff {m l l' : ℕ} {k : Fin d → ℕ}
    (p : StableStrTuple F E n d m k l) (f : Fin (l' + 1) → Fin (l + 1)) (β : Fin m) :
    (p.spatial f).1.2 β = ∅ ↔ p.1.2 β = ∅ := by
  refine ⟨fun h => ?_, fun h => congrArg (GraphInf.map f ⁻¹' ·) h⟩
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hG⟩ := hr β
  have hM {l : ℕ} (τ : StrSimplex F E r n d k l) : τ.graphInf = ∅ ↔ τ.M = ∅ := by
    rw [← Set.image_eq_empty (f := fun z : GraphInf F E d l => z.1.1), τ.image_graphInf,
      Set.image_eq_empty]
  rw [← hG, hM]
  refine σ.toPBordSimplex.M_eq_empty_of_spatial f ((hM (σ.spatial f)).1 ?_)
  rw [σ.graphInf_spatial f, hG]
  exact h

/-- Being empty is constant on the path components of the spaces of structured bordisms. -/
theorem PBordStrGamma.eq_empty_iff_of_π₀_mk_eq {m : SegalGamma} {K : (Fin d → SimplexCategory)ᵒᵖ}
    {x y : (((PBordStrGamma F E n d).obj m).obj K) _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (β : Fin m) : x.1.2 β = ∅ ↔ y.1.2 β = ∅ := by
  refine iff_of_eq (congrArg (SSet.π₀.lift
    (fun z : (((PBordStrGamma F E n d).obj m).obj K) _⦋0⦌ => z.1.2 β = ∅) fun u v e => ?_) h)
  exact (congrArg (fun z => z.1.2 β = ∅) e.src_eq).symm.trans
    ((propext ((StableStrTuple.spatial_eq_empty_iff e.edge _ β).trans
      (StableStrTuple.spatial_eq_empty_iff e.edge _ β).symm)).trans
        (congrArg (fun z => z.1.2 β = ∅) e.tgt_eq))

end HigherBord
