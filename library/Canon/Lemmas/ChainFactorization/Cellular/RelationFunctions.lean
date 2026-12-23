/-
Functions on nodal surfaces that satisfy the relations between cells.
-/
import Canon.Lemmas.FurtherTheory.Costello.StableBasis

/-!
# Functions on nodal surfaces

`ChainFactorization.CellRelation` lists the relations between nodal surfaces: changes of
orientation, and rules that absorb small discs.  A function on the stable surfaces that respects
changes of orientation extends in exactly one way to a function on all nodal surfaces that satisfies
the relations.  So the relations identify no two chains of stable surfaces, and determine every
nodal surface as a chain of these.

## Main results

* `ChainFactorization.existsUnique_satisfies_cellRelation`
-/

universe v w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L} {m : ℤ}
  {M : Type v} [AddCommGroup M] [Module K M]

/-- A linear map on the cellular chains of the moduli space `G(α, β)` extends in exactly one way to
a function on the nodal surfaces of the same degree that satisfies the relations between cells. -/
theorem existsUnique_satisfies_cellRelation (φ : CellGroup K d α β m →ₗ[K] M) :
    ∃! f : CellList α β → M,
      (∀ l, ¬ (l.IsNodal ∧ l.degree d = m) → f l = 0) ∧
      (∀ l c l', l.IsNodal → l.degree d = m → CellRelation d l c l' → f l = (c : K) • f l') ∧
      ∀ l : SurfaceCell d α β m, f l.1 = φ (Submodule.Quotient.mk (Finsupp.single l 1)) := by
  let e := LinearEquiv.ofBijective (ofStable K d α β m)
    (FurtherTheory.Costello.bijective_ofStable K d α β m)
  have he (l : SurfaceCell d α β m) :
      e (Submodule.Quotient.mk (Finsupp.single l 1)) = nodalClass K d m l.1 :=
    FurtherTheory.Costello.ofStable_single K l
  refine ⟨fun l => φ (e.symm (nodalClass K d m l)), ⟨fun l hl => ?_, fun l c l' hl hm h => ?_,
    fun l => congrArg φ (e.symm_apply_eq.2 (he l).symm)⟩, ?_⟩
  · simp [nodalClass, freeCell, hl]
  · simp only [nodalClass_eq_of_relation ⟨hl, hm⟩ h, map_smul]
  · rintro g ⟨h0, hr, hs⟩
    have hg (l : CellList α β) :
        Finsupp.linearCombination K (fun l : NodalCell d α β m => g l.1)
          (freeCell K d α β m l) = g l := by
      by_cases h : l.IsNodal ∧ l.degree d = m
      · simp [freeCell, h]
      · simp [freeCell, h, h0 l h]
    let ψ : NodalGroup K d α β m →ₗ[K] M :=
      (cellRelations K d α β m).liftQ
        (Finsupp.linearCombination K fun l : NodalCell d α β m => g l.1) (by
          rw [cellRelations, Submodule.span_le]
          rintro _ ⟨l, c, l', hl, h, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hg, hg,
            hr l c l' hl.1 hl.2 h, sub_self])
    have hψ : ψ ∘ₗ e.toLinearMap = φ := by
      ext l
      exact (congrArg ψ (he l)).trans ((hg l.1).trans (hs l))
    funext l
    rw [← hψ]
    exact ((congrArg ψ (e.apply_symm_apply (nodalClass K d m l))).trans (hg l)).symm

end ChainFactorization
