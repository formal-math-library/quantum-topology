import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction

/-!
# Horn fillers pulled back along retractions

Let a Kan complex have pullbacks along continuous maps of its standard simplices to themselves.
A horn of a subcomplex has a filler in the complex, and pulling it back along a retraction of the
simplex onto the horn gives a filler each point of which lies over a face in the subcomplex.

## Main results

* `CobordismLow.Stage.kanComplex_of_pullback`: subcomplexes closed under such pullbacks are Kan.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace CobordismLow.Stage

/-- A subcomplex of a Kan complex with pullbacks is a Kan complex when it contains the pullback of
each simplex along a map every point of which goes into a face lying in the subcomplex. -/
theorem kanComplex_of_pullback {X : SSet.{0}} [SSet.KanComplex X] (A : X.Subcomplex)
    (pull : ∀ {l : ℕ}, C(Canon.TopologicalSimplex l, Canon.TopologicalSimplex l) →
      X _⦋l⦌ → X _⦋l⦌)
    (hpull : ∀ {l : ℕ} (ρ : C(Canon.TopologicalSimplex (l + 1), Canon.TopologicalSimplex (l + 1)))
      (x : X _⦋l + 1⦌) (j : Fin (l + 2)),
      ρ.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ j)) =
        Canon.TopologicalSimplex.map (SimplexCategory.δ j) →
      X.map (SimplexCategory.δ j).op (pull ρ x) = X.map (SimplexCategory.δ j).op x)
    (hA : ∀ {l : ℕ} (ρ : C(Canon.TopologicalSimplex (l + 1), Canon.TopologicalSimplex (l + 1)))
      (x : X _⦋l + 1⦌),
      (∀ s, ∃ j, X.map (SimplexCategory.δ j).op x ∈ A.obj (op ⦋l⦌) ∧
        ∃ t, ρ s = Canon.TopologicalSimplex.map (SimplexCategory.δ j) t) →
      pull ρ x ∈ A.obj (op ⦋l + 1⦌)) :
    SSet.KanComplex (A : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  have hf' : SSet.horn.IsCompatible fun j hj ↦ f j hj ≫ A.ι := by
    cases l with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.iff.1 inferInstance (fun j hj ↦ f j hj ≫ A.ι) hf'
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := Canon.TopologicalSimplex.exists_hornRetraction i
  choose sel hsel using hcov
  let ρ₀ : Canon.TopologicalSimplex (l + 1) → Canon.TopologicalSimplex (l + 1) := fun x ↦
    Canon.TopologicalSimplex.map (SimplexCategory.δ (sel x).1) (r (sel x) ⟨x, hsel x⟩)
  have hρc : Continuous ρ₀ := by
    refine (locallyFinite_of_finite C).continuous (iUnion_eq_univ_iff.2 fun x ↦ ⟨sel x, hsel x⟩)
      hC fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    exact ((Canon.TopologicalSimplex.map (SimplexCategory.δ j.1)).continuous.comp
      (r j).continuous).congr fun x ↦ hov j (sel x.1) x.1 x.2 (hsel x.1)
  let ρ : C(Canon.TopologicalSimplex (l + 1), Canon.TopologicalSimplex (l + 1)) := ⟨ρ₀, hρc⟩
  let x : X _⦋l + 1⦌ := SSet.yonedaEquiv τ
  have hxface : ∀ j (hj : j ≠ i), X.map (SimplexCategory.δ j).op x =
      (SSet.yonedaEquiv (f j hj)).1 := fun j hj ↦ by
    rw [show X.map (SimplexCategory.δ j).op x =
        SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ τ) from
      (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm, hτ j hj]
    rfl
  have hy : pull ρ x ∈ A.obj (op ⦋l + 1⦌) := hA ρ x fun s ↦
    ⟨(sel s).1, by rw [hxface _ (sel s).2]; exact (SSet.yonedaEquiv (f _ _)).2, _, rfl⟩
  refine ⟨SSet.yonedaEquiv.symm ⟨pull ρ x, hy⟩, fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans (Subtype.ext ?_)
  refine Eq.trans (hpull ρ x j ?_) (hxface j hj)
  refine ContinuousMap.ext fun u ↦ ?_
  obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
  exact (hov ⟨j, hj⟩ _ _ hu (hsel _)).symm.trans (by rw [hr])

end CobordismLow.Stage
