import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.InfinityCat.EquivalenceSliceVertices
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationLift
import Canon.Lemmas.SSet.FunctorComplexHo

/-!
# Functors between the fibres of a trivial fibration

The fibres of a trivial fibration are contractible.  So any two functors into a fibre are naturally
equivalent, and every functor from one fibre to another is induced by each edge between the two
points of the base.

## Main results

* `ComplementaryLemmas.areEquivalentFunctors_of_comp_eq`: lifts along a trivial fibration are unique up to
  natural equivalence.
* `ComplementaryLemmas.areEquivalentFunctors_fiber`
* `ComplementaryLemmas.isFibreTransport_of_trivialFibrations`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace ComplementaryLemmas

variable {A Z S : SSet.{u}} {p : Z ⟶ S}

/-- Equal functors are naturally equivalent. -/
theorem areEquivalentFunctors_of_eq {F G : A ⟶ Z} (h : F = G) :
    InfinityCat.AreEquivalentFunctors F G :=
  h ▸ ⟨Iso.refl _⟩

/-- Functors into the source of a trivial fibration with the same image are naturally
equivalent. -/
theorem areEquivalentFunctors_of_comp_eq (hp : trivialFibrations p) {F G : A ⟶ Z}
    (h : F ≫ p = G ≫ p) : InfinityCat.AreEquivalentFunctors F G := by
  obtain ⟨e, he⟩ := InfinityCat.exists_isInvertibleEdge_of_trivialFibrations
    (trivialFibrations_ihom_map hp A) (diagramVertex F) (diagramVertex G)
    (by rw [ihom_map_app_diagramVertex, ihom_map_app_diagramVertex, h])
  exact nonempty_hoIso_of_edge e he

/-- Any two functors into a fibre of a trivial fibration are naturally equivalent. -/
theorem areEquivalentFunctors_fiber (hp : trivialFibrations p) {s : S _⦋0⦌}
    (F G : A ⟶ fiber p s) : InfinityCat.AreEquivalentFunctors F G :=
  areEquivalentFunctors_of_comp_eq
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback p (SSet.const s)) hp)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Along an edge of the base of a trivial fibration every functor between the fibres over its ends
is induced by the edge. -/
theorem isFibreTransport_of_trivialFibrations (hp : trivialFibrations p) {g : S _⦋1⦌}
    {x y : S _⦋0⦌} (hx : S.δ 1 g = x) (hy : S.δ 0 g = y) (F : fiber p x ⟶ fiber p y) :
    IsFibreTransport p g F := by
  have h₀ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      snd (fiber p x) Δ[1] ≫ yonedaEquiv.symm g = SSet.const x := by
    rw [lift_snd_assoc, const_comp, ← hx]
    exact congrArg _ (InfinityCat.yonedaEquiv_symm_app_zero g)
  have h₁ : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      snd (fiber p x) Δ[1] ≫ yonedaEquiv.symm g = SSet.const y := by
    rw [lift_snd_assoc, const_comp, ← hy]
    exact congrArg _ (InfinityCat.yonedaEquiv_symm_app_one g)
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := InfinityCat.exists_cylinder_lift_of_trivialFibrations hp
    (⊥ : (fiber p x).Subcomplex) (fst _ _ ≫ (⊥ : (fiber p x).Subcomplex).ι ≫ pullback.fst _ _)
    (pullback.fst _ _) (F ≫ pullback.fst _ _) (snd (fiber p x) Δ[1] ≫ yonedaEquiv.symm g)
    (by
      ext d b
      exact absurd b.2 (by simp))
    (by
      ext d b
      exact absurd b.2 (by simp))
    (by
      ext d b
      exact absurd b.1.2 (by simp))
    (by rw [pullback.condition, comp_const]; exact h₀.symm)
    (by rw [Category.assoc, pullback.condition, comp_const, comp_const]; exact h₁.symm)
  exact ⟨H, hH₀, hH₁, hH, fun c n σ τ _ sq =>
    (hp _ (MorphismProperty.monomorphisms.infer_property Λ[n + 2, 0].ι)).sq_hasLift sq⟩

end ComplementaryLemmas
