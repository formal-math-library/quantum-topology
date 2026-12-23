import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.InfinityCat.SliceFamily
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Cocones on a simplex and on its last vertex

For a diagram on a small shape in a quasicategory, restriction of the cocones with a given vertex
from a simplex of the shape to its last vertex is a weak equivalence.

See more: Lurie, *Higher topos theory*, Proposition 4.2.3.10.

## Main results

* `InfinityCat.trivialFibrations_sliceOverRestrict`
* `InfinityCat.isWeakEquivalence_sliceFamily_lastVertex`
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat

/-- If restriction of slices is a trivial fibration, so is restriction of cocones with vertex in
a family. -/
theorem trivialFibrations_sliceOverRestrict {D B N N' : SSet.{w}} (π : B ⟶ D) (i : N' ⟶ N)
    {q : N ⟶ D} (hi : trivialFibrations (altSlice.restrict i q)) :
    trivialFibrations (sliceOver.restrict π i (q := q) rfl) := by
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{w}).rlp)
    (f := pullback.fst _ _) (g := altSlice.restrict i q) (f' := pullback.fst _ _) ?_ hi
  refine IsPullback.of_bot (v₂₁ := sliceOver.proj π (i ≫ q)) (v₂₂ := altSlice.forget (i ≫ q))
    (h₃₁ := π) ?_ ?_ (IsPullback.of_hasPullback _ π)
  · rw [sliceOver.restrict_proj, altSlice.restrict_forget]
    exact IsPullback.of_hasPullback (altSlice.forget q) π
  · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
    simp

/-- The point and the simplices, in two universes. -/
noncomputable def simplexTwoUniverses (n : ℕ) :
    (Δ[0] : SSet.{max u v}) ⊗ Δ[n] ≅ SSet.uliftFunctor.{u, v}.obj (Δ[n] : SSet.{v}) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2)⟩
      invFun := fun z => (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0),
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down))
      left_inv := fun _ => Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
        rfl
      right_inv := fun _ => rfl }) fun _ => rfl

variable {D : SSet.{max u v}} [Quasicategory D] {K : SSet.{v}}
  (q : SSet.uliftFunctor.{u, v}.obj K ⟶ D) (x : D _⦋0⦌)

/-- Restriction of cocones from a simplex to its last vertex is a weak equivalence. -/
theorem isWeakEquivalence_sliceFamily_lastVertex {n : ℕ} (s : (Δ[n] : SSet.{v}) ⟶ K) :
    HigherCat.IsWeakEquivalence ((sliceFamily q x).map
      (Over.homMk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) :
        Over.mk (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ s) ⟶
          Over.mk s).op) := by
  let l := SSet.uliftFunctor.{u, v}.map
    (stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)))
  let e := simplexTwoUniverses.{v, u} n
  let i : (Δ[0] : SSet.{max u v}) ⟶ (Δ[0] : SSet.{max u v}) ⊗ Δ[n] :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)))
  let e₀ : SSet.uliftFunctor.{u, v}.obj (Δ[0] : SSet.{v}) ≅ (Δ[0] : SSet.{max u v}) :=
    (simplexTwoUniverses.{v, u} 0).symm ≪≫
      ⟨snd _ _, lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
        by simp⟩
  have hl : l = (e₀.hom ≫ i) ≫ e.hom := by
    ext d z
    rfl
  let q₁ := shapeDiagram q (Over.mk s)
  let π : (Δ[0] : SSet.{max u v}) ⟶ D := SSet.const x
  have h₁ : HigherCat.IsWeakEquivalence (sliceOver.restrict π i (q := e.hom ≫ q₁) rfl) :=
    HigherCat.isWeakEquivalence_of_rlp_monomorphisms (trivialFibrations_sliceOverRestrict π i
      (altSlice.trivialFibrations_restrict_lastVertices (Δ[0] : SSet.{max u v}) n (e.hom ≫ q₁)))
  have := sliceOver.isIso_restrict (π := π) e.hom (q := q₁) rfl
  have := sliceOver.isIso_restrict (π := π) e₀.hom (q := i ≫ e.hom ≫ q₁) rfl
  have key : HigherCat.IsWeakEquivalence ((sliceOver.restrict π e.hom (q := q₁) rfl ≫
      sliceOver.restrict π i rfl) ≫ sliceOver.restrict π e₀.hom rfl) :=
    ((HigherCat.isWeakEquivalence_of_isIso _).comp h₁).comp (HigherCat.isWeakEquivalence_of_isIso _)
  rw [sliceOver.restrict_comp, sliceOver.restrict_comp,
    sliceOver.restrict_congr ((Category.assoc _ _ _).symm.trans hl.symm)] at key
  exact key

end InfinityCat
