/-
The first power of a row and the infinity-category underlying it.
-/
import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport

/-!
# The first power and the underlying infinity-category

With no tensor products the first power of a symmetric monoidal infinity-category is equivalent to
the infinity-category underlying it, by evaluation at the identity of `⟨1⟩`.

## Main results

* `HigherCat.Bridge.exists_trivialFibration_deltaPower_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat.Bridge

open InfinityCat

/-- Evaluation at the identity of `⟨k⟩` is a trivial fibration from the `k`-th power with no
tensor products onto the fibre over `⟨k⟩`. -/
theorem exists_trivialFibration_deltaPower_fibre {V : SSet.{u}} (q : V ⟶ NFin.{u})
    (hq : IsCoCartesianFibration q) (k : ℕ) :
    ∃ e : (deltaPower q 0 k : SSet.{u}) ⟶ (fibre q (NFin.pt k) : SSet.{u}),
      (MorphismProperty.monomorphisms SSet.{u}).rlp e ∧ e ≫ (fibre q (NFin.pt k)).ι =
        lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))))) (𝟙 _) ≫
          MonoidalClosed.uncurry ((deltaPower q 0 k).ι ≫ fst _ _) := by
  let x₀ : (gammaUnder.{u}.obj (op (k : SegalGamma))) _⦋0⦌ :=
    nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))
  let g : NDelta.{u} 0 ⟶ NFin.{u} :=
    lift (SSet.const x₀) (𝟙 _) ≫ gammaBase.{u} 0 (k : SegalGamma)
  let v₀ : (NDelta.{u} 0) _⦋0⦌ := nerveEquiv.symm (op (DeltaN.of fun i => i.elim0))
  have hg : g = SSet.const (NFin.pt k) := by
    rw [← Category.id_comp g, NDelta.hom_zero_ext _ (𝟙 _) (SSet.const v₀), SSet.const_comp]
    refine congrArg SSet.const (ComposableArrows.ext₀ ?_)
    exact ULift.ext _ _ (mul_one _)
  let π : (fibre q (NFin.pt k) : SSet.{u}) ⟶ NDelta.{u} 0 := SSet.const v₀
  have w : (fibre q (NFin.pt k)).ι ≫ q = π ≫ g := by
    rw [hg, SSet.comp_const]
    exact fibre_ι_comp q _
  have sq : IsPullback (fibre q (NFin.pt k)).ι π q g :=
    IsPullback.mk' w (fun _ _ _ h _ => (cancel_mono (fibre q (NFin.pt k)).ι).1 h)
    fun T u v huv => by
      rw [hg, SSet.comp_const] at huv
      exact ⟨Subcomplex.lift u (range_le_fibre q _ u huv), Subcomplex.lift_ι _ _,
        NDelta.hom_zero_ext _ _ _⟩
  obtain ⟨e, -, he, hrlp⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj k)) (g := gammaBase.{u} 0 (k : SegalGamma))
    Under.mkIdInitial sq
  exact ⟨e, hrlp, he⟩

end HigherCat.Bridge
