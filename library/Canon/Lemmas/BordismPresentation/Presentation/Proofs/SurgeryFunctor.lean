/-
The functor of rules of surgery.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Birth.Chain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.BirthCancel.NearValue
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Functor
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.NearValue

/-!
# Rules of surgery give a functor

The near value of a Morse function is unchanged along paths of Morse functions and by cancelling
pairs, hence the same for all Morse functions on a bordism.  So the values under rules of surgery
depend on the class of the bordism alone and define a functor which extends the given values of
diffeomorphisms and of the pieces of slabs.

## Main results

* `BordismPresentation.Surgery.Rules.HasValue.eq_of_hasValue`: independence of the function.
* `BordismPresentation.Surgery.Rules.exists_slabFunctor`: the functor.
-/

open scoped Manifold ContDiff Topology
open Set Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D] {R : Rules D} {L M : ClosedOrientedManifold 2}
  {W : BordismB L M} {f g : W.carrier → ℝ} {a b : ℝ} {v w : R.obj L ⟶ R.obj M}

/-- Any two Morse functions on a bordism with the same interval have the same near values. -/
theorem nearValue_iff_of_isMorseFunctionOn (R : Rules D) (hf : IsMorseFunctionOn W f a b)
    (hg : IsMorseFunctionOn W g a b) (v : R.obj L ⟶ R.obj M) :
    R.NearValue W f a b v ↔ R.NearValue W g a b v := by
  refine Iff.of_eq (hf.apply_eq_of_invariant hg
    (Φ := fun h => R.NearValue W h a b v) (fun h k hp => propext ?_)
    fun G G' p q c η i hG hG' hpair ha hb =>
      propext (R.nearValue_iff_of_isCancellingPair hG hG' hpair ha hb v))
  obtain ⟨K, hK, rfl, rfl, ⟨ε, hε, hcol⟩, hm⟩ := hp
  exact R.nearValue_iff_of_path hK hε hcol hm v

/-- **Independence.**  The value does not depend on the Morse function. -/
theorem HasValue.eq_of_hasValue (hv : R.HasValue W f a b v) (hw : R.HasValue W g a b w) :
    v = w := by
  have hf := hv.isMorseFunctionOn
  have hg := hw.isMorseFunctionOn
  exact ((nearValue_iff_hasValue hg hw.injOn).1 ((R.nearValue_iff_of_isMorseFunctionOn hf hg v).1
    ((nearValue_iff_hasValue hf hv.injOn).2 hv))).unique hw

/-- **Rules of surgery give a functor**: values of all morphisms which compose, are those of the
diffeomorphisms on their classes and are those of the pieces of slabs. -/
theorem exists_slabFunctor (R : Rules D) :
    ∃ G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M),
      (∀ {L M N : ClosedOrientedManifold 2} (x : L ⟶ M) (y : M ⟶ N), G (x ≫ y) = G x ≫ G y) ∧
      (∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M) (hx : Generation.diffeoClasses 2 x),
        G x = R.map x hx) ∧
      ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (P : Piece x) {W : BordismB L M}
        {f : W.carrier → ℝ} {p : W.carrier} {a b : ℝ}, IsMorseFunctionOn W f a b →
        {z | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f z} = {p} → IsSlabPiece W f p P →
        G x = R.el P := by
  obtain ⟨G, hG⟩ := R.exists_functor @fun L M W f g a b v w hv hw => hv.eq_of_hasValue hw
  refine ⟨G, fun x y => (hG.1 x y), hG.2.1, fun {L M x} P {W f p a b} h hC hP => ?_⟩
  obtain rfl := hP.eq_mk
  exact hG.2.2 _ W f a b _ rfl (.single h hC hP)

end BordismPresentation.Surgery.Rules
