/-
Tests for the value of a truncated theory at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Sanity
import Canon.HigherFusion.GappedBoundary.TVRT.OnceExtended
import Canon.Lemmas.RefinedNotions.OnceExtended.TruncationModel
import Canon.Lemmas.RefinedNotions.OnceExtended.Uniqueness

/-!
# Tests for the value of a truncated theory at the bounding circle

* A theory and its truncation have the same values at the bounding circle. Two values of one
  truncation are braided equivalent, whatever strict functors it is read in, and every braided
  category equivalent to a value is a value.
* For a theory with a fusion category at the point the values are the braided categories equivalent
  to its Drinfeld centre. A category in which all parallel morphisms agree is not among them.
* In the 3-category with the even and the odd line as its only 2-morphisms the truncation of the
  constant theory has the category of the two lines as its value. The super lines, the same tensor
  category with another braiding, are not its value, nor is the trivial category.
-/

namespace RefinedNotions.OnceExtended.Tests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord HigherFusion TensorCat
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs FurtherNotions.CircleModels
open HigherFusion.CircleValueTests

universe v w v' w'

section Theories

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj}
  {F : (symmMonoidalFun (loopGamma 1 (PBordFrGamma 3 3) emptyBord) D).Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']

/-- A theory is its own image under the identity. -/
theorem imageTheory_id (T : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
    imageTheory (𝟙 A) T = T :=
  Subtype.ext (funext fun _ => funext fun _ => Category.comp_id _)

/-- Two braided categories that are values of one once-extended theory are equivalent. So the value
does not depend on the theory on all bordisms in which it is read. -/
theorem exists_braided_of_isCircleValue (h : IsCircleValue F B) (h' : IsCircleValue F B') :
    ∃ (H : B ⥤ B') (_ : H.Braided), H.IsEquivalence := by
  obtain ⟨_, _, _, c, hc⟩ := h
  obtain ⟨_, _, _, c', hc'⟩ := h'
  exact exists_braided_of_loops c c' hc hc'

/-- A braided category equivalent to a value is a value. -/
theorem isCircleValue_of_braided (h : IsCircleValue F B) (H : B ⥤ B') [H.Braided]
    [H.IsEquivalence] : IsCircleValue F B' := by
  obtain ⟨R, f, k, c, hR⟩ := h
  exact ⟨R, f, k, c.comp H, hR⟩

/-- **A theory and its truncation have the same values at the bounding circle.** -/
theorem isTruncationValue_iff (hA : IsSymmetricMonoidal A)
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    IsTruncationValue T B ↔ IsCircleModel (𝟙 A) B (fun _ => fun _ => True) T := by
  have hs {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {j : A ⟶ R} {f : PBordFrGamma 3 3 ⟶ R}
      (h : IsStrictModel T j f) : IsSymmetricMonoidal R :=
    (FurtherTheory.FusionLoops.HigherCat.isSymmetricMonoidal_iff_of_levelwise j kA h.kanComplex
      h.weakEquivalence).1 hA
  constructor
  · rintro ⟨R, f, k, c, hR, hR', h₀, hk, e⟩
    obtain ⟨_, _, _, hm⟩ := exists_isStrictModel hA T
    obtain ⟨Q, i, g, -, hg, -, -, hg'⟩ := exists_injective_strictModel hm
    obtain ⟨l, hl, e'⟩ := exists_isWeakEquivalence_truncation kA hg
    obtain ⟨_, h⟩ := exists_isStrictModel_slide hg.point hg.fibrant hl e'
    obtain ⟨_, h'⟩ := exists_isStrictModel_slide h₀ hR' hk e
    obtain ⟨S⟩ := DiscFamily.nonempty_states (f := f) h₀ hR' hR
    have := c.isEquivalence_value h₀ hR' hR S
    obtain ⟨d⟩ := nonempty_comparisons hg.point hg.fibrant (hs hg) hg' h h' c.value c.products
    exact ⟨T, Q, i, g, d, imageTheory_id T, hg, trivial⟩
  · rintro ⟨T', R, j, f, c, hT, hm, -⟩
    obtain rfl := (imageTheory_id T').symm.trans hT
    obtain ⟨k, hk, e⟩ := exists_isWeakEquivalence_truncation kA hm
    exact ⟨R, f, k, c, hs hm, hm.fibrant, hm.point, hk, e⟩

end Theories

section Lines

/-- In the 3-category of the even and the odd line the truncation of the constant theory has the two
lines as its value, not the super lines, in which the braiding of two odd lines is `-1`. -/
theorem isTruncationValue_gradedLines_iff {b : ZMod 2 →+ ZMod 2 →+ ZMod 2} :
    IsTruncationValue (symmMonoidalFun.ofNatTrans lineTheory) (Labelled b) ↔ b = 0 := by
  rw [isTruncationValue_iff isSymmetricMonoidal_gradedLines fun _ _ => discrete_kanComplex _]
  refine ⟨fun h => ?_, fun h => h ▸ isCircleModel_lines trivial⟩
  have := lineComparisons.isEquivalence
  obtain ⟨H, _, _⟩ := exists_braided_of_isCircleModel isSymmetricMonoidal_gradedLines
    (fun _ _ => discrete_kanComplex _) h (isCircleModel_lines (L := fun _ => fun _ => True) trivial)
  exact eq_of_braided H

/-- The trivial category is not the value of the truncation of the constant theory there. -/
theorem not_isTruncationValue_trivial :
    ¬ IsTruncationValue (symmMonoidalFun.ofNatTrans lineTheory) PointModels.Trivial := by
  rw [isTruncationValue_iff isSymmetricMonoidal_gradedLines fun _ _ => discrete_kanComplex _]
  exact not_isCircleModel_trivial

end Lines

section Fusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (PBordFrGamma 3 3) E.part).Obj} {Φ : FinTensorCat.{0, 0, 1} ℂ}
  {y : (E.model.obj (1 : ℕ)).Obj} {B : Type w} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **A theory with the fusion category `Φ` at the point** has a truncation whose value is the
Drinfeld centre of `Φ`, and every other value is a braided category equivalent to this one. -/
theorem isTruncationValue_iff_exists_braided (hΦ : IsFusionCat Φ)
    (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ))
    (hT : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y)
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T)) :
    IsTruncationValue T B ↔
      ∃ (H : DrinfeldCenter Φ.carrier ⥤ B) (_ : H.Braided), H.IsEquivalence := by
  have := hΦ.1
  obtain ⟨R, j, f, c, h, -⟩ := exists_comparisons_of_isLoopCategory E hT
    (FurtherTheory.isLoopCategory_drinfeldCenter E hy)
  have h : IsTruncationValue T (DrinfeldCenter Φ.carrier) :=
    (isTruncationValue_iff E.isPart.2.1.2.1.1 fun m K => (E.isPart.2.1.2.1.2 m).2.1 K.unop).2
      ⟨T, R, j, f, c, imageTheory_id T, h, trivial⟩
  exact ⟨exists_braided_of_isCircleValue h, fun ⟨H, _, _⟩ => isCircleValue_of_braided h H⟩

/-- A category in which all parallel morphisms agree is not its value. -/
theorem not_isTruncationValue_of_subsingleton (hΦ : IsFusionCat Φ)
    (hy : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) (E.pres.obj Φ))
    (hT : IsEquivalentObj (E.part.obj (1 : ℕ)) (objMap (E.incl.app (1 : ℕ)) y)
      ((PBordFrGamma.evalPoint 3 E.part).app (op ⦋0⦌) T))
    [∀ X Y : B, Subsingleton (X ⟶ Y)] : ¬ IsTruncationValue T B := fun h => by
  have := hΦ.1
  obtain ⟨H, _, _⟩ := (isTruncationValue_iff_exists_braided hΦ hy hT).1 h
  have hz : Limits.IsZero (𝟙_ (DrinfeldCenter Φ.carrier)) :=
    (Limits.IsZero.iff_id_eq_zero _).2 (H.map_injective (Subsingleton.elim _ _))
  exact hΦ.2 ((DrinfeldCenter.forget Φ.carrier).map_isZero hz)

end Fusion

end RefinedNotions.OnceExtended.Tests
