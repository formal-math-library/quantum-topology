/-
The closed morphism from the twisted complex of cyclic words to the circle.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ComplexesInclusion
import Canon.Lemmas.CategoryTheory.Twisted.Rank
import Canon.Lemmas.ChainFactorization.CircleResolution.Boundary
import Canon.Lemmas.ChainFactorization.CircleResolution.Resolution

/-!
# The twisted complex of cyclic words and the circle

Over all surfaces the annuli of cyclic words form a closed morphism of degree `0` from the twisted
complex of cyclic words to the circle.  The twist of this complex makes words shorter.

* `ChainFactorization.CircleResolution.annuli`, `ChainFactorization.CircleResolution.closed_annuli`
* `ChainFactorization.CircleResolution.hasRank_closedResolution`
-/

universe w v u

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau DerivedExtension
  AnnulusFreeness ClosedSector

/-- A morphism from a twisted object to an object is closed if its boundary is the twist followed by
it. -/
theorem closed_ofObj {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] {X : Twisted R C} {Z : C} {f : X.obj ⟶ Z}
    (hf : f ∈ homDeg X.obj Z 0) (h : ChainDGCategory.d X.obj Z f = X.twist ≫ f) :
    closedDegZero (Twisted R C) (X := X) (Y := Twisted.ofObj R C Z) f := by
  refine ⟨hf, (Twisted.diff_apply (X := X) (Y := Twisted.ofObj R C Z) hf).trans ?_⟩
  change ChainDGCategory.d X.obj Z f + f ≫ (0 : Z ⟶ Z) - (0 : ℤ).negOnePow • (X.twist ≫ f) = 0
  simp [h]

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d L) in
/-- The intervals of all cyclic words, as a sum over all surfaces. -/
abbrev closedWordSum : Sums.{u} K (Shifted (OpenClosed K d L)) :=
  Sums.mapObj (Shifted.map (openInclusion K d L).toFunctor) (wordSum K d L)

variable (K d L) in
/-- The circle, as a sum with one summand. -/
abbrev circleSum : Sums.{u} K (Shifted (OpenClosed K d L)) := Sums.of ⟨oneCircle K d L, 0⟩

/-- A morphism to the circle as one of formal shifts. -/
def toCircleSum (X : Shifted (OpenClosed K d L)) :
    (X.obj ⟶ oneCircle K d L) →ₗ[K] Sums.Row X (circleSum K d L) :=
  Sums.single (circleSum K d L) PUnit.unit ∘ₗ
    (LinearMap.id : (X.obj ⟶ oneCircle K d L) →ₗ[K] (X.obj ⟶ oneCircle K d L))

variable (K d L) in
/-- The annuli of all words, as a matrix. -/
def annuliMat : Sums.Mat (closedWordSum K d L) (circleSum K d L) :=
  fun W => toCircleSum _ (annulus K d W)

theorem mul_annuliMat_toRow (X : Shifted (Open K d L)) (r : Words (representable X.obj)) :
    Sums.mul (annuliMat K d L) (Sums.rowMap (Shifted.map (openInclusion K d L).toFunctor)
      (wordSum K d L) (toRow X r)) =
      toCircleSum ((Shifted.map (openInclusion K d L).toFunctor).obj X) (circleAfter X.obj r) := by
  refine LinearMap.congr_fun (f := Sums.mul (annuliMat K d L) ∘ₗ
      Sums.rowMap (Shifted.map (openInclusion K d L).toFunctor) (wordSum K d L) ∘ₗ toRow X)
    (g := toCircleSum ((Shifted.map (openInclusion K d L).toFunctor).obj X) ∘ₗ circleAfter X.obj)
    (words_ext fun W x => ?_) r
  simp only [LinearMap.comp_apply]
  rw [toRow_incl, Sums.rowMap_single, Sums.mul_single]
  exact (Sums.precomp_single _ _ _).trans
    (congrArg (toCircleSum ((Shifted.map (openInclusion K d L).toFunctor).obj X))
      (circleAfter_incl X.obj W x)).symm

theorem rowD_toCircleSum (X : Shifted (OpenClosed K d L)) (f : X.obj ⟶ oneCircle K d L) :
    Sums.rowD X (circleSum K d L) (toCircleSum X f) = toCircleSum X (ChainDGCategory.d _ _ f) :=
  (Sums.rowD_single _ _).trans (congrArg (Sums.single (circleSum K d L) PUnit.unit)
    (by
      change (((0 : ℤ).negOnePow : ℤ) : K) • ChainDGCategory.d _ _ f = _
      simp))

theorem annuliMat_mem :
    annuliMat K d L ∈ Sums.matDeg (closedWordSum K d L) (circleSum K d L) 0 :=
  Sums.diag_mem (U := closedWordSum K d L) (V := circleSum K d L) (σ := fun _ => PUnit.unit)
    fun W => by
      change annulus K d W ∈ homDeg _ _ (0 + ((W.size : ℤ) - 1 - 0))
      rw [zero_add, sub_zero]
      exact annulus_mem W

variable (K d L) in
/-- The twisted complex of cyclic words, over all surfaces. -/
abbrev closedResolution : TwistedComplexes.{u} K (OpenClosed K d L) :=
  (TwistedComplexes.map (openInclusion K d L)).obj (resolution K d L)

/-- The twist makes words shorter. -/
theorem hasRank_closedResolution : (closedResolution K d L).HasRank ClosedWord.size :=
  fun _ _ h => (congrArg (fun f => (openInclusion K d L).map f) (twistMat_eq_zero h)).trans
    (map_zero (mapLinear (openInclusion K d L) _ _))

variable (K d L) in
/-- The annuli of all words, as a morphism of twisted complexes. -/
def annuli : closedResolution K d L ⟶
    (TwistedComplexes.inclusion K (OpenClosed K d L)).obj (oneCircle K d L) :=
  ⟨annuliMat K d L, Sums.matDeg_le_bounded 0 annuliMat_mem⟩

/-- **The annuli form a closed morphism** from the twisted complex of cyclic words to the circle. -/
theorem closed_annuli : closedDegZero _ (annuli K d L) := by
  refine closed_ofObj (X := closedResolution K d L) annuliMat_mem
    (Subtype.ext (funext fun W => ?_))
  have h := mul_annuliMat_toRow ((wordSum K d L).obj W)
    (mergeSum (representable (wordObject W : Open K d L)) W.size (incl _ W (reprId (wordObject W))))
  refine (rowD_toCircleSum _ _).trans (Eq.trans ?_ h.symm)
  exact congrArg _ (d_annulus W)

end ChainFactorization.CircleResolution
