/-
The twisted complex of cyclic words.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Complexes
import Canon.Lemmas.ChainFactorization.CircleResolution.Twist

/-!
# The twisted complex of cyclic words

* `ChainFactorization.CircleResolution.resolution`: the twisted complex.
-/

universe u

open scoped DirectSum

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d L) in
/-- The intervals of all based cyclic words, a word of `n` intervals being shifted by `n - 1`. -/
abbrev wordSum : Sums.{u} K (Shifted (Open K d L)) where
  ι := ClosedWord L
  obj W := ⟨wordObject W, W.size - 1⟩

/-- A value of a representable functor as a morphism of formal shifts. -/
def toHom (X : Shifted (Open K d L)) (W : ClosedWord L) :
    (representable X.obj).obj (wordObject W) →ₗ[K] (X ⟶ (wordSum K d L).obj W) :=
  (LinearMap.id : (X.obj ⟶ wordObject W) →ₗ[K] (X.obj ⟶ wordObject W))

/-- The values of a representable functor at all words as a row. -/
def toRow (X : Shifted (Open K d L)) :
    Words (representable X.obj) →ₗ[K] Sums.Row X (wordSum K d L) :=
  onWords _ fun W => Sums.single (wordSum K d L) W ∘ₗ toHom X W

theorem toRow_incl (X : Shifted (Open K d L)) (W : ClosedWord L)
    (a : (representable X.obj).obj (wordObject W)) :
    toRow X (incl (representable X.obj) W a) = Sums.single (wordSum K d L) W (toHom X W a) :=
  onWords_incl _ _ W a

theorem toRow_apply (X : Shifted (Open K d L)) (r : Words (representable X.obj))
    (V : ClosedWord L) : toRow X r V = toHom X V (component (representable X.obj) V r) := by
  refine LinearMap.congr_fun (f := DirectSum.component K _ _ V ∘ₗ toRow X)
    (g := toHom X V ∘ₗ component (representable X.obj) V) (words_ext fun W a => ?_) r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toRow_incl]
  rcases eq_or_ne W V with rfl | h
  · rw [component_incl_self]
    exact Sums.single_apply_self (R := K) (Y := wordSum K d L) W (toHom X W a)
  · rw [component_incl_of_ne _ h, map_zero]
    exact Sums.single_apply_of_ne (R := K) (Y := wordSum K d L) h.symm (toHom X W a)

variable (K d L) in
/-- The discs that merge letters, as a matrix. -/
def twistMat : Sums.Mat (wordSum K d L) (wordSum K d L) := fun W =>
  toRow ((wordSum K d L).obj W) (mergeSum (representable (wordObject W : Open K d L)) W.size
    (incl _ W (reprId (wordObject W))))

/-- Composition with a morphism as a natural transformation of representable functors. -/
def precompose {X Z : Open K d L} (a : Z ⟶ X) (Y : Open K d L) :
    (representable X).obj Y →ₗ[K] (representable Z).obj Y :=
  (Linear.leftComp K Y a : (X ⟶ Y) →ₗ[K] (Z ⟶ Y))

theorem precompose_act {X Z : Open K d L} (a : Z ⟶ X) {Y Y' : Open K d L} (φ : Y ⟶ Y')
    (x : (representable X).obj Y) :
    precompose a Y' ((representable X).act φ x) = (representable Z).act φ (precompose a Y x) :=
  (Category.assoc a (x : X ⟶ Y) φ).symm

theorem precompose_reprId {X Z : Open K d L} (a : (representable Z).obj X) :
    precompose (a : Z ⟶ X) X (reprId X) = a :=
  Category.comp_id (a : Z ⟶ X)

theorem toRow_mapWords {X Z : Shifted (Open K d L)} (a : Z ⟶ X) (r : Words (representable X.obj)) :
    toRow Z (mapWords (precompose (X := X.obj) (Z := Z.obj) a) r) =
      Sums.precomp (wordSum K d L) a (toRow X r) := by
  refine LinearMap.congr_fun (f := toRow Z ∘ₗ mapWords (precompose (X := X.obj) (Z := Z.obj) a))
    (g := Sums.precomp (wordSum K d L) a ∘ₗ toRow X) (words_ext fun W x => ?_) r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mapWords_incl, toRow_incl, toRow_incl,
    Sums.precomp_single]
  rfl

/-- The cyclic bar differential of a representable functor. -/
theorem toRow_boundary (X : Shifted (Open K d L)) (r : Words (representable X.obj)) :
    toRow X ((wordBar (representable X.obj)).boundary r) =
      Sums.rowD X (wordSum K d L) (toRow X r) + Sums.mul (twistMat K d L) (toRow X r) := by
  refine LinearMap.congr_fun (f := toRow X ∘ₗ (wordBar (representable X.obj)).boundary)
    (g := (Sums.rowD X (wordSum K d L) + Sums.mul (twistMat K d L)) ∘ₗ toRow X)
    (words_ext fun W a => ?_) r
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, toRow_incl,
    Sums.rowD_single, Sums.mul_single, boundary_incl_eq, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [innerD, onWords_incl, LinearMap.smul_apply, map_zsmul, LinearMap.comp_apply, toRow_incl,
      ← map_zsmul, ← map_zsmul, ← Int.cast_smul_eq_zsmul K]
    rfl
  · rw [twistMat, ← toRow_mapWords, mapWords_mergeSum (precompose_act _), mapWords_incl]
    exact congrArg (fun x => toRow X (mergeSum _ _ (incl _ W x))) (precompose_reprId a).symm

theorem mergeSum_reprId_mem (W : ClosedWord L) :
    mergeSum (representable (wordObject W : Open K d L)) W.size
      (incl _ W (reprId (wordObject W))) ∈ totalDeg _ ((W.size : ℤ) - 2) := by
  have h := mergeSum_mem W.size (incl_mem_totalDeg (q := (W.size : ℤ) - 1)
    (x := reprId (wordObject W : Open K d L)) (by
      rw [sub_add_cancel, sub_self]
      exact id_mem (wordObject W : Open K d L)))
  rwa [sub_sub, one_add_one_eq_two] at h

theorem twistMat_mem : twistMat K d L ∈ Sums.matDeg (wordSum K d L) (wordSum K d L) (-1) :=
  fun W V => by
    have h := mem_totalDeg.1 (mergeSum_reprId_mem (K := K) (d := d) W) V
    rw [twistMat, toRow_apply]
    have e : (-1 : ℤ) + ((W.size - 1 : ℤ) - (V.size - 1)) = (W.size : ℤ) - 2 + 1 - V.size := by
      ring
    change _ ∈ homDeg (wordObject W : Open K d L) (wordObject V) (-1 + _)
    rw [e]
    exact h

theorem twistMat_eq_boundary (W : ClosedWord L) : twistMat K d L W =
    toRow ((wordSum K d L).obj W) ((wordBar (representable (wordObject W : Open K d L))).boundary
      (incl _ W (reprId (wordObject W)))) := by
  have h : (representable (wordObject W : Open K d L)).d _ (reprId (wordObject W)) = 0 :=
    d_id (wordObject W : Open K d L)
  rw [boundary_incl_eq, innerD, onWords_incl, LinearMap.smul_apply, LinearMap.comp_apply, h,
    map_zero, smul_zero, zero_add]
  rfl

theorem rowD_twistMat (W : ClosedWord L) :
    Sums.rowD ((wordSum K d L).obj W) (wordSum K d L) (twistMat K d L W) +
      Sums.mul (twistMat K d L) (twistMat K d L W) = 0 := by
  have h := toRow_boundary ((wordSum K d L).obj W)
    ((wordBar (representable (wordObject W : Open K d L))).boundary
      (incl _ W (reprId (wordObject W))))
  rw [← twistMat_eq_boundary] at h
  rw [← h, ← LinearMap.comp_apply (wordBar _).boundary, (wordBar _).boundary_boundary,
    LinearMap.zero_apply, map_zero]

/-- The discs merge letters, so they make words shorter. -/
theorem twistMat_eq_zero {W V : ClosedWord L} (h : W.size ≤ V.size) : twistMat K d L W V = 0 := by
  have hc : component _ V (mergeSum (representable (wordObject W : Open K d L)) W.size
      (incl _ W (reprId (wordObject W)))) = 0 := by
    rw [mergeSum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs := Finset.mem_Icc.1 hs
    have hm := (wordBar (representable (wordObject W : Open K d L))).slotSum_mem (j' := 0) hs.1
      ((comap_wordLength _ _).ge (incl_mem _ W (reprId (wordObject W))))
    have hm' := (comap_wordLength (representable (wordObject W : Open K d L)) _).le hm
    simp only [wordLength, Submodule.mem_iInf, LinearMap.mem_ker] at hm'
    exact hm' V (by omega)
  rw [twistMat, toRow_apply, hc, map_zero]

variable (K d L) in
/-- **The twisted complex of cyclic words.** -/
def resolution : TwistedComplexes.{u} K (Open K d L) where
  obj := wordSum K d L
  twist := ⟨twistMat K d L, Sums.matDeg_le_bounded _ twistMat_mem⟩
  twist_mem := twistMat_mem
  maurerCartan := Subtype.ext (funext rowD_twistMat)

end ChainFactorization.CircleResolution
