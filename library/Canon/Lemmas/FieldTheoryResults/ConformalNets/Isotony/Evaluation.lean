/-
The evaluation defect of a conformal net and isotony on the intervals of one colour.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteNet
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionBundles
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite.Irreducible
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet

/-!
# The evaluation of a finite net is injective on white intervals only if the net is irreducible

The counit of the duality of a net `A` with its opposite gives a bicoloured interval the value of
`A` on two copies of its white part, joined at the colour change. A central element of `A` on the
white part acts in the same way from both copies. So the maps of white intervals have kernels unless
the algebras of `A` are factors. These are the defects by which every finite net is dualisable, so
isotony cannot be asked of the white intervals in a defect.

## Main results

* `ConformalNet.Net.IsEvaluation.isDefect_and_injective_white_iff`: the evaluation of a finite net
  is a defect, injective on white intervals exactly when the net is irreducible.
* `FieldTheoryResults.ConformalNets.Defect.exists_isEvaluation_injective_white_iff`: the counit of a finite
  net is a defect, injective on white intervals exactly when the net is irreducible.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An element of both factors of a tensor product is a scalar. -/
theorem exists_eq_smul_one_of_leftFactor {M N : VonNeumannAlgCat.{0}} [Nontrivial N.space]
    {x : M.Elements} {y : N.Elements} (h : leftFactor N.alg x = rightFactor M.alg y) :
    ∃ c : ℂ, x = c • 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : N.space)
  refine ⟨inner ℂ u (y.1 u) / inner ℂ u u, Subtype.ext (ContinuousLinearMap.ext fun v =>
    ext_inner_left ℂ fun w => ?_)⟩
  have h' : tensorVector (x.1 v) u = tensorVector v (y.1 u) :=
    (leftAmp_tensorVector x.1 v u).symm.trans
      ((congrArg (fun T : (spatialTensor M.alg N.alg).toStarSubalgebra => T.1 (tensorVector v u))
        h).trans (rightAmp_tensorVector y.1 v u))
  have h₁ := congrArg (inner ℂ (tensorVector w u)) h'
  rw [HilbertTensor.inner_tensorVector, HilbertTensor.inner_tensorVector] at h₁
  show inner ℂ w (x.1 v) = inner ℂ w ((inner ℂ u (y.1 u) / inner ℂ u u) • v)
  rw [inner_smul_right, div_mul_eq_mul_div, eq_div_iff (inner_self_ne_zero.2 hu), h₁, mul_comm]

namespace Net.IsEvaluation

/-- If the evaluation of a finite conformal net is injective on a white interval, that interval has
a factor: a central element acts in the same way on the interval and on its mirror image. -/
theorem isFactor_of_injective {A T : Net} {τ : Net.TensorProduct A A.reverse T}
    {r : BicolouredNet T Net.trivial} (hr : Net.IsEvaluation τ r) (hA : A.IsConformal)
    (hf : A.IsFinite) {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I)
    (hg : Function.Injective (r.white g)) : (A.alg K).alg.IsFactor := by
  have := (FurtherNotions.ConformalNets.isSemisimple_of_isFinite hf).finiteDimensional_centreAlgebra K
  obtain ⟨e, he, -, h₁, h₂⟩ := hr
  refine isFactor_iff_isFactorB.2 fun z hz hz' => ?_
  let z₀ : (A.alg K).Elements := ⟨z, hz⟩
  have hc : ∀ x, Commute z₀ x := fun x => Subtype.ext (mem_commutant_iff.1 hz' x x.2).symm
  have h := hA.map_map_affine (I₀ := K) (I.mirrorWhite.toOriented.comp
    (BiInterval.whiteInPlace g).toEmb) hc
  rw [Interval.affine_self, A.map_id] at h
  replace h := h.trans (hA.map_map_affine (I₀ := K) (I.mirrorWhite.toOriented.comp
    (BiInterval.whiteMirror g).toEmb) hc).symm
  let w : (A.reverse.alg K).Elements := A.map (Interval.affine K K.reverse) z₀
  obtain ⟨a, ha⟩ := (τ.bijective K).2 (leftFactor _ z₀)
  obtain ⟨b, hb⟩ := (τ.bijective K).2 (rightFactor _ w)
  have hab : a = b := hg ((he I).1 ((h₁ g (BiInterval.whiteInPlace g) (fun _ => rfl) a _ ha).trans
    (h.trans (h₂ g (BiInterval.whiteMirror g) (fun _ => rfl) b _ hb).symm)))
  replace h : leftFactor (A.reverse.alg K).alg z₀ = rightFactor (A.alg K).alg w :=
    ha.symm.trans ((congrArg (τ.iso K).toStarAlgHom hab).trans hb)
  rcases subsingleton_or_nontrivial (A.reverse.alg K).space with hs | hs
  · exact ⟨0, congrArg Subtype.val (show z₀ = (0 : ℂ) • 1 from
      A.map_injective (Interval.affine K K.reverse) (Subtype.ext
        (ContinuousLinearMap.ext fun v => hs.elim _ _)))⟩
  · obtain ⟨c, hc⟩ := exists_eq_smul_one_of_leftFactor h
    exact ⟨c, congrArg Subtype.val hc⟩

/-- **The evaluation of a finite net is a defect, and injective on white intervals exactly when the
net is irreducible.** The evaluation is the counit of the duality between the net and its opposite,
so a reducible net could not have this dual if defects had to be injective there. -/
theorem isDefect_and_injective_white_iff {A T : Net} {τ : Net.TensorProduct A A.reverse T}
    {r : BicolouredNet T Net.trivial} (hr : Net.IsEvaluation τ r) (hA : A.IsConformal)
    (hf : A.IsFinite) : r.IsDefect ∧
      ((∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
        Function.Injective (r.white g)) ↔ A.IsIrreducible) := by
  refine ⟨hr.isDefect hA, fun h K => ?_, fun h K I g => ?_⟩
  · let I : BiInterval := ⟨⟨-2, 1, by norm_num⟩, by norm_num, one_pos, true⟩
    exact hr.isFactor_of_injective hA hf ((I.initialWhite (m := -1) (by norm_num [I])
      (by norm_num)).comp (Interval.affine K _)) (h _)
  · rcases subsingleton_or_nontrivial (r.alg I).space with hs | hs
    · have h₁ : (1 : (r.alg I).Elements) = 0 :=
        Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
      obtain ⟨e, -⟩ := hr
      have h₂ : (1 : (A.alg I.mirrorWhite.oriented).Elements) = 0 :=
        (_root_.map_one (e I).toStarAlgHom).symm.trans
          ((congrArg (e I).toStarAlgHom h₁).trans (_root_.map_zero (e I).toStarAlgHom))
      have h₃ : (1 : (A.alg K).Elements) = 0 :=
        A.map_injective (Interval.affine K I.mirrorWhite.oriented)
          ((A.map_one _).trans (h₂.trans (_root_.map_zero _).symm))
      have h₄ : τ.iso K 1 = τ.iso K 0 :=
        (_root_.map_one (τ.iso K).toStarAlgHom).trans
          ((_root_.map_one (leftFactorHom _ _).toStarAlgHom).symm.trans
            ((congrArg (leftFactor _) h₃).trans
              ((_root_.map_zero (leftFactorHom _ _).toStarAlgHom).trans
                (_root_.map_zero (τ.iso K).toStarAlgHom).symm)))
      replace h₄ := (τ.bijective K).1 h₄
      intro x y _
      rw [← one_mul x, ← one_mul y, h₄, zero_mul, zero_mul]
    · exact FurtherNotions.ConformalNets.injective_white r
        (FieldTheoryResults.ConformalNets.isIrreducible_of_tensorProduct τ h fun J => h J.reverse) g

end Net.IsEvaluation

end ConformalNet

namespace FieldTheoryResults.ConformalNets

open ConformalNet

/-- **The counit of a finite net is a defect with kernels on white intervals**, unless the net is
irreducible: the evaluation `r`, by which the opposite net is its dual. -/
theorem Defect.exists_isEvaluation_injective_white_iff (A : FiniteNet) :
    ∃ (T : FiniteNet) (τ : Net.TensorProduct A.net A.net.reverse T.net)
      (r : Defect T FiniteNet.trivial), Net.IsEvaluation τ r.net ∧
        ((∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
          Function.Injective (r.net.white g)) ↔ A.net.IsIrreducible) := by
  obtain ⟨T, τ, r, s, -, -, -, -, -, -, -, -, h, -⟩ := exists_adjunctionBundles A fun T _ ⟨σ⟩ =>
    isFinite_tensorProduct σ A.isConformal A.isFinite A.isConformal.reverse A.isFinite.reverse
  exact ⟨T, τ, r, h.1, (h.1.isDefect_and_injective_white_iff A.isConformal A.isFinite).2⟩

end FieldTheoryResults.ConformalNets
