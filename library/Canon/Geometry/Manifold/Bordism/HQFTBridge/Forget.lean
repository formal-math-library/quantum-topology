import Canon.Geometry.Manifold.Bordism.HQFTBridge.Join
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Ends

open Set Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Bordism.HQFTBridge

variable {n : ℕ}

/-- THE FRAME DETERMINANT: let `A : ℝⁿ → ℝⁿ⁺¹` have zero first coordinate (the derivative of
an end, tangent to the boundary hyperplane), `e` a basis of `ℝⁿ`, and `c` a basis of the
Cobordism carrier's model space whose first `n` vectors are `rechartCLE n (A (e i))`. Then the determinant
of `c` against `rechartStdBasis n` (the standard basis carried by the re-charting) is
`(-1)^n · (-(last coordinate of c's last vector)) · det e · boundaryOrientationDet A`. The
`(-1)^n` is the move of the normal from last place to first.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem det_rechartStdBasis_frame
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hA : ∀ u, A u 0 = 0)
    (c : Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)))
    (e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hc : ∀ i, c i.castSucc = rechartCLE n (A (e i))) :
    (rechartStdBasis n).det c = (-1) ^ n * -(c (Fin.last n)).2 0 *
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det e * HQFT.boundaryOrientationDet A := by
  have h3 : (Matrix.of fun i k : Fin n => A (e k) i.succ) =
      (Matrix.of fun i k : Fin n => A (EuclideanSpace.single k 1) i.succ) *
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix e := by
    ext i k
    have hs : A (e k) i.succ = ∑ l, A (EuclideanSpace.single l 1) i.succ * e k l := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (e k)]
      simp [map_sum, map_smul, mul_comm]
    simp [Matrix.mul_apply, Basis.toMatrix_apply, hs]
  have h2 : HQFT.boundaryOrientationDet A =
      -(Matrix.of fun i k : Fin n => A (EuclideanSpace.single k 1) i.succ).det := by
    rw [HQFT.boundaryOrientationDet, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [Matrix.submatrix]
  have h1 : (rechartStdBasis n).det c =
      (-1) ^ n * (c (Fin.last n)).2 0 * (Matrix.of fun i k : Fin n => A (e k) i.succ).det := by
    rw [rechartStdBasis, Basis.det_map, Basis.det_apply, Matrix.det_succ_row_zero,
      Fin.sum_univ_castSucc]
    simp [Basis.toMatrix_apply, hc, rechartCLE_symm_apply, hA, Fin.succAbove_last,
      Matrix.submatrix]
  rw [h1, h3, Matrix.det_mul, h2, Basis.det_apply]
  ring

/-- A map `f` from a manifold over `𝓡 n` into a manifold over the half-space model
`𝓡∂ (n + 1)`, differentiable at `x`, with `f x` a boundary point: every vector of the derivative
at `x` has first coordinate `0`. In charts the first coordinate of `f` is `≥ 0` everywhere (the
half-space) and `0` at `x` (the boundary), a minimum, so its derivative vanishes. Hypotheses:
`MDifferentiableAt` at `x` and `f x` in the boundary.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_apply_zero_of_mem_boundary {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] {f : M → N} {x : M}
    (hf : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) f x)
    (hb : f x ∈ (𝓡∂ (n + 1)).boundary N) (u : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x u) = 0 := by
  have hg := hf.differentiableWithinAt_writtenInExtChartAt
  rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hg
  rw [hf.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  set g := writtenInExtChartAt (𝓡 n) (𝓡∂ (n + 1)) x f
  set z₀ := extChartAt (𝓡 n) x x
  have hh := (EuclideanSpace.proj (0 : Fin (n + 1)) (𝕜 := ℝ)).hasFDerivAt.comp z₀
    hg.hasFDerivAt
  have hmin : IsLocalMin (⇑(EuclideanSpace.proj (0 : Fin (n + 1)) (𝕜 := ℝ)) ∘ g) z₀ := by
    refine Filter.Eventually.of_forall fun z => ?_
    have h0 : g z₀ 0 = 0 := by
      have hb' : extChartAt (𝓡∂ (n + 1)) (f x) (f x) ∈ frontier (range (𝓡∂ (n + 1))) := hb
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
      simp only [g, z₀, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
      exact hb'.symm
    have hz : 0 ≤ g z 0 := (chartAt (EuclideanHalfSpace (n + 1)) (f x)
      (f ((extChartAt (𝓡 n) x).symm z))).2
    simpa [h0] using hz
  have hd := hh.fderiv
  rw [hmin.fderiv_eq_zero] at hd
  exact (congrArg (fun L => L u) hd).symm

/-- The chain rule for an end read into the re-charted total space: the derivative of
`toRecharted n N ∘ f` (over the Cobordism carrier's model) is `rechartCLE n` after the derivative
of `f` (over HQFT's model). Hypothesis: `f` differentiable at `x`. Clause (c3), the heart.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem mfderiv_toRecharted_comp {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] {f : M → N} {x : M}
    (hf : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) f x) :
    mfderiv (𝓡 n) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n N ∘ f) x =
      (rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)).comp
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f x) := by
  rw [mfderiv_comp x (((contMDiff_toRecharted 1) (f x)).mdifferentiableAt one_ne_zero) hf,
    mfderiv_toRecharted]
  rfl

/-- A sign rule on reals: if `y² = 1`, `a > 0`, `w · y · d > 0`, `X = ε · a · D · d` and
`Z = ε · y`, then `w · X` is positive exactly when `Z · D` is. Used with `w`, `y` the chart signs
of the total space and of the end, `d` HQFT's boundary determinant, `a` minus the normal
coordinate, `D` the determinant of the end's frame and `ε = (-1)^n`. Clause (c3), the heart.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem pos_iff_of_sign {w y ε a D d X Z : ℝ} (hy : y * y = 1) (ha : 0 < a)
    (h1 : 0 < w * y * d) (hX : X = ε * a * D * d) (hZ : Z = ε * y) :
    0 < w * X ↔ 0 < Z * D := by
  subst hX hZ
  have h : w * (ε * a * D * d) = ε * y * D * (a * (w * y * d)) := by
    linear_combination (-(ε * a * D * d * w)) * hy
  rw [h]
  exact mul_pos_iff_of_pos_right (mul_pos ha h1)

/-- THE SIGN BETWEEN THE TWO CARRIERS' BOUNDARY RULES, for every `n`, for any end. Then, in the Cobordism carrier's rule (outward normal last), the re-charted
orientation `toRechartedTangentOrientation o` induces along `toRecharted n N ∘ f` the orientation
of sign `(-1)^n · s y` against the standard basis of `ℝⁿ`. Hypotheses: those named.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isBoundaryOrientation_toRecharted {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N] [IsManifold (𝓡∂ (n + 1)) 1 N]
    (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) N) (f : M → N) (s : M → ℤˣ)
    (hf : ∀ y, MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) f y)
    (hb : ∀ y, f y ∈ (𝓡∂ (n + 1)).boundary N)
    (hs : ∀ y, 0 < (((o.sign (f y) * s y : ℤˣ) : ℤ) : ℝ) *
      HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y)) :
    (toRechartedTangentOrientation o).IsBoundaryOrientation (toRecharted n N ∘ f)
      fun y => orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((-1 : ℤˣ) ^ n * s y) := by
  intro y c e hc hneg
  have hA := mfderiv_apply_zero_of_mem_boundary (hf y) (hb y)
  have hm := mfderiv_toRecharted_comp (hf y)
  have hc' : ∀ i, c i.castSucc = rechartCLE n (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y (e i)) :=
    fun i => (hc i).trans (congrArg (fun L => L (e i)) hm)
  have hdet := det_rechartStdBasis_frame (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y)
    (fun u => hA u) c e hc'
  have hy : (((s y : ℤˣ) : ℤ) : ℝ) * (((s y : ℤˣ) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (s y) with h | h <;> simp [h]
  have h1 : 0 < (((o.sign (f y) : ℤˣ) : ℤ) : ℝ) * (((s y : ℤˣ) : ℤ) : ℝ) *
      HQFT.boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) f y) := by
    have := hs y
    push_cast at this
    exact this
  have hL := orientation_eq_orientationOfSign_iff (rechartStdBasis n) c (o.sign (f y))
  have hR := orientation_eq_orientationOfSign_iff (EuclideanSpace.basisFun (Fin n) ℝ).toBasis e
    ((-1 : ℤˣ) ^ n * s y)
  have hcast : ((((-1 : ℤˣ) ^ n * s y : ℤˣ) : ℤ) : ℝ) = (-1) ^ n * (((s y : ℤˣ) : ℤ) : ℝ) := by
    simp
  exact hL.trans ((pos_iff_of_sign hy (neg_pos.2 hneg) h1 hdet hcast).trans hR.symm)

/-- The end of the target carrier built from a base `P` of an HQFT cobordism: the space of
`forgetBasepoints P` (base points forgotten), oriented by the chart signs of `P` multiplied by
`(-1)^n`, read as frames against the standard basis of `ℝⁿ` (`toTangentOrientation`).
So it is `forgetBasepoints P` for `n` even and `forgetBasepoints P` reversed for `n` odd
(`forgetEnd_orientation_of_even | _of_odd`). This is the orientation that the target's boundary
rule (outward normal last) admits on both ends of the forgotten cobordism, HQFT's rule being
outward normal first (`isBoundaryOrientation_incl₀ | incl₁`).
Catalogue: none; auxiliary to qt-def-cobordism. -/
def forgetEnd (P : HQFT.PointedClosedManifold.{u} n) : ClosedOrientedManifold.{u} n :=
  { forgetBasepoints P with
    orientation := toTangentOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      { sign := fun y => (-1 : ℤˣ) ^ n * P.orientation.sign y
        eventually_coherent := fun x => by
          have h : ∀ a b : ℤˣ, (-1 : ℤˣ) ^ n * a * ((-1) ^ n * b) = a * b := fun a b => by
            rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
          simp only [h]
          exact P.orientation.eventually_coherent x } }

/-- For `n` even the end carries the orientation of `forgetBasepoints P`. Clause (c3), the sign.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetEnd_orientation_of_even (P : HQFT.PointedClosedManifold.{u} n) (hn : Even n) :
    (forgetEnd P).orientation = (forgetBasepoints P).orientation :=
  tangentOrientation_ext fun y => by
    show orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((-1 : ℤˣ) ^ n * P.orientation.sign y) =
      orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (P.orientation.sign y)
    rw [hn.neg_one_pow, one_mul]

/-- For `n` odd the end carries the orientation of `forgetBasepoints P` reversed. Clause (c3),
the sign.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forgetEnd_orientation_of_odd (P : HQFT.PointedClosedManifold.{u} n) (hn : Odd n) :
    (forgetEnd P).orientation = (forgetBasepoints P).orientation.neg :=
  tangentOrientation_ext fun y => by
    show orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((-1 : ℤˣ) ^ n * P.orientation.sign y) =
      -orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (P.orientation.sign y)
    rw [hn.neg_one_pow, neg_one_mul, orientationOfSign_neg]

/-- THE SIGN BETWEEN THE TWO CARRIERS' BOUNDARY RULES, outgoing end, every `n`: HQFT's
`orientation₁` (outward normal first) gives the target's `IsBoundaryOrientation` (outward normal
last) of the re-charted orientation `toRechartedTangentOrientation W.orientation` along
`toRecharted n W.W ∘ W.incl₁`, with the end oriented by `forgetEnd W.base₁`: the base's
orientation times `(-1)^n`. This is the target's field `isBoundaryOrientation_out`. No
hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isBoundaryOrientation_incl₁ (W : HQFT.Cobordism.{u} n) :
    (toRechartedTangentOrientation W.orientation).IsBoundaryOrientation (Y := forgetEnd W.base₁)
      (toRecharted n W.W ∘ W.incl₁) (forgetEnd W.base₁).orientation.toFun :=
  isBoundaryOrientation_toRecharted W.orientation W.incl₁ W.base₁.orientation.sign
    (fun y => (W.contMDiff₁ y).mdifferentiableAt (by simp))
    (fun y => by rw [← W.range_union]; exact Or.inr ⟨y, rfl⟩) W.orientation₁

/-- THE SIGN BETWEEN THE TWO CARRIERS' BOUNDARY RULES, incoming end, every `n`: HQFT's
`orientation₀` (the opposite of the induced orientation, outward normal first) gives the target's
`IsBoundaryOrientation` along `toRecharted n W.W ∘ W.incl₀` with the opposite of
`forgetEnd W.base₀`'s orientation, as the target's field `isBoundaryOrientation_in` asks: again
the base's orientation times `(-1)^n`. No hypothesis.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem isBoundaryOrientation_incl₀ (W : HQFT.Cobordism.{u} n) :
    (toRechartedTangentOrientation W.orientation).IsBoundaryOrientation (Y := forgetEnd W.base₀)
      (toRecharted n W.W ∘ W.incl₀) fun y => -(forgetEnd W.base₀).orientation.toFun y := by
  have h := isBoundaryOrientation_toRecharted W.orientation W.incl₀
    (fun y => -W.base₀.orientation.sign y)
    (fun y => (W.contMDiff₀ y).mdifferentiableAt (by simp))
    (fun y => by rw [← W.range_union]; exact Or.inl ⟨y, rfl⟩)
    (fun y => by
      have := W.orientation₀ y
      push_cast at this ⊢
      linarith)
  intro y c e hc hneg
  refine (h y c e hc hneg).trans ?_
  have hσ : orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      ((-1 : ℤˣ) ^ n * -W.base₀.orientation.sign y) =
      -orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((-1 : ℤˣ) ^ n * W.base₀.orientation.sign y) := by
    rw [mul_neg, orientationOfSign_neg]
  exact Iff.of_eq (congrArg (fun o => e.orientation = o) hσ)

/-- THE FORGETFUL MAP, on the stated domain: an HQFT cobordism `W` whose ends are Mathlib
immersions (`EndsAreImmersions W`, the one hypothesis) gives a cobordism of the Cobordism carrier
between `forgetEnd W.base₀` and `forgetEnd W.base₁` (the bases with base points forgotten and
orientations times `(-1)^n`). Total space: `Recharted n W.W` (the synonym carrying the
re-charted structure over `(𝓡 n).prod (𝓡∂ 1)` as instances, so that the target's instance fields
are found; the same type as `W.W`); orientation: `toRechartedTangentOrientation`;
ends: `toRecharted n W.W ∘ W.incl₀ | incl₁`; smooth embeddings under `hW`; the
boundary; disjointness from HQFT's field; the boundary orientations by
`isBoundaryOrientation_incl₀ | incl₁`. Every field supplied, none assumed beyond `hW`.
Catalogue: none; auxiliary to qt-def-cobordism. -/
def forget (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    Σ Y₀ Y₁ : ClosedOrientedManifold.{u} n, ClosedOrientedManifold.Cobordism Y₀ Y₁ :=
  ⟨forgetEnd W.base₀, forgetEnd W.base₁,
    { W := Recharted n W.W
      compactSpace := inferInstanceAs (CompactSpace W.W)
      t2Space := inferInstanceAs (T2Space W.W)
      orientation := toRechartedTangentOrientation W.orientation
      inclIn := toRecharted n W.W ∘ W.incl₀
      inclOut := toRecharted n W.W ∘ W.incl₁
      isSmoothEmbedding_inclIn := isSmoothEmbedding_incl₀_rechart W hW
      isSmoothEmbedding_inclOut := isSmoothEmbedding_incl₁_rechart W hW
      disjoint_range := W.disjoint_range
      range_union := range_union_rechart W
      isBoundaryOrientation_in := isBoundaryOrientation_incl₀ W
      isBoundaryOrientation_out := isBoundaryOrientation_incl₁ W }⟩

/-- The incoming end of `forget W hW` is `forgetEnd W.base₀`, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forget_fst (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    (forget W hW).1 = forgetEnd W.base₀ :=
  rfl

/-- The outgoing end of `forget W hW` is `forgetEnd W.base₁`, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forget_snd_fst (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    (forget W hW).2.1 = forgetEnd W.base₁ :=
  rfl

/-- The total space of `forget W hW` is `Recharted n W.W`, the space of `W` re-charted over the
Cobordism carrier's model, by definition. Clause (c3).
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forget_W (W : HQFT.Cobordism.{u} n) (hW : EndsAreImmersions W) :
    (forget W hW).2.2.W = Recharted n W.W :=
  rfl

/-- Compatibility with reversal: forgetting the reversal `W.reverse` of an X-cobordism (opposite
orientation, bases exchanged) gives, to the letter, the dual (`ClosedOrientedManifold.Cobordism.
dual`: opposite orientation, ends swapped) of the forgotten `W`. The domain hypothesis of the
reversal is that of `W` with its two halves exchanged. Hypothesis: `EndsAreImmersions` of `W`.
Clause (c3), item (4): what both carriers have in common.
Catalogue: none; auxiliary to qt-def-cobordism. -/
theorem forget_reverse {X : Type*} [TopologicalSpace X] {x : X} (W : HQFT.XCobordism.{u} X x n)
    (hW : EndsAreImmersions W.toCobordism) :
    (forget W.reverse.toCobordism ⟨hW.2, hW.1⟩).2.2 = (forget W.toCobordism hW).2.2.dual := by
  have ho := toRechartedTangentOrientation_reverse W.orientation
  simp only [forget, ClosedOrientedManifold.Cobordism.dual]
  congr 1

end Bordism.HQFTBridge
