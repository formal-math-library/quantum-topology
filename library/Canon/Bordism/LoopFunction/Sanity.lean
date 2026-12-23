/-
Tests for the loop functions and their coefficients.
-/
import Canon.Bordism.LoopFunction
import Canon.Lemmas.Bordism.ColouringCoeff
import Canon.Lemmas.Bordism.EulerLoopFunction

/-!
# Tests for `loopFunctions`
-/

namespace BordismB

open CategoryTheory MonoidalCategory ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct ComplexConjugate

namespace UnitarySurfaceTheory

/-- **Value.**  In the rank-one theory with parameter `κ` the loop function of genus `g` with
`n` boundary circles is `exp (κ * (2 - 2 * g - n))`, the exponential of `κ` times the Euler
characteristic. -/
theorem loopFunctions_euler (κ : ℝ) (g n : ℕ) :
    ((euler κ).loopFunctions (eulerBasis κ)).1.1 g n = Complex.exp (κ * (2 - 2 * g - n)) :=
  euler_loopFunction κ g n

/-- **Value.**  The number `Z_g` of the closed surface of genus `g` in the rank-one theory is
`exp (κ * (2 - 2 * g))`; for the torus it is `1`. -/
theorem loopFunctions_euler_closed (κ : ℝ) (g : ℕ) :
    (euler κ).unit (((euler κ).loopFunctions (eulerBasis κ)).1.1 g 0) =
        Complex.exp (κ * (2 - 2 * g)) ∧
      (euler κ).unit (((euler κ).loopFunctions (eulerBasis κ)).1.1 1 0) = 1 := by
  have h : ∀ g : ℕ, (euler κ).unit (((euler κ).loopFunctions (eulerBasis κ)).1.1 g 0) =
      Complex.exp (κ * (2 - 2 * g)) := fun g =>
    (euler_loopFunction κ g 0).trans (by rw [Nat.cast_zero, sub_zero])
  exact ⟨h g, (h 1).trans (by simp)⟩

/-- **Value.**  In the rank-one theory, with the basis vector `1` of the complex line, the
coefficients are `d = exp κ`, `q = 1` and `C = exp (-κ)`: the Euler characteristics of the disc,
the cylinder and the sphere with three holes are `1`, `0` and `-1`. -/
theorem loopFunctions_euler_coeff (κ : ℝ) :
    ((euler κ).loopFunctions (eulerBasis κ)).1.2.1 () = Complex.exp κ ∧
      ((euler κ).loopFunctions (eulerBasis κ)).1.2.2.1 () () = 1 ∧
      ((euler κ).loopFunctions (eulerBasis κ)).1.2.2.2 () () () = Complex.exp (-κ) := by
  have e : starRingEnd ℂ ((eulerBasis κ).1 ()) = 1 := by rw [eulerBasis_apply, map_one]
  refine ⟨(euler_discCoeff κ _ _).trans ?_, (euler_cylinderCoeff κ _ _ _).trans ?_,
    (euler_pantsCoeff κ _ _ _ _).trans ?_⟩
  · exact (congrArg (Complex.exp κ * ·) e).trans (mul_one _)
  · exact (congrArg₂ (· * ·) e e).trans (mul_one _)
  · exact (congrArg (Complex.exp (-κ) * ·) ((congrArg₂ (· * ·) e
      ((congrArg₂ (· * ·) e e).trans (mul_one _))).trans (mul_one _))).trans (mul_one _)

/-- **Value.**  The coefficients depend on the basis: the complex line has one more basis with
`x* = x`, the vector `-1`, and with it the coefficients of the rank-one theory are
`d = -exp κ`, `q = 1` and `C = -exp (-κ)`. -/
theorem loopFunctions_euler_coeff_neg (κ : ℝ) :
    ((euler κ).loopFunctions (eulerBasisNeg κ)).1.2.1 () = -Complex.exp κ ∧
      ((euler κ).loopFunctions (eulerBasisNeg κ)).1.2.2.1 () () = 1 ∧
      ((euler κ).loopFunctions (eulerBasisNeg κ)).1.2.2.2 () () () = -Complex.exp (-κ) := by
  have e : starRingEnd ℂ ((eulerBasisNeg κ).1 ()) = -1 := by
    rw [eulerBasisNeg_apply, map_neg, map_one]
  refine ⟨(euler_discCoeff κ _ _).trans ?_, (euler_cylinderCoeff κ _ _ _).trans ?_,
    (euler_pantsCoeff κ _ _ _ _).trans ?_⟩
  · exact (congrArg (Complex.exp κ * ·) e).trans (by ring)
  · exact (congrArg₂ (· * ·) e e).trans (by ring)
  · exact (congrArg (Complex.exp (-κ) * ·) (congrArg₂ (· * ·) e (congrArg₂ (· * ·) e e))).trans
      (by ring)

/-- **Value.**  In the colouring theory with `n` colours the Hilbert space of the circle is
`ℂⁿ`, with the basis `x` of the colours, and the loop function of every genus with `m` boundary
circles is `∑ i, x_i ⊗ ⋯ ⊗ x_i`: a connected surface has only constant colourings. -/
theorem loopFunctions_colouring (n g m : ℕ) :
    ((colouring n).loopFunctions (colouringRealBasis n)).1.1 g m =
      ∑ i, (colouring n).pureTensor fun _ : Fin m => (colouringRealBasis n).1 i :=
  colouring_loopFunction n g m

/-- **Value.**  In the colouring theory the coefficients in the basis of the colours are
`d_i = 1`, `q_{ij} = δ_{ij}` and `C_{ijk} = δ_{ij} δ_{jk}`. -/
theorem loopFunctions_colouring_coeff (n : ℕ) (i j k : Fin n) :
    ((colouring n).loopFunctions (colouringRealBasis n)).1.2.1 i = 1 ∧
      ((colouring n).loopFunctions (colouringRealBasis n)).1.2.2.1 i j =
        (if i = j then 1 else 0) ∧
      ((colouring n).loopFunctions (colouringRealBasis n)).1.2.2.2 i j k =
        if i = j ∧ j = k then 1 else 0 :=
  ⟨colouring_discCoeff n i, colouring_cylinderCoeff n i j, colouring_pantsCoeff n i j k⟩

/-- **Non-example.**  The genus matters: in the rank-one theory with `κ = 1` the loop functions
of the disc and of the torus with one hole differ. -/
theorem loopFunctions_euler_genus_ne :
    ((euler 1).loopFunctions (eulerBasis 1)).1.1 1 1 ≠
      ((euler 1).loopFunctions (eulerBasis 1)).1.1 0 1 := by
  have h₁ : ((euler 1).loopFunctions (eulerBasis 1)).1.1 1 1 = Complex.exp ((-1 : ℝ) : ℂ) :=
    (euler_loopFunction 1 1 1).trans (by congr 1; push_cast; ring)
  have h₀ : ((euler 1).loopFunctions (eulerBasis 1)).1.1 0 1 = Complex.exp ((1 : ℝ) : ℂ) :=
    (euler_loopFunction 1 0 1).trans (by congr 1; push_cast; ring)
  exact fun h => exp_ofReal_ne_exp_ofReal (by norm_num : (-1 : ℝ) ≠ 1)
    (h₁.symm.trans (h.trans h₀))

/-- **Non-example.**  Connectedness matters: two discs have the same boundary as the cylinder,
up to the empty summand, but in the rank-one theory with `κ = 1` their partition function is
`exp 2`, and the loop function of the cylinder is `1`. -/
theorem Z_two_discs_ne_loopFunctions :
    (euler 1).Z ((λ_ (𝟙_ (ClosedOrientedManifold 1))).inv ≫
        ((Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle) ⊗ₘ
          (Hom.mk disc : 𝟙_ (ClosedOrientedManifold 1) ⟶ circle))) = Complex.exp (2 : ℝ) ∧
      ((euler 1).loopFunctions (eulerBasis 1)).1.1 0 2 = Complex.exp (0 : ℝ) ∧
      Complex.exp ((2 : ℝ) : ℂ) ≠ Complex.exp ((0 : ℝ) : ℂ) := by
  refine ⟨?_, (euler_loopFunction 1 0 2).trans (by congr 1; push_cast; ring),
    exp_ofReal_ne_exp_ofReal (by norm_num)⟩
  rw [euler_Z, Hom.eulerWeight_categoryComp, leftUnitor_eq, isoOfDiffeo_inv,
    Hom.eulerWeight_ofDiffeo, one_mul, tensorHom_eq, Hom.eulerWeight_tensor, eulerWeight_mk_disc,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Non-example.**  The vector `i` of the complex line is not fixed by the involution of the
rank-one theory, so it is not a basis of the kind that the coefficients are taken in; with it
the coefficient of the disc would be `-i exp κ`, which is not real. -/
theorem discCoeff_imaginaryBasis (κ : ℝ) :
    (euler κ).circleSpace.1.2.2 (imaginaryBasis ()) ≠ imaginaryBasis () ∧
      (euler κ).discCoeff imaginaryBasis () = -Complex.I * Complex.exp κ := by
  have e : starRingEnd ℂ (imaginaryBasis ()) = -Complex.I := by
    rw [imaginaryBasis_apply, Complex.conj_I]
  refine ⟨fun h => ?_, (euler_discCoeff κ _ _).trans ((congrArg (Complex.exp κ * ·) e).trans
    (by ring))⟩
  have h' : -Complex.I = Complex.I := e.symm.trans (h.trans (imaginaryBasis_apply ()))
  have h'' := congrArg Complex.im h'
  norm_num at h''

variable (T : UnitarySurfaceTheory) {ι : Type*} [Fintype ι]
  (b : {b : OrthonormalBasis ι ℂ (T.H circle) // ∀ i, T.circleSpace.1.2.2 (b i) = b i})

/-- **Property.**  The loop function is the partition function of every connected surface of
genus `g` whose boundary is `n` standard circles. -/
theorem loopFunctions_connected {n : ℕ}
    (W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n))
    [ConnectedSpace W.carrier] {g : ℕ} (hg : ∀ c, genus W c = g) :
    T.Z (Hom.mk W) = (T.loopFunctions b).1.1 g n :=
  T.Z_mk_eq_loopFunction W hg

/-- **Example.**  For all `g` and `n` there is a connected surface of genus `g` whose boundary
is `n` standard circles, and the loop function `Z_{g,n}` is its partition function. -/
theorem loopFunctions_exists_connected (g n : ℕ) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n))
      (_ : ConnectedSpace W.carrier), (∀ c, genus W c = g) ∧
        T.Z (Hom.mk W) = (T.loopFunctions b).1.1 g n := by
  obtain ⟨W, hW⟩ := Hom.exists_rep (loopSurface g n)
  have hc : ConnectedSpace W.carrier :=
    connectedSpace_of_compCount_mk W (by rw [hW]; exact compCount_loopSurface g n)
  refine ⟨W, hc, fun c => ?_, congrArg T.Z hW⟩
  rw [genus_eq_genusSum W c, hW, genusSum_loopSurface]

/-- **Property.**  All connected surfaces of genus `g` whose boundary is `n` standard circles
belong to one class of surfaces, the class `loopSurface g n`, and the loop function is the
partition function of this class. -/
theorem loopFunctions_class {n : ℕ}
    (W : BordismB (ClosedOrientedManifold.empty 1) (BraidRep.tensorPow circle n))
    [ConnectedSpace W.carrier] {g : ℕ} (hg : ∀ c, genus W c = g) :
    Hom.mk W = loopSurface g n ∧ T.Z (loopSurface g n) = (T.loopFunctions b).1.1 g n :=
  ⟨Hom.mk_eq_loopSurface W hg, rfl⟩

/-- **Property.**  The loop function is fixed by the map of every orientation-preserving
diffeomorphism of the `n` boundary circles, in particular by those that permute the circles. -/
theorem loopFunctions_U (g n : ℕ)
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f) :
    T.U f hf ((T.loopFunctions b).1.1 g n) = (T.loopFunctions b).1.1 g n :=
  T.U_loopFunction g n f hf

/-- **Property.**  The loop functions do not depend on the basis in which the coefficients are
taken. -/
theorem loopFunctions_basis_independent {ι' : Type*} [Fintype ι']
    (b' : {b : OrthonormalBasis ι' ℂ (T.H circle) // ∀ i, T.circleSpace.1.2.2 (b i) = b i}) :
    (T.loopFunctions b).1.1 = (T.loopFunctions b').1.1 :=
  rfl

/-- **Property.**  In the Hilbert space of the circle itself, the partition function of the disc
is `∑ i, d_i x_i`; the number `d_i` is the inner product of `x_i` with it and, as `x_i* = x_i`,
also the value of the form of the circle on it and `x_i`. -/
theorem loopFunctions_disc (i : ι) :
    T.Z (Hom.mk disc) = ∑ j, (T.loopFunctions b).1.2.1 j • b.1 j ∧
      (T.loopFunctions b).1.2.1 i = inner ℂ (b.1 i) (T.Z (Hom.mk disc)) ∧
      (T.loopFunctions b).1.2.1 i = T.circleSpace.1.2.1 (T.Z (Hom.mk disc)) (b.1 i) :=
  ⟨(T.sum_discCoeff_smul_basis b.1).symm, T.discCoeff_eq_inner b.1 i,
    T.discCoeff_eq_circleForm b.1 b.2 i⟩

/-- **Property.**  The coefficients are determined by the expansions: any numbers that expand
the three loop functions in the basis are the `d_i`, the `q_{ij}` and the `C_{ijk}`. -/
theorem loopFunctions_coeff_unique (d : ι → ℂ) (q : ι → ι → ℂ) (C : ι → ι → ι → ℂ)
    (hd : (T.loopFunctions b).1.1 0 1 = ∑ i, d i • T.pureTensor ![b.1 i])
    (hq : (T.loopFunctions b).1.1 0 2 = ∑ i, ∑ j, q i j • T.pureTensor ![b.1 i, b.1 j])
    (hC : (T.loopFunctions b).1.1 0 3 =
      ∑ i, ∑ j, ∑ k, C i j k • T.pureTensor ![b.1 i, b.1 j, b.1 k]) :
    (T.loopFunctions b).1.2.1 = d ∧ (T.loopFunctions b).1.2.2.1 = q ∧
      (T.loopFunctions b).1.2.2.2 = C :=
  ⟨funext fun i => T.discCoeff_eq_of_sum_smul b.1 d hd.symm i,
    funext fun i => funext fun j => T.cylinderCoeff_eq_of_sum_smul b.1 q hq.symm i j,
    funext fun i => funext fun j => funext fun k =>
      T.pantsCoeff_eq_of_sum_smul b.1 C hC.symm i j k⟩

/-- **Property.**  The numbers `q_{ij}` and `C_{ijk}` are unchanged when two of their indices
are exchanged, and `C_{ijk}` under the cyclic permutations of its indices. -/
theorem loopFunctions_coeff_symm (i j k : ι) :
    (T.loopFunctions b).1.2.2.1 i j = (T.loopFunctions b).1.2.2.1 j i ∧
      (T.loopFunctions b).1.2.2.2 i j k = (T.loopFunctions b).1.2.2.2 j i k ∧
      (T.loopFunctions b).1.2.2.2 i j k = (T.loopFunctions b).1.2.2.2 i k j ∧
      (T.loopFunctions b).1.2.2.2 i j k = (T.loopFunctions b).1.2.2.2 k j i ∧
      (T.loopFunctions b).1.2.2.2 i j k = (T.loopFunctions b).1.2.2.2 j k i ∧
      (T.loopFunctions b).1.2.2.2 i j k = (T.loopFunctions b).1.2.2.2 k i j :=
  ⟨T.cylinderCoeff_symm b.1 i j, T.pantsCoeff_swap_left b.1 i j k,
    T.pantsCoeff_swap_right b.1 i j k,
    ((T.pantsCoeff_swap_left b.1 i j k).trans (T.pantsCoeff_swap_right b.1 j i k)).trans
      (T.pantsCoeff_swap_left b.1 j k i),
    (T.pantsCoeff_swap_left b.1 i j k).trans (T.pantsCoeff_swap_right b.1 j i k),
    (T.pantsCoeff_swap_right b.1 i j k).trans (T.pantsCoeff_swap_left b.1 i k j)⟩

/-- **Property.**  The loop functions are real: the inner product of a tensor product of basis
vectors with a loop function of any genus is a real number.  In particular the numbers `d_i`
are real, as `q_{ij}` and `C_{ijk}` are. -/
theorem loopFunctions_real (g : ℕ) {n : ℕ} (f : Fin n → ι) (i j k : ι) :
    (inner ℂ (T.pureTensor fun a => b.1 (f a)) ((T.loopFunctions b).1.1 g n)).im = 0 ∧
      ((T.loopFunctions b).1.2.1 i).im = 0 ∧ ((T.loopFunctions b).1.2.2.1 i j).im = 0 ∧
      ((T.loopFunctions b).1.2.2.2 i j k).im = 0 :=
  ⟨T.inner_pureTensor_loopFunction_im g _ fun a => b.2 (f a), T.discCoeff_im b.1 b.2 i,
    T.cylinderCoeff_im b.1 b.2 i j, T.pantsCoeff_im b.1 b.2 i j k⟩

end UnitarySurfaceTheory

end BordismB
