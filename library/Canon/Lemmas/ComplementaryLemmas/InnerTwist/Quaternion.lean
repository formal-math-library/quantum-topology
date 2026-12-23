import Canon.Lemmas.ComplementaryLemmas.InnerTwist.SplitRank
import Canon.RepresentationTheory.Endoscopy.KGroup
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The invertible quaternions as an inner twist of `GL(2)`

The group of invertible quaternions is an affine group scheme over every commutative ring.  Over the
complex numbers it becomes `GL(2)`, and over the real numbers it is an inner twist of `GL(2)`: the
isomorphism differs from its complex conjugate by conjugation by the matrix of a quarter turn.  Its
split tori have dimension at most one, that of the scalars.

## Main results

* `ComplementaryLemmas.InnerTwist.quaternionGroup`: the group of invertible quaternions.
* `ComplementaryLemmas.InnerTwist.quaternionIso`: its isomorphism with `GL(2)` over the complex numbers.
* `ComplementaryLemmas.InnerTwist.isInnerTwist_quaternionIso`: it is an inner twist.
* `ComplementaryLemmas.InnerTwist.isClosedEmbedding_scalarHom`: the torus of scalars.
* `ComplementaryLemmas.InnerTwist.le_one_of_closedSubgroup_quaternionGroup`: the bound for split tori.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme AlgebraicGroup
open scoped Quaternion

namespace ComplementaryLemmas.InnerTwist

section Units

variable (k : Type u) [CommRing k]

/-- A quaternion is invertible if its norm is. -/
def quaternionUnit {R : Type*} [CommRing R] (x : ℍ[R]) (h : IsUnit (Quaternion.normSq x)) :
    ℍ[R]ˣ where
  val := x
  inv := star x * ((h.unit⁻¹ : Rˣ) : R)
  val_inv := by
    rw [← mul_assoc, Quaternion.self_mul_star, ← Quaternion.coe_mul, h.mul_val_inv,
      Quaternion.coe_one]
  inv_val := by
    rw [mul_assoc, Quaternion.coe_mul_eq_smul, mul_smul_comm, Quaternion.star_mul_self,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, h.val_inv_mul, Quaternion.coe_one]

/-- The map of quaternions that applies `f` to the coordinates. -/
def mapQuaternion {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun x := ⟨f x.re, f x.imI, f x.imJ, f x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := Quaternion.ext _ _ (map_add f _ _) (map_add f _ _) (map_add f _ _)
    (map_add f _ _)
  map_mul' x y := Quaternion.ext _ _
    (Eq.trans (by simp) (Quaternion.re_mul _ _).symm)
    (Eq.trans (by simp) (Quaternion.imI_mul _ _).symm)
    (Eq.trans (by simp) (Quaternion.imJ_mul _ _).symm)
    (Eq.trans (by simp) (Quaternion.imK_mul _ _).symm)

/-- The group of the invertible quaternions, through its points. -/
def quaternionGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of ℍ[R]ˣ
  map f := GrpCat.ofHom (Units.map (mapQuaternion f.hom.toRingHom).toMonoidHom)
  map_id _ := GrpCat.ext fun _ => Units.ext rfl
  map_comp _ _ := GrpCat.ext fun _ => Units.ext rfl

/-- The norm of a quaternion, as a polynomial in its coordinates. -/
def normPoly : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2

/-- The coordinates of the general quaternion. -/
def coordinate (i : Fin 4) : Localization.Away (normPoly k) :=
  algebraMap (MvPolynomial (Fin 4) k) _ (MvPolynomial.X i)

/-- The quaternion whose coordinates are the images of the variables. -/
def pointOfHom {R : Type u} [CommRing R] [Algebra k R]
    (f : Localization.Away (normPoly k) →ₐ[k] R) : ℍ[R] :=
  ⟨f (coordinate k 0), f (coordinate k 1), f (coordinate k 2), f (coordinate k 3)⟩

theorem map_normPoly {R : Type*} [CommRing R] (f : MvPolynomial (Fin 4) k →+* R) :
    f (normPoly k) = f (.X 0) ^ 2 + f (.X 1) ^ 2 + f (.X 2) ^ 2 + f (.X 3) ^ 2 := by
  simp only [normPoly, map_add, map_pow]

theorem normSq_pointOfHom {R : Type u} [CommRing R] [Algebra k R]
    (f : Localization.Away (normPoly k) →ₐ[k] R) :
    Quaternion.normSq (pointOfHom k f) =
      f (algebraMap (MvPolynomial (Fin 4) k) _ (normPoly k)) :=
  (Quaternion.normSq_def' _).trans
    (map_normPoly k (f.toRingHom.comp (algebraMap (MvPolynomial (Fin 4) k) _))).symm

/-- The invertible quaternions over `R` are the maps to `R` from the ring of polynomials in the
coordinates in which the norm is inverted. -/
def quaternionPoints (R : Type u) [CommRing R] [Algebra k R] :
    (Localization.Away (normPoly k) →ₐ[k] R) ≃ ℍ[R]ˣ where
  toFun f := quaternionUnit (pointOfHom k f) (by
    rw [normSq_pointOfHom]
    exact (IsLocalization.Away.algebraMap_isUnit (normPoly k)).map f)
  invFun x := IsLocalization.Away.liftAlgHom (normPoly k)
    (f := MvPolynomial.aeval ![x.1.re, x.1.imI, x.1.imJ, x.1.imK]) (by
      have h := x.isUnit.map Quaternion.normSq
      rw [Quaternion.normSq_def'] at h
      simpa [normPoly] using h)
  left_inv f := by
    refine IsLocalization.algHom_ext (Submonoid.powers (normPoly k))
      (MvPolynomial.algHom_ext fun i => ?_)
    change IsLocalization.lift _ (algebraMap _ _ _) = _
    rw [IsLocalization.lift_eq]
    fin_cases i <;> exact MvPolynomial.aeval_X _ _
  right_inv x := by
    refine Units.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
    · change IsLocalization.lift _ (algebraMap _ _ _) = _
      rw [IsLocalization.lift_eq]
      exact MvPolynomial.aeval_X _ _

/-- The coordinate ring of the group of invertible quaternions. -/
def quaternionCorep : (quaternionGroup k ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of k (Localization.Away (normPoly k))) where
  homEquiv {R} := ⟨fun f => quaternionPoints k R f.hom,
    fun x => CommAlgCat.ofHom ((quaternionPoints k R).symm x),
    fun f => CommAlgCat.hom_ext ((quaternionPoints k R).symm_apply_apply f.hom),
    fun x => (quaternionPoints k R).apply_symm_apply x⟩
  homEquiv_comp _ _ := Units.ext rfl

instance : (quaternionGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (quaternionCorep k).isCorepresentable

/-- The scalars in the group of invertible quaternions. -/
def scalarHom : splitTorus k 1 ⟶ quaternionGroup k where
  app R := GrpCat.ofHom ((Units.map (algebraMap R ℍ[R]).toMonoidHom).comp
    (Pi.evalMonoidHom (fun _ : Fin 1 => Rˣ) 0))
  naturality R S f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (Quaternion.ext _ _ rfl ?_ ?_ ?_)) <;>
    exact (map_zero f.hom).symm

/-- The scalars form a split torus of dimension one. -/
theorem isClosedEmbedding_scalarHom : AffineGroupScheme.IsClosedEmbedding (scalarHom k) := by
  refine isClosedEmbedding_of_forall _ fun {S A} j hj h g hg => ?_
  have e : j.hom g.1.re = (h 0).1 := congrArg (fun x : ℍ[A]ˣ => x.1.re) hg
  have e' : j.hom g⁻¹.1.re = (h 0)⁻¹.1 := congrArg (fun x : ℍ[A]ˣ => x⁻¹.1.re) hg
  have e1 : g.1.re * g⁻¹.1.re = 1 := hj <| by
    rw [map_mul, e, e', Units.mul_inv, map_one]
  refine ⟨fun _ => ⟨g.1.re, g⁻¹.1.re, e1, (mul_comm _ _).trans e1⟩, ?_⟩
  exact funext fun i => Units.ext (e.trans (by rw [Subsingleton.elim i 0]))

end Units

/-- A split torus in the group of invertible real quaternions has dimension at most one. -/
theorem le_one_of_closedSubgroup_quaternionGroup {m : ℕ}
    (T : ClosedSubgroup (quaternionGroup ℝ)) (e : T.group ≅ splitTorus ℝ m) : m ≤ 1 := by
  refine le_of_injective_splitTorus two_ne_zero T e fun f hf => ?_
  let f' : (Fin m → ℤˣ) →* ℍ[ℝ]ˣ := f
  have h (x : Fin m → ℤˣ) : f' x = 1 ∨ f' x = -1 := by
    have hx : f' x * f' x = 1 := by
      rw [← map_mul, show x * x = 1 from funext fun i => Int.units_mul_self _, map_one]
    exact (mul_self_eq_one_iff.1 (congrArg Units.val hx)).imp Units.ext Units.ext
  classical
  have hinj : Function.Injective fun x => decide (f' x = 1) := fun x y hxy => hf <| by
    have hd : f' x = 1 ↔ f' y = 1 := decide_eq_decide.1 hxy
    change f' x = f' y
    rcases h x with hx | hx
    · rw [hx, hd.1 hx]
    · rcases h y with hy | hy
      · rw [hy, hd.2 hy]
      · rw [hx, hy]
  have hc := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_units_int, Nat.card_eq_fintype_card, Fintype.card_bool] at hc

section Complex

variable (R : Type*) [CommRing R] [Algebra ℂ R]

/-- The image of the complex number `i` in an algebra. -/
def imUnit : R := algebraMap ℂ R Complex.I

theorem imUnit_mul_self : imUnit R * imUnit R = -1 := by
  rw [imUnit, ← map_mul, Complex.I_mul_I, map_neg, map_one]

/-- The image of one half in an algebra. -/
def half : R := algebraMap ℂ R (1 / 2)

theorem half_add_half : half R + half R = 1 := by
  rw [half, ← map_add, add_halves, map_one]

/-- Over a complex algebra the quaternions are the matrices of size two. -/
def quaternionMatrix : ℍ[R] ≃* Matrix (Fin 2) (Fin 2) R where
  toFun x := !![x.re + imUnit R * x.imI, x.imJ + imUnit R * x.imK;
    -x.imJ + imUnit R * x.imK, x.re - imUnit R * x.imI]
  invFun m := ⟨half R * (m 0 0 + m 1 1), -(half R * imUnit R * (m 0 0 - m 1 1)),
    half R * (m 0 1 - m 1 0), -(half R * imUnit R * (m 0 1 + m 1 0))⟩
  left_inv x := by
    have h := half_add_half R
    have hi := imUnit_mul_self R
    refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
    · simp
      linear_combination x.re * h
    · simp
      linear_combination x.imI * h - 2 * half R * x.imI * hi
    · simp
      linear_combination x.imJ * h
    · simp
      linear_combination x.imK * h - 2 * half R * x.imK * hi
  right_inv m := by
    have h := half_add_half R
    have hi := imUnit_mul_self R
    ext i j
    fin_cases i <;> fin_cases j
    · simp
      linear_combination m 0 0 * h - half R * (m 0 0 - m 1 1) * hi
    · simp
      linear_combination m 0 1 * h - half R * (m 0 1 + m 1 0) * hi
    · simp
      linear_combination m 1 0 * h - half R * (m 0 1 + m 1 0) * hi
    · simp
      linear_combination m 1 1 * h + half R * (m 0 0 - m 1 1) * hi
  map_mul' x y := by
    have hi := imUnit_mul_self R
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(x.imI * y.imI + x.imK * y.imK) * hi
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(x.imI * y.imK - x.imK * y.imI) * hi
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (x.imI * y.imK - x.imK * y.imI) * hi
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(x.imI * y.imI + x.imK * y.imK) * hi

end Complex

/-- Over the complex numbers the group of invertible quaternions is `GL(2)`. -/
def quaternionIso : restrictBase ℂ (quaternionGroup ℝ) ≅ restrictBase ℂ (generalLinear ℝ 2) :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso (Units.mapEquiv (quaternionMatrix R)))
    fun {R S} f => by
      refine GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext ?_)
      have hi : f.hom (imUnit R) = imUnit S := f.hom.commutes _
      let x' : ℍ[R]ˣ := x
      ext i j
      fin_cases i <;> fin_cases j
      · change f.hom x'.1.re + imUnit S * f.hom x'.1.imI = f.hom (x'.1.re + imUnit R * x'.1.imI)
        rw [map_add, map_mul, hi]
      · change f.hom x'.1.imJ + imUnit S * f.hom x'.1.imK = f.hom (x'.1.imJ + imUnit R * x'.1.imK)
        rw [map_add, map_mul, hi]
      · change -f.hom x'.1.imJ + imUnit S * f.hom x'.1.imK =
          f.hom (-x'.1.imJ + imUnit R * x'.1.imK)
        rw [map_add, map_mul, map_neg, hi]
      · change f.hom x'.1.re - imUnit S * f.hom x'.1.imI = f.hom (x'.1.re - imUnit R * x'.1.imI)
        rw [map_sub, map_mul, hi]

/-- The matrix that sends the first basis vector to minus the second and the second to the first. -/
def turn : GL (Fin 2) ℂ := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩

/-- The matrix of the quaternions composed with its conjugate by `τ`. -/
theorem quaternionMatrix_twist (τ : ℂ ≃ₐ[ℝ] ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    quaternionMatrix ℂ (mapQuaternion (τ : ℂ →+* ℂ) ((quaternionMatrix ℂ).symm (m.map τ.symm))) =
      (2 : ℂ)⁻¹ • !![m 0 0 + m 1 1 - Complex.I * τ Complex.I * (m 0 0 - m 1 1),
        m 0 1 - m 1 0 - Complex.I * τ Complex.I * (m 0 1 + m 1 0);
        m 1 0 - m 0 1 - Complex.I * τ Complex.I * (m 0 1 + m 1 0),
        m 0 0 + m 1 1 + Complex.I * τ Complex.I * (m 0 0 - m 1 1)] := by
  have h (z : ℂ) : τ (τ.symm z) = z := τ.apply_symm_apply z
  have h2 : τ 2 = 2 := map_ofNat τ 2
  ext i j
  fin_cases i <;> fin_cases j
  · change τ (half ℂ * (τ.symm (m 0 0) + τ.symm (m 1 1))) +
      imUnit ℂ * τ (-(half ℂ * imUnit ℂ * (τ.symm (m 0 0) - τ.symm (m 1 1)))) = _
    simp [half, imUnit, h, h2]
    ring
  · change τ (half ℂ * (τ.symm (m 0 1) - τ.symm (m 1 0))) +
      imUnit ℂ * τ (-(half ℂ * imUnit ℂ * (τ.symm (m 0 1) + τ.symm (m 1 0)))) = _
    simp [half, imUnit, h, h2]
    ring
  · change -τ (half ℂ * (τ.symm (m 0 1) - τ.symm (m 1 0))) +
      imUnit ℂ * τ (-(half ℂ * imUnit ℂ * (τ.symm (m 0 1) + τ.symm (m 1 0)))) = _
    simp [half, imUnit, h, h2]
    ring
  · change τ (half ℂ * (τ.symm (m 0 0) + τ.symm (m 1 1))) -
      imUnit ℂ * τ (-(half ℂ * imUnit ℂ * (τ.symm (m 0 0) - τ.symm (m 1 1)))) = _
    simp [half, imUnit, h, h2]
    ring

theorem turn_conj (m : Matrix (Fin 2) (Fin 2) ℂ) :
    !![0, 1; -1, 0] * m * !![0, -1; 1, 0] = !![m 1 1, -m 1 0; -m 0 1, m 0 0] := by
  conv_lhs => rw [m.eta_fin_two]
  simp

/-- The real quaternions are an inner twist of `GL(2)`. -/
theorem isInnerTwist_quaternionIso : IsInnerTwist quaternionIso := by
  intro τ
  have key (m : Matrix (Fin 2) (Fin 2) ℂ) := quaternionMatrix_twist τ m
  rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with h | h
  · have hI : τ Complex.I = Complex.I := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) h
    have e (m : Matrix (Fin 2) (Fin 2) ℂ) : quaternionMatrix ℂ (mapQuaternion (τ : ℂ →+* ℂ)
        ((quaternionMatrix ℂ).symm (m.map τ.symm))) = m := by
      rw [key, hI, Complex.I_mul_I]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    refine ⟨1, fun y => (Units.ext (e (y : GL (Fin 2) ℂ).1)).trans ?_⟩
    rw [one_mul, inv_one, mul_one]
  · have hI : τ Complex.I = -Complex.I :=
      (congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f Complex.I) h).trans Complex.conj_I
    have e (m : Matrix (Fin 2) (Fin 2) ℂ) : quaternionMatrix ℂ (mapQuaternion (τ : ℂ →+* ℂ)
        ((quaternionMatrix ℂ).symm (m.map τ.symm))) =
          !![0, 1; -1, 0] * m * !![0, -1; 1, 0] := by
      rw [key, hI, mul_neg, Complex.I_mul_I, turn_conj]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    exact ⟨turn, fun y => Units.ext (e (y : GL (Fin 2) ℂ).1)⟩

/-- The real numbers are a local field. -/
instance isLocalField_real : IsLocalField ℝ where
  not_discreteTopology h :=
    (NormedField.nhdsNE_neBot (0 : ℝ)).ne (discreteTopology_iff_nhds_ne.1 h 0)

end ComplementaryLemmas.InnerTwist
