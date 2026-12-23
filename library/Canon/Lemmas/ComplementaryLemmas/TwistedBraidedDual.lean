/-
The braided coproduct of a quasitriangular Hopf algebra, twisted by a power of the double braiding.
-/
import Canon.Lemmas.Hopf.CubicCharacter
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.RingTheory.HopfAlgebra.Pairing
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic

/-!
# The twisted braided coproduct

Let `H` be a Hopf algebra with universal R-matrix `R = ∑ aᵢ ⊗ bᵢ` and coproduct `Δ`.

* `flip_mul_comul`: `D = R₂₁ R` satisfies `D₁₂ (Δ ⊗ id)(D) = D₂₃ (id ⊗ Δ)(D)`.
* `twist_comul`: so does `T = R Dⁿ` for every integer `n`.
* `braidedComul_coassoc`: the map `h ↦ ∑ (aᵢ ⊗ 1) T Δ(h) (1 ⊗ S(bᵢ))` is coassociative.
* `braidedComul_central_mul`: its change under a central `w` with `Δ(w) Dᵐ = w ⊗ w`.
* `pair`: the values on `H ⊗ H` of an element of `H° ⊗ H°`, for the restricted dual `H°`.
-/

noncomputable section

open TensorProduct Hopf HopfAlgebra

namespace ComplementaryLemmas.TwistedBraidedDual

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Legs -/

theorem rotLeft_leg23 (X : A ⊗[k] A) : rotLeft k A (leg23 k X) = leg12 k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

theorem rotRight_leg12 (X : A ⊗[k] A) : rotRight k A (leg12 k X) = leg23 k X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul a b => simp

theorem swapFst_leg12 (X : A ⊗[k] A) :
    swapFst k A (leg12 k X) = leg12 k (TensorProduct.comm k A A X) := by
  simp [leg12_apply]

variable {R : A ⊗[k] A}

/-- `R₃₁ R₃₂ R₁₂ = R₁₂ R₃₂ R₃₁`. -/
theorem yangBaxter₃₁₂ (hR : IsUniversalRMatrix k R) :
    leg13 k (TensorProduct.comm k A A R) * leg23 k (TensorProduct.comm k A A R) * leg12 k R =
      leg12 k R * leg23 k (TensorProduct.comm k A A R) *
        leg13 k (TensorProduct.comm k A A R) := by
  have h := congrArg (rotLeft k A) hR.yangBaxter
  simpa only [map_mul, rotLeft_leg12, rotLeft_leg13, rotLeft_leg23] using h

/-- `R₃₂ R₃₁ R₂₁ = R₂₁ R₃₁ R₃₂`. -/
theorem yangBaxter₃₂₁ (hR : IsUniversalRMatrix k R) :
    leg23 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) *
        leg12 k (TensorProduct.comm k A A R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) *
        leg23 k (TensorProduct.comm k A A R) := by
  have h := congrArg (swapFst k A) (yangBaxter₃₁₂ hR)
  simpa only [map_mul, swapFst_leg12, swapFst_leg13, swapFst_leg23] using h

/-- `R₂₃ R₂₁ R₃₁ = R₃₁ R₂₁ R₂₃`. -/
theorem yangBaxter₂₃₁ (hR : IsUniversalRMatrix k R) :
    leg23 k R * leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) =
      leg13 k (TensorProduct.comm k A A R) * leg12 k (TensorProduct.comm k A A R) *
        leg23 k R := by
  have h := congrArg (rotRight k A) hR.yangBaxter
  simpa only [map_mul, rotRight_leg12, rotRight_leg13, rotRight_leg23] using h

/-! ### The coproduct of the double braiding -/

theorem comulFst_comm (hR : IsUniversalRMatrix k R) :
    comulFst k A (TensorProduct.comm k A A R) =
      leg23 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) := by
  have h := congrArg (rotLeft k A) hR.comul_snd
  rwa [← comulSnd_apply, rotLeft_comulSnd, map_mul, rotLeft_leg13, rotLeft_leg12] at h

theorem comulSnd_comm (hR : IsUniversalRMatrix k R) :
    comulSnd k A (TensorProduct.comm k A A R) =
      leg12 k (TensorProduct.comm k A A R) * leg13 k (TensorProduct.comm k A A R) := by
  have h := congrArg (rotRight k A) hR.comul_fst
  rwa [← comulFst_apply, rotRight_comulFst, map_mul, rotRight_leg13, rotRight_leg23] at h

theorem comulFst_eq (hR : IsUniversalRMatrix k R) :
    comulFst k A R = leg13 k R * leg23 k R := by
  rw [comulFst_apply, hR.comul_fst]

theorem comulSnd_eq (hR : IsUniversalRMatrix k R) :
    comulSnd k A R = leg13 k R * leg12 k R := by
  rw [comulSnd_apply, hR.comul_snd]

/-- `D = R₂₁ R` satisfies `D₁₂ (Δ ⊗ id)(D) = D₂₃ (id ⊗ Δ)(D)`. -/
theorem flip_mul_comul (hR : IsUniversalRMatrix k R) :
    leg12 k (TensorProduct.comm k A A R * R) *
        comulFst k A (TensorProduct.comm k A A R * R) =
      leg23 k (TensorProduct.comm k A A R * R) *
        comulSnd k A (TensorProduct.comm k A A R * R) := by
  have h₃₁₂ := yangBaxter₃₁₂ hR
  have h₃₂₁ := yangBaxter₃₂₁ hR
  have h₂₃₁ := yangBaxter₂₃₁ hR
  rw [map_mul, map_mul, map_mul, map_mul, comulFst_comm hR, comulSnd_comm hR, comulFst_eq hR,
    comulSnd_eq hR]
  generalize TensorProduct.comm k A A R = F at *
  calc leg12 k F * leg12 k R * (leg23 k F * leg13 k F * (leg13 k R * leg23 k R))
      = leg12 k F * (leg12 k R * leg23 k F * leg13 k F) * (leg13 k R * leg23 k R) := by
        simp only [mul_assoc]
    _ = leg12 k F * leg13 k F * leg23 k F * (leg12 k R * leg13 k R * leg23 k R) := by
        rw [← h₃₁₂]
        simp only [mul_assoc]
    _ = leg23 k F * (leg13 k F * leg12 k F * leg23 k R) * (leg13 k R * leg12 k R) := by
        rw [← h₃₂₁, hR.yangBaxter]
        simp only [mul_assoc]
    _ = leg23 k F * leg23 k R * (leg12 k F * leg13 k F * (leg13 k R * leg12 k R)) := by
        rw [← h₂₃₁]
        simp only [mul_assoc]

/-- An element that commutes with the coproduct commutes with `Δ ⊗ id`. -/
theorem commute_leg12_comulFst {D : A ⊗[k] A}
    (hD : ∀ x : A, D * Coalgebra.comul (R := k) x = Coalgebra.comul (R := k) x * D)
    (X : A ⊗[k] A) : Commute (leg12 k D) (comulFst k A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa using hx.add_right hy
  | tmul a b =>
    rw [comulFst_apply, LinearMap.rTensor_tmul, leg12_apply]
    simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, hD, one_mul, mul_one]

/-- `X₂₃` is `1 ⊗ X`, read in `(A ⊗ A) ⊗ A`. -/
theorem leg23_eq (X : A ⊗[k] A) :
    leg23 k X = (Algebra.TensorProduct.assoc k k k A A A).symm ((1 : A) ⊗ₜ[k] X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, tmul_add, map_add, hx, hy]
  | tmul a b => rfl

theorem comulSnd_tmul (a b : A) :
    comulSnd k A (a ⊗ₜ[k] b) = (Algebra.TensorProduct.assoc k k k A A A).symm
      (a ⊗ₜ[k] Coalgebra.comul (R := k) b) :=
  rfl

/-- An element that commutes with the coproduct commutes with `id ⊗ Δ`. -/
theorem commute_leg23_comulSnd {D : A ⊗[k] A}
    (hD : ∀ x : A, D * Coalgebra.comul (R := k) x = Coalgebra.comul (R := k) x * D)
    (X : A ⊗[k] A) : Commute (leg23 k D) (comulSnd k A X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa using hx.add_right hy
  | tmul a b =>
    rw [comulSnd_tmul, leg23_eq]
    simp only [Commute, SemiconjBy, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hD, one_mul,
      mul_one]

/-- The powers of the double braiding commute with the coproduct. -/
theorem zpow_mul_comul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) (x : A) :
    Units.val (D ^ n) * Coalgebra.comul (R := k) x =
      Coalgebra.comul (R := k) x * Units.val (D ^ n) := by
  have h : Commute (Coalgebra.comul (R := k) x) (D : A ⊗[k] A) := by
    rw [hD]
    exact (hR.comm_mul_mul_comul x).symm
  exact ((h.units_zpow_right n).eq).symm

/-- Every power `D ^ n` of the double braiding satisfies
`(D ^ n)₁₂ (Δ ⊗ id)(D ^ n) = (D ^ n)₂₃ (id ⊗ Δ)(D ^ n)`. -/
theorem zpow_comul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) :
    leg12 k (Units.val (D ^ n)) * comulFst k A (Units.val (D ^ n)) =
      leg23 k (Units.val (D ^ n)) * comulSnd k A (Units.val (D ^ n)) := by
  have hc : ∀ x : A, (D : A ⊗[k] A) * Coalgebra.comul (R := k) x =
      Coalgebra.comul (R := k) x * D := fun x => by rw [hD, hR.comm_mul_mul_comul]
  let f₁ := Units.map (leg12 k (A := A)).toMonoidHom
  let f₂ := Units.map (comulFst k A).toMonoidHom
  let f₃ := Units.map (leg23 k (A := A)).toMonoidHom
  let f₄ := Units.map (comulSnd k A).toMonoidHom
  have h₁ : Commute (f₁ D) (f₂ D) := Units.ext (commute_leg12_comulFst hc D)
  have h₂ : Commute (f₃ D) (f₄ D) := Units.ext (commute_leg23_comulSnd hc D)
  have h₃ : f₁ D * f₂ D = f₃ D * f₄ D := by
    refine Units.ext ?_
    change leg12 k (D : A ⊗[k] A) * comulFst k A D = leg23 k (D : A ⊗[k] A) * comulSnd k A D
    rw [hD, flip_mul_comul hR]
  have hu : f₁ (D ^ n) * f₂ (D ^ n) = f₃ (D ^ n) * f₄ (D ^ n) := by
    rw [map_zpow, map_zpow, map_zpow, map_zpow, ← h₁.mul_zpow, ← h₂.mul_zpow, h₃]
  exact congrArg Units.val hu

/-- For every integer `n` the element `T = R Dⁿ`, where `D = R₂₁ R`, satisfies
`T₁₂ (Δ ⊗ id)(T) = T₂₃ (id ⊗ Δ)(T)`. -/
theorem twist_comul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) :
    leg12 k (R * Units.val (D ^ n)) * comulFst k A (R * Units.val (D ^ n)) =
      leg23 k (R * Units.val (D ^ n)) * comulSnd k A (R * Units.val (D ^ n)) := by
  have hc := zpow_mul_comul hR hD n
  have hv := zpow_comul hR hD n
  generalize Units.val (D ^ n) = E at *
  calc leg12 k (R * E) * comulFst k A (R * E)
      = leg12 k R * (leg12 k E * comulFst k A R) * comulFst k A E := by
        simp only [map_mul, mul_assoc]
    _ = leg12 k R * comulFst k A R * (leg12 k E * comulFst k A E) := by
        rw [(commute_leg12_comulFst hc R).eq]
        simp only [mul_assoc]
    _ = leg23 k R * comulSnd k A R * (leg23 k E * comulSnd k A E) := by
        rw [hv, comulFst_eq hR, comulSnd_eq hR, ← mul_assoc (leg12 k R), ← mul_assoc (leg23 k R),
          hR.yangBaxter]
    _ = leg23 k R * (leg23 k E * comulSnd k A R) * comulSnd k A E := by
        rw [(commute_leg23_comulSnd hc R).eq]
        simp only [mul_assoc]
    _ = leg23 k (R * E) * comulSnd k A (R * E) := by
        simp only [map_mul, mul_assoc]

/-! ### The braided coproduct -/

variable (k A) in
/-- The map `X ↦ (a ⊗ 1) X (1 ⊗ S(b))` of `A ⊗ A`, for `a ⊗ b` in `A ⊗ A`. -/
def sandwich : A ⊗[k] A →ₗ[k] A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b =>
      LinearMap.mulLeft k (a ⊗ₜ[k] (1 : A)) ∘ₗ LinearMap.mulRight k ((1 : A) ⊗ₜ[k] antipode k b))
    (fun a a' b => LinearMap.ext fun X => by simp [add_tmul, add_mul])
    (fun c a b => LinearMap.ext fun X => by simp [smul_tmul', ← smul_mul_assoc])
    (fun a b b' => LinearMap.ext fun X => by simp [tmul_add, mul_add])
    (fun c a b => LinearMap.ext fun X => by simp [tmul_smul]))

@[simp] theorem sandwich_tmul (a b : A) (X : A ⊗[k] A) :
    sandwich k A (a ⊗ₜ[k] b) X = (a ⊗ₜ[k] (1 : A)) * (X * ((1 : A) ⊗ₜ[k] antipode k b)) :=
  rfl

/-- The braided coproduct `h ↦ ∑ (aᵢ ⊗ 1) T Δ(h) (1 ⊗ S(bᵢ))`, for `R = ∑ aᵢ ⊗ bᵢ`. -/
def braidedComul (R T : A ⊗[k] A) : A →ₗ[k] A ⊗[k] A :=
  sandwich k A R ∘ₗ LinearMap.mulLeft k T ∘ₗ Coalgebra.comul

theorem braidedComul_apply (R T : A ⊗[k] A) (h : A) :
    braidedComul R T h = sandwich k A R (T * Coalgebra.comul (R := k) h) :=
  rfl

/-- The map `m ⊗ n ↦ f m * Z * g n`. -/
def frame {M N B : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Ring B]
    [Algebra k B] (f : M →ₗ[k] B) (g : N →ₗ[k] B) (Z : B) : M ⊗[k] N →ₗ[k] B :=
  LinearMap.mul' k B ∘ₗ TensorProduct.map f (LinearMap.mulLeft k Z ∘ₗ g)

@[simp] theorem frame_tmul {M N B : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] [Ring B] [Algebra k B] (f : M →ₗ[k] B) (g : N →ₗ[k] B) (Z : B) (m : M) (n : N) :
    frame f g Z (m ⊗ₜ[k] n) = f m * (Z * g n) :=
  rfl

variable (k A) in
/-- The antipode on the last of three factors. -/
def lastAntipode : A →ₗ[k] (A ⊗[k] A) ⊗[k] A :=
  TensorProduct.mk k (A ⊗[k] A) A 1 ∘ₗ antipode k

@[simp] theorem lastAntipode_apply (b : A) :
    lastAntipode k A b = (1 : A ⊗[k] A) ⊗ₜ[k] antipode k b :=
  rfl

theorem comulFst_sandwich (Q W : A ⊗[k] A) {T : A ⊗[k] A}
    (hT : ∀ x : A, T * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * T) :
    leg12 k T * comulFst k A (sandwich k A Q W) =
      frame (leg12 k (A := A)).toLinearMap (lastAntipode k A) (leg12 k T * comulFst k A W)
        (swapFst k A (comulFst k A Q)) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | tmul a b =>
    have h₁ : comulFst k A (a ⊗ₜ[k] (1 : A)) = leg12 k (Coalgebra.comul (R := k) a) := rfl
    have h₂ : comulFst k A ((1 : A) ⊗ₜ[k] antipode k b) = lastAntipode k A b := by
      rw [comulFst_apply, LinearMap.rTensor_tmul, Bialgebra.comul_one, lastAntipode_apply]
    have h₃ : swapFst k A (comulFst k A (a ⊗ₜ[k] b)) =
        TensorProduct.comm k A A (Coalgebra.comul (R := k) a) ⊗ₜ[k] b := rfl
    rw [sandwich_tmul, map_mul, map_mul, h₁, h₂, h₃, frame_tmul, ← mul_assoc, ← map_mul, hT,
      map_mul]
    simp only [AlgHom.toLinearMap_apply, mul_assoc]

variable (k A) in
/-- The first of three factors. -/
def first : A →ₗ[k] (A ⊗[k] A) ⊗[k] A :=
  (leg12 k (A := A)).toLinearMap ∘ₗ (TensorProduct.mk k A A).flip 1

@[simp] theorem first_apply (a : A) : first k A a = (a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) :=
  rfl

variable (k A) in
/-- The antipode on the last two of three factors. -/
def lastAntipodes : A ⊗[k] A →ₗ[k] (A ⊗[k] A) ⊗[k] A :=
  (leg23 k (A := A)).toLinearMap ∘ₗ TensorProduct.map (antipode k) (antipode k)

@[simp] theorem lastAntipodes_tmul (a b : A) :
    lastAntipodes k A (a ⊗ₜ[k] b) = ((1 : A) ⊗ₜ[k] antipode k a) ⊗ₜ[k] antipode k b :=
  rfl

variable (k A) in
/-- The map `(a ⊗ b) ⊗ c ↦ a ⊗ (c ⊗ b)`. -/
def swapSnd : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
  (TensorProduct.comm k A A).toLinearMap.lTensor A ∘ₗ (TensorProduct.assoc k A A A).toLinearMap

@[simp] theorem swapSnd_tmul (a b c : A) :
    swapSnd k A ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = a ⊗ₜ[k] (c ⊗ₜ[k] b) :=
  rfl

theorem comulSnd_sandwich (Q W T : A ⊗[k] A) :
    leg23 k T * comulSnd k A (sandwich k A Q W) =
      frame (first k A) (lastAntipodes k A) (leg23 k T * comulSnd k A W)
        (swapSnd k A (comulSnd k A Q)) := by
  induction Q using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | tmul a b =>
    have h₁ : comulSnd k A (a ⊗ₜ[k] (1 : A)) = first k A a := by
      rw [comulSnd_tmul, Bialgebra.comul_one]
      rfl
    have h₂ : comulSnd k A ((1 : A) ⊗ₜ[k] antipode k b) =
        lastAntipodes k A (TensorProduct.comm k A A (Coalgebra.comul (R := k) b)) := by
      rw [comulSnd_tmul, ← leg23_eq, comul_antipode]
      rfl
    have h₃ : swapSnd k A (comulSnd k A (a ⊗ₜ[k] b)) =
        a ⊗ₜ[k] TensorProduct.comm k A A (Coalgebra.comul (R := k) b) := by
      rw [comulSnd_apply, LinearMap.lTensor_tmul, swapSnd, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.lTensor_tmul]
      rfl
    have h₄ : leg23 k T * first k A a = first k A a * leg23 k T := by
      generalize T = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
      | tmul c d => simp
    rw [sandwich_tmul, map_mul, map_mul, h₁, h₂, h₃, frame_tmul, ← mul_assoc, h₄]
    simp only [mul_assoc]

/-- The sandwich on the first two of three factors. -/
theorem rTensor_sandwich_tmul (a b : A) (X : (A ⊗[k] A) ⊗[k] A) :
    (sandwich k A (a ⊗ₜ[k] b)).rTensor A X =
      first k A a * (X * (((1 : A) ⊗ₜ[k] antipode k b) ⊗ₜ[k] (1 : A))) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_mul, mul_add]
  | tmul x c => simp

/-- The sandwich on the last two of three factors. -/
theorem lTensor_sandwich_tmul (a b : A) (X : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k A A A).symm
        ((sandwich k A (a ⊗ₜ[k] b)).lTensor A (TensorProduct.assoc k A A A X)) =
      (((1 : A) ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) * (X * lastAntipode k A b) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_mul, mul_add]
  | tmul x c =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_tmul, map_add, map_add, map_add, hx, hy, add_mul, mul_add]
    | tmul u v => simp [Algebra.TensorProduct.one_def]

theorem sandwich_frame (Q₁ Q₂ Q₃ : A ⊗[k] A) (Z : (A ⊗[k] A) ⊗[k] A) :
    (sandwich k A Q₁).rTensor A (frame (leg12 k (A := A)).toLinearMap (lastAntipode k A) Z
        (leg23 k Q₂ * leg13 k Q₃)) =
      (TensorProduct.assoc k A A A).symm ((sandwich k A Q₂).lTensor A (TensorProduct.assoc k A A A
        (frame (first k A) (lastAntipodes k A) Z (swapSnd k A (leg13 k Q₁ * leg12 k Q₃))))) := by
  induction Q₁ using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply, add_mul, hx, hy]
  | tmul a₁ b₁ =>
    induction Q₂ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.lTensor_add, LinearMap.add_apply, add_mul, hx, hy]
    | tmul a₂ b₂ =>
      induction Q₃ using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul a₃ b₃ =>
        rw [rTensor_sandwich_tmul, lTensor_sandwich_tmul]
        simp only [leg23_tmul, leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, frame_tmul, swapSnd_tmul, AlgHom.toLinearMap_apply, first_apply,
          lastAntipode_apply, lastAntipodes_tmul, antipode_mul_antidistrib]
        rw [mul_assoc _ _ (((1 : A) ⊗ₜ[k] antipode k b₁) ⊗ₜ[k] (1 : A)), mul_assoc Z,
          ← mul_assoc ((a₁ ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)),
          mul_assoc _ _ ((1 : A ⊗[k] A) ⊗ₜ[k] antipode k b₂), mul_assoc Z,
          ← mul_assoc (((1 : A) ⊗ₜ[k] a₂) ⊗ₜ[k] (1 : A))]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The braided coproduct twisted by `Dⁿ` is coassociative. -/
theorem braidedComul_coassoc (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) (h : A) :
    (braidedComul R (R * Units.val (D ^ n))).rTensor A
        (braidedComul R (R * Units.val (D ^ n)) h) =
      (TensorProduct.assoc k A A A).symm ((braidedComul R (R * Units.val (D ^ n))).lTensor A
        (braidedComul R (R * Units.val (D ^ n)) h)) := by
  have hT := twist_comul hR hD n
  have hc : ∀ x : A, R * Units.val (D ^ n) * Coalgebra.comul (R := k) x =
      TensorProduct.comm k A A (Coalgebra.comul (R := k) x) * (R * Units.val (D ^ n)) := fun x => by
    rw [mul_assoc, zpow_mul_comul hR hD, ← mul_assoc, hR.mul_comul, mul_assoc]
  generalize R * Units.val (D ^ n) = T at *
  have e₁ : ∀ X : A ⊗[k] A, (braidedComul R T).rTensor A X =
      (sandwich k A R).rTensor A (leg12 k T * comulFst k A X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a b =>
      rw [comulFst_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, leg12_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul, braidedComul_apply]
  have e₂ : ∀ X : A ⊗[k] A, (braidedComul R T).lTensor A X =
      (sandwich k A R).lTensor A (TensorProduct.assoc k A A A (leg23 k T * comulSnd k A X)) :=
    fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul a b =>
      rw [comulSnd_tmul, leg23_eq, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        LinearMap.lTensor_tmul, braidedComul_apply]
      exact (congrArg ((sandwich k A R).lTensor A) (LinearEquiv.apply_symm_apply
        (TensorProduct.assoc k A A A) (a ⊗ₜ[k] (T * Coalgebra.comul (R := k) b)))).symm
  have e₃ : comulFst k A (Coalgebra.comul (R := k) h) =
      comulSnd k A (Coalgebra.comul (R := k) h) := by
    rw [comulFst_apply, comulSnd_apply, LinearEquiv.eq_symm_apply]
    exact Coalgebra.coassoc_apply h
  rw [e₁, e₂, braidedComul_apply, comulFst_sandwich _ _ hc, comulSnd_sandwich, comulFst_eq hR,
    comulSnd_eq hR, map_mul (swapFst k A), swapFst_leg13, swapFst_leg23, map_mul (comulFst k A) T,
    map_mul (comulSnd k A) T, ← mul_assoc (leg12 k T), ← mul_assoc (leg23 k T), hT, e₃]
  exact sandwich_frame R R R _

theorem counitRight_comm (X : A ⊗[k] A) :
    counitRight k A (TensorProduct.comm k A A X) = counitLeft k A X := by
  rw [← counitLeft_comm, TensorProduct.comm_comm]

/-- An algebra map that sends `D` to `1` sends its powers to `1`. -/
theorem map_zpow_eq_one {B : Type*} [Ring B] [Algebra k B] (f : A ⊗[k] A →ₐ[k] B)
    {D : (A ⊗[k] A)ˣ} (h : f (D : A ⊗[k] A) = 1) (n : ℤ) : f (Units.val (D ^ n)) = 1 := by
  have h' : Units.map f.toMonoidHom D = 1 := Units.ext h
  have := congrArg Units.val (map_zpow (Units.map f.toMonoidHom) D n)
  rw [h', one_zpow] at this
  exact this

/-- The counit is a left counit of the braided coproduct. -/
theorem counitLeft_braidedComul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) (h : A) :
    counitLeft k A (braidedComul R (R * Units.val (D ^ n)) h) = h := by
  have hs : ∀ Q X : A ⊗[k] A, counitLeft k A (sandwich k A Q X) =
      counitLeft k A X * antipode k (counitLeft k A Q) := fun Q X => by
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
    | tmul a b => simp
  have h1 : counitLeft k A (D : A ⊗[k] A) = 1 := by
    rw [hD, map_mul, counitLeft_comm, hR.counitLeft_eq_one, hR.counitRight_eq_one, mul_one]
  rw [braidedComul_apply, hs, map_mul, map_mul, map_zpow_eq_one _ h1, hR.counitLeft_eq_one,
    counitLeft_comul, one_mul, one_mul, antipode_one, mul_one]

/-- The counit is a right counit of the braided coproduct. -/
theorem counitRight_braidedComul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n : ℤ) (h : A) :
    counitRight k A (braidedComul R (R * Units.val (D ^ n)) h) = h := by
  have hs : ∀ Q X : A ⊗[k] A, counitRight k A (sandwich k A Q X) =
      counitRight k A Q * counitRight k A X := fun Q X => by
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]
    | tmul a b => simp
  have h1 : counitRight k A (D : A ⊗[k] A) = 1 := by
    rw [hD, map_mul, counitRight_comm, hR.counitLeft_eq_one, hR.counitRight_eq_one, mul_one]
  rw [braidedComul_apply, hs, map_mul, map_mul, map_zpow_eq_one _ h1, hR.counitRight_eq_one,
    counitRight_comul, one_mul, one_mul, one_mul]

/-- A central `w` with `Δ(w) Dᵐ = w ⊗ w` changes the twist by `m`. -/
theorem braidedComul_central_mul (hR : IsUniversalRMatrix k R) {D : (A ⊗[k] A)ˣ}
    (hD : (D : A ⊗[k] A) = TensorProduct.comm k A A R * R) (n m : ℤ) {w : A}
    (hw : ∀ x : A, w * x = x * w)
    (hwD : Coalgebra.comul (R := k) w * Units.val (D ^ m) = w ⊗ₜ[k] w) (h : A) :
    braidedComul R (R * Units.val (D ^ (n + m))) (w * h) =
      (w ⊗ₜ[k] w) * braidedComul R (R * Units.val (D ^ n)) h := by
  have hc : ∀ X : A ⊗[k] A, (w ⊗ₜ[k] w) * X = X * (w ⊗ₜ[k] w) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, hw]
  have hs : ∀ Q X : A ⊗[k] A, sandwich k A Q ((w ⊗ₜ[k] w) * X) =
      (w ⊗ₜ[k] w) * sandwich k A Q X := fun Q X => by
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
    | tmul a b => rw [sandwich_tmul, sandwich_tmul, mul_assoc, ← mul_assoc, ← hc, mul_assoc]
  rw [braidedComul_apply, braidedComul_apply, ← hs, Bialgebra.comul_mul, zpow_add, Units.val_mul]
  congr 1
  calc R * (Units.val (D ^ n) * Units.val (D ^ m)) *
        (Coalgebra.comul (R := k) w * Coalgebra.comul (R := k) h)
      = R * Units.val (D ^ n) * (Units.val (D ^ m) * Coalgebra.comul (R := k) w) *
          Coalgebra.comul (R := k) h := by simp only [mul_assoc]
    _ = (w ⊗ₜ[k] w) * (R * Units.val (D ^ n) * Coalgebra.comul (R := k) h) := by
        rw [zpow_mul_comul hR hD, hwD, ← hc]
        simp only [mul_assoc]

/-! ### Elements of the restricted dual -/

section FiniteDual

open WithConv

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- The values of an element of `H° ⊗ H°` on `H ⊗ H`. -/
def pair : finiteDual k H ⊗[k] finiteDual k H →ₗ[k] Module.Dual k (H ⊗[k] H) :=
  TensorProduct.dualDistrib k H H ∘ₗ
    TensorProduct.map ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)
      ((WithConv.linearEquiv k _).toLinearMap ∘ₗ (finiteDual k H).val.toLinearMap)

@[simp] theorem pair_tmul (x y : finiteDual k H) (a b : H) :
    pair (x ⊗ₜ[k] y) (a ⊗ₜ[k] b) = x.1.ofConv a * y.1.ofConv b :=
  rfl

/-- The product of `H°` is dual to the coproduct of `H`. -/
theorem mul'_apply (t : finiteDual k H ⊗[k] finiteDual k H) (h : H) :
    (LinearMap.mul' k (finiteDual k H) t).1.ofConv h = pair t (Coalgebra.comul (R := k) h) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, ← hs, ← ht]; rfl
  | tmul x y =>
    refine Eq.trans (b := LinearMap.mul' k k (TensorProduct.map x.1.ofConv y.1.ofConv
      (Coalgebra.comul (R := k) h))) rfl ?_
    generalize Coalgebra.comul (R := k) h = X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp

/-! ### Sweedler's algebra -/

open Hopf.Sweedler

/-- Sweedler's algebra with `R_1` is quasitriangular. -/
theorem isQuasitriangular_sweedler : IsQuasitriangular (rMatrix (2⁻¹ : ℚ) 1) := by
  have h := (isTriangular_rMatrix (h := (2⁻¹ : ℚ)) (by norm_num) 1).toIsUniversalRMatrix
  exact ⟨h.isUnit, fun x => (h.mul_comul x).symm, h.map_comulAlgHom_id, comulSnd_eq h⟩

/-- The coordinate along `x`, an element of the restricted dual of Sweedler's algebra. -/
def sweedlerCoordinate : finiteDual ℚ (Hopf.Sweedler ℚ) :=
  ⟨toConv coeffXLin, { carrier := Hopf.Sweedler ℚ, ρ := Algebra.lmul ℚ (Hopf.Sweedler ℚ) },
    (1 : Hopf.Sweedler ℚ), coeffXLin, ofConv_injective (LinearMap.ext fun h => by
      change coeffXLin (h * 1) = coeffXLin h
      rw [mul_one])⟩

/-- The R-matrix `R_1` in sums. -/
theorem rMatrix_sweedler : rMatrix (2⁻¹ : ℚ) 1 =
    (1 : Hopf.Sweedler ℚ) ⊗ₜ[ℚ] ((2⁻¹ : ℚ) • (1 + g : Hopf.Sweedler ℚ)) +
      g ⊗ₜ[ℚ] ((2⁻¹ : ℚ) • (1 - g : Hopf.Sweedler ℚ)) +
      x ⊗ₜ[ℚ] ((2⁻¹ : ℚ) • (x + gx : Hopf.Sweedler ℚ)) +
      gx ⊗ₜ[ℚ] ((2⁻¹ : ℚ) • (gx - x : Hopf.Sweedler ℚ)) := by
  simp only [rMatrix, rTensor, tmul_smul, tmul_add, tmul_sub]
  module

/-! ### Functions on a finite commutative group -/

section Functions

open Hadic.FunctionMonoid

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

variable {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The evaluation at `x`, in the restricted dual of the functions on `G`. -/
def evaluation (x : G) : finiteDual k (G → k) :=
  ⟨toConv (LinearMap.proj x),
    { carrier := k, ρ := (Algebra.lmul k k).comp (Pi.evalAlgHom k (fun _ : G => k) x) },
    (1 : k), LinearMap.id, ofConv_injective (LinearMap.ext fun h => by
      change h x * 1 = h x
      rw [mul_one])⟩

theorem evaluation_mul (x y : G) :
    (evaluation x * evaluation y : finiteDual k (G → k)) = evaluation (x * y) := by
  refine Subtype.ext (ofConv_injective (LinearMap.ext fun h => ?_))
  refine Eq.trans (b := LinearMap.mul' k k (TensorProduct.map
    (LinearMap.proj x : (G → k) →ₗ[k] k) (LinearMap.proj y)
    ((hopfAlgebra k G).comul h))) rfl ?_
  show _ = h (x * y)
  rw [← eval₂_comul h x y]
  generalize (hopfAlgebra k G).comul h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b => simp [eval₂_tmul]

end Functions

end FiniteDual

end ComplementaryLemmas.TwistedBraidedDual

end
