import Canon.Algebra.Lie.Bialgebra.Quantization
import Canon.Lemmas.Lie.QuasiHopfTwist
import Canon.Lemmas.Lie.QuasiHopfTwistOrderOne
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Algebra.Hom.Rat

noncomputable section

open scoped TensorProduct
open TensorProduct (lid rid)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

section Series

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

/-- Composing two `h`-constant series is `h`-constant, with the composite as constant term.
Catalogue: qt-con-cobracket. -/
theorem seriesComp_const (f : W →ₗ[k] X) (f' : V →ₗ[k] W) :
    seriesComp (seriesConst f) (seriesConst f') = seriesConst (f ∘ₗ f') := by
  funext n
  rcases n with _ | n
  · simp [seriesComp, seriesConst]
  · simp [seriesComp, seriesConst, Finset.Nat.antidiagonal_succ]

/-- Tensoring two `h`-constant series is `h`-constant, with the tensor product as constant term.
Catalogue: qt-con-cobracket. -/
theorem seriesTensor_const (f : V →ₗ[k] W) (f' : V' →ₗ[k] W') :
    seriesTensor (seriesConst f) (seriesConst f') = seriesConst (TensorProduct.map f f') := by
  funext n
  rcases n with _ | n
  · simp [seriesTensor, seriesConst]
  · simp [seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ]

/-- The identity series is a left unit for composition of series.
Catalogue: qt-con-cobracket. -/
theorem seriesComp_id_left (f : ℕ → V →ₗ[k] W) : seriesComp (seriesConst LinearMap.id) f = f := by
  funext n
  rw [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp [seriesConst]

/-- `(h f) ∘ (h f') = h² (f ∘ f')`: composition adds `h`-degrees.
Catalogue: qt-con-cobracket. -/
theorem seriesComp_single_one (f : W →ₗ[k] X) (f' : V →ₗ[k] W) :
    seriesComp (Pi.single 1 f) (Pi.single 1 f') = (Pi.single 2 (f ∘ₗ f') : ℕ → V →ₗ[k] X) := by
  funext n
  simp only [seriesComp]
  by_cases hn : n = 2
  · subst hn
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, Pi.single_apply]
  · rw [Pi.single_eq_of_ne hn]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 1
    · rw [Pi.single_eq_of_ne (show p.2 ≠ 1 by omega), LinearMap.comp_zero]
    · rw [Pi.single_eq_of_ne h1, LinearMap.zero_comp]

/-- `(h f) ⊗̂ (h f') = h² (f ⊗ f')`: the completed tensor product adds `h`-degrees.
Catalogue: qt-con-cobracket. -/
theorem seriesTensor_single_one (f : V →ₗ[k] W) (f' : V' →ₗ[k] W') :
    seriesTensor (Pi.single 1 f) (Pi.single 1 f') =
      (Pi.single 2 (TensorProduct.map f f') : ℕ → V ⊗[k] V' →ₗ[k] W ⊗[k] W') := by
  funext n
  simp only [seriesTensor]
  by_cases hn : n = 2
  · subst hn
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, Pi.single_apply]
  · rw [Pi.single_eq_of_ne hn]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 = 1
    · rw [Pi.single_eq_of_ne (show p.2 ≠ 1 by omega), TensorProduct.map_zero_right]
    · rw [Pi.single_eq_of_ne h1, TensorProduct.map_zero_left]

end Series

section Inverse

variable {k : Type u} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

/-- The composite of two sequences of endomorphisms is the product of the power series with
these coefficients.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seriesComp_eq_coeff_mul (S T : ℕ → V →ₗ[k] V) (n : ℕ) :
    seriesComp S T n = PowerSeries.coeff n
      ((PowerSeries.mk S : PowerSeries (Module.End k V)) * PowerSeries.mk T) := by
  simp [seriesComp, PowerSeries.coeff_mul, Module.End.mul_eq_comp]

/-- The sequence of the identity is the power series `1`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seriesConst_id_eq_coeff_one (n : ℕ) :
    (seriesConst LinearMap.id : ℕ → V →ₗ[k] V) n =
      PowerSeries.coeff n (1 : PowerSeries (Module.End k V)) := by
  rcases n with _ | n <;> simp [seriesConst, PowerSeries.coeff_one, Module.End.one_eq_id]

/-- A sequence of endomorphisms has a two-sided inverse for the composition of sequences, that
is, it is bijective as a map of formal power series, if and only if its term of index `0` is
bijective.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem exists_seriesComp_inverse_iff (S : ℕ → V →ₗ[k] V) :
    (∃ T : ℕ → V →ₗ[k] V, seriesComp S T = seriesConst LinearMap.id ∧
      seriesComp T S = seriesConst LinearMap.id) ↔ Function.Bijective (S 0) := by
  constructor
  · rintro ⟨T, h₁, h₂⟩
    have h₁0 : S 0 ∘ₗ T 0 = LinearMap.id := by simpa [seriesComp, seriesConst] using congrFun h₁ 0
    have h₂0 : T 0 ∘ₗ S 0 = LinearMap.id := by simpa [seriesComp, seriesConst] using congrFun h₂ 0
    exact ⟨Function.LeftInverse.injective fun x => LinearMap.congr_fun h₂0 x,
      Function.RightInverse.surjective fun x => LinearMap.congr_fun h₁0 x⟩
  · intro h
    let e : V ≃ₗ[k] V := LinearEquiv.ofBijective (S 0) h
    let w : (Module.End k V)ˣ := ⟨S 0, e.symm.toLinearMap,
      LinearMap.ext fun x => e.apply_symm_apply x, LinearMap.ext fun x => e.symm_apply_apply x⟩
    have hw : PowerSeries.constantCoeff (PowerSeries.mk S : PowerSeries (Module.End k V)) = w := by
      simp [w]
    refine ⟨fun n => PowerSeries.coeff n (PowerSeries.invOfUnit (PowerSeries.mk S) w), ?_, ?_⟩ <;>
      funext n <;> rw [seriesComp_eq_coeff_mul, seriesConst_id_eq_coeff_one]
    · rw [show PowerSeries.mk (fun n => PowerSeries.coeff n (PowerSeries.invOfUnit
        (PowerSeries.mk S) w)) = PowerSeries.invOfUnit (PowerSeries.mk S) w from
        PowerSeries.ext fun n => by simp, PowerSeries.mul_invOfUnit _ w hw]
    · rw [show PowerSeries.mk (fun n => PowerSeries.coeff n (PowerSeries.invOfUnit
        (PowerSeries.mk S) w)) = PowerSeries.invOfUnit (PowerSeries.mk S) w from
        PowerSeries.ext fun n => by simp, PowerSeries.invOfUnit_mul _ w hw]

end Inverse

section Shuffle

variable {k : Type u} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

private lemma map_mul_shuffle (f : B ⊗[k] B →ₗ[k] B) (hf : ∀ x y, f (x ⊗ₜ y) = x * y)
    (X Y : A ⊗[k] B) : TensorProduct.map (LinearMap.mul' k A) f
      (TensorProduct.tensorTensorTensorComm k A B A B (X ⊗ₜ Y)) = X * Y := by
  induction X with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp [hf]

private lemma one_mul_tensor (X : A ⊗[k] B) : 1 * X = X := one_mul X

private lemma mul_one_tensor (X : A ⊗[k] B) : X * 1 = X := mul_one X

end Shuffle

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

local notation "U" => UniversalEnvelopingAlgebra k g

private lemma m₂_tmul (X Y : U ⊗[k] U) : TensorProduct.map (LinearMap.mul' k U) (LinearMap.mul' k U)
    (TensorProduct.tensorTensorTensorComm k U U U U (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun _ _ => LinearMap.mul'_apply) X Y

private lemma m₃_tmul (X Y : U ⊗[k] (U ⊗[k] U)) :
    TensorProduct.map (LinearMap.mul' k U) (TensorProduct.map (LinearMap.mul' k U)
      (LinearMap.mul' k U) ∘ₗ (TensorProduct.tensorTensorTensorComm k U U U U).toLinearMap)
      (TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U) (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun x y => by simpa using m₂_tmul k g x y) X Y

private lemma m₄_tmul (X Y : U ⊗[k] (U ⊗[k] (U ⊗[k] U))) :
    TensorProduct.map (LinearMap.mul' k U) (TensorProduct.map (LinearMap.mul' k U)
      (TensorProduct.map (LinearMap.mul' k U) (LinearMap.mul' k U) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k U U U U).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)).toLinearMap)
      (TensorProduct.tensorTensorTensorComm k U (U ⊗[k] (U ⊗[k] U)) U (U ⊗[k] (U ⊗[k] U))
        (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun x y => by simpa using m₃_tmul k g x y) X Y

private lemma antipode_ι (x : g) :
    HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x : U) =
      -UniversalEnvelopingAlgebra.ι k x := by
  change UniversalEnvelopingAlgebra.antipode k g _ = _
  simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]

private lemma antipode_involutive : Function.Involutive (HopfAlgebra.antipode k : U →ₗ[k] U) := by
  let T : U →ₐ[k] U := AlgHom.ofLinearMap (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)
    (by simp) (fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib])
  have hT : T = AlgHom.id k U := UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x => by
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k (UniversalEnvelopingAlgebra.ι k x : U)) =
      UniversalEnvelopingAlgebra.ι k x
    rw [antipode_ι, map_neg, antipode_ι, neg_neg]
  intro a
  simpa [T] using congr($hT a)

/-- The undeformed `U(g)⟦h⟧`: the multiplication, unit, comultiplication and counit of `U(g)`,
constant in `h`, with the antipode of `U(g)`, make a QUE algebra.
Catalogue: qt-con-cobracket. -/
theorem exists_que_const :
    ∃ A : QUEAlgebra k g,
      A.mul = seriesConst (LinearMap.mul' k U) ∧ A.unit = seriesConst (Algebra.linearMap k U) ∧
      A.comul = seriesConst Coalgebra.comul ∧ A.counit = seriesConst Coalgebra.counit :=
  ⟨{mul := seriesConst (LinearMap.mul' k U)
    unit := seriesConst (Algebra.linearMap k U)
    comul := seriesConst Coalgebra.comul
    counit := seriesConst Coalgebra.counit
    mul_zero := Pi.single_eq_same _ _
    unit_zero := Pi.single_eq_same _ _
    comul_zero := Pi.single_eq_same _ _
    counit_zero := Pi.single_eq_same _ _
    mul_assoc := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]
    unit_mul := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
    mul_unit := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes]
    comul_mul := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact TensorProduct.ext' fun x y => by simp [m₂_tmul]
    comul_unit := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    counit_mul := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact TensorProduct.ext' fun x y => by simp
    counit_unit := by
      simp only [seriesComp_const]; congr 1
      exact LinearMap.ext_ring (by simp)
    counit_comul := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      refine (Coalgebra.rTensor_counit_comp_comul (R := k) (A := U)).trans ?_
      exact LinearMap.ext fun x => by simp
    comul_counit := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      refine (Coalgebra.lTensor_counit_comp_comul (R := k) (A := U)).trans ?_
      exact LinearMap.ext fun x => by simp
    antipode := seriesConst (HopfAlgebra.antipode k)
    coassoc := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact Coalgebra.coassoc
    antipode_left := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact HopfAlgebra.mul_antipode_rTensor_comul
    antipode_right := by
      simp only [seriesTensor_const, seriesComp_const]; congr 1
      exact HopfAlgebra.mul_antipode_lTensor_comul }, rfl, rfl, rfl, rfl⟩

/-- The undeformed `U(g)⟦h⟧`, with the antipode of `U(g)`, is a QUE algebra.
Catalogue: qt-con-cobracket. -/
theorem exists_que_undeformed :
    ∃ A : QUEAlgebra k g, A.comul = seriesConst Coalgebra.comul := by
  obtain ⟨A, -, -, hcomul, -⟩ := exists_que_const k g
  exact ⟨A, hcomul⟩

/-- Degenerate case: the undeformed QUE algebra has zero cobracket.
Catalogue: qt-con-cobracket. -/
theorem exists_que_cobracket_eq_zero : ∃ A : QUEAlgebra k g, A.cobracket = 0 := by
  obtain ⟨A, hA⟩ := exists_que_undeformed k g
  exact ⟨A, by simp [QUEAlgebra.cobracket, hA, seriesConst]⟩

variable {k g} in
/-- The term of index `0` of the comultiplication of a quasi-Hopf QUE algebra is the
comultiplication of the bialgebra `U(g)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem comul_zero_eq_comul (A : QuasiHopfQUEAlgebra k g) :
    A.comul 0 = Coalgebra.comul :=
  A.comul_zero

variable {k g} in
/-- The term of index `0` of the counit of a quasi-Hopf QUE algebra is the counit of the
bialgebra `U(g)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem counit_zero_eq_counit (A : QuasiHopfQUEAlgebra k g) :
    A.counit 0 = Coalgebra.counit :=
  A.counit_zero

variable {k g} in
/-- The antipode of a QUE algebra reduces modulo `h` to the antipode of `U(g)`: its term of index
`0`, on which the structure puts no condition, is forced by the two antipode laws.
Catalogue: qt-con-cobracket. -/
theorem antipode_zero (A : QUEAlgebra k g) :
    A.antipode 0 = (HopfAlgebra.antipode k : U →ₗ[k] U) := by
  have hl := congrFun A.antipode_left 0
  have hr := congrFun A.antipode_right 0
  simp only [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Pi.single_eq_same, A.mul_zero, A.unit_zero,
    (show A.comul 0 = Coalgebra.comul from A.comul_zero),
    (show A.counit 0 = Coalgebra.counit from A.counit_zero)]
    at hl hr
  have h1 : WithConv.toConv (A.antipode 0) * WithConv.toConv (LinearMap.id : U →ₗ[k] U) = 1 :=
    congrArg WithConv.toConv hl
  have h2 : WithConv.toConv (LinearMap.id : U →ₗ[k] U) * WithConv.toConv (A.antipode 0) = 1 :=
    congrArg WithConv.toConv hr
  exact WithConv.toConv_injective (left_inv_eq_right_inv h1 LinearMap.id_mul_antipode)

variable {k g} in
/-- The antipode of a QUE algebra is bijective on `U(g)⟦h⟧`: it has a two-sided inverse for the
composition of sequences.
Catalogue: qt-con-cobracket. -/
theorem exists_antipode_inverse (A : QUEAlgebra k g) :
    ∃ T : ℕ → U →ₗ[k] U, seriesComp A.antipode T = seriesConst LinearMap.id ∧
      seriesComp T A.antipode = seriesConst LinearMap.id :=
  (exists_seriesComp_inverse_iff A.antipode).2 <| by
    rw [antipode_zero]
    exact (antipode_involutive k g).bijective

/-- The cobracket is the quasiclassical limit: for every `x ∈ A` with `x ≡ ι y (mod h)`, the
coefficient of `h` in `Δ(x) - Δ^op(x)` is `δ(y)`.
Catalogue: qt-con-cobracket. -/
theorem coeff_one_comul_sub_comul_op (A : QUEAlgebra k g) (x : ℕ → U) (y : g)
    (hx : x 0 = UniversalEnvelopingAlgebra.ι k y) :
    (∑ p ∈ Finset.antidiagonal 1, A.comul p.1 (x p.2)) -
      TensorProduct.comm k U U (∑ p ∈ Finset.antidiagonal 1, A.comul p.1 (x p.2)) =
      A.cobracket y := by
  simp [Finset.Nat.antidiagonal_succ, (show A.comul 0 = Coalgebra.comul from A.comul_zero),
    QUEAlgebra.cobracket, hx]

/-- `Δ` is cocommutative modulo `h`: the constant term of `Δ(x) - Δ^op(x)` vanishes.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem comul_zero_comm (A : QuasiHopfQUEAlgebra k g) (x : U) :
    TensorProduct.comm k U U (A.comul 0 x) = A.comul 0 x := by
  simp [comul_zero_eq_comul A]

/-- The cobracket is antisymmetric: `τ ∘ δ = -δ`.
Catalogue: qt-con-cobracket. -/
theorem comm_cobracket (A : QUEAlgebra k g) (y : g) :
    TensorProduct.comm k U U (A.cobracket y) = -A.cobracket y := by
  simp [QUEAlgebra.cobracket]

/-- Degenerate case `g = 0`: every QUE algebra of the zero Lie algebra has zero cobracket.
Catalogue: qt-con-cobracket. -/
theorem cobracket_eq_zero_of_subsingleton [Subsingleton g] (A : QUEAlgebra k g) :
    A.cobracket = 0 :=
  LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Coassociativity modulo `h²`: the coefficient `Δ₁` of `h` in the coproduct of a QUE algebra is
a 2-cocycle of the coalgebra `U(g)`, that is,
`(Δ₀ ⊗ id) ∘ Δ₁ + (Δ₁ ⊗ id) ∘ Δ₀ = (id ⊗ Δ₀) ∘ Δ₁ + (id ⊗ Δ₁) ∘ Δ₀` up to the associativity
isomorphism, where `Δ₀` is the coproduct of `U(g)`.
Catalogue: qt-con-cobracket. -/
theorem comul_one_cocycle (A : QUEAlgebra k g) (a : U) :
    TensorProduct.assoc k U U U
        (TensorProduct.map Coalgebra.comul LinearMap.id (A.comul 1 a) +
          TensorProduct.map (A.comul 1) LinearMap.id (Coalgebra.comul a)) =
      TensorProduct.map LinearMap.id Coalgebra.comul (A.comul 1 a) +
        TensorProduct.map LinearMap.id (A.comul 1) (Coalgebra.comul a) := by
  have h := LinearMap.congr_fun (congrFun A.coassoc 1) a
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    (show A.comul 0 = Coalgebra.comul from A.comul_zero)]
    using h

/-- The coefficient of `h` in `Δ(1)` is a symmetric tensor, for every QUE algebra.
Catalogue: qt-con-cobracket. -/
theorem comm_comul_one_one (A : QUEAlgebra k g) :
    TensorProduct.comm k U U (A.comul 1 1) = A.comul 1 1 := by
  have h := LinearMap.congr_fun (congrFun A.comul_unit 1) 1
  simp [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    (show A.comul 0 = Coalgebra.comul from A.comul_zero), A.unit_zero] at h
  rw [eq_sub_of_add_eq' h]
  simp [add_comm]

/-- Associativity modulo `h²`: the coefficient `μ₁` of `h` in the product of a quasi-Hopf QUE
algebra is a Hochschild 2-cocycle of `U(g)`, that is,
`μ₁(a ⊗ b) c + μ₁(ab ⊗ c) = a μ₁(b ⊗ c) + μ₁(a ⊗ bc)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem mul_one_cocycle (A : QuasiHopfQUEAlgebra k g) (a b c : U) :
    A.mul 1 (a ⊗ₜ b) * c + A.mul 1 ((a * b) ⊗ₜ c) =
      a * A.mul 1 (b ⊗ₜ c) + A.mul 1 (a ⊗ₜ (b * c)) := by
  have h := LinearMap.congr_fun (congrFun A.mul_assoc 1) ((a ⊗ₜ b) ⊗ₜ c)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.mul_zero]
    using h

/-- The left unit law modulo `h²`: `η₁(1) a + μ₁(1 ⊗ a) = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem unit_one_mul_add (A : QuasiHopfQUEAlgebra k g) (a : U) :
    A.unit 1 1 * a + A.mul 1 (1 ⊗ₜ a) = 0 := by
  have h := LinearMap.congr_fun (congrFun A.unit_mul 1) (1 ⊗ₜ a)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.mul_zero,
    A.unit_zero] using h

/-- The right unit law modulo `h²`: `a η₁(1) + μ₁(a ⊗ 1) = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem mul_unit_one_add (A : QuasiHopfQUEAlgebra k g) (a : U) :
    a * A.unit 1 1 + A.mul 1 (a ⊗ₜ 1) = 0 := by
  have h := LinearMap.congr_fun (congrFun A.mul_unit 1) (a ⊗ₜ 1)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.mul_zero,
    A.unit_zero] using h

/-- The counit is multiplicative modulo `h²`:
`ε₀(μ₁(a ⊗ b)) + ε₁(ab) = ε₀(a) ε₁(b) + ε₁(a) ε₀(b)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem counit_one_mul (A : QuasiHopfQUEAlgebra k g) (a b : U) :
    Coalgebra.counit (R := k) (A.mul 1 (a ⊗ₜ b)) + A.counit 1 (a * b) =
      Coalgebra.counit a * A.counit 1 b + A.counit 1 a * Coalgebra.counit b := by
  have h := LinearMap.congr_fun (congrFun A.counit_mul 1) (a ⊗ₜ b)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.mul_zero,
    counit_zero_eq_counit A] using h

/-- The counit preserves the unit modulo `h²`: `ε₀(η₁(1)) + ε₁(1) = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem counit_one_unit (A : QuasiHopfQUEAlgebra k g) :
    Coalgebra.counit (R := k) (A.unit 1 1) + A.counit 1 1 = 0 := by
  have h := LinearMap.congr_fun (congrFun A.counit_unit 1) 1
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.unit_zero,
    counit_zero_eq_counit A] using h

/-- The left counit law modulo `h²`: `(ε₀ ⊗ id)(Δ₁(a)) + (ε₁ ⊗ id)(Δ₀(a)) = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem counit_comul_one (A : QuasiHopfQUEAlgebra k g) (a : U) :
    TensorProduct.map (Coalgebra.counit (R := k)) LinearMap.id (A.comul 1 a) +
      TensorProduct.map (A.counit 1) LinearMap.id (Coalgebra.comul a) = 0 := by
  have h := LinearMap.congr_fun (congrFun A.counit_comul 1) a
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    comul_zero_eq_comul A, counit_zero_eq_counit A] using h

/-- The right counit law modulo `h²`: `(id ⊗ ε₀)(Δ₁(a)) + (id ⊗ ε₁)(Δ₀(a)) = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem comul_counit_one (A : QuasiHopfQUEAlgebra k g) (a : U) :
    TensorProduct.map LinearMap.id (Coalgebra.counit (R := k)) (A.comul 1 a) +
      TensorProduct.map LinearMap.id (A.counit 1) (Coalgebra.comul a) = 0 := by
  have h := LinearMap.congr_fun (congrFun A.comul_counit 1) a
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    comul_zero_eq_comul A, counit_zero_eq_counit A] using h

section Rotation

variable {k g}

/-- The first tensor factor of a threefold tensor is moved to the last place:
`a ⊗ b ⊗ c ↦ b ⊗ c ⊗ a`. -/
private def rot : U ⊗[k] (U ⊗[k] U) →ₗ[k] U ⊗[k] (U ⊗[k] U) :=
  (TensorProduct.assoc k U U U).toLinearMap ∘ₗ (TensorProduct.comm k U (U ⊗[k] U)).toLinearMap

/-- The last two tensor factors of a threefold tensor are exchanged:
`a ⊗ b ⊗ c ↦ a ⊗ c ⊗ b`. -/
private def swapLast : U ⊗[k] (U ⊗[k] U) →ₗ[k] U ⊗[k] (U ⊗[k] U) :=
  TensorProduct.map LinearMap.id (TensorProduct.comm k U U).toLinearMap

private lemma rot_assoc_tmul (w : U ⊗[k] U) (v : U) :
    rot (TensorProduct.assoc k U U U (w ⊗ₜ[k] v)) =
      swapLast (TensorProduct.assoc k U U U (TensorProduct.comm k U U w ⊗ₜ[k] v)) := by
  induction w with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul p q => simp [rot, swapLast]

private lemma assoc_map_comul_comm (z : U ⊗[k] U) :
    TensorProduct.assoc k U U U (TensorProduct.map Coalgebra.comul LinearMap.id
      (TensorProduct.comm k U U z)) = rot (TensorProduct.map LinearMap.id Coalgebra.comul z) := by
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p q => simp [rot]

private lemma swapLast_map_id_comul (z : U ⊗[k] U) :
    swapLast (TensorProduct.map LinearMap.id Coalgebra.comul z) =
      TensorProduct.map LinearMap.id Coalgebra.comul z := by
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p q => simp [swapLast]

private lemma rot_assoc_map_comul (z : U ⊗[k] U) :
    rot (TensorProduct.assoc k U U U (TensorProduct.map Coalgebra.comul LinearMap.id z)) =
      swapLast (TensorProduct.assoc k U U U
        (TensorProduct.map Coalgebra.comul LinearMap.id z)) := by
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p q => simp [rot_assoc_tmul]

private lemma rot_swap_left (t : U ⊗[k] U) :
    ((1 : U) ⊗ₜ[k] t - TensorProduct.assoc k U U U (t ⊗ₜ[k] (1 : U))) -
        swapLast ((1 : U) ⊗ₜ[k] t - TensorProduct.assoc k U U U (t ⊗ₜ[k] (1 : U))) +
        rot ((1 : U) ⊗ₜ[k] t - TensorProduct.assoc k U U U (t ⊗ₜ[k] (1 : U))) =
      TensorProduct.assoc k U U U (TensorProduct.map
        ((TensorProduct.mk k U U).flip 1 + TensorProduct.mk k U U 1) LinearMap.id
        (t - TensorProduct.comm k U U t)) := by
  induction t with
  | zero => simp
  | add a b ha hb =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_sub] at ha hb ⊢
    have h := congrArg₂ (· + ·) ha hb
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  | tmul p q =>
    simp [rot, swapLast, TensorProduct.add_tmul]
    abel

private lemma rot_swap_symm (a : U) {c : U ⊗[k] U} (hc : TensorProduct.comm k U U c = c) :
    (a ⊗ₜ[k] c - TensorProduct.assoc k U U U (c ⊗ₜ[k] a)) -
        swapLast (a ⊗ₜ[k] c - TensorProduct.assoc k U U U (c ⊗ₜ[k] a)) +
        rot (a ⊗ₜ[k] c - TensorProduct.assoc k U U U (c ⊗ₜ[k] a)) = 0 := by
  have h1 : swapLast (a ⊗ₜ[k] c) = a ⊗ₜ[k] c := by simp [swapLast, hc]
  have h2 : rot (a ⊗ₜ[k] c) = TensorProduct.assoc k U U U (c ⊗ₜ[k] a) := by simp [rot]
  have h3 := rot_assoc_tmul c a
  rw [hc] at h3
  simp only [map_sub, h1, h2, h3]
  abel

private lemma map_id_comm (f : U →ₗ[k] U ⊗[k] U) (z : U ⊗[k] U) :
    TensorProduct.map LinearMap.id f (TensorProduct.comm k U U z) =
      TensorProduct.comm k (U ⊗[k] U) U (TensorProduct.map f LinearMap.id z) := by
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p q => simp

end Rotation

/-- The cobracket of `x` is primitive in its first tensor factor, for every QUE algebra:
`(Δ₀ ⊗ id)(δ x) = (δ x)₁₃ + (δ x)₂₃`, where `Δ₀` is the comultiplication of `U(g)`, of which
the primitive elements over a field of characteristic zero are those of `g`.
Catalogue: qt-con-cobracket. -/
theorem map_comul_cobracket (A : QUEAlgebra k g) (x : g) :
    TensorProduct.map (Coalgebra.comul : U →ₗ[k] U ⊗[k] U) LinearMap.id (A.cobracket x) =
      TensorProduct.map ((TensorProduct.mk k U U).flip 1 + TensorProduct.mk k U U 1) LinearMap.id
        (A.cobracket x) := by
  have H := comul_one_cocycle k g A (UniversalEnvelopingAlgebra.ι k x)
  rw [QuasiHopfQUEAlgebra.comul_ι_eq] at H
  simp only [map_add, TensorProduct.map_tmul, LinearMap.id_apply] at H
  have hc := comm_comul_one_one k g A
  apply (TensorProduct.assoc k U U U).injective
  have e : A.cobracket x = A.comul 1 (UniversalEnvelopingAlgebra.ι k x) -
      TensorProduct.comm k U U (A.comul 1 (UniversalEnvelopingAlgebra.ι k x)) := by
    simp [QUEAlgebra.cobracket]
  rw [e, ← rot_swap_left, map_sub, map_sub, assoc_map_comul_comm]
  have h1 := rot_swap_symm (UniversalEnvelopingAlgebra.ι k x) hc
  have h2 := swapLast_map_id_comul (A.comul 1 (UniversalEnvelopingAlgebra.ι k x))
  have h3 := rot_assoc_map_comul (A.comul 1 (UniversalEnvelopingAlgebra.ι k x))
  have hs := congrArg swapLast H
  have hr := congrArg rot H
  simp only [map_add, h2] at hs
  simp only [map_add, h3] at hr
  simp only [map_sub] at h1 ⊢
  rw [eq_sub_of_add_eq hr.symm, eq_sub_of_add_eq hs, eq_sub_of_add_eq H.symm, ← sub_eq_zero,
    ← h1]
  abel

/-- The cobracket of `x` is primitive in its second tensor factor, for every QUE algebra:
`(id ⊗ Δ₀)(δ x) = (δ x)₁₂ + (δ x)₁₃`.
Catalogue: qt-con-cobracket. -/
theorem map_id_comul_cobracket (A : QUEAlgebra k g) (x : g) :
    TensorProduct.map LinearMap.id (Coalgebra.comul : U →ₗ[k] U ⊗[k] U) (A.cobracket x) =
      TensorProduct.map LinearMap.id ((TensorProduct.mk k U U).flip 1 + TensorProduct.mk k U U 1)
        (A.cobracket x) := by
  have h := comm_cobracket k g A x
  rw [← neg_eq_iff_eq_neg] at h
  rw [← h, map_neg, map_neg, map_id_comm, map_id_comm, map_comul_cobracket]

/-- The coefficient of `h` in `Δ(ab)` for `a` and `b` in `g`: it is `Δ₀(a) Δ₁(b) + Δ₁(a) Δ₀(b)`
up to a symmetric tensor, which collects the terms of the deformed multiplication.
Catalogue: qt-con-cobracket. -/
theorem comul_one_mul_ι (A : QUEAlgebra k g) (x y : g) :
    ∃ s : U ⊗[k] U, TensorProduct.comm k U U s = s ∧
      A.comul 1 (UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y) =
        Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) *
            A.comul 1 (UniversalEnvelopingAlgebra.ι k y) +
          A.comul 1 (UniversalEnvelopingAlgebra.ι k x) *
            Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k y) + s := by
  have h := LinearMap.congr_fun (congrFun A.comul_mul 1)
    (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y)
  simp only [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_singleton, Finset.map_singleton,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one, zero_add,
    Function.Embedding.prodMap, Function.Embedding.refl_apply, Pi.single_eq_same,
    LinearMap.comp_apply, LinearMap.add_apply, (show A.comul 0 = Coalgebra.comul from A.comul_zero),
    A.mul_zero, LinearEquiv.coe_coe,
    TensorProduct.map_tmul, LinearMap.mul'_apply,
    Pi.single_eq_of_ne (one_ne_zero : (1 : ℕ) ≠ 0), LinearMap.zero_apply, add_zero,
    map_add, QuasiHopfQUEAlgebra.m₂_tmul] at h
  refine ⟨TensorProduct.map (LinearMap.mul' k U) (A.mul 1)
        (TensorProduct.tensorTensorTensorComm k U U U U
          (Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) ⊗ₜ[k]
            Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k y))) +
      TensorProduct.map (A.mul 1) (LinearMap.mul' k U)
        (TensorProduct.tensorTensorTensorComm k U U U U
          (Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) ⊗ₜ[k]
            Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k y))) -
      Coalgebra.comul (R := k) (A.mul 1
        (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y)), ?_, ?_⟩
  · rw [QuasiHopfQUEAlgebra.comul_ι_eq, QuasiHopfQUEAlgebra.comul_ι_eq]
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_sub,
      TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      TensorProduct.comm_tmul, Coalgebra.comm_comul, mul_one, one_mul]
    abel
  · rw [eq_sub_of_add_eq' h]
    abel

/-- The cobracket is a `1`-cocycle of `g` with values in `U(g) ⊗ U(g)`, for every QUE algebra:
`δ([x, y]) = [Δ₀(x), δ(y)] - [Δ₀(y), δ(x)]`, where `Δ₀` is the comultiplication of `U(g)`.
Catalogue: qt-con-cobracket. -/
theorem cobracket_lie (A : QUEAlgebra k g) (x y : g) :
    A.cobracket ⁅x, y⁆ =
      (Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x) * A.cobracket y -
          A.cobracket y * Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k x)) -
        (Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k y) * A.cobracket x -
          A.cobracket x * Coalgebra.comul (R := k) (UniversalEnvelopingAlgebra.ι k y)) := by
  have hτ : ∀ X Y : U ⊗[k] U, TensorProduct.comm k U U (X * Y) =
      TensorProduct.comm k U U X * TensorProduct.comm k U U Y :=
    fun X Y => map_mul (Algebra.TensorProduct.comm k U U) X Y
  obtain ⟨s, hs, h1⟩ := comul_one_mul_ι k g A x y
  obtain ⟨s', hs', h2⟩ := comul_one_mul_ι k g A y x
  have hxy : UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := by
    rw [LieHom.map_lie, Ring.lie_def]
  simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply,
    LieHom.coe_toLinearMap, LinearEquiv.coe_coe, hxy, map_sub, h1, h2, map_add, hτ, hs, hs',
    Coalgebra.comm_comul, mul_sub, sub_mul]
  abel

variable {k} in
/-- Swapping the two factors after two bilinear maps on interleaved tensors swaps the maps.
Catalogue: qt-con-cobracket. -/
theorem comm_map_tensorTensorTensorComm {B : Type*} [AddCommMonoid B] [Module k B]
    (f f' : B ⊗[k] B →ₗ[k] B) (X Y : B ⊗[k] B) :
    TensorProduct.comm k B B (TensorProduct.map f f'
      (TensorProduct.tensorTensorTensorComm k B B B B (X ⊗ₜ[k] Y))) =
    TensorProduct.map f' f (TensorProduct.tensorTensorTensorComm k B B B B
      (TensorProduct.comm k B B X ⊗ₜ[k] TensorProduct.comm k B B Y)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X X' hX hX' => simp only [TensorProduct.add_tmul, map_add, hX, hX']
  | tmul a a' =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' => simp only [TensorProduct.tmul_add, map_add, hY, hY']
    | tmul b b' => simp

variable {k g} in
/-- The term of index `1` of the comultiplication of a product of any two elements of `U(g)`:
it is `Δ₀(a) Δ₁(b) + Δ₁(a) Δ₀(b)` up to a symmetric tensor.
Catalogue: qt-con-cobracket. -/
theorem comul_one_mul (A : QUEAlgebra k g) (a b : UniversalEnvelopingAlgebra k g) :
    ∃ s : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      TensorProduct.comm k _ _ s = s ∧
      A.comul 1 (a * b) = Coalgebra.comul (R := k) a * A.comul 1 b +
        A.comul 1 a * Coalgebra.comul (R := k) b + s := by
  have h := LinearMap.congr_fun (congrFun A.comul_mul 1) (a ⊗ₜ[k] b)
  simp only [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_singleton, Finset.map_singleton,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one, zero_add,
    Function.Embedding.prodMap, Function.Embedding.refl_apply, Pi.single_eq_same,
    LinearMap.comp_apply, LinearMap.add_apply, (show A.comul 0 = Coalgebra.comul from A.comul_zero),
    A.mul_zero, LinearEquiv.coe_coe,
    TensorProduct.map_tmul, LinearMap.mul'_apply,
    Pi.single_eq_of_ne (one_ne_zero : (1 : ℕ) ≠ 0), LinearMap.zero_apply, add_zero,
    map_add, QuasiHopfQUEAlgebra.m₂_tmul] at h
  refine ⟨TensorProduct.map (LinearMap.mul' k _) (A.mul 1)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) a ⊗ₜ[k] Coalgebra.comul (R := k) b)) +
      TensorProduct.map (A.mul 1) (LinearMap.mul' k _)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _
          (Coalgebra.comul (R := k) a ⊗ₜ[k] Coalgebra.comul (R := k) b)) -
      Coalgebra.comul (R := k) (A.mul 1 (a ⊗ₜ[k] b)), ?_, ?_⟩
  · simp only [map_add, map_sub, comm_map_tensorTensorTensorComm, Coalgebra.comm_comul]
    abel
  · rw [eq_sub_of_add_eq' h]
    abel

variable {k g} in
/-- The co-Leibniz rule: for every QUE algebra, the term of index `1` of `Δ - Δᵒᵖ` is a
derivation of `U(g)` along the comultiplication of `U(g)`, so that it is determined by its
values on `g`, the cobracket.
Catalogue: qt-con-cobracket. -/
theorem comul_one_sub_comm_mul (A : QUEAlgebra k g) (a b : UniversalEnvelopingAlgebra k g) :
    A.comul 1 (a * b) - TensorProduct.comm k _ _ (A.comul 1 (a * b)) =
      Coalgebra.comul (R := k) a * (A.comul 1 b - TensorProduct.comm k _ _ (A.comul 1 b)) +
        (A.comul 1 a - TensorProduct.comm k _ _ (A.comul 1 a)) * Coalgebra.comul (R := k) b := by
  have hτ : ∀ X Y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      TensorProduct.comm k _ _ (X * Y) = TensorProduct.comm k _ _ X * TensorProduct.comm k _ _ Y :=
    fun X Y => map_mul (Algebra.TensorProduct.comm k _ _) X Y
  obtain ⟨s, hs, h1⟩ := comul_one_mul A a b
  simp only [h1, map_add, hτ, hs, Coalgebra.comm_comul, mul_sub, sub_mul]
  abel

variable {k g} in
/-- The cobracket determines the whole first-order term of `Δ - Δᵒᵖ`: two QUE algebras of `g`
with the same cobracket have the same term of index `1` of `Δ(a) - Δᵒᵖ(a)` for every `a` in
`U(g)`, since `g` generates `U(g)` and this term obeys the co-Leibniz rule.
Catalogue: qt-con-cobracket. -/
theorem comul_one_sub_comm_eq_of_cobracket_eq {A A' : QUEAlgebra k g}
    (h : A.cobracket = A'.cobracket) (a : UniversalEnvelopingAlgebra k g) :
    A.comul 1 a - TensorProduct.comm k _ _ (A.comul 1 a) =
      A'.comul 1 a - TensorProduct.comm k _ _ (A'.comul 1 a) := by
  have h1 : ∀ B : QUEAlgebra k g, B.comul 1 (1 : UniversalEnvelopingAlgebra k g) -
      TensorProduct.comm k _ _ (B.comul 1 1) = 0 := fun B => by
    have := comul_one_sub_comm_mul B 1 1
    simpa [Bialgebra.comul_one] using this
  let S : Subalgebra k (UniversalEnvelopingAlgebra k g) :=
    { carrier := {a | A.comul 1 a - TensorProduct.comm k _ _ (A.comul 1 a) =
        A'.comul 1 a - TensorProduct.comm k _ _ (A'.comul 1 a)}
      mul_mem' := fun {a b} ha hb => by
        change _ = _ at ha hb ⊢
        rw [comul_one_sub_comm_mul, comul_one_sub_comm_mul, ha, hb]
      add_mem' := fun {a b} ha hb => by
        change _ = _ at ha hb ⊢
        rw [map_add, map_add, map_add, map_add, add_sub_add_comm, ha, hb, add_sub_add_comm]
      algebraMap_mem' := fun c => by
        change _ = _
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, ← smul_sub, h1] }
  have hι : ∀ x : g, UniversalEnvelopingAlgebra.ι k x ∈ S := fun x => by
    have := LinearMap.congr_fun h x
    simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply,
      LieHom.coe_toLinearMap, LinearEquiv.coe_coe] at this
    exact this
  let f : g →ₗ⁅k⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι k x, hι x⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x)
      map_lie' := fun {x y} => Subtype.ext (by
        change UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
          UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
            UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x
        rw [LieHom.map_lie, Ring.lie_def]) }
  have hf : S.val.comp (UniversalEnvelopingAlgebra.lift k f) = AlgHom.id k _ :=
    UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x => by
      change S.val (UniversalEnvelopingAlgebra.lift k f (UniversalEnvelopingAlgebra.ι k x)) =
        UniversalEnvelopingAlgebra.ι k x
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
  have ha : a = (UniversalEnvelopingAlgebra.lift k f a : UniversalEnvelopingAlgebra k g) :=
    (congr($hf a)).symm
  rw [ha]
  exact (UniversalEnvelopingAlgebra.lift k f a).2

variable {k g} in
/-- Two quantizations of the same cobracket `δ` have the same first-order term of `Δ - Δᵒᵖ` on
all of `U(g)`: the condition on `g` fixes the co-Poisson structure of the classical limit.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem IsQuantization.comul_one_sub_comm_eq {A A' : QUEAlgebra k g} {δ : g →ₗ[k] g ⊗[k] g}
    (h : A.IsQuantization δ) (h' : A'.IsQuantization δ) (a : UniversalEnvelopingAlgebra k g) :
    A.comul 1 a - TensorProduct.comm k _ _ (A.comul 1 a) =
      A'.comul 1 a - TensorProduct.comm k _ _ (A'.comul 1 a) :=
  comul_one_sub_comm_eq_of_cobracket_eq (h.trans h'.symm) a

/-- Over a field, when `g` embeds in `U(g)`, a QUE algebra is a quantization of at most one
`δ`: the condition determines the cobracket.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem IsQuantization.eq_of_injective {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] {A : QUEAlgebra K L} {δ δ' : L →ₗ[K] L ⊗[K] L}
    (hι : Function.Injective
      (UniversalEnvelopingAlgebra.ι K : L →ₗ⁅K⁆ UniversalEnvelopingAlgebra K L))
    (h : A.IsQuantization δ) (h' : A.IsQuantization δ') : δ = δ' :=
  LinearMap.ext fun x => TensorProduct.map_injective_of_flat_flat _ _ hι hι
    (LinearMap.congr_fun (h.symm.trans h') x)

/-- Degenerate case: the undeformed QUE algebra quantizes the zero Lie bialgebra structure.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem exists_que_isQuantization_zero : ∃ A : QUEAlgebra k g, A.IsQuantization 0 := by
  obtain ⟨A, hA⟩ := exists_que_cobracket_eq_zero k g
  exact ⟨A, by simp [QUEAlgebra.IsQuantization, hA]⟩

/-- A cobracket that is quantized is antisymmetric in `U(g) ⊗ U(g)`.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem IsQuantization.comm_apply {A : QUEAlgebra k g} {δ : g →ₗ[k] g ⊗[k] g}
    (h : A.IsQuantization δ) (y : g) :
    TensorProduct.comm k U U (TensorProduct.map (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U)
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap (δ y)) =
      -TensorProduct.map (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap
        (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap (δ y) := by
  have := comm_cobracket k g A y
  rw [h] at this
  simpa using this

/-- The undeformed `U(g)⟦h⟧` with `Φ = 1`, `S` the antipode of `U(g)` and `α = β = 1` is a
quasi-Hopf QUE algebra.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem exists_quasiHopfQUE_undeformed :
    ∃ A : QuasiHopfQUEAlgebra k g, A.assoc = seriesConst (Algebra.linearMap k _) := by
  obtain ⟨D, hmul, hunit, hcomul, hcounit⟩ := exists_que_const k g
  have hr : LinearMap.mul' k U ∘ₗ (TensorProduct.map LinearMap.id (Algebra.linearMap k U) ∘ₗ
      (rid k U).symm.toLinearMap) = LinearMap.id := LinearMap.ext fun x => by simp
  refine ⟨{ __ := D
            assoc := seriesConst (Algebra.linearMap k _)
            assocInv := seriesConst (Algebra.linearMap k _)
            assoc_zero := Pi.single_eq_same _ _
            assoc_inv := ?_
            comul_comul := ?_
            pentagon := ?_
            assoc_counit := ?_
            exists_antipode := ⟨seriesConst (HopfAlgebra.antipode k),
              seriesConst (Algebra.linearMap k U), seriesConst (Algebra.linearMap k U), ?_⟩ },
    rfl⟩ <;>
    (try dsimp only) <;>
    simp only [hmul, hunit, hcomul, hcounit, seriesTensor_const, seriesComp_const]
  · constructor <;> congr 1 <;> exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
      m₃_tmul, mul_one, one_mul]
    exact (Coalgebra.coassoc_apply x).symm
  · congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · simp only [hr, LinearMap.id_comp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1
      exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
    · congr 1
      exact LinearMap.ext_ring (by simp)
    · congr 1
      exact HopfAlgebra.mul_antipode_rTensor_comul
    · congr 1
      exact HopfAlgebra.mul_antipode_lTensor_comul
    · congr 1
      exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · congr 1
      exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · simpa [seriesConst] using (antipode_involutive k g).bijective

/-- `Φ⁻¹ ≡ 1 (mod h)` in every quasi-Hopf QUE algebra (the reduction is `U(g)` with `Φ = 1`).
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem assocInv_zero (A : QuasiHopfQUEAlgebra k g) :
    A.assocInv 0 1 = 1 := by
  have h := congr($(A.assoc_inv.1) 0 1)
  simp [FormalLinearMap.seriesComp, FormalLinearMap.seriesTensor, FormalLinearMap.seriesConst,
    A.assoc_zero, A.mul_zero, A.unit_zero, m₃_tmul] at h
  simpa only [← Algebra.TensorProduct.one_def, one_mul] using h

/-- The pentagon identity in `h`-degree one: when the multiplication, the unit and the
comultiplication are those of `U(g)`, the term `φ` of index `1` of `Φ` is a cocycle,
`(id ⊗ id ⊗ Δ)φ + (Δ ⊗ id ⊗ id)φ = 1 ⊗ φ + (id ⊗ Δ ⊗ id)φ + φ ⊗ 1`. -/
theorem assoc_one_cocycle (A : QuasiHopfQUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k U))
    (hu : A.unit = seriesConst (Algebra.linearMap k U))
    (hc : A.comul = seriesConst Coalgebra.comul) :
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul)
        (A.assoc 1 1) +
      TensorProduct.assoc k U U (U ⊗[k] U)
        (TensorProduct.map Coalgebra.comul LinearMap.id (A.assoc 1 1)) =
    (1 : U) ⊗ₜ[k] A.assoc 1 1 +
      TensorProduct.map LinearMap.id (TensorProduct.assoc k U U U).toLinearMap
        (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id)
          (A.assoc 1 1)) +
      TensorProduct.congr (.refl k U) (TensorProduct.assoc k U U U)
        (TensorProduct.assoc k U (U ⊗[k] U) U (A.assoc 1 1 ⊗ₜ[k] (1 : U))) := by
  have h0 : A.assoc 0 1 = 1 := by rw [A.assoc_zero, Algebra.linearMap_apply, map_one]
  have hp := LinearMap.congr_fun (congrFun A.pentagon 1) (1 : k)
  simp [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hm, hu, hc, h0]
    at hp
  simp only [m₄_tmul] at hp
  simp [Algebra.TensorProduct.one_def] at hp
  simp only [← Algebra.TensorProduct.one_def, mul_one] at hp
  have h1 : ∀ X : U ⊗[k] (U ⊗[k] (U ⊗[k] U)), 1 * X = X := fun X => one_mul_tensor X
  have h2 : ∀ X : U ⊗[k] (U ⊗[k] (U ⊗[k] U)), X * 1 = X := fun X => mul_one_tensor X
  rw [h1, h2, h1, h1, h2, add_comm] at hp
  rw [hp]
  abel

/-- The counit identity in `h`-degree one: when the unit and the counit are those of `U(g)`, the
term `φ` of index `1` of `Φ` satisfies `(id ⊗ ε ⊗ id)φ = 0`. -/
theorem assoc_one_counit (A : QuasiHopfQUEAlgebra k g)
    (hu : A.unit = seriesConst (Algebra.linearMap k U))
    (he : A.counit = seriesConst Coalgebra.counit) :
    TensorProduct.map LinearMap.id (lid k U).toLinearMap
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id)
        (A.assoc 1 1)) = 0 := by
  have hp := LinearMap.congr_fun (congrFun A.assoc_counit 1) (1 : k)
  simpa [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hu, he] using hp

/-- Coassociativity up to `Φ` in `h`-degree one: when the multiplication is that of `U(g)`, the
term of index `1` of `(id ⊗ Δ)Δ(a) - (Δ ⊗ id)Δ(a)` is the commutator `φ X - X φ` of the term `φ`
of index `1` of `Φ` with the threefold coproduct `X = (id ⊗ Δ₀)Δ₀(a)` of `a` in `U(g)`.  So `Φ`
stands on the left of `(Δ ⊗ id)Δ(a)` and on the right of `(id ⊗ Δ)Δ(a)`: with the sides
exchanged the commutator would change its sign. -/
theorem comul_one_sub_eq_commutator (A : QuasiHopfQUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k U)) (a : U) :
    TensorProduct.map LinearMap.id Coalgebra.comul (A.comul 1 a) +
        TensorProduct.map LinearMap.id (A.comul 1) (Coalgebra.comul a) -
      TensorProduct.assoc k U U U
        (TensorProduct.map Coalgebra.comul LinearMap.id (A.comul 1 a) +
          TensorProduct.map (A.comul 1) LinearMap.id (Coalgebra.comul a)) =
      A.assoc 1 1 * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) -
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) * A.assoc 1 1 := by
  have h0 : A.assoc 0 1 = 1 := by rw [A.assoc_zero, Algebra.linearMap_apply, map_one]
  have hp := LinearMap.congr_fun (congrFun A.comul_comul 1) a
  simp [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hm,
    (show A.comul 0 = Coalgebra.comul from A.comul_zero), h0]
    at hp
  simp only [m₃_tmul] at hp
  have hco : TensorProduct.assoc k U U U
      (TensorProduct.map Coalgebra.comul LinearMap.id (Coalgebra.comul a)) =
      TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul a) :=
    Coalgebra.coassoc_apply a
  rw [hco, mul_one_tensor, one_mul_tensor, ← map_add] at hp
  rw [sub_eq_sub_iff_add_eq_add, add_comm (A.assoc 1 1 * _), ← hp, add_comm]

section Antipode

variable {k g}

/-- The identities of an antipode `(S, α, β)` for a multiplication `μ`, unit `η`, comultiplication
`Δ` and counit `ε` on `U(g)⟦h⟧` and the elements `Φ = ∑ X¹ ⊗ X² ⊗ X³` and
`Φ' = ∑ x¹ ⊗ x² ⊗ x³`: `S` is anti-multiplicative and unital, `∑ S(a₁) α a₂ = ε(a) α`,
`∑ a₁ β S(a₂) = ε(a) β`, `∑ X¹ β S(X²) α X³ = 1` and `∑ S(x¹) α x² β S(x³) = 1`. -/
def IsAntipodeTriple (μ : ℕ → U ⊗[k] U →ₗ[k] U) (η : ℕ → k →ₗ[k] U) (Δ : ℕ → U →ₗ[k] U ⊗[k] U)
    (ε : ℕ → U →ₗ[k] k) (Φ Φ' : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)) (S : ℕ → U →ₗ[k] U)
    (α β : ℕ → k →ₗ[k] U) : Prop :=
  let r : (ℕ → k →ₗ[k] U) → ℕ → U →ₗ[k] U := fun x => seriesComp μ
    (seriesComp (seriesTensor (seriesConst LinearMap.id) x)
      (seriesConst (rid k U).symm.toLinearMap))
  seriesComp S μ = seriesComp μ (seriesComp (seriesTensor S S)
      (seriesConst (TensorProduct.comm k U U).toLinearMap)) ∧
    seriesComp S η = η ∧
    seriesComp μ (seriesComp (seriesTensor (seriesComp (r α) S) (seriesConst LinearMap.id))
      Δ) = seriesComp α ε ∧
    seriesComp μ (seriesComp (seriesTensor (r β) S) Δ) = seriesComp β ε ∧
    seriesComp μ (seriesComp (seriesTensor (r β) (seriesComp μ
      (seriesTensor (seriesComp (r α) S) (seriesConst LinearMap.id)))) Φ) = η ∧
    seriesComp μ (seriesComp (seriesTensor (seriesComp (r α) S) (seriesComp μ
      (seriesTensor (r β) S))) Φ') = η

/-- The triple `(S, α, β)` is an antipode for the multiplication `μ`, unit `η`, comultiplication
`Δ` and counit `ε` on `U(g)⟦h⟧` and the elements `Φ` and `Φ'`: it satisfies the identities of an
antipode and `S` is bijective modulo `h`. These are the conditions that a quasi-Hopf QUE algebra
asks of some triple, for its structure maps, its `Φ` and its `Φ⁻¹`. -/
def IsAntipode (μ : ℕ → U ⊗[k] U →ₗ[k] U) (η : ℕ → k →ₗ[k] U) (Δ : ℕ → U →ₗ[k] U ⊗[k] U)
    (ε : ℕ → U →ₗ[k] k) (Φ Φ' : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)) (S : ℕ → U →ₗ[k] U)
    (α β : ℕ → k →ₗ[k] U) : Prop :=
  IsAntipodeTriple μ η Δ ε Φ Φ' S α β ∧ Function.Bijective (S 0)

/-- Every quasi-Hopf QUE algebra has an antipode `(S, α, β)`. -/
theorem exists_isAntipode (A : QuasiHopfQUEAlgebra k g) :
    ∃ S α β, IsAntipode A.mul A.unit A.comul A.counit A.assoc A.assocInv S α β := by
  obtain ⟨S, α, β, h1, h2, h3, h4, h5, h6, h7⟩ := A.exists_antipode
  refine ⟨S, α, β, ?_⟩
  unfold IsAntipode IsAntipodeTriple
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩

/-- The identity `∑ X¹ β S(X²) α X³ = 1` modulo `h`: every antipode `(S, α, β)` of a quasi-Hopf
QUE algebra has `β α = 1` modulo `h`, since `Φ = 1 ⊗ 1 ⊗ 1` and `S(1) = 1` modulo `h`. -/
theorem IsAntipode.coeff_zero_mul {A : QuasiHopfQUEAlgebra k g} {S : ℕ → U →ₗ[k] U}
    {α β : ℕ → k →ₗ[k] U} (h : IsAntipode A.mul A.unit A.comul A.counit A.assoc A.assocInv S α β) :
    β 0 1 * α 0 1 = 1 := by
  obtain ⟨⟨-, h2, -, -, h5, -⟩, -⟩ := h
  have hS0 := LinearMap.congr_fun (congrFun h2 0) (1 : k)
  have h50 := LinearMap.congr_fun (congrFun h5 0) (1 : k)
  simp [FormalLinearMap.seriesComp, A.unit_zero] at hS0
  simp [FormalLinearMap.seriesComp, FormalLinearMap.seriesTensor, seriesConst, A.mul_zero,
    A.unit_zero, A.assoc_zero, hS0, Algebra.TensorProduct.one_def] at h50
  exact h50

/-- The map `S` of an antipode `(S, α, β)` is bijective on `U(g)⟦h⟧`: it has a two-sided inverse
for the composition of sequences.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem IsAntipode.exists_inverse {μ : ℕ → U ⊗[k] U →ₗ[k] U} {η : ℕ → k →ₗ[k] U}
    {Δ : ℕ → U →ₗ[k] U ⊗[k] U} {ε : ℕ → U →ₗ[k] k} {Φ Φ' : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)}
    {S : ℕ → U →ₗ[k] U} {α β : ℕ → k →ₗ[k] U} (h : IsAntipode μ η Δ ε Φ Φ' S α β) :
    ∃ T : ℕ → U →ₗ[k] U, seriesComp S T = seriesConst LinearMap.id ∧
      seriesComp T S = seriesConst LinearMap.id :=
  (exists_seriesComp_inverse_iff S).2 h.2

/-- In the conditions of an antipode, `S` bijective modulo `h` is the same as `S` bijective on
`U(g)⟦h⟧`: a triple is an antipode if and only if it satisfies the identities of an antipode and
`S` has a two-sided inverse for the composition of sequences.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem isAntipode_iff_exists_inverse {μ : ℕ → U ⊗[k] U →ₗ[k] U} {η : ℕ → k →ₗ[k] U}
    {Δ : ℕ → U →ₗ[k] U ⊗[k] U} {ε : ℕ → U →ₗ[k] k} {Φ Φ' : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)}
    {S : ℕ → U →ₗ[k] U} {α β : ℕ → k →ₗ[k] U} :
    IsAntipode μ η Δ ε Φ Φ' S α β ↔ IsAntipodeTriple μ η Δ ε Φ Φ' S α β ∧
      ∃ T : ℕ → U →ₗ[k] U, seriesComp S T = seriesConst LinearMap.id ∧
        seriesComp T S = seriesConst LinearMap.id :=
  and_congr_right fun _ => (exists_seriesComp_inverse_iff S).symm

end Antipode

/-- A twist of the undeformed `U(g)⟦h⟧`, for any Lie algebra `g` over a ring with an element `ε`
of square zero and any `x`, `y` in `g`: twisting by `F = 1 + h ε x ⊗ y²` gives a quasi-Hopf QUE
algebra with the multiplication, unit and counit of `U(g)`, the comultiplication
`F Δ F⁻¹ = Δ + h ε [x ⊗ y², Δ]` and the associator `1 + 2 h ε x ⊗ y ⊗ y`. When `g` is not
abelian the comultiplication is deformed and the associator is not central. -/
theorem exists_quasiHopfQUE_twist {ε : k} (hε : ε * ε = 0) (x y : g) :
    ∃ A : QuasiHopfQUEAlgebra k g, A.mul = seriesConst (LinearMap.mul' k U) ∧
      A.unit = seriesConst (Algebra.linearMap k U) ∧ A.counit = seriesConst Coalgebra.counit ∧
      A.comul 1 = ε • ((LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y)) -
        LinearMap.mulRight k (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
          (UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k y))) ∘ₗ
        Coalgebra.comul) ∧
      A.assoc 1 1 = (2 * ε) • (UniversalEnvelopingAlgebra.ι k x ⊗ₜ[k]
        (UniversalEnvelopingAlgebra.ι k y ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k y)) :=
  QuasiHopfQUEAlgebra.exists_twist hε x y

namespace MatrixTwist

/-- The dual numbers `ℚ[ε]`, with `ε² = 0`. -/
abbrev K : Type := DualNumber ℚ

/-- The Lie algebra `𝔤𝔩₂(ℚ[ε])` of two by two matrices, with the commutator as bracket. -/
abbrev gl₂ : Type := Matrix (Fin 2) (Fin 2) K

/-- The image in `U(𝔤𝔩₂)` of the matrix unit `E₂₂`. -/
abbrev e₂₂ : UniversalEnvelopingAlgebra K gl₂ :=
  UniversalEnvelopingAlgebra.ι K (Matrix.single 1 1 1)

/-- The image in `U(𝔤𝔩₂)` of the matrix unit `E₁₂`. -/
abbrev e₁₂ : UniversalEnvelopingAlgebra K gl₂ :=
  UniversalEnvelopingAlgebra.ι K (Matrix.single 0 1 1)

/-- `U(𝔤𝔩₂)` is not commutative: `E₁₂ E₂₂ ≠ E₂₂ E₁₂`. -/
theorem e₁₂_mul_e₂₂_ne : e₁₂ * e₂₂ ≠ e₂₂ * e₁₂ :=
  UniversalEnvelopingAlgebra.ι_mul_ι_ne fun h => by
    have h1 := congrFun (congrFun h 0) 1
    simp at h1

/-- The tensor `2ε E₂₂ ⊗ E₁₂ ⊗ E₁₂` of `U(𝔤𝔩₂)^{⊗3}` is not zero. -/
theorem two_mul_eps_smul_tmul_tmul_ne_zero :
    (2 * (DualNumber.eps : K)) • (e₂₂ ⊗ₜ[K] (e₁₂ ⊗ₜ[K] e₁₂)) ≠ 0 := fun h =>
  DualNumber.two_mul_two_mul_eps_ne_zero (by
    rw [UniversalEnvelopingAlgebra.smul_tmul_tmul_eq_zero (Matrix.entryLinearMap K K 1 1)
      (Matrix.entryLinearMap K K 0 1) (by simp) (by simp) h, mul_zero])

/-- A quasi-Hopf QUE algebra on `U(𝔤𝔩₂)⟦h⟧` over `ℚ[ε]`, where `U(𝔤𝔩₂)` is not commutative, with
a deformed comultiplication and `Φ ≢ 1 (mod h²)`: the twist of `U(𝔤𝔩₂)` by
`1 + h ε E₂₂ ⊗ E₁₂²`. The multiplication and the unit are those of `U(𝔤𝔩₂)`; the
comultiplication has `2ε E₂₂ ⊗ E₁₂²` as term of index `1` at `E₂₂`, and `Φ` has the non-zero
`2ε E₂₂ ⊗ E₁₂ ⊗ E₁₂` as term of index `1`. -/
theorem exists_quasiHopfQUE_matrix_twist :
    e₁₂ * e₂₂ ≠ e₂₂ * e₁₂ ∧ ∃ A : QuasiHopfQUEAlgebra K gl₂,
      A.mul = seriesConst (LinearMap.mul' K (UniversalEnvelopingAlgebra K gl₂)) ∧
      A.unit = seriesConst (Algebra.linearMap K (UniversalEnvelopingAlgebra K gl₂)) ∧
      A.comul 1 e₂₂ = (2 * (DualNumber.eps : K)) • (e₂₂ ⊗ₜ[K] (e₁₂ * e₁₂)) ∧
      A.assoc 1 1 = (2 * (DualNumber.eps : K)) • (e₂₂ ⊗ₜ[K] (e₁₂ ⊗ₜ[K] e₁₂)) ∧
      A.assoc 1 1 ≠ 0 := by
  obtain ⟨A, hm, hu, hc, ha⟩ := QuasiHopfQUEAlgebra.exists_twist_of_lie_eq
    (DualNumber.eps_mul_eps (R := ℚ)) (Matrix.lie_single_zero_one_single_one_one K)
  exact ⟨e₁₂_mul_e₂₂_ne, A, hm, hu, hc, ha, ha ▸ two_mul_eps_smul_tmul_tmul_ne_zero⟩

/-- In every quasi-Hopf QUE algebra on `U(𝔤𝔩₂)⟦h⟧` over `ℚ[ε]` with the multiplication and unit
of `U(𝔤𝔩₂)` whose comultiplication has `2ε E₂₂ ⊗ E₁₂²` as term of index `1` at `E₂₂`, the term
`φ` of index `1` of `Φ` does not commute with `X = (id ⊗ Δ₀)Δ₀(E₂₂)`:
`φ X - X φ = 4ε E₂₂ ⊗ E₁₂ ⊗ E₁₂`. -/
theorem assoc_one_mul_sub_of_comul_one (A : QuasiHopfQUEAlgebra K gl₂)
    (hm : A.mul = seriesConst (LinearMap.mul' K (UniversalEnvelopingAlgebra K gl₂)))
    (hu : A.unit = seriesConst (Algebra.linearMap K (UniversalEnvelopingAlgebra K gl₂)))
    (hc : A.comul 1 e₂₂ = (2 * (DualNumber.eps : K)) • (e₂₂ ⊗ₜ[K] (e₁₂ * e₁₂))) :
    A.assoc 1 1 * TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul e₂₂) -
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul e₂₂) * A.assoc 1 1 =
      (2 * (2 * (DualNumber.eps : K))) • (e₂₂ ⊗ₜ[K] (e₁₂ ⊗ₜ[K] e₁₂)) :=
  QuasiHopfQUEAlgebra.assoc_one_mul_sub_of_comul_one A hm hu _ _ _ hc

/-- In such a quasi-Hopf QUE algebra `Φ ≢ 1 (mod h²)`: the comultiplication is not
coassociative, and no `Φ` with vanishing term of index `1` serves it. -/
theorem assoc_one_ne_zero_of_comul_one (A : QuasiHopfQUEAlgebra K gl₂)
    (hm : A.mul = seriesConst (LinearMap.mul' K (UniversalEnvelopingAlgebra K gl₂)))
    (hu : A.unit = seriesConst (Algebra.linearMap K (UniversalEnvelopingAlgebra K gl₂)))
    (hc : A.comul 1 e₂₂ = (2 * (DualNumber.eps : K)) • (e₂₂ ⊗ₜ[K] (e₁₂ * e₁₂))) :
    A.assoc 1 1 ≠ 0 :=
  QuasiHopfQUEAlgebra.assoc_one_ne_zero_of_comul_one A hm hu (Matrix.entryLinearMap K K 1 1)
    (Matrix.entryLinearMap K K 0 1) (by simp) (by simp) hc
    DualNumber.two_mul_two_mul_eps_ne_zero

end MatrixTwist

section Rescaled

variable {k}
variable {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

/-- The sequence of the multiples of a linear map by the coefficients of a power series. -/
def scal (φ : PowerSeries k) (f : V →ₗ[k] W) : ℕ → V →ₗ[k] W :=
  fun n => PowerSeries.coeff n φ • f

theorem scal_congr {φ ψ : PowerSeries k} {f f' : V →ₗ[k] W} (h : φ = ψ) (h' : f = f') :
    scal φ f = scal ψ f' := by
  rw [h, h']

theorem seriesConst_eq_scal (f : V →ₗ[k] W) : seriesConst f = scal 1 f := by
  funext n
  rcases n with _ | n
  · simp [scal, seriesConst]
  · simp [scal, seriesConst, PowerSeries.coeff_one]

theorem seriesComp_scal (φ ψ : PowerSeries k) (f : W →ₗ[k] X) (f' : V →ₗ[k] W) :
    seriesComp (scal φ f) (scal ψ f') = scal (φ * ψ) (f ∘ₗ f') := by
  funext n
  simp only [seriesComp, scal, PowerSeries.coeff_mul, Finset.sum_smul, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]

theorem seriesTensor_scal (φ ψ : PowerSeries k) (f : V →ₗ[k] W) (f' : V' →ₗ[k] W') :
    seriesTensor (scal φ f) (scal ψ f') = scal (φ * ψ) (TensorProduct.map f f') := by
  funext n
  simp only [seriesTensor, scal, PowerSeries.coeff_mul, Finset.sum_smul,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul]
  exact Finset.sum_congr rfl fun p _ => by rw [mul_comm]

end Rescaled

/-- The structure maps of `U(g)` rescaled by a power series `s` with constant term `1` and inverse
`t` form a QUE algebra: multiplication `s μ`, unit `t η`, comultiplication `t Δ`, counit `s ε` and
the antipode of `U(g)`. It is the undeformed structure carried along the multiplication by `s`
on `U(g)⟦h⟧`; its multiplication and comultiplication are deformed as soon as `s ≠ 1`. -/
theorem exists_que_rescaled (s t : PowerSeries k) (hst : s * t = 1)
    (hs : PowerSeries.constantCoeff s = 1) (ht : PowerSeries.constantCoeff t = 1) :
    ∃ A : QUEAlgebra k g, A.mul = scal s (LinearMap.mul' k U) ∧
      A.unit = scal t (Algebra.linearMap k U) ∧ A.comul = scal t Coalgebra.comul ∧
      A.counit = scal s Coalgebra.counit ∧ A.antipode = seriesConst (HopfAlgebra.antipode k) := by
  have hs0 : PowerSeries.coeff 0 s = 1 := by simpa using hs
  have ht0 : PowerSeries.coeff 0 t = 1 := by simpa using ht
  refine ⟨{ mul := scal s (LinearMap.mul' k U)
            unit := scal t (Algebra.linearMap k U)
            comul := scal t Coalgebra.comul
            counit := scal s Coalgebra.counit
            antipode := seriesConst (HopfAlgebra.antipode k)
            mul_zero := by simp [scal, hs0]
            unit_zero := by simp [scal, ht0]
            comul_zero := by simp [scal, ht0]; rfl
            counit_zero := by simp [scal, hs0]; rfl
            mul_assoc := ?_
            unit_mul := ?_
            mul_unit := ?_
            comul_mul := ?_
            comul_unit := ?_
            counit_mul := ?_
            counit_unit := ?_
            counit_comul := ?_
            comul_counit := ?_
            coassoc := ?_
            antipode_left := ?_
            antipode_right := ?_ }, rfl, rfl, rfl, rfl, rfl⟩ <;>
    simp only [seriesConst_eq_scal, seriesTensor_scal, seriesComp_scal]
  · exact scal_congr (by ring) (TensorProduct.ext_threefold fun x y z => by simp [mul_assoc])
  · exact scal_congr (by linear_combination hst)
      (TensorProduct.ext' fun r x => by simp [Algebra.smul_def])
  · exact scal_congr (by linear_combination hst)
      (TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes])
  · exact scal_congr (by linear_combination (-(s * t)) * hst)
      (TensorProduct.ext' fun x y => by simp [m₂_tmul])
  · exact scal_congr (by ring) (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def]))
  · exact scal_congr (by ring) (TensorProduct.ext' fun x y => by simp)
  · exact scal_congr (by linear_combination hst) (LinearMap.ext_ring (by simp))
  · refine scal_congr (by linear_combination hst) ?_
    refine (Coalgebra.rTensor_counit_comp_comul (R := k) (A := U)).trans ?_
    exact LinearMap.ext fun x => by simp
  · refine scal_congr (by linear_combination hst) ?_
    refine (Coalgebra.lTensor_counit_comp_comul (R := k) (A := U)).trans ?_
    exact LinearMap.ext fun x => by simp
  · exact scal_congr (by ring) Coalgebra.coassoc
  · exact scal_congr (by ring) HopfAlgebra.mul_antipode_rTensor_comul
  · exact scal_congr (by ring) HopfAlgebra.mul_antipode_lTensor_comul

/-- A QUE algebra whose multiplication is deformed, for every Lie algebra: rescaling by `1 - h`,
whose inverse is `1 + h + h² + ⋯`, gives `-μ` as the term of index `1` of the multiplication and
`Δ` as the term of index `1` of the comultiplication. -/
theorem exists_que_mul_one_eq_neg :
    ∃ A : QUEAlgebra k g, A.mul 1 = -LinearMap.mul' k U ∧ A.comul 1 = Coalgebra.comul := by
  obtain ⟨A, hm, -, hc, -, -⟩ := exists_que_rescaled k g (1 - PowerSeries.X) (PowerSeries.mk 1)
    (by rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one k) (by simp) (by simp)
  refine ⟨A, ?_, ?_⟩
  · rw [hm]; simp [scal, PowerSeries.coeff_one]
  · rw [hc]; simp [scal]

/-- Degenerate witness: the undeformed `U(g)⟦h⟧` for the zero Lie algebra `g = PUnit` over `ℚ`, as
a QUE algebra (zero cobracket).
Catalogue: qt-con-cobracket. -/
def queAlgebra_degenerate : QUEAlgebra ℚ PUnit.{1} :=
  (exists_que_undeformed ℚ PUnit.{1}).choose

/-- Degenerate witness: the undeformed `U(g)⟦h⟧` for the zero Lie algebra `g = PUnit` over `ℚ`, as
a quasi-Hopf QUE algebra with `Φ = 1`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def quasiHopfQUEAlgebra_degenerate : QuasiHopfQUEAlgebra ℚ PUnit.{1} :=
  (exists_quasiHopfQUE_undeformed ℚ PUnit.{1}).choose

end QuantizationSanity

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace PrepWitness

open PowerSeries
open Finset (antidiagonal)

section Series

variable {V W X : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
  [CommRing X] [Algebra ℚ X]

lemma sum_ad_left {M : Type*} [AddCommMonoid M] (n : ℕ) (t : ℕ → ℕ → M)
    (h : ∀ i j, i ≠ 0 → t i j = 0) : ∑ p ∈ antidiagonal n, t p.1 p.2 = t 0 n := by
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  rintro ⟨i, j⟩ hb hne
  refine h i j fun hi => hne ?_
  simp only [Finset.mem_antidiagonal] at hb
  subst hi; simp_all

lemma sum_ad_right {M : Type*} [AddCommMonoid M] (n : ℕ) (t : ℕ → ℕ → M)
    (h : ∀ i j, j ≠ 0 → t i j = 0) : ∑ p ∈ antidiagonal n, t p.1 p.2 = t n 0 := by
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  rintro ⟨i, j⟩ hb hne
  refine h i j fun hj => hne ?_
  simp only [Finset.mem_antidiagonal] at hb
  subst hj; simp_all

/-- The `n`-th coefficient, as a `ℚ`-linear map. -/
def cf (n : ℕ) : PowerSeries W →ₗ[ℚ] W where
  toFun := coeff n
  map_add' := map_add _
  map_smul' c s := coeff_smul n s c

/-- The coefficient sequence `n ↦ coeff n ∘ F` of a map into power series. -/
def ser (F : V →ₗ[ℚ] PowerSeries W) : ℕ → V →ₗ[ℚ] W := fun n => cf n ∘ₗ F

@[simp] lemma ser_apply (F : V →ₗ[ℚ] PowerSeries W) (n : ℕ) (v : V) :
    ser F n v = coeff n (F v) := rfl

/-- Constant power series, as a `ℚ`-algebra map. -/
def Ca : W →ₐ[ℚ] PowerSeries W := (C (R := W)).toRatAlgHom

@[simp] lemma Ca_apply (w : W) : Ca w = C w := rfl

/-- Coefficientwise application of an algebra map. -/
def mapA (φ : V →ₐ[ℚ] W) : PowerSeries V →ₐ[ℚ] PowerSeries W := (map φ.toRingHom).toRatAlgHom

@[simp] lemma coeff_mapA (φ : V →ₐ[ℚ] W) (n : ℕ) (s : PowerSeries V) :
    coeff n (mapA φ s) = φ (coeff n s) := coeff_map _ _ _

@[simp] lemma mapA_C (φ : V →ₐ[ℚ] W) (v : V) : mapA φ (C v) = C (φ v) := by
  ext n; simp [coeff_C]; split_ifs <;> simp

lemma mapA_mapA (φ : V →ₐ[ℚ] W) (ψ : W →ₐ[ℚ] X) (s : PowerSeries V) :
    mapA ψ (mapA φ s) = mapA (ψ.comp φ) s := by
  ext n; simp

/-- Coefficientwise application of a linear map. -/
def mapL (f : V →ₗ[ℚ] W) : PowerSeries V →ₗ[ℚ] PowerSeries W where
  toFun s := mk fun n => f (coeff n s)
  map_add' s t := by ext n; simp
  map_smul' c s := by ext n; simp

@[simp] lemma coeff_mapL (f : V →ₗ[ℚ] W) (n : ℕ) (s : PowerSeries V) :
    coeff n (mapL f s) = f (coeff n s) := by
  simp only [mapL, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

lemma mapL_eq_mapA (f : V →ₗ[ℚ] W) (φ : V →ₐ[ℚ] W) (h : ∀ v, f v = φ v) (s : PowerSeries V) :
    mapL f s = mapA φ s := by
  ext n; simp [h]

@[simp] lemma coeff_rescale_exp (c : W) (n : ℕ) :
    coeff n (rescale c (exp W)) = c ^ n * algebraMap ℚ W (1 / n.factorial) := by
  rw [coeff_rescale, coeff_exp]

lemma mapA_exp (φ : V →ₐ[ℚ] W) (c : V) :
    mapA φ (rescale c (exp V)) = rescale (φ c) (exp W) := by
  ext n; simp

@[simp] lemma constantCoeff_rescale_exp (c : W) : constantCoeff (rescale c (exp W)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale_exp]; simp

@[simp] lemma constantCoeff_mapA (φ : V →ₐ[ℚ] W) (s : PowerSeries V) :
    constantCoeff (mapA φ s) = φ (constantCoeff s) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mapA, coeff_zero_eq_constantCoeff_apply]

variable {V' W' : Type*} [CommRing V'] [Algebra ℚ V'] [CommRing W'] [Algebra ℚ W']

/-- The completed tensor product of two algebra maps into power series. -/
def tensA (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W') :
    V ⊗[ℚ] V' →ₐ[ℚ] PowerSeries (W ⊗[ℚ] W') :=
  Algebra.TensorProduct.productMap ((mapA Algebra.TensorProduct.includeLeft).comp F)
    ((mapA Algebra.TensorProduct.includeRight).comp G)

@[simp] lemma tensA_tmul (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W')
    (v : V) (v' : V') :
    tensA F G (v ⊗ₜ v') =
      mapA Algebra.TensorProduct.includeLeft (F v) * mapA Algebra.TensorProduct.includeRight
        (G v') := by
  simp [tensA]

lemma rescale_zero_exp : rescale (0 : W) (exp W) = 1 := by
  ext n; rcases n with _ | n <;> simp [coeff_one]

lemma tmap_eq_algMap (f : V →ₗ[ℚ] W) (g : V' →ₗ[ℚ] W') (φ : V →ₐ[ℚ] W) (ψ : V' →ₐ[ℚ] W')
    (hf : ∀ v, f v = φ v) (hg : ∀ v, g v = ψ v) (t : V ⊗[ℚ] V') :
    TensorProduct.map f g t = Algebra.TensorProduct.map φ ψ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [hf, hg]
  | add a b ha hb => simp [ha, hb]

end Series

/-- The abelian Lie algebra `ℚ²`, with basis `xG = (1, 0)`, `yG = (0, 1)`. -/
def G : Type := ℚ × ℚ

instance instCommRingG : CommRing G := inferInstanceAs (CommRing (ℚ × ℚ))
instance instAlgebraG : Algebra ℚ G := inferInstanceAs (Algebra ℚ (ℚ × ℚ))

/-- The first basis vector of `ℚ²`. -/
def xG : G := ((1 : ℚ), (0 : ℚ))
/-- The second basis vector of `ℚ²`. -/
def yG : G := ((0 : ℚ), (1 : ℚ))

lemma decomp (v : G) : v = (v : ℚ × ℚ).1 • xG + (v : ℚ × ℚ).2 • yG := by
  change (v : ℚ × ℚ) = ((v : ℚ × ℚ).1 • ((1 : ℚ), (0 : ℚ)) + (v : ℚ × ℚ).2 • ((0 : ℚ), (1 : ℚ)))
  refine Prod.ext ?_ ?_ <;> simp

/-- The linear map `ℚ² → B`, `xG ↦ X`, `yG ↦ Y`. -/
def lin2 {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) : G →ₗ[ℚ] B where
  toFun v := (v : ℚ × ℚ).1 • X + (v : ℚ × ℚ).2 • Y
  map_add' v w := by
    change ((v : ℚ × ℚ).1 + (w : ℚ × ℚ).1) • X + ((v : ℚ × ℚ).2 + (w : ℚ × ℚ).2) • Y = _
    simp only [add_smul]; abel
  map_smul' c v := by
    change (c * (v : ℚ × ℚ).1) • X + (c * (v : ℚ × ℚ).2) • Y = c • (_ + _)
    simp only [mul_smul, smul_add]

@[simp] lemma lin2_x {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) :
    lin2 X Y xG = X := by
  change (1 : ℚ) • X + (0 : ℚ) • Y = X; simp

@[simp] lemma lin2_y {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y : B) :
    lin2 X Y yG = Y := by
  change (0 : ℚ) • X + (1 : ℚ) • Y = Y; simp

/-- A linear map from the abelian Lie algebra `ℚ²` to a commutative algebra is a Lie map. -/
def abelLieHom {B : Type*} [CommRing B] [Algebra ℚ B] (f : G →ₗ[ℚ] B) : G →ₗ⁅ℚ⁆ B :=
  { f with
    map_lie' := fun {a b} => by
      change f (a * b - b * a) = f a * f b - f b * f a
      rw [mul_comm a b, sub_self, map_zero, mul_comm, sub_self] }

local notation "U" => UniversalEnvelopingAlgebra ℚ G
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U)

attribute [-simp] UniversalEnvelopingAlgebra.ι_apply

lemma ι_comm (a b : G) : ιU a * ιU b = ιU b * ιU a := by
  have h := (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U).map_lie a b
  rw [Ring.lie_def, Ring.lie_def, mul_comm a b, sub_self, map_zero] at h
  exact sub_eq_zero.mp h.symm

lemma mk_surj : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ G) := by
  intro u
  obtain ⟨t, ht⟩ := Quot.exists_rep u
  exact ⟨t, ht⟩

lemma commute_ι (v : G) (b : U) : Commute (ιU v) b := by
  obtain ⟨t, rfl⟩ := mk_surj b
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | ι w => exact ι_comm v w
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

lemma U_comm (a b : U) : a * b = b * a := by
  obtain ⟨t, rfl⟩ := mk_surj a
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | ι w => exact commute_ι w b
  | mul a c ha hc => rw [map_mul]; exact (Commute.mul_left ha hc).eq
  | add a c ha hc => rw [map_add]; exact (Commute.add_left ha hc).eq

/-- `U(ℚ²) = ℚ[x, y]` is commutative. -/
instance instCommRingU : CommRing U := { (inferInstance : Ring U) with mul_comm := U_comm }

lemma hom_ext2 {A : Type*} [Ring A] [Algebra ℚ A] {f g : U →ₐ[ℚ] A}
    (hx : f (ιU xG) = g (ιU xG)) (hy : f (ιU yG) = g (ιU yG)) : f = g := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun v => ?_
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom]
  rw [decomp v]
  simp only [map_add, map_smul, hx, hy]

@[simp] lemma comul_ι (v : G) :
    Coalgebra.comul (R := ℚ) (ιU v) = ιU v ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU v := by
  change UniversalEnvelopingAlgebra.comulAlgHom ℚ G (ιU v) = _
  rw [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

@[simp] lemma counit_ι (v : G) : Coalgebra.counit (R := ℚ) (ιU v) = 0 := by
  change UniversalEnvelopingAlgebra.counitAlgHom ℚ G (ιU v) = 0
  rw [UniversalEnvelopingAlgebra.counitAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- `e^{hx} ∈ U⟦h⟧`. -/
def K : PowerSeries U := rescale (ιU xG) (exp U)

/-- The deformed coproduct, the algebra map `U → (U ⊗ U)⟦h⟧` with `x ↦ x ⊗ 1 + 1 ⊗ x` and
`y ↦ y ⊗ e^{hx} + 1 ⊗ y`. -/
def comulH : U →ₐ[ℚ] PowerSeries (U ⊗[ℚ] U) :=
  UniversalEnvelopingAlgebra.lift ℚ (abelLieHom (lin2
    (C (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG))
    (C (ιU yG ⊗ₜ[ℚ] (1 : U)) * mapA Algebra.TensorProduct.includeRight K +
      C ((1 : U) ⊗ₜ[ℚ] ιU yG))))

@[simp] lemma comulH_x :
    comulH (ιU xG) = C (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG) := by
  rw [comulH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_x _ _

@[simp] lemma comulH_y :
    comulH (ιU yG) = C (ιU yG ⊗ₜ[ℚ] (1 : U)) * mapA Algebra.TensorProduct.includeRight K +
      C ((1 : U) ⊗ₜ[ℚ] ιU yG) := by
  rw [comulH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_y _ _

lemma mulShuffle_tmul (X Y : U ⊗[ℚ] U) : TensorProduct.map (LinearMap.mul' ℚ U)
    (LinearMap.mul' ℚ U) (TensorProduct.tensorTensorTensorComm ℚ U U U U (X ⊗ₜ Y)) = X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp

section SeriesCalculus

variable {V W X : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
  [CommRing X] [Algebra ℚ X] {V' W' : Type*} [CommRing V'] [Algebra ℚ V'] [CommRing W']
  [Algebra ℚ W']

/-- An `h`-constant series is the coefficient sequence of the map into constant power series.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma seriesConst_eq (f : V →ₗ[ℚ] W) :
    seriesConst f = ser ((Ca : W →ₐ[ℚ] PowerSeries W).toLinearMap ∘ₗ f) := by
  funext n
  ext v
  rcases n with _ | n <;> simp [seriesConst, coeff_C]

/-- Composing with an `h`-constant series on the left is coefficientwise application.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma seriesConst_comp_ser (f : W →ₗ[ℚ] X) (F : V →ₗ[ℚ] PowerSeries W) :
    seriesComp (seriesConst f) (ser F) = ser (mapL f ∘ₗ F) := by
  funext n
  ext v
  simp only [FormalLinearMap.seriesComp, LinearMap.sum_apply, LinearMap.comp_apply, ser_apply,
    coeff_mapL]
  rw [sum_ad_left n (fun i j => (seriesConst f i) (coeff j (F v))) (fun i j hi => by
    simp [seriesConst, hi])]
  simp [seriesConst]

/-- Composing with an `h`-constant series on the right is precomposition.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma ser_comp_seriesConst (F : W →ₗ[ℚ] PowerSeries X) (f : V →ₗ[ℚ] W) :
    seriesComp (ser F) (seriesConst f) = ser (F ∘ₗ f) := by
  funext n
  ext v
  simp only [FormalLinearMap.seriesComp, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [sum_ad_right n (fun i j => (ser F i) (seriesConst f j v)) (fun i j hj => by
    simp [seriesConst, hj])]
  simp [seriesConst]

/-- The completed tensor product of coefficient sequences is that of the algebra maps.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma seriesTensor_ser (F : V →ₐ[ℚ] PowerSeries W) (G : V' →ₐ[ℚ] PowerSeries W') :
    seriesTensor (ser F.toLinearMap) (ser G.toLinearMap) = ser (tensA F G).toLinearMap := by
  funext n
  refine TensorProduct.ext' fun v v' => ?_
  simp [FormalLinearMap.seriesTensor, coeff_mul, LinearMap.sum_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

end SeriesCalculus

/-- Left composition with an `h`-constant series, coefficientwise.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma const_comp {V W X : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    [AddCommMonoid X] [Module ℚ X] (f : W →ₗ[ℚ] X) (H : ℕ → V →ₗ[ℚ] W) :
    seriesComp (seriesConst f) H = fun n => f ∘ₗ H n := by
  funext n
  rw [FormalLinearMap.seriesComp, sum_ad_left n (fun i j => seriesConst f i ∘ₗ H j)
    (fun i j hi => by simp [seriesConst, hi])]
  simp [seriesConst]

/-- Right composition with an `h`-constant series, coefficientwise.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
lemma comp_const {V W X : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    [AddCommMonoid X] [Module ℚ X] (H : ℕ → W →ₗ[ℚ] X) (f : V →ₗ[ℚ] W) :
    seriesComp H (seriesConst f) = fun n => H n ∘ₗ f := by
  funext n
  rw [FormalLinearMap.seriesComp, sum_ad_right n (fun i j => H i ∘ₗ seriesConst f j)
    (fun i j hj => by simp [seriesConst, hj])]
  simp [seriesConst]

/-- `Δ₀` is the coproduct of `U(ℚ²)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem ser_comulH_zero : ser comulH.toLinearMap 0 = (Coalgebra.comul : U →ₗ[ℚ] U ⊗[ℚ] U) := by
  have h : (constantCoeff (R := U ⊗[ℚ] U)).toRatAlgHom.comp comulH =
      Bialgebra.comulAlgHom ℚ U := hom_ext2 (by simp) (by simp [K])
  refine LinearMap.ext fun u => ?_
  simpa [coeff_zero_eq_constantCoeff_apply] using congr($h u)

/-- The deformed `Δ` is multiplicative.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem ser_comulH_comul_mul :
    seriesComp (ser comulH.toLinearMap) (seriesConst (LinearMap.mul' ℚ U)) =
      seriesComp (seriesTensor (seriesConst (LinearMap.mul' ℚ U))
        (seriesConst (LinearMap.mul' ℚ U)))
        (seriesComp (seriesConst (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap)
          (seriesTensor (ser comulH.toLinearMap) (ser comulH.toLinearMap))) := by
  rw [QuantizationSanity.seriesTensor_const, seriesTensor_ser, const_comp, const_comp,
    comp_const]
  funext n
  refine TensorProduct.ext' fun a b => ?_
  simp [coeff_mul, mulShuffle_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The deformed `Δ` is unital.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem ser_comulH_comul_unit :
    seriesComp (ser comulH.toLinearMap) (seriesConst (Algebra.linearMap ℚ U)) =
      seriesComp (seriesTensor (seriesConst (Algebra.linearMap ℚ U))
        (seriesConst (Algebra.linearMap ℚ U)))
        (seriesConst (TensorProduct.lid ℚ ℚ).symm.toLinearMap) := by
  rw [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const,
    ser_comp_seriesConst]
  erw [seriesConst_eq]
  congr 1
  refine LinearMap.ext_ring ?_
  simp
  rw [← Algebra.TensorProduct.one_def, map_one]

/-- The undeformed `ε` is a left counit for the deformed `Δ`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem ser_comulH_counit_comul :
    seriesComp (seriesTensor (seriesConst (Coalgebra.counit : U →ₗ[ℚ] ℚ))
      (seriesConst (LinearMap.id : U →ₗ[ℚ] U))) (ser comulH.toLinearMap) =
      seriesConst (TensorProduct.lid ℚ U).symm.toLinearMap := by
  rw [QuantizationSanity.seriesTensor_const]
  erw [seriesConst_comp_ser, seriesConst_eq]
  congr 1
  have h : (mapA (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U)
      (AlgHom.id ℚ U))).comp comulH =
      Ca.comp (Algebra.TensorProduct.lid ℚ U).symm.toAlgHom :=
    hom_ext2 (by simp) (by simp [mapA_mapA])
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, mapL_eq_mapA _ _ (tmap_eq_algMap _ _ (Bialgebra.counitAlgHom ℚ U)
    (AlgHom.id ℚ U) (fun _ => rfl) (fun _ => rfl))]
  exact congr($h u)

/-- The undeformed `ε` is a right counit for the deformed `Δ`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem ser_comulH_comul_counit :
    seriesComp (seriesTensor (seriesConst (LinearMap.id : U →ₗ[ℚ] U))
      (seriesConst (Coalgebra.counit : U →ₗ[ℚ] ℚ))) (ser comulH.toLinearMap) =
      seriesConst (TensorProduct.rid ℚ U).symm.toLinearMap := by
  rw [QuantizationSanity.seriesTensor_const]
  erw [seriesConst_comp_ser, seriesConst_eq]
  congr 1
  have h : (mapA (Algebra.TensorProduct.map (AlgHom.id ℚ U)
      (Bialgebra.counitAlgHom ℚ U))).comp comulH =
      Ca.comp (Algebra.TensorProduct.rid ℚ ℚ U).symm.toAlgHom :=
    hom_ext2 (by simp) (by simp [K, mapA_exp])
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, mapL_eq_mapA _ _ (tmap_eq_algMap _ _ (AlgHom.id ℚ U)
    (Bialgebra.counitAlgHom ℚ U) (fun _ => rfl) (fun _ => rfl))]
  exact congr($h u)

end PrepWitness

open PowerSeries PrepWitness

/-- `ℚ²` as an abelian Lie ring, so that the type of `queAlgebra_prepWitness` elaborates in
files importing this one. -/
instance PrepWitness.instLieRingG : LieRing G := LieRing.ofAssociativeRing

/-- `ℚ²` as an abelian Lie algebra over `ℚ`, so that the type of `queAlgebra_prepWitness`
elaborates in files importing this one. -/
instance PrepWitness.instLieAlgebraG : LieAlgebra ℚ G := LieAlgebra.ofAssociativeAlgebra

end QuantizationSanity

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace PrepWitness

open PowerSeries
open Finset (antidiagonal)

section QUEPlumbing

variable {V W X : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
  [CommRing X] [Algebra ℚ X]

lemma sum4 {M : Type*} [AddCommMonoid M] (n : ℕ) (T : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal p.2, ∑ r ∈ antidiagonal p.1, T q.1 q.2 r.1 r.2 =
    ∑ u ∈ antidiagonal n, ∑ v ∈ antidiagonal u.1, ∑ w ∈ antidiagonal u.2,
      T v.2 w.2 v.1 w.1 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.1, x.2.1.1), (x.2.2.2, x.2.1.2)⟩)
    (fun y => ⟨(y.2.1.1 + y.2.2.1, y.2.1.2 + y.2.2.2), (y.2.1.2, y.2.2.2), (y.2.1.1, y.2.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1; subst h2; subst h3; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2; subst h3; subst h1; rfl
  · intro _ _; rfl

/-- The `h`-linear extension `Σ wⱼ hʲ ↦ Σ F(wⱼ) hʲ` of a map into power series. -/
def extL (F : W →ₗ[ℚ] PowerSeries X) : PowerSeries W →ₗ[ℚ] PowerSeries X where
  toFun s := mk fun n => ∑ p ∈ antidiagonal n, coeff p.1 (F (coeff p.2 s))
  map_add' s t := by ext n; simp [Finset.sum_add_distrib]
  map_smul' c s := by ext n; simp [Finset.smul_sum]

lemma coeff_extL (F : W →ₗ[ℚ] PowerSeries X) (n : ℕ) (s : PowerSeries W) :
    coeff n (extL F s) = ∑ p ∈ antidiagonal n, coeff p.1 (F (coeff p.2 s)) := by
  simp only [extL, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]

lemma extL_C (F : W →ₗ[ℚ] PowerSeries X) (w : W) : extL F (C w) = F w := by
  ext n
  rw [coeff_extL]
  simp only [coeff_C]
  rw [sum_ad_right n (fun i j => coeff i (F (if j = 0 then w else 0)))
    (fun i j hj => by simp [hj])]
  simp

lemma extL_mul (F : W →ₐ[ℚ] PowerSeries X) (a b : PowerSeries W) :
    extL F.toLinearMap (a * b) = extL F.toLinearMap a * extL F.toLinearMap b := by
  ext n
  simp only [coeff_extL, coeff_mul, map_sum, AlgHom.toLinearMap_apply, map_mul,
    Finset.sum_mul_sum]
  exact sum4 n fun q1 q2 r1 r2 => coeff r1 (F (coeff q1 a)) * coeff r2 (F (coeff q2 b))

/-- The `h`-linear extension of an algebra map into power series, an algebra map. -/
def extA (F : W →ₐ[ℚ] PowerSeries X) : PowerSeries W →ₐ[ℚ] PowerSeries X :=
  AlgHom.ofLinearMap (extL F.toLinearMap) (by simpa using extL_C F.toLinearMap 1) (extL_mul F)

@[simp] lemma extA_C (F : W →ₐ[ℚ] PowerSeries X) (w : W) : extA F (C w) = F w :=
  extL_C F.toLinearMap w

lemma extA_apply (F : W →ₐ[ℚ] PowerSeries X) (s : PowerSeries W) :
    extA F s = extL F.toLinearMap s := rfl

lemma extA_exp (F : W →ₐ[ℚ] PowerSeries X) (c : W) (c' : X) (h : F c = C c') :
    extA F (rescale c (exp W)) = rescale c' (exp X) := by
  ext n
  rw [extA_apply, coeff_extL]
  have : ∀ j, F (coeff j (rescale c (exp W))) =
      C (c' ^ j * algebraMap ℚ X (1 / j.factorial)) := by
    intro j
    rw [coeff_rescale_exp, map_mul, map_pow, h, AlgHom.commutes, map_mul, map_pow,
      algebraMap_apply]
  simp only [AlgHom.toLinearMap_apply, this, coeff_C]
  rw [sum_ad_left n (fun i j => if i = 0 then c' ^ j * algebraMap ℚ X (1 / j.factorial) else 0)
    (fun i j hi => by simp [hi])]
  simp

end QUEPlumbing

lemma rescale_add_exp {W : Type*} [CommRing W] [Algebra ℚ W] (c d : W) :
    rescale (c + d) (exp W) = rescale c (exp W) * rescale d (exp W) :=
  (exp_mul_exp_eq_exp_add c d).symm

local notation "U" => UniversalEnvelopingAlgebra ℚ G
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U)

attribute [-simp] UniversalEnvelopingAlgebra.ι_apply

/-- `e^{-hx} ∈ U⟦h⟧`. -/
def Kinv : PowerSeries U := rescale (-ιU xG) (exp U)

/-- The deformed antipode, the algebra map `U → U⟦h⟧` with `x ↦ -x`, `y ↦ -y e^{-hx}`. -/
def antipodeH : U →ₐ[ℚ] PowerSeries U :=
  UniversalEnvelopingAlgebra.lift ℚ (abelLieHom (lin2 (C (-ιU xG)) (-(C (ιU yG) * Kinv))))

@[simp] lemma antipodeH_x : antipodeH (ιU xG) = C (-ιU xG) := by
  rw [antipodeH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_x _ _

@[simp] lemma antipodeH_y : antipodeH (ιU yG) = -(C (ιU yG) * Kinv) := by
  rw [antipodeH, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_y _ _

/-- Evaluation `ℚ[x, y] → ℚ` at `x = a`, `y = b`. -/
def evU (a b : ℚ) : U →ₐ[ℚ] ℚ := UniversalEnvelopingAlgebra.lift ℚ (abelLieHom (lin2 a b))

lemma evU_x (a b : ℚ) : evU a b (ιU xG) = a := by
  rw [evU, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_x _ _

lemma evU_y (a b : ℚ) : evU a b (ιU yG) = b := by
  rw [evU, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin2_y _ _

/-- Composition of coefficient sequences is the composite of the `h`-linear extensions.
Catalogue: qt-con-cobracket. -/
lemma seriesComp_ser {V W X : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
    [CommRing X] [Algebra ℚ X] (F' : W →ₗ[ℚ] PowerSeries X) (F : V →ₗ[ℚ] PowerSeries W) :
    seriesComp (ser F') (ser F) = ser (extL F' ∘ₗ F) := by
  funext n
  ext v
  simp [FormalLinearMap.seriesComp, coeff_extL, LinearMap.sum_apply]

/-- The deformed `Δ` is coassociative.
Catalogue: qt-con-cobracket. -/
theorem ser_comulH_coassoc :
    seriesComp (seriesConst (TensorProduct.assoc ℚ U U U).toLinearMap)
      (seriesComp (seriesTensor (ser comulH.toLinearMap) (seriesConst LinearMap.id))
        (ser comulH.toLinearMap)) =
      seriesComp (seriesTensor (seriesConst LinearMap.id) (ser comulH.toLinearMap))
        (ser comulH.toLinearMap) := by
  rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
    seriesTensor_ser, seriesComp_ser, seriesComp_ser, const_comp]
  have e1 : extA (tensA comulH Ca) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
      rescale ((1 : U ⊗[ℚ] U) ⊗ₜ[ℚ] ιU xG) (exp _) := extA_exp _ _ _ (by simp)
  have e2 : extA (tensA Ca comulH) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
      rescale ((1 : U) ⊗ₜ[ℚ] (ιU xG ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU xG)) (exp _) :=
    extA_exp _ _ _ (by simp [TensorProduct.tmul_add])
  have h : (mapA (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U).toAlgHom).comp
      ((extA (tensA comulH Ca)).comp comulH) = (extA (tensA Ca comulH)).comp comulH := by
    refine hom_ext2 ?_ ?_
    · simp [Algebra.TensorProduct.one_def, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    · simp [K, mapA_exp, e1, e2, mapA_mapA, Algebra.TensorProduct.one_def,
        TensorProduct.tmul_add, TensorProduct.add_tmul, rescale_add_exp]
      ring
  funext n
  refine LinearMap.ext fun u => ?_
  have := congr(coeff n $(congr($h u)))
  simp [extA_apply] at this
  exact this

/-- `S` is a left antipode for the deformed `Δ`: `μ(S ⊗ id)Δ = ηε`.
Catalogue: qt-con-cobracket. -/
theorem ser_antipodeH_left :
    seriesComp (seriesConst (LinearMap.mul' ℚ U))
      (seriesComp (seriesTensor (ser antipodeH.toLinearMap) (seriesConst LinearMap.id))
        (ser comulH.toLinearMap)) =
      seriesComp (seriesConst (Algebra.linearMap ℚ U)) (seriesConst Coalgebra.counit) := by
  rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
    seriesComp_ser, QuantizationSanity.seriesComp_const]
  erw [seriesConst_comp_ser, seriesConst_eq]
  congr 1
  have e1 : extA (tensA antipodeH Ca) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
      rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _) := extA_exp _ _ _ (by simp)
  have h : (mapA (Algebra.TensorProduct.lmul' ℚ)).comp
      ((extA (tensA antipodeH Ca)).comp comulH) =
      Ca.comp ((Algebra.ofId ℚ U).comp (Bialgebra.counitAlgHom ℚ U)) := by
    refine hom_ext2 ?_ ?_
    · simp
    · simp [K, Kinv, mapA_exp, e1, mapA_mapA]
      rw [mul_assoc, exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_exp]
      simp
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    mapL_eq_mapA _ (Algebra.TensorProduct.lmul' ℚ) (fun _ => rfl)]
  exact congr($h u)

/-- `S` is a right antipode for the deformed `Δ`: `μ(id ⊗ S)Δ = ηε`.
Catalogue: qt-con-cobracket. -/
theorem ser_antipodeH_right :
    seriesComp (seriesConst (LinearMap.mul' ℚ U))
      (seriesComp (seriesTensor (seriesConst LinearMap.id) (ser antipodeH.toLinearMap))
        (ser comulH.toLinearMap)) =
      seriesComp (seriesConst (Algebra.linearMap ℚ U)) (seriesConst Coalgebra.counit) := by
  rw [seriesConst_eq (LinearMap.id : U →ₗ[ℚ] U), LinearMap.comp_id, seriesTensor_ser,
    seriesComp_ser, QuantizationSanity.seriesComp_const]
  erw [seriesConst_comp_ser, seriesConst_eq]
  congr 1
  have e1 : extA (tensA Ca antipodeH) (rescale ((1 : U) ⊗ₜ[ℚ] ιU xG) (exp _)) =
      rescale (-((1 : U) ⊗ₜ[ℚ] ιU xG)) (exp _) := extA_exp _ _ _ (by simp)
  have h : (mapA (Algebra.TensorProduct.lmul' ℚ)).comp
      ((extA (tensA Ca antipodeH)).comp comulH) =
      Ca.comp ((Algebra.ofId ℚ U).comp (Bialgebra.counitAlgHom ℚ U)) := by
    refine hom_ext2 ?_ ?_
    · simp
    · simp [K, Kinv, mapA_exp, e1, mapA_mapA]
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    mapL_eq_mapA _ (Algebra.TensorProduct.lmul' ℚ) (fun _ => rfl)]
  exact congr($h u)

end PrepWitness

open PowerSeries PrepWitness

local notation "ιU" =>
  (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ UniversalEnvelopingAlgebra ℚ G)

/-- Non-degenerate witness: the QUE algebra `U(ℚ²)⟦h⟧` with undeformed product, unit and counit,
`Δ(x) = x ⊗ 1 + 1 ⊗ x`, `Δ(y) = y ⊗ e^{hx} + 1 ⊗ y`, `S(x) = -x`, `S(y) = -y e^{-hx}` (the
formal function algebra of the `ax + b` group). Non-degenerate because `Δ` is not cocommutative:
its cobracket `δ(y) = y ⊗ x - x ⊗ y` is non-zero (`cobracket_prepWitness_yG`).
Compare Drinfeld, Quantum groups, ICM 1986,
where `[x₁, x₂] = αx₂` with `α ≠ 0`; here `α = 0`.
Catalogue: qt-con-cobracket. -/
def queAlgebra_prepWitness : QUEAlgebra ℚ G where
  mul := seriesConst (LinearMap.mul' ℚ _)
  unit := seriesConst (Algebra.linearMap ℚ _)
  comul := ser comulH.toLinearMap
  counit := seriesConst Coalgebra.counit
  mul_zero := Pi.single_eq_same _ _
  unit_zero := Pi.single_eq_same _ _
  comul_zero := ser_comulH_zero
  counit_zero := Pi.single_eq_same _ _
  mul_assoc := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]
  unit_mul := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
  mul_unit := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes]
  comul_mul := ser_comulH_comul_mul
  comul_unit := ser_comulH_comul_unit
  counit_mul := by
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x y => by simp
  counit_unit := by
    simp only [QuantizationSanity.seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp)
  counit_comul := ser_comulH_counit_comul
  comul_counit := ser_comulH_comul_counit
  antipode := ser antipodeH.toLinearMap
  coassoc := ser_comulH_coassoc
  antipode_left := ser_antipodeH_left
  antipode_right := ser_antipodeH_right

/-- The coefficient of `h` in `Δ(y)` is `y ⊗ x` (non-zero: see `cobracket_prepWitness_yG`).
Catalogue: qt-con-cobracket. -/
theorem queAlgebra_prepWitness_comul_one_y :
    queAlgebra_prepWitness.comul 1 (UniversalEnvelopingAlgebra.ι ℚ yG) =
      UniversalEnvelopingAlgebra.ι ℚ yG ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ xG := by
  change coeff 1 (comulH (UniversalEnvelopingAlgebra.ι ℚ yG)) = _
  rw [comulH_y]
  simp [K, coeff_C_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The Lie bialgebra cobracket on `ℚ²`: `δ(x) = 0`, `δ(y) = y ⊗ x - x ⊗ y`.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
def deltaG_prepWitness : G →ₗ[ℚ] G ⊗[ℚ] G := lin2 0 (yG ⊗ₜ[ℚ] xG - xG ⊗ₜ[ℚ] yG)

/-- The cobracket of `queAlgebra_prepWitness` vanishes on `x` (`Δ(x)` is undeformed).
Catalogue: qt-con-cobracket. -/
theorem cobracket_prepWitness_xG : QUEAlgebra.cobracket queAlgebra_prepWitness xG = 0 := by
  have h1 : queAlgebra_prepWitness.comul 1 (ιU xG) = 0 := by
    change coeff 1 (comulH (ιU xG)) = 0
    rw [comulH_x]
    simp [coeff_C]
  simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LieHom.coe_toLinearMap, h1, map_zero, sub_zero]

/-- Test for `QUEAlgebra.cobracket`: on `queAlgebra_prepWitness` it sends `y` to
`y ⊗ x - x ⊗ y`, which is non-zero (detected by evaluating at `(x, y) = (0, 1) ⊗ (1, 0)`); this
rules out the zero map as the value of the cobracket.
Catalogue: qt-con-cobracket. -/
theorem cobracket_prepWitness_yG :
    QUEAlgebra.cobracket queAlgebra_prepWitness yG = ιU yG ⊗ₜ[ℚ] ιU xG - ιU xG ⊗ₜ[ℚ] ιU yG ∧
      QUEAlgebra.cobracket queAlgebra_prepWitness yG ≠ 0 := by
  have h1 : queAlgebra_prepWitness.comul 1 (ιU yG) = ιU yG ⊗ₜ[ℚ] ιU xG :=
    queAlgebra_prepWitness_comul_one_y
  have hy : QUEAlgebra.cobracket queAlgebra_prepWitness yG =
      ιU yG ⊗ₜ[ℚ] ιU xG - ιU xG ⊗ₜ[ℚ] ιU yG := by
    simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LieHom.coe_toLinearMap, h1, TensorProduct.comm_tmul]
  refine ⟨hy, fun h0 => ?_⟩
  rw [hy] at h0
  have := congrArg (fun t => Algebra.TensorProduct.lmul' ℚ
    (Algebra.TensorProduct.map (evU 0 1) (evU 1 0) t)) h0
  simp only [map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
    evU_x, evU_y, map_zero] at this
  norm_num at this

/-- Test for `QUEAlgebra.IsQuantization`, both directions on explicit data:
`queAlgebra_prepWitness` quantizes `deltaG_prepWitness` (rules out ⸤always False⸥) and does not
quantize the zero cobracket (rules out ⸤always True⸥).
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem isQuantization_prepWitness :
    QUEAlgebra.IsQuantization queAlgebra_prepWitness deltaG_prepWitness ∧
      ¬ QUEAlgebra.IsQuantization queAlgebra_prepWitness 0 := by
  refine ⟨?_, fun h => ?_⟩
  · unfold QUEAlgebra.IsQuantization
    refine LinearMap.ext fun v => ?_
    rw [decomp v]
    simp only [map_add, map_smul, LinearMap.comp_apply, cobracket_prepWitness_xG,
      cobracket_prepWitness_yG.1, deltaG_prepWitness, lin2_x, lin2_y, map_zero, map_sub,
      TensorProduct.map_tmul, LieHom.coe_toLinearMap, smul_zero, zero_add]
  · rw [QUEAlgebra.IsQuantization, LinearMap.comp_zero] at h
    exact cobracket_prepWitness_yG.2 (by simp [h])

/-- On `queAlgebra_prepWitness` every value of the cobracket lies in the image of `g ⊗ g`, as the
source asserts of the cobracket of a QUE algebra.
Catalogue: qt-con-cobracket. -/
theorem cobracket_prepWitness_mem_range (v : G) :
    QUEAlgebra.cobracket queAlgebra_prepWitness v ∈
      LinearMap.range (TensorProduct.map (ιU).toLinearMap (ιU).toLinearMap) :=
  ⟨deltaG_prepWitness v, (LinearMap.congr_fun isQuantization_prepWitness.1 v).symm⟩

/-- The Lie algebra `ℚ²` of the witness embeds in its universal enveloping algebra.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem ι_injective_prepWitness : Function.Injective
    (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ UniversalEnvelopingAlgebra ℚ G) := by
  intro v w h
  have hx := congrArg (evU 1 0) h
  have hy := congrArg (evU 0 1) h
  rw [decomp v, decomp w] at hx hy ⊢
  simp only [map_add, map_smul, evU_x, evU_y, smul_eq_mul, mul_one, mul_zero, add_zero,
    zero_add] at hx hy
  rw [hx, hy]

/-- `queAlgebra_prepWitness` is a quantization of `deltaG_prepWitness` and of no other `δ`.
Catalogue: qt-def-quantization-of-a-lie-bialgebra. -/
theorem isQuantization_prepWitness_iff (δ : G →ₗ[ℚ] G ⊗[ℚ] G) :
    QUEAlgebra.IsQuantization queAlgebra_prepWitness δ ↔ δ = deltaG_prepWitness :=
  ⟨fun h => IsQuantization.eq_of_injective ι_injective_prepWitness h isQuantization_prepWitness.1,
    fun h => h ▸ isQuantization_prepWitness.1⟩

/-- The coproduct of `queAlgebra_prepWitness` is not the undeformed one: its coefficient
of `h` sends `y` to `y ⊗ x ≠ 0`. -/
theorem queAlgebra_prepWitness_comul_ne :
    queAlgebra_prepWitness.comul ≠ seriesConst Coalgebra.comul := fun h0 => by
  have h1 := queAlgebra_prepWitness_comul_one_y
  rw [h0] at h1
  have := congrArg (fun t => Algebra.TensorProduct.lmul' ℚ
    (Algebra.TensorProduct.map (evU 0 1) (evU 1 0) t)) h1
  simp only [seriesConst, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
    LinearMap.zero_apply, map_zero, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, evU_x, evU_y] at this
  norm_num at this

end QuantizationSanity

noncomputable section

open scoped TensorProduct
open TensorProduct (lid rid)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace QuantizationQH

open FormalLinearMap (seriesComp seriesTensor seriesConst)

open PowerSeries QuantizationSanity QuantizationSanity.PrepWitness

section SeriesCalculus

variable {V W V' : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]
  [CommRing V'] [Algebra ℚ V']

/-- An algebra map into power series sends the unit series to the unit series. -/
lemma ser_comp_unit (F : V →ₐ[ℚ] PowerSeries W) :
    seriesComp (ser F.toLinearMap) (seriesConst (Algebra.linearMap ℚ V)) =
      seriesConst (Algebra.linearMap ℚ W) := by
  rw [ser_comp_seriesConst, seriesConst_eq]
  congr 1
  refine LinearMap.ext_ring ?_
  simp

/-- `𝟙 ⊗̂ F` for an algebra map `F` into power series. -/
lemma id_tensor_ser (F : V →ₐ[ℚ] PowerSeries W) :
    seriesTensor (seriesConst (LinearMap.id : V' →ₗ[ℚ] V')) (ser F.toLinearMap) =
      ser (tensA Ca F).toLinearMap := by
  rw [seriesConst_eq (LinearMap.id : V' →ₗ[ℚ] V'), LinearMap.comp_id, seriesTensor_ser]

/-- `F ⊗̂ 𝟙` for an algebra map `F` into power series. -/
lemma ser_tensor_id (F : V →ₐ[ℚ] PowerSeries W) :
    seriesTensor (ser F.toLinearMap) (seriesConst (LinearMap.id : V' →ₗ[ℚ] V')) =
      ser (tensA F Ca).toLinearMap := by
  rw [seriesConst_eq (LinearMap.id : V' →ₗ[ℚ] V'), LinearMap.comp_id, seriesTensor_ser]

/-- Composing with the constant product, for an algebra map into power series. -/
lemma mul_comp_ser (F : V →ₐ[ℚ] PowerSeries (W ⊗[ℚ] W)) :
    seriesComp (seriesConst (LinearMap.mul' ℚ W)) (ser F.toLinearMap) =
      ser ((mapA (Algebra.TensorProduct.lmul' ℚ)).comp F).toLinearMap := by
  erw [seriesConst_comp_ser]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  exact mapL_eq_mapA (LinearMap.mul' ℚ W) (Algebra.TensorProduct.lmul' ℚ) (fun _ => rfl) _

end SeriesCalculus

section Tensor

variable {V W V' W' : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
  [AddCommMonoid V'] [Module ℚ V'] [AddCommMonoid W'] [Module ℚ W']

/-- Tensoring a series with an `h`-constant series on the right, coefficientwise. -/
lemma seriesTensor_const_right (H : ℕ → V →ₗ[ℚ] W) (f : V' →ₗ[ℚ] W') :
    seriesTensor H (seriesConst f) = fun n => TensorProduct.map (H n) f := by
  funext n
  rw [FormalLinearMap.seriesTensor, sum_ad_right n (fun i j => TensorProduct.map (H i)
    (seriesConst f j)) (fun i j hj => by simp [seriesConst, hj])]
  simp [seriesConst]

/-- Tensoring a series with an `h`-constant series on the left, coefficientwise. -/
lemma seriesTensor_const_left (f : V →ₗ[ℚ] W) (H : ℕ → V' →ₗ[ℚ] W') :
    seriesTensor (seriesConst f) H = fun n => TensorProduct.map f (H n) := by
  funext n
  rw [FormalLinearMap.seriesTensor, sum_ad_left n (fun i j => TensorProduct.map (seriesConst f i)
    (H j)) (fun i j hi => by simp [seriesConst, hi])]
  simp [seriesConst]

end Tensor

local notation "U" => UniversalEnvelopingAlgebra ℚ G
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U)

attribute [-simp] UniversalEnvelopingAlgebra.ι_apply

/-- The product of `A^{⊗̂3}` after the shuffle is the product of `U ⊗ (U ⊗ U)`. -/
lemma m3_tmul (X Y : U ⊗[ℚ] (U ⊗[ℚ] U)) :
    TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (LinearMap.mul' ℚ U) ∘ₗ (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap)
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U) (X ⊗ₜ Y)) = X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp [mulShuffle_tmul]

/-- The product of the witness is that of `U(ℚ²)`. -/
lemma fd_mul : queAlgebra_prepWitness.mul = seriesConst (LinearMap.mul' ℚ U) := rfl
/-- The unit of the witness is that of `U(ℚ²)`. -/
lemma fd_unit : queAlgebra_prepWitness.unit = seriesConst (Algebra.linearMap ℚ U) := rfl
/-- The coproduct of the witness is `comulH`. -/
lemma fd_comul : queAlgebra_prepWitness.comul = ser comulH.toLinearMap := rfl
/-- The counit of the witness is that of `U(ℚ²)`. -/
lemma fd_counit : queAlgebra_prepWitness.counit = seriesConst Coalgebra.counit := rfl

/-- `μ(𝟙 ⊗ η)` composed with `rid⁻¹` is the identity series. -/
lemma mul_id_unit :
    seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesComp
      (seriesTensor (seriesConst LinearMap.id) (seriesConst (Algebra.linearMap ℚ U)))
      (seriesConst (rid ℚ U).symm.toLinearMap)) = seriesConst LinearMap.id := by
  simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
  congr 1
  exact LinearMap.ext fun x => by simp

/-- The deformed antipode is anti-multiplicative: `S ∘ μ = μ ∘ (S ⊗ S) ∘ τ`. -/
theorem ser_antipodeH_mul :
    seriesComp (ser antipodeH.toLinearMap) (seriesConst (LinearMap.mul' ℚ U)) =
      seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesComp
        (seriesTensor (ser antipodeH.toLinearMap) (ser antipodeH.toLinearMap))
        (seriesConst (TensorProduct.comm ℚ U U).toLinearMap)) := by
  rw [seriesTensor_ser, comp_const, comp_const, const_comp]
  funext n
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, LinearMap.mul'_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul]
  rw [mul_comm a b]
  simp [coeff_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The constant term `S₀` of the deformed antipode is an involution. -/
theorem ser_antipodeH_zero_involutive : Function.Involutive (ser antipodeH.toLinearMap 0) := by
  let T : U →ₐ[ℚ] U := (constantCoeff (R := U)).toRatAlgHom.comp antipodeH
  have hT : T.comp T = AlgHom.id ℚ U := hom_ext2 (by simp [T]) (by simp [T, Kinv])
  intro a
  simpa [T, coeff_zero_eq_constantCoeff_apply] using congr($hT a)

/-- `queAlgebra_prepWitness` as a quasi-Hopf QUE algebra: `Δ(y) = y ⊗ e^{hx} + 1 ⊗ y`, trivial
associator `Φ = Φ⁻¹ = 1 ⊗ 1 ⊗ 1`, `α = β = 1` and `S(x) = -x`, `S(y) = -y e^{-hx}`. The
coproduct is not cocommutative (`quasiHopfQUEAlgebra_prepWitness_not_cocomm`); `Φ` is trivial.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def quasiHopfQUEAlgebra_prepWitness : QuasiHopfQUEAlgebra ℚ G where
  __ := queAlgebra_prepWitness
  assoc := seriesConst (Algebra.linearMap ℚ _)
  assocInv := seriesConst (Algebra.linearMap ℚ _)
  assoc_zero := Pi.single_eq_same _ _
  assoc_inv := by
    dsimp only
    simp only [fd_mul, fd_unit, QuantizationSanity.seriesTensor_const,
      QuantizationSanity.seriesComp_const]
    constructor <;> congr 1 <;> exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  comul_comul := by
    dsimp only
    simp only [fd_mul, fd_comul]
    rw [ser_comulH_coassoc]
    simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const,
      seriesTensor_const_left, seriesTensor_const_right, const_comp, comp_const]
    funext n
    refine LinearMap.ext fun x => ?_
    simp [m3_tmul, ← Algebra.TensorProduct.one_def]
  pentagon := by
    dsimp only
    simp only [fd_mul, fd_unit, fd_comul, id_tensor_ser, ser_tensor_id, ser_comp_unit,
      QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  assoc_counit := by
    simp only [fd_counit, fd_unit, QuantizationSanity.seriesTensor_const,
      QuantizationSanity.seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  exists_antipode := by
    refine ⟨ser antipodeH.toLinearMap, seriesConst (Algebra.linearMap ℚ U),
      seriesConst (Algebra.linearMap ℚ U), ?_⟩
    dsimp only
    simp only [fd_mul, fd_unit, fd_comul, fd_counit, mul_id_unit,
      QuantizationSanity.seriesComp_id_left]
    refine ⟨ser_antipodeH_mul, ser_comp_unit _, ser_antipodeH_left, ser_antipodeH_right,
      ?_, ?_, ser_antipodeH_zero_involutive.bijective⟩
    · simp only [ser_tensor_id, id_tensor_ser, mul_comp_ser, ser_comp_unit, seriesComp_const]
      congr 1
      exact LinearMap.ext_ring (by simp)
    · simp only [id_tensor_ser, mul_comp_ser, seriesTensor_ser, ser_comp_unit, seriesComp_const]
      congr 1
      exact LinearMap.ext_ring (by simp)

/-- The coproduct of `quasiHopfQUEAlgebra_prepWitness` is not cocommutative: `τ ∘ Δ ≠ Δ`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUEAlgebra_prepWitness_not_cocomm :
    seriesComp (seriesConst (TensorProduct.comm ℚ U U).toLinearMap)
      quasiHopfQUEAlgebra_prepWitness.comul ≠ quasiHopfQUEAlgebra_prepWitness.comul := by
  intro h
  rw [const_comp] at h
  have h1 : (TensorProduct.comm ℚ U U).toLinearMap ∘ₗ queAlgebra_prepWitness.comul 1 =
      queAlgebra_prepWitness.comul 1 := congr_fun h 1
  apply cobracket_prepWitness_yG.2
  simp only [QUEAlgebra.cobracket, h1, sub_self, LinearMap.zero_comp, LinearMap.zero_apply]

end QuantizationQH

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace QHAssoc

open PowerSeries PrepWitness
open Finset (antidiagonal)

section El

variable {V W : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]

/-- A sequence `a : ℕ → V` read as an element `Σ hⁿ aₙ` of `V⟦h⟧`, i.e. as the series of maps
`ℚ → V`, `r ↦ r • aₙ`. -/
def el (a : ℕ → V) : ℕ → ℚ →ₗ[ℚ] V := fun n => LinearMap.toSpanSingleton ℚ V (a n)

/-- An `h`-constant map applied to an element acts coefficientwise. -/
theorem const_comp_el (f : V →ₗ[ℚ] W) (a : ℕ → V) :
    seriesComp (seriesConst f) (el a) = el (fun n => f (a n)) := by
  rw [const_comp]
  funext n
  refine LinearMap.ext_ring ?_
  simp [el]

/-- The completed tensor product of two elements is their Cauchy product of pure tensors. -/
theorem tensor_el (a : ℕ → V) (b : ℕ → W) :
    seriesComp (seriesTensor (el a) (el b)) (seriesConst (lid ℚ ℚ).symm.toLinearMap) =
      el (fun n => ∑ p ∈ antidiagonal n, a p.1 ⊗ₜ b p.2) := by
  rw [comp_const]
  funext n
  refine LinearMap.ext_ring ?_
  simp [el, FormalLinearMap.seriesTensor]

/-- An `h`-constant element `g : ℚ → V` is the sequence `g 1, 0, 0, …`. -/
theorem seriesConst_eq_el (g : ℚ →ₗ[ℚ] V) :
    seriesConst g = el (fun n => if n = 0 then g 1 else 0) := by
  funext n
  refine LinearMap.ext_ring ?_
  rcases n with _ | n <;> simp [el, seriesConst]

/-- Elements with the same coefficients are equal. -/
theorem el_congr {a b : ℕ → V} (h : ∀ n, a n = b n) : el a = el b := by
  rw [funext h]

end El

section Exp

variable {V W : Type*} [CommRing V] [Algebra ℚ V] [CommRing W] [Algebra ℚ W]

/-- The power series `exp(h c) = Σ hⁿ cⁿ / n!`. -/
def E (c : V) : PowerSeries V := rescale c (exp V)

/-- An algebra map applied to the coefficients of `exp(h c)` gives those of `exp(h φ(c))`. -/
theorem coeff_E_map (φ : V →ₐ[ℚ] W) (c : V) (n : ℕ) :
    φ (coeff n (E c)) = coeff n (E (φ c)) := by
  simp only [E, coeff_rescale_exp, map_mul, map_pow, AlgHom.commutes]

/-- `exp(h c) exp(h d) = exp(h (c + d))` in a commutative algebra. -/
theorem E_add (c d : V) : E c * E d = E (c + d) := exp_mul_exp_eq_exp_add c d

/-- `exp(h · 0) = 1`. -/
theorem E_zero : E (0 : V) = 1 := rescale_zero_exp

/-- A function that agrees with an algebra map commutes with the coefficients of `exp(h c)`. -/
theorem coeff_E_fun (F : V → W) (A : V →ₐ[ℚ] W) (h : ∀ x, F x = A x) (c : V) (j : ℕ) :
    F (coeff j (E c)) = coeff j (E (F c)) := by
  rw [h, coeff_E_map, h]

end Exp

/-- A map that multiplies pure tensors multiplies after the middle shuffle `(13)(24)`. -/
theorem shuffle_mul {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : B ⊗[ℚ] B →ₗ[ℚ] B) (hf : ∀ x y, f (x ⊗ₜ y) = x * y) (X Y : A ⊗[ℚ] B) :
    (TensorProduct.map (LinearMap.mul' ℚ A) f ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ A B A B).toLinearMap) (X ⊗ₜ Y) = X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, add_mul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd, mul_add]
    | tmul c d => simp [hf, Algebra.TensorProduct.tmul_mul_tmul]

local notation "U" => UniversalEnvelopingAlgebra ℚ G
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G →ₗ⁅ℚ⁆ U)

/-- The product of `A^{⊗̂2}` is that of `U ⊗ U`. -/
theorem m2_mul (x y : U ⊗[ℚ] U) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (LinearMap.mul' ℚ U) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) (x ⊗ₜ y) = x * y :=
  shuffle_mul _ (fun _ _ => LinearMap.mul'_apply) x y

/-- The product of `A^{⊗̂3}` is that of `U ⊗ (U ⊗ U)`. -/
theorem m3_mul (x y : U ⊗[ℚ] (U ⊗[ℚ] U)) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (LinearMap.mul' ℚ U) ∘ₗ (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U)).toLinearMap)
      (x ⊗ₜ y) = x * y :=
  shuffle_mul _ m2_mul x y

/-- The product of `A^{⊗̂4}` is that of `U ⊗ (U ⊗ (U ⊗ U))`. -/
theorem m4_mul (x y : U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U))) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (TensorProduct.map (LinearMap.mul' ℚ U) (LinearMap.mul' ℚ U) ∘ₗ
        (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U)).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] (U ⊗[ℚ] U)) U
        (U ⊗[ℚ] (U ⊗[ℚ] U))).toLinearMap) (x ⊗ₜ y) = x * y :=
  shuffle_mul _ m3_mul x y

/-- The antipode of `U(ℚ²)` is `-1` on generators. -/
theorem antipode_ιU (v : G) : HopfAlgebra.antipode ℚ (ιU v) = -ιU v := by
  change UniversalEnvelopingAlgebra.antipode ℚ G _ = _
  simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]

/-- The antipode of the commutative algebra `U(ℚ²)`, as an algebra map. -/
def SA : U →ₐ[ℚ] U :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode ℚ) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm])

/-- `SA` is the antipode. -/
theorem SA_apply (a : U) : SA a = HopfAlgebra.antipode ℚ a := rfl

/-- The antipode of `U(ℚ²)` is an involution. -/
theorem antipode_involutive : Function.Involutive (HopfAlgebra.antipode ℚ : U →ₗ[ℚ] U) := by
  have h : SA.comp SA = AlgHom.id ℚ U :=
    hom_ext2 (by simp only [AlgHom.comp_apply, SA_apply, antipode_ιU, map_neg, neg_neg,
      AlgHom.id_apply]) (by simp only [AlgHom.comp_apply, SA_apply, antipode_ιU, map_neg,
      neg_neg, AlgHom.id_apply])
  intro a
  simpa [SA_apply] using congr($h a)

/-- The exponent `φ = x ⊗ x ⊗ y - y ⊗ x ⊗ x ∈ U ⊗ (U ⊗ U)` of the associator. -/
def phi : U ⊗[ℚ] (U ⊗[ℚ] U) := ιU xG ⊗ₜ (ιU xG ⊗ₜ ιU yG) - ιU yG ⊗ₜ (ιU xG ⊗ₜ ιU xG)

/-- The undeformed QUE algebra `U(ℚ²)⟦h⟧`: `μ, η, Δ, ε` those of `U(ℚ²)`. -/
def undeformed : QUEAlgebra ℚ G :=
  (exists_que_const ℚ G).choose

/-- The structure maps of `undeformed` are those of `U(ℚ²)`, constant in `h`. -/
theorem undeformed_spec : undeformed.mul = seriesConst (LinearMap.mul' ℚ U) ∧
    undeformed.unit = seriesConst (Algebra.linearMap ℚ U) ∧
    undeformed.comul = seriesConst Coalgebra.comul ∧
    undeformed.counit = seriesConst Coalgebra.counit :=
  (exists_que_const ℚ G).choose_spec

/-- The unit of `U(ℚ²)⟦h⟧`, as the element `1`. -/
theorem unit_eq_el :
    seriesConst (Algebra.linearMap ℚ U) = el (fun n => coeff n (1 : PowerSeries U)) := by
  rw [seriesConst_eq_el]
  refine el_congr fun n => ?_
  rw [coeff_one]
  simp

/-- `1 ⊗ exp(h c) = exp(h (1 ⊗ c))`, coefficientwise. -/
theorem sum_one_left (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 (1 : PowerSeries U) ⊗ₜ[ℚ] coeff p.2 (E c) =
      coeff n (E ((1 : U) ⊗ₜ[ℚ] c)) := by
  rw [sum_ad_left n (fun i j => coeff i (1 : PowerSeries U) ⊗ₜ[ℚ] coeff j (E c))
    (fun i j hi => by simp [coeff_one, hi])]
  simp only [coeff_zero_eq_constantCoeff, map_one]
  exact coeff_E_fun (fun x => (1 : U) ⊗ₜ[ℚ] x) Algebra.TensorProduct.includeRight
    (fun x => (Algebra.TensorProduct.includeRight_apply x).symm) c n

/-- `exp(h c) ⊗ 1 = exp(h (c ⊗ 1))`, coefficientwise. -/
theorem sum_one_right (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 (E c) ⊗ₜ[ℚ] coeff p.2 (1 : PowerSeries U) =
      coeff n (E (c ⊗ₜ[ℚ] (1 : U))) := by
  rw [sum_ad_right n (fun i j => coeff i (E c) ⊗ₜ[ℚ] coeff j (1 : PowerSeries U))
    (fun i j hj => by simp [coeff_one, hj])]
  simp only [coeff_zero_eq_constantCoeff, map_one]
  exact coeff_E_fun (fun x => x ⊗ₜ[ℚ] (1 : U)) Algebra.TensorProduct.includeLeft
    (fun x => (Algebra.TensorProduct.includeLeft_apply x).symm) c n

/-- `(id ⊗ id ⊗ Δ)` commutes with the coefficients of `exp(h c)`. -/
theorem F1_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul)
      (coeff j (E c)) = coeff j (E (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id Coalgebra.comul) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (AlgHom.id ℚ U)
    (Algebra.TensorProduct.map (AlgHom.id ℚ U) (Bialgebra.comulAlgHom ℚ U))) ?_ c j
  have h : (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] _) = (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (AlgHom.id ℚ U) (Bialgebra.comulAlgHom ℚ U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `(Δ ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem F2_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map Coalgebra.comul LinearMap.id (coeff j (E c)) =
      coeff j (E (TensorProduct.map Coalgebra.comul LinearMap.id c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U)
    (AlgHom.id ℚ (U ⊗[ℚ] U))) ?_ c j
  have h : (TensorProduct.map Coalgebra.comul LinearMap.id :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] (U ⊗[ℚ] U)) =
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U)
        (AlgHom.id ℚ (U ⊗[ℚ] U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- The associativity map commutes with the coefficients of `exp(h c)`. -/
theorem F3_E (c : (U ⊗[ℚ] U) ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.assoc ℚ U U (U ⊗[ℚ] U) (coeff j (E c)) =
      coeff j (E (TensorProduct.assoc ℚ U U (U ⊗[ℚ] U) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U (U ⊗[ℚ] U)).toAlgHom ?_ c j
  intro x; rfl

/-- `(id ⊗ Δ ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem F4_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id)
      (coeff j (E c)) = coeff j (E (TensorProduct.map LinearMap.id
        (TensorProduct.map Coalgebra.comul LinearMap.id) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (AlgHom.id ℚ U)
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U) (AlgHom.id ℚ U))) ?_ c j
  have h : (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] _) = (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U) (AlgHom.id ℚ U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `id ⊗ assoc` commutes with the coefficients of `exp(h c)`. -/
theorem F5_E (c : U ⊗[ℚ] ((U ⊗[ℚ] U) ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U) (coeff j (E c)) =
      coeff j (E (TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.congr AlgEquiv.refl
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U)).toAlgHom ?_ c j
  have h : ((TensorProduct.congr (LinearEquiv.refl ℚ U)
      (TensorProduct.assoc ℚ U U U)).toLinearMap : U ⊗[ℚ] ((U ⊗[ℚ] U) ⊗[ℚ] U) →ₗ[ℚ] _) =
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U)).toAlgHom.toLinearMap := by
    ext a b c d; simp
  exact fun x => LinearMap.congr_fun h x

/-- The reassociation `(U ⊗ (U ⊗ U)) ⊗ U ≃ U ⊗ (U ⊗ (U ⊗ U))` commutes with the coefficients of
`exp(h c)`. -/
theorem F6_E (c : (U ⊗[ℚ] (U ⊗[ℚ] U)) ⊗[ℚ] U) (j : ℕ) :
    (TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)) (coeff j (E c)) =
      coeff j (E ((TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)) c)) := by
  refine coeff_E_fun _ ((Algebra.TensorProduct.assoc ℚ ℚ ℚ U (U ⊗[ℚ] U) U).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U))).toAlgHom ?_ c j
  have h : ((TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)).toLinearMap :
      (U ⊗[ℚ] (U ⊗[ℚ] U)) ⊗[ℚ] U →ₗ[ℚ] _) =
      ((Algebra.TensorProduct.assoc ℚ ℚ ℚ U (U ⊗[ℚ] U) U).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl
          (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U))).toAlgHom.toLinearMap := by
    ext a b c d; simp
  exact fun x => LinearMap.congr_fun h x

/-- `(id ⊗ ε ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem G1_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id)
        (coeff j (E c))) = coeff j (E (TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id) c))) := by
  refine coeff_E_fun (fun x => TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id) x))
    ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.lid ℚ U)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U) (AlgHom.id ℚ U)))) ?_ c j
  have h : ((TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)).toLinearMap ∘ₗ
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id)) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U ⊗[ℚ] U) =
      ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.lid ℚ U)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U)
          (AlgHom.id ℚ U)))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `X¹ ⊗ X² ⊗ X³ ↦ X¹ S(X²) X³` commutes with the coefficients of `exp(h c)`. -/
theorem H5_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) (coeff j (E c))) =
    coeff j (E (LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) c))) := by
  refine coeff_E_fun (fun x => LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) x))
    ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U)
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA (AlgHom.id ℚ U)))))
    ?_ c j
  have h : (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U) =
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U)
      ((Algebra.TensorProduct.lmul' ℚ).comp
        (Algebra.TensorProduct.map SA (AlgHom.id ℚ U))))).toLinearMap := by
    ext a b c; simp [SA_apply]
  exact fun x => LinearMap.congr_fun h x

/-- `X̄¹ ⊗ X̄² ⊗ X̄³ ↦ S(X̄¹) X̄² S(X̄³)` commutes with the coefficients of `exp(h c)`. -/
theorem H6_E (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ) (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) (coeff j (E c))) =
    coeff j (E (LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) c))) := by
  refine coeff_E_fun (fun x => LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) x))
    ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U) SA))))
    ?_ c j
  have h : (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U) =
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA
      ((Algebra.TensorProduct.lmul' ℚ).comp
        (Algebra.TensorProduct.map (AlgHom.id ℚ U) SA)))).toLinearMap := by
    ext a b c; simp [SA_apply]
  exact fun x => LinearMap.congr_fun h x

/-- Degenerate witness (`Φ ≠ 1`, but a twist of `Φ = 1`): the quasi-Hopf QUE algebra
`U(ℚ²)⟦h⟧` (`g = ℚ²` abelian with basis `x, y`) with the usual product, unit, coproduct and
counit, the associator `Φ = exp(h (x ⊗ x ⊗ y - y ⊗ x ⊗ x))`,
`Φ⁻¹ = exp(-h (x ⊗ x ⊗ y - y ⊗ x ⊗ x))`, and the antipode `(S, 1, 1)` with `S` the antipode of
`U(ℚ²)`. This is not the model of the source: here there is no `t`, no `R`, and `Φ` is not a
Drinfeld associator; only `μ`, `Δ`, `ε`, `S` are as there. For the source's model, which uses
`t`, `R` and a Drinfeld associator, see Etingof–Gelaki–Nikshych–Ostrik, Tensor categories,
§8.27.7, printed p. 268, pdf p. 285; for the definition, see §5.16.1, printed p. 117,
pdf p. 134. `Φ ≢ 1 (mod h²)`: `quasiHopfQUE_assoc_assoc_one`.
`U(ℚ²)` is commutative, so `comul_comul` holds for every `Φ`. Up to sign
`φ = d(½(x² ⊗ y + y ⊗ x²))`, so the term is a twist of the undeformed `Φ = 1` model (not proved here); `∧³ℚ² = 0`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def quasiHopfQUE_assoc : QuasiHopfQUEAlgebra ℚ G where
  __ := undeformed
  assoc := el (fun n => coeff n (E phi))
  assocInv := el (fun n => coeff n (E (-phi)))
  assoc_zero := by
    refine LinearMap.ext_ring ?_
    simp only [el, E, LinearMap.toSpanSingleton_apply_one, coeff_zero_eq_constantCoeff_apply,
      Algebra.linearMap_apply, map_one]
    exact constantCoeff_rescale_exp phi
  assoc_inv := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hu]
    simp only [seriesTensor_const, seriesComp_const, tensor_el, const_comp_el]
    rw [seriesConst_eq_el]
    constructor <;> refine el_congr fun n => ?_ <;>
      simp only [map_sum, m3_mul, ← coeff_mul, E_add, neg_add_cancel, add_neg_cancel, E_zero,
        coeff_one] <;> split_ifs <;> simp [Algebra.TensorProduct.one_def]
  comul_comul := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hc]
    simp only [seriesTensor_const, seriesComp_const, QuantizationQH.seriesTensor_const_left,
      QuantizationQH.seriesTensor_const_right, const_comp, comp_const]
    funext n
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
    rw [QuantizationQH.m3_tmul, QuantizationQH.m3_tmul, mul_comm]
    congr 1
    exact (Coalgebra.coassoc_apply a).symm
  pentagon := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hu, hc, unit_eq_el]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el, tensor_el]
    refine el_congr fun n => ?_
    simp only [map_sum, m4_mul, F1_E, F2_E, F3_E, F4_E, F5_E, F6_E, LinearEquiv.coe_coe,
      sum_one_left, sum_one_right, ← coeff_mul, E_add]
    congr 2
    simp only [phi, map_sub, map_add, TensorProduct.map_tmul, LinearMap.id_apply, comul_ι,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.assoc_tmul, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    abel
  assoc_counit := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    rw [he, hu]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el]
    rw [seriesConst_eq_el]
    refine el_congr fun n => ?_
    simp only [LinearEquiv.coe_coe, G1_E]
    have h0 : ∀ c : U ⊗[ℚ] U, c = 0 → coeff n (E c) = if n = 0 then
        (TensorProduct.map (Algebra.linearMap ℚ U) (Algebra.linearMap ℚ U) ∘ₗ
          (lid ℚ ℚ).symm.toLinearMap) 1 else 0 := by
      rintro c rfl
      rw [E_zero, coeff_one]
      simp [Algebra.TensorProduct.one_def]
    apply h0
    simp only [phi, map_sub, TensorProduct.map_tmul, LinearMap.id_apply, counit_ι,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, sub_self]
  exists_antipode := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    refine ⟨seriesConst (HopfAlgebra.antipode ℚ), seriesConst (Algebra.linearMap ℚ U),
      seriesConst (Algebra.linearMap ℚ U), ?_⟩
    dsimp only
    rw [hm, hu, hc, he]
    simp only [QuantizationQH.mul_id_unit, seriesComp_id_left]
    have h0 : ∀ (n : ℕ) (c : U), c = 0 → coeff n (E c) = if n = 0 then
        (Algebra.linearMap ℚ U) 1 else 0 := by
      rintro n c rfl
      rw [E_zero, coeff_one]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
    · simp only [seriesComp_const]
      congr 1
      exact LinearMap.ext_ring (by simp)
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact HopfAlgebra.mul_antipode_rTensor_comul
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact HopfAlgebra.mul_antipode_lTensor_comul
    · simp only [seriesTensor_const, seriesComp_const, const_comp_el]
      rw [seriesConst_eq_el]
      refine el_congr fun n => ?_
      simp only [H5_E]
      apply h0
      simp only [phi, map_sub, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.mul'_apply, antipode_ιU]
      ring
    · simp only [seriesTensor_const, seriesComp_const, const_comp_el]
      rw [seriesConst_eq_el]
      refine el_congr fun n => ?_
      simp only [H6_E]
      apply h0
      simp only [phi, map_neg, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.mul'_apply, antipode_ιU]
      ring
    · simpa [seriesConst] using antipode_involutive.bijective

/-- Identification of `quasiHopfQUE_assoc`: `μ, η, Δ, ε` are those of `U(ℚ²)` (constant in `h`),
and the `n`-th coefficients of `Φ` and `Φ⁻¹` are those of `exp(± h φ)`,
`φ = x ⊗ x ⊗ y - y ⊗ x ⊗ x`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc_spec :
    quasiHopfQUE_assoc.mul = seriesConst (LinearMap.mul' ℚ U) ∧
    quasiHopfQUE_assoc.unit = seriesConst (Algebra.linearMap ℚ U) ∧
    quasiHopfQUE_assoc.comul = seriesConst Coalgebra.comul ∧
    quasiHopfQUE_assoc.counit = seriesConst Coalgebra.counit ∧
    (∀ n, quasiHopfQUE_assoc.assoc n 1 = coeff n (E phi)) ∧
    ∀ n, quasiHopfQUE_assoc.assocInv n 1 = coeff n (E (-phi)) := by
  obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
  exact ⟨hm, hu, hc, he, fun n => by simp [quasiHopfQUE_assoc, el],
    fun n => by simp [quasiHopfQUE_assoc, el]⟩

/-- The linear functional `a ⊗ b ⊗ c ↦ a(1, 0) b(1, 0) c(0, 1)` on `U ⊗ (U ⊗ U)` (evaluation of
polynomials in `x, y`). -/
def ev3 : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evU 1 0).toLinearMap
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evU 1 0).toLinearMap (evU 0 1).toLinearMap)

/-- `ev3 φ = 1`. -/
theorem ev3_phi : ev3 phi = 1 := by
  simp only [ev3, phi, map_sub, LinearMap.comp_apply, TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, evU_x, evU_y, LinearMap.mul'_apply]
  norm_num

/-- `φ = x ⊗ x ⊗ y - y ⊗ x ⊗ x` is not zero. -/
theorem phi_ne_zero : phi ≠ 0 := fun h => by
  have h1 := ev3_phi
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The coefficient of `h` in the associator of `quasiHopfQUE_assoc` is `φ`, which is non-zero:
`Φ ≢ 1 (mod h²)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc_assoc_one :
    quasiHopfQUE_assoc.assoc 1 1 = phi ∧ quasiHopfQUE_assoc.assoc 1 1 ≠ 0 := by
  have h : quasiHopfQUE_assoc.assoc 1 1 = phi := by
    rw [quasiHopfQUE_assoc_spec.2.2.2.2.1]
    simp [E, ← Algebra.TensorProduct.one_def]
  exact ⟨h, h ▸ phi_ne_zero⟩

/-- A quasi-Hopf QUE algebra on `U(ℚ²)⟦h⟧` with the multiplication, unit and comultiplication of
`U(ℚ²)` whose associator has `φ = x ⊗ x ⊗ y - y ⊗ x ⊗ x` as its term of index `1`. -/
theorem exists_quasiHopfQUE_assoc_one_eq_phi :
    ∃ A : QuasiHopfQUEAlgebra ℚ G, A.mul = seriesConst (LinearMap.mul' ℚ U) ∧
      A.unit = seriesConst (Algebra.linearMap ℚ U) ∧ A.comul = seriesConst Coalgebra.comul ∧
      A.assoc 1 1 = phi :=
  ⟨quasiHopfQUE_assoc, quasiHopfQUE_assoc_spec.1, quasiHopfQUE_assoc_spec.2.1,
    quasiHopfQUE_assoc_spec.2.2.1, quasiHopfQUE_assoc_assoc_one.1⟩

/-- Separation from the degenerate terms: the associator of `quasiHopfQUE_assoc` is not
the trivial associator `Φ = 1 ⊗ 1 ⊗ 1` of `QuantizationQH.quasiHopfQUEAlgebra_prepWitness` (the
two conjuncts are one statement: that associator is `seriesConst (Algebra.linearMap ℚ _)` by
definition).
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc_ne_degenerate :
    quasiHopfQUE_assoc.assoc ≠ seriesConst (Algebra.linearMap ℚ _) ∧
    quasiHopfQUE_assoc.assoc ≠ QuantizationQH.quasiHopfQUEAlgebra_prepWitness.assoc := by
  have h : quasiHopfQUE_assoc.assoc ≠ seriesConst (Algebra.linearMap ℚ _) := fun h0 => by
    have h1 := congr($h0 1 1)
    rw [quasiHopfQUE_assoc_assoc_one.1] at h1
    exact phi_ne_zero (by simpa [seriesConst] using h1)
  exact ⟨h, h⟩

/-- A remark of the source after Def. 5.12.5, at the term (not a first theorem: the first
conjunct is `Coalgebra.coassoc` of `U(ℚ²)`, the second is `quasiHopfQUE_assoc_ne_degenerate.1`):
a quasi-Hopf algebra can have a coassociative coproduct and still have `Φ ≠ 1`. At
`quasiHopfQUE_assoc` the coproduct is coassociative and the associator is not `1`
(Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.12, Def. 5.12.5 and its footnote 2,
printed p. 111, pdf p. 128).
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc_coassoc :
    seriesComp (seriesConst (TensorProduct.assoc ℚ U U U).toLinearMap)
      (seriesComp (seriesTensor quasiHopfQUE_assoc.comul (seriesConst LinearMap.id))
        quasiHopfQUE_assoc.comul) =
      seriesComp (seriesTensor (seriesConst LinearMap.id) quasiHopfQUE_assoc.comul)
        quasiHopfQUE_assoc.comul ∧
    quasiHopfQUE_assoc.assoc ≠ seriesConst (Algebra.linearMap ℚ _) := by
  refine ⟨?_, quasiHopfQUE_assoc_ne_degenerate.1⟩
  rw [quasiHopfQUE_assoc_spec.2.2.1]
  simp only [seriesTensor_const, seriesComp_const]
  congr 1
  exact Coalgebra.coassoc

section El

variable {V W : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]

/-- A series of maps applied to an element: the Cauchy product of the values. -/
theorem comp_el (H : ℕ → V →ₗ[ℚ] W) (a : ℕ → V) :
    seriesComp H (el a) = el (fun n => ∑ p ∈ antidiagonal n, H p.1 (a p.2)) := by
  funext n
  refine LinearMap.ext_ring ?_
  simp [el, FormalLinearMap.seriesComp]

/-- Every series of maps `ℚ → V` is the element with its values at `1` as coefficients. -/
theorem eq_el (α : ℕ → ℚ →ₗ[ℚ] V) : α = el (fun n => α n 1) := by
  funext n
  refine LinearMap.ext_ring ?_
  simp [el]

end El

/-- Right multiplication by an element `Σ hⁿ bₙ` of `U(ℚ²)⟦h⟧`, for the multiplication of
`U(ℚ²)`: its coefficients are the right multiplications by the `bₙ`. -/
theorem mulRight_el (b : ℕ → U) :
    seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesComp
      (seriesTensor (seriesConst LinearMap.id) (el b))
      (seriesConst (rid ℚ U).symm.toLinearMap)) = fun n => LinearMap.mulRight ℚ (b n) := by
  rw [QuantizationQH.seriesTensor_const_left, comp_const, const_comp]
  funext n
  refine LinearMap.ext fun a => ?_
  simp [el]

/-- The exponent `ψ = x ⊗ y ⊗ y ∈ U ⊗ (U ⊗ U)` of the associator. -/
def psi : U ⊗[ℚ] (U ⊗[ℚ] U) := ιU xG ⊗ₜ (ιU yG ⊗ₜ ιU yG)

/-- The element `χ = x y² ∈ U`. -/
def chi : U := ιU xG * ιU yG * ιU yG

/-- In the commutative algebra `U(ℚ²)`, a right multiplication in the first factor comes out of
`X¹ ⊗ Y ↦ X¹ T(Y)`. -/
theorem mul_map_mulRight {M : Type*} [AddCommGroup M] [Module ℚ M] (b : U) (T : M →ₗ[ℚ] U)
    (X : U ⊗[ℚ] M) :
    LinearMap.mul' ℚ U (TensorProduct.map (LinearMap.mulRight ℚ b) T X) =
      b * LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id T X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc, mul_add]
  | tmul a Y =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulRight_apply,
      LinearMap.id_apply]
    ring

/-- In the commutative algebra `U(ℚ²)`, a right multiplication in the second factor comes out of
`X¹ ⊗ X² ⊗ X³ ↦ S(X¹) X² S(X³)`. -/
theorem mul_map_mul_map_mulRight (b : U) (X : U ⊗[ℚ] (U ⊗[ℚ] U)) :
    LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ) (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (LinearMap.mulRight ℚ b) (HopfAlgebra.antipode ℚ)) X) =
      b * LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ) (LinearMap.mul' ℚ U ∘ₗ
        TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc, mul_add]
  | tmul a Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd =>
      simp only [TensorProduct.tmul_add, map_add, mul_add] at hc hd ⊢
      rw [hc, hd]
    | tmul c d =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulRight_apply,
        LinearMap.id_apply, LinearMap.comp_apply]
      ring

/-- The triple `(S, 1, exp(h x y²))`, with `S` the antipode of `U(ℚ²)`, is an antipode for the
structure maps of `U(ℚ²)` and the associator `Φ = exp(h x ⊗ y ⊗ y)`, `Φ⁻¹ = exp(-h x ⊗ y ⊗ y)`:
here `∑ X¹ β S(X²) α X³ = exp(h x y²) exp(-h x y²) = 1`. -/
theorem isAntipode_undeformed_tmul :
    IsAntipode undeformed.mul undeformed.unit undeformed.comul undeformed.counit
      (el fun n => coeff n (E psi)) (el fun n => coeff n (E (-psi)))
      (seriesConst (HopfAlgebra.antipode ℚ)) (seriesConst (Algebra.linearMap ℚ U))
      (el fun n => coeff n (E chi)) := by
  obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
  unfold IsAntipode IsAntipodeTriple
  dsimp only
  rw [hm, hu, hc, he]
  simp only [QuantizationQH.mul_id_unit, seriesComp_id_left, mulRight_el]
  have h0 : ∀ (n : ℕ) (c : U), c = 0 → coeff n (E c) = if n = 0 then
      (Algebra.linearMap ℚ U) 1 else 0 := by
    rintro n c rfl
    rw [E_zero, coeff_one]
    simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [seriesTensor_const, seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
  · simp only [seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp)
  · simp only [seriesTensor_const, seriesComp_const]
    congr 1
    exact HopfAlgebra.mul_antipode_rTensor_comul
  · rw [QuantizationQH.seriesTensor_const_right, comp_const, const_comp, comp_const]
    funext n
    refine LinearMap.ext fun a => ?_
    have h := LinearMap.congr_fun (HopfAlgebra.mul_antipode_lTensor_comul (R := ℚ) (A := U)) a
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.lTensor] at h
    simp only [LinearMap.comp_apply, el, LinearMap.toSpanSingleton_apply, mul_map_mulRight, h,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  · have e1 : seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesTensor
        (seriesConst (HopfAlgebra.antipode ℚ : U →ₗ[ℚ] U)) (seriesConst LinearMap.id)) =
        seriesConst (LinearMap.mul' ℚ U ∘ₗ
          TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) := by
      rw [seriesTensor_const, seriesComp_const]
    rw [e1, QuantizationQH.seriesTensor_const_right, comp_el, const_comp_el, seriesConst_eq_el]
    refine el_congr fun n => ?_
    simp only [map_sum, mul_map_mulRight, H5_E, ← coeff_mul, E_add]
    apply h0
    simp only [psi, chi, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.mul'_apply, antipode_ιU]
    ring
  · have e1 : seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesTensor
        (fun n => LinearMap.mulRight ℚ (coeff n (E chi)))
        (seriesConst (HopfAlgebra.antipode ℚ : U →ₗ[ℚ] U))) =
        fun n => LinearMap.mul' ℚ U ∘ₗ TensorProduct.map
          (LinearMap.mulRight ℚ (coeff n (E chi))) (HopfAlgebra.antipode ℚ) := by
      rw [QuantizationQH.seriesTensor_const_right, const_comp]
    rw [e1, QuantizationQH.seriesTensor_const_left, comp_el, const_comp_el, seriesConst_eq_el]
    refine el_congr fun n => ?_
    simp only [map_sum, mul_map_mul_map_mulRight, H6_E, ← coeff_mul, E_add]
    apply h0
    simp only [psi, chi, map_neg, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, LinearMap.mul'_apply, antipode_ιU]
    ring
  · simpa [seriesConst] using antipode_involutive.bijective


/-- The quasi-Hopf QUE algebra `U(ℚ²)⟦h⟧` (`g = ℚ²` abelian with basis `x, y`) with the
multiplication, unit, comultiplication and counit of `U(ℚ²)`, the associator
`Φ = exp(h x ⊗ y ⊗ y)`, `Φ⁻¹ = exp(-h x ⊗ y ⊗ y)`, and the antipode `(S, 1, exp(h x y²))` with
`S` the antipode of `U(ℚ²)`: here `X¹ β S(X²) α X³ = exp(h x y²) exp(-h x y²) = 1`. -/
def quasiHopfQUE_tmul : QuasiHopfQUEAlgebra ℚ G where
  __ := undeformed
  assoc := el (fun n => coeff n (E psi))
  assocInv := el (fun n => coeff n (E (-psi)))
  assoc_zero := by
    refine LinearMap.ext_ring ?_
    simp only [el, E, LinearMap.toSpanSingleton_apply_one, coeff_zero_eq_constantCoeff_apply,
      Algebra.linearMap_apply, map_one]
    exact constantCoeff_rescale_exp psi
  assoc_inv := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hu]
    simp only [seriesTensor_const, seriesComp_const, tensor_el, const_comp_el]
    rw [seriesConst_eq_el]
    constructor <;> refine el_congr fun n => ?_ <;>
      simp only [map_sum, m3_mul, ← coeff_mul, E_add, neg_add_cancel, add_neg_cancel, E_zero,
        coeff_one] <;> split_ifs <;> simp [Algebra.TensorProduct.one_def]
  comul_comul := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hc]
    simp only [seriesTensor_const, seriesComp_const, QuantizationQH.seriesTensor_const_left,
      QuantizationQH.seriesTensor_const_right, const_comp, comp_const]
    funext n
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
    rw [QuantizationQH.m3_tmul, QuantizationQH.m3_tmul, mul_comm]
    congr 1
    exact (Coalgebra.coassoc_apply a).symm
  pentagon := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    dsimp only
    rw [hm, hu, hc, unit_eq_el]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el, tensor_el]
    refine el_congr fun n => ?_
    simp only [map_sum, m4_mul, F1_E, F2_E, F3_E, F4_E, F5_E, F6_E, LinearEquiv.coe_coe,
      sum_one_left, sum_one_right, ← coeff_mul, E_add]
    congr 2
    simp only [psi, map_add, TensorProduct.map_tmul, LinearMap.id_apply, comul_ι,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.assoc_tmul,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    abel
  assoc_counit := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
    rw [he, hu]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el]
    rw [seriesConst_eq_el]
    refine el_congr fun n => ?_
    simp only [LinearEquiv.coe_coe, G1_E]
    have h0 : ∀ c : U ⊗[ℚ] U, c = 0 → coeff n (E c) = if n = 0 then
        (TensorProduct.map (Algebra.linearMap ℚ U) (Algebra.linearMap ℚ U) ∘ₗ
          (lid ℚ ℚ).symm.toLinearMap) 1 else 0 := by
      rintro c rfl
      rw [E_zero, coeff_one]
      simp [Algebra.TensorProduct.one_def]
    apply h0
    simp only [psi, TensorProduct.map_tmul, LinearMap.id_apply, counit_ι,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  exists_antipode := by
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := isAntipode_undeformed_tmul
    exact ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7⟩


/-- The quasi-Hopf QUE algebra `quasiHopfQUE_tmul` has the multiplication, unit, comultiplication
and counit of `U(ℚ²)`, constant in `h`, and `x ⊗ y ⊗ y` as the term of index `1` of its
associator. -/
theorem quasiHopfQUE_tmul_spec :
    quasiHopfQUE_tmul.mul = seriesConst (LinearMap.mul' ℚ U) ∧
    quasiHopfQUE_tmul.unit = seriesConst (Algebra.linearMap ℚ U) ∧
    quasiHopfQUE_tmul.comul = seriesConst Coalgebra.comul ∧
    quasiHopfQUE_tmul.counit = seriesConst Coalgebra.counit ∧
    quasiHopfQUE_tmul.assoc 1 1 = ιU xG ⊗ₜ (ιU yG ⊗ₜ ιU yG) := by
  obtain ⟨hm, hu, hc, he⟩ := undeformed_spec
  refine ⟨hm, hu, hc, he, ?_⟩
  have h : quasiHopfQUE_tmul.assoc 1 1 = coeff 1 (E psi) := by simp [quasiHopfQUE_tmul, el]
  rw [h, E, coeff_rescale_exp]
  simp [psi]

/-- A quasi-Hopf QUE algebra on `U(ℚ²)⟦h⟧` with the multiplication, unit and comultiplication of
`U(ℚ²)` whose associator has `x ⊗ y ⊗ y` as its term of index `1`. -/
theorem exists_quasiHopfQUE_assoc_one_eq_tmul :
    ∃ A : QuasiHopfQUEAlgebra ℚ G, A.mul = seriesConst (LinearMap.mul' ℚ U) ∧
      A.unit = seriesConst (Algebra.linearMap ℚ U) ∧ A.comul = seriesConst Coalgebra.comul ∧
      A.assoc 1 1 = ιU xG ⊗ₜ (ιU yG ⊗ₜ ιU yG) :=
  ⟨quasiHopfQUE_tmul, quasiHopfQUE_tmul_spec.1, quasiHopfQUE_tmul_spec.2.1,
    quasiHopfQUE_tmul_spec.2.2.1, quasiHopfQUE_tmul_spec.2.2.2.2⟩

/-- The antipode `(S, 1, exp(h x y²))` of `quasiHopfQUE_tmul`, with `S` the antipode of `U(ℚ²)`:
its `β` has `x y²` as its term of index `1`. -/
theorem isAntipode_quasiHopfQUE_tmul :
    IsAntipode quasiHopfQUE_tmul.mul quasiHopfQUE_tmul.unit quasiHopfQUE_tmul.comul
      quasiHopfQUE_tmul.counit quasiHopfQUE_tmul.assoc quasiHopfQUE_tmul.assocInv
      (seriesConst (HopfAlgebra.antipode ℚ)) quasiHopfQUE_tmul.unit
      (el fun n => coeff n (E (ιU xG * ιU yG * ιU yG))) := by
  have h := isAntipode_undeformed_tmul
  rw [← undeformed_spec.2.1] at h
  exact h

/-- `x y²` is not zero in `U(ℚ²)`. -/
theorem ι_mul_ι_mul_ι_ne_zero : ιU xG * ιU yG * ιU yG ≠ 0 := fun h => by
  have h1 := congrArg (evU 1 1) h
  simp only [map_mul, evU_x, evU_y, map_zero] at h1
  norm_num at h1

/-- The identity `∑ X¹ β S(X²) α X³ = 1` in `h`-degree one, for the associator with `x ⊗ y ⊗ y` as
its term of index `1` on the undeformed `U(ℚ²)⟦h⟧`: every antipode `(S, α, β)` has
`α β = 1 + h x y² + …`. So `α` and `β` are placed as in `∑ X¹ β S(X²) α X³ = 1`, with the
antipode applied to the middle factor of `Φ`: without `S` there, the term `x y²` would change
its sign. -/
theorem IsAntipode.coeff_one_mul {A : QuasiHopfQUEAlgebra ℚ G}
    (hm : A.mul = seriesConst (LinearMap.mul' ℚ U))
    (hu : A.unit = seriesConst (Algebra.linearMap ℚ U))
    (hc : A.comul = seriesConst Coalgebra.comul)
    (hΦ : A.assoc 1 1 = ιU xG ⊗ₜ (ιU yG ⊗ₜ ιU yG))
    {S : ℕ → U →ₗ[ℚ] U} {α β : ℕ → ℚ →ₗ[ℚ] U}
    (h : IsAntipode A.mul A.unit A.comul A.counit A.assoc A.assocInv S α β) :
    α 0 1 * β 1 1 + α 1 1 * β 0 1 = ιU xG * ιU yG * ιU yG := by
  have h50 := IsAntipode.coeff_zero_mul h
  obtain ⟨⟨-, h2, h3, -, h5, -⟩, -⟩ := h
  have h0 : A.assoc 0 1 = 1 := by rw [A.assoc_zero, Algebra.linearMap_apply, map_one]
  have hS0 := LinearMap.congr_fun (congrFun h2 0) (1 : ℚ)
  have hS1 := LinearMap.congr_fun (congrFun h2 1) (1 : ℚ)
  have h3' := LinearMap.congr_fun (congrFun h3 0) (ιU yG)
  have h51 := LinearMap.congr_fun (congrFun h5 1) (1 : ℚ)
  simp [FormalLinearMap.seriesComp, seriesConst, Finset.Nat.antidiagonal_succ, hu] at hS0 hS1
  simp [-UniversalEnvelopingAlgebra.ι_apply, FormalLinearMap.seriesComp,
    FormalLinearMap.seriesTensor, seriesConst, hm, hc,
    (show A.counit 0 = Coalgebra.counit from A.counit_zero), hS0] at h3'
  simp [-UniversalEnvelopingAlgebra.ι_apply, FormalLinearMap.seriesComp,
    FormalLinearMap.seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, hm, hu, h0, hΦ, hS0,
    hS1, Algebra.TensorProduct.one_def] at h51
  linear_combination h51 - ιU xG * β 0 1 * ιU yG * h3' + ιU xG * ιU yG * ιU yG * h50

/-- The need for `α` and `β`: the associator with `x ⊗ y ⊗ y` as its term of index `1` on the
undeformed `U(ℚ²)⟦h⟧` has no antipode of the form `(S, 1, 1)`. -/
theorem not_isAntipode_unit {A : QuasiHopfQUEAlgebra ℚ G}
    (hm : A.mul = seriesConst (LinearMap.mul' ℚ U))
    (hu : A.unit = seriesConst (Algebra.linearMap ℚ U))
    (hc : A.comul = seriesConst Coalgebra.comul)
    (hΦ : A.assoc 1 1 = ιU xG ⊗ₜ (ιU yG ⊗ₜ ιU yG)) (S : ℕ → U →ₗ[ℚ] U) :
    ¬ IsAntipode A.mul A.unit A.comul A.counit A.assoc A.assocInv S A.unit A.unit := fun h => by
  have h1 := IsAntipode.coeff_one_mul hm hu hc hΦ h
  rw [hu] at h1
  simp [seriesConst] at h1
  exact ι_mul_ι_mul_ι_ne_zero h1.symm

end QHAssoc

end QuantizationSanity

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace QHAssoc3

open PowerSeries PrepWitness QHAssoc
open Finset (antidiagonal)

section Alternation

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- The transposition of the first two factors of `M ⊗ (M ⊗ M)`. -/
def P12 : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] M ⊗[ℚ] (M ⊗[ℚ] M) :=
  (TensorProduct.assoc ℚ M M M).toLinearMap ∘ₗ
    TensorProduct.map (TensorProduct.comm ℚ M M).toLinearMap LinearMap.id ∘ₗ
    (TensorProduct.assoc ℚ M M M).symm.toLinearMap

/-- The transposition of the last two factors of `M ⊗ (M ⊗ M)`. -/
def P23 : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] M ⊗[ℚ] (M ⊗[ℚ] M) :=
  TensorProduct.map LinearMap.id (TensorProduct.comm ℚ M M).toLinearMap

/-- `P12 (a ⊗ b ⊗ c) = b ⊗ a ⊗ c`. -/
theorem P12_tmul (a b c : M) : P12 (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) = b ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] c) := by
  simp only [P12, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, TensorProduct.comm_tmul, LinearMap.id_apply,
    TensorProduct.assoc_tmul]

/-- `P23 (a ⊗ b ⊗ c) = a ⊗ c ⊗ b`. -/
theorem P23_tmul (a b c : M) : P23 (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) = a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] b) := by
  simp only [P23, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.id_apply]

/-- The alternation `Alt = Σ_σ sign(σ) σ` on `M ⊗ (M ⊗ M)`. -/
def Alt : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] M ⊗[ℚ] (M ⊗[ℚ] M) :=
  LinearMap.id - P12 - P23 + P12 ∘ₗ P23 + P23 ∘ₗ P12 - P12 ∘ₗ P23 ∘ₗ P12

/-- `Alt` on a pure tensor. -/
theorem Alt_tmul (a b c : M) : Alt (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c)) =
    a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] c) - b ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] c) - a ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] b) +
      c ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b) + b ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] a) - c ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] a) := by
  simp only [Alt, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, P12_tmul, P23_tmul]

/-- `Alt ∘ P12 = -Alt`. -/
theorem Alt_comp_P12 : (Alt : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] _) ∘ₗ P12 = -Alt := by
  refine TensorProduct.ext' fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul b c =>
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, P12_tmul, Alt_tmul]
    abel
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- `Alt ∘ P23 = -Alt`. -/
theorem Alt_comp_P23 : (Alt : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] _) ∘ₗ P23 = -Alt := by
  refine TensorProduct.ext' fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul b c =>
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, P23_tmul, Alt_tmul]
    abel
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- `Alt ∘ P23 ∘ P12 = Alt` (a cyclic permutation is even). -/
theorem Alt_comp_cyc : (Alt : M ⊗[ℚ] (M ⊗[ℚ] M) →ₗ[ℚ] _) ∘ₗ P23 ∘ₗ P12 = Alt := by
  refine TensorProduct.ext' fun a t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul b c =>
    simp only [LinearMap.comp_apply, P12_tmul, P23_tmul, Alt_tmul]
    abel
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

/-- A vector of a `ℚ`-module equal to its negative is zero. -/
theorem eq_zero_of_eq_neg {v : M} (h : v = -v) : v = 0 := by
  have h2 : (2 : ℚ) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel v
  calc v = (2 : ℚ)⁻¹ • ((2 : ℚ) • v) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

end Alternation

/-- The abelian Lie algebra `ℚ³`, with basis `xG3 = (1, 0, 0)`, `yG3 = (0, 1, 0)`,
`zG3 = (0, 0, 1)`. -/
def G3 : Type := ℚ × ℚ × ℚ

/-- `ℚ³` as a commutative ring, coordinatewise. -/
scoped instance instCommRingG3 : CommRing G3 := inferInstanceAs (CommRing (ℚ × ℚ × ℚ))
/-- `ℚ³` as a `ℚ`-algebra, coordinatewise. -/
scoped instance instAlgebraG3 : Algebra ℚ G3 := inferInstanceAs (Algebra ℚ (ℚ × ℚ × ℚ))

/-- The first basis vector of `ℚ³`. -/
def xG3 : G3 := ((1 : ℚ), (0 : ℚ), (0 : ℚ))
/-- The second basis vector of `ℚ³`. -/
def yG3 : G3 := ((0 : ℚ), (1 : ℚ), (0 : ℚ))
/-- The third basis vector of `ℚ³`. -/
def zG3 : G3 := ((0 : ℚ), (0 : ℚ), (1 : ℚ))

/-- The linear map `ℚ³ → B`, `xG3 ↦ X`, `yG3 ↦ Y`, `zG3 ↦ Z`. -/
def lin3 {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y Z : B) : G3 →ₗ[ℚ] B where
  toFun v := (v : ℚ × ℚ × ℚ).1 • X + (v : ℚ × ℚ × ℚ).2.1 • Y + (v : ℚ × ℚ × ℚ).2.2 • Z
  map_add' v w := by
    change ((v : ℚ × ℚ × ℚ).1 + (w : ℚ × ℚ × ℚ).1) • X +
      ((v : ℚ × ℚ × ℚ).2.1 + (w : ℚ × ℚ × ℚ).2.1) • Y +
      ((v : ℚ × ℚ × ℚ).2.2 + (w : ℚ × ℚ × ℚ).2.2) • Z = _
    simp only [add_smul]; abel
  map_smul' c v := by
    change (c * (v : ℚ × ℚ × ℚ).1) • X + (c * (v : ℚ × ℚ × ℚ).2.1) • Y +
      (c * (v : ℚ × ℚ × ℚ).2.2) • Z = c • (_ + _ + _)
    simp only [mul_smul, smul_add]

/-- `lin3 X Y Z` sends `xG3` to `X`. -/
theorem lin3_x {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y Z : B) : lin3 X Y Z xG3 = X := by
  change (1 : ℚ) • X + (0 : ℚ) • Y + (0 : ℚ) • Z = X
  simp only [one_smul, zero_smul, add_zero]

/-- `lin3 X Y Z` sends `yG3` to `Y`. -/
theorem lin3_y {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y Z : B) : lin3 X Y Z yG3 = Y := by
  change (0 : ℚ) • X + (1 : ℚ) • Y + (0 : ℚ) • Z = Y
  simp only [one_smul, zero_smul, add_zero, zero_add]

/-- `lin3 X Y Z` sends `zG3` to `Z`. -/
theorem lin3_z {B : Type*} [AddCommGroup B] [Module ℚ B] (X Y Z : B) : lin3 X Y Z zG3 = Z := by
  change (0 : ℚ) • X + (0 : ℚ) • Y + (1 : ℚ) • Z = Z
  simp only [one_smul, zero_smul, zero_add]

/-- A linear map from the abelian Lie algebra `ℚ³` to a commutative algebra is a Lie map. -/
def abelLieHom3 {B : Type*} [CommRing B] [Algebra ℚ B] (f : G3 →ₗ[ℚ] B) : G3 →ₗ⁅ℚ⁆ B :=
  { f with
    map_lie' := fun {a b} => by
      change f (a * b - b * a) = f a * f b - f b * f a
      rw [mul_comm a b, sub_self, map_zero, mul_comm, sub_self] }

local notation "U" => UniversalEnvelopingAlgebra ℚ G3
local notation "ιU" => (UniversalEnvelopingAlgebra.ι ℚ : G3 →ₗ⁅ℚ⁆ U)

/-- The generators of `U(ℚ³)` commute. -/
theorem ι_comm3 (a b : G3) : ιU a * ιU b = ιU b * ιU a := by
  have h := (UniversalEnvelopingAlgebra.ι ℚ : G3 →ₗ⁅ℚ⁆ U).map_lie a b
  rw [Ring.lie_def, Ring.lie_def, mul_comm a b, sub_self, map_zero] at h
  exact sub_eq_zero.mp h.symm

/-- The quotient map `T(ℚ³) → U(ℚ³)` is onto. -/
theorem mk_surj3 : Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom ℚ G3) := by
  intro u
  obtain ⟨t, ht⟩ := Quot.exists_rep u
  exact ⟨t, ht⟩

/-- A generator of `U(ℚ³)` commutes with everything. -/
theorem commute_ι3 (v : G3) (b : U) : Commute (ιU v) b := by
  obtain ⟨t, rfl⟩ := mk_surj3 b
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | ι w => exact ι_comm3 v w
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- `U(ℚ³)` is commutative. -/
theorem U_comm3 (a b : U) : a * b = b * a := by
  obtain ⟨t, rfl⟩ := mk_surj3 a
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes _ _
  | ι w => exact commute_ι3 w b
  | mul a c ha hc => rw [map_mul]; exact (Commute.mul_left ha hc).eq
  | add a c ha hc => rw [map_add]; exact (Commute.add_left ha hc).eq

/-- `U(ℚ³) = ℚ[x, y, z]` as a commutative ring. -/
scoped instance instCommRingU3 : CommRing U :=
  { (inferInstance : Ring U) with mul_comm := U_comm3 }

/-- The generators of `U(ℚ³)` are primitive. -/
theorem comul_ι3 (v : G3) :
    Coalgebra.comul (R := ℚ) (ιU v) = ιU v ⊗ₜ[ℚ] (1 : U) + (1 : U) ⊗ₜ[ℚ] ιU v := by
  change UniversalEnvelopingAlgebra.comulAlgHom ℚ G3 (ιU v) = _
  rw [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The counit of `U(ℚ³)` vanishes on generators. -/
theorem counit_ι3 (v : G3) : Coalgebra.counit (R := ℚ) (ιU v) = 0 := by
  change UniversalEnvelopingAlgebra.counitAlgHom ℚ G3 (ιU v) = 0
  rw [UniversalEnvelopingAlgebra.counitAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The coproduct of `U(ℚ³)` is cocommutative. -/
theorem comul_comm3 (a : U) :
    TensorProduct.comm ℚ U U (Coalgebra.comul a) = Coalgebra.comul a := by
  change Algebra.TensorProduct.comm ℚ U U (Bialgebra.comulAlgHom ℚ U a) =
    Bialgebra.comulAlgHom ℚ U a
  obtain ⟨t, rfl⟩ := mk_surj3 a
  induction t using TensorAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, AlgEquiv.commutes]
  | ι w =>
    change Algebra.TensorProduct.comm ℚ U U (Bialgebra.comulAlgHom ℚ U (ιU w)) =
      Bialgebra.comulAlgHom ℚ U (ιU w)
    rw [Bialgebra.comulAlgHom_apply, comul_ι3, map_add, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.comm_tmul]
    exact add_comm _ _
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The evaluation `U(ℚ³) → ℚ` at `(x, y, z) = (a, b, c)`. -/
def evU3 (a b c : ℚ) : U →ₐ[ℚ] ℚ := UniversalEnvelopingAlgebra.lift ℚ (abelLieHom3 (lin3 a b c))

/-- `evU3 a b c x = a`. -/
theorem evU3_x (a b c : ℚ) : evU3 a b c (ιU xG3) = a := by
  rw [evU3, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin3_x _ _ _

/-- `evU3 a b c y = b`. -/
theorem evU3_y (a b c : ℚ) : evU3 a b c (ιU yG3) = b := by
  rw [evU3, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin3_y _ _ _

/-- `evU3 a b c z = c`. -/
theorem evU3_z (a b c : ℚ) : evU3 a b c (ιU zG3) = c := by
  rw [evU3, UniversalEnvelopingAlgebra.lift_ι_apply]; exact lin3_z _ _ _

/-- The product of `A^{⊗̂2}` is that of `U ⊗ U`. -/
theorem m2_mul3 (x y : U ⊗[ℚ] U) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (LinearMap.mul' ℚ U) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) (x ⊗ₜ y) = x * y :=
  shuffle_mul _ (fun _ _ => LinearMap.mul'_apply) x y

/-- The product of `A^{⊗̂3}` is that of `U ⊗ (U ⊗ U)`. -/
theorem m3_mul3 (x y : U ⊗[ℚ] (U ⊗[ℚ] U)) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (LinearMap.mul' ℚ U) ∘ₗ (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U)).toLinearMap)
      (x ⊗ₜ y) = x * y :=
  shuffle_mul _ m2_mul3 x y

/-- The product of `A^{⊗̂3}` after the shuffle is the product of `U ⊗ (U ⊗ U)`. -/
theorem m3_tmul3 (X Y : U ⊗[ℚ] (U ⊗[ℚ] U)) :
    TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (LinearMap.mul' ℚ U) ∘ₗ (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap)
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U) (X ⊗ₜ Y)) = X * Y :=
  m3_mul3 X Y

/-- The product of `A^{⊗̂4}` is that of `U ⊗ (U ⊗ (U ⊗ U))`. -/
theorem m4_mul3 (x y : U ⊗[ℚ] (U ⊗[ℚ] (U ⊗[ℚ] U))) :
    (TensorProduct.map (LinearMap.mul' ℚ U) (TensorProduct.map (LinearMap.mul' ℚ U)
      (TensorProduct.map (LinearMap.mul' ℚ U) (LinearMap.mul' ℚ U) ∘ₗ
        (TensorProduct.tensorTensorTensorComm ℚ U U U U).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] U) U (U ⊗[ℚ] U)).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm ℚ U (U ⊗[ℚ] (U ⊗[ℚ] U)) U
        (U ⊗[ℚ] (U ⊗[ℚ] U))).toLinearMap) (x ⊗ₜ y) = x * y :=
  shuffle_mul _ m3_mul3 x y

/-- `μ(𝟙 ⊗ η)` composed with `rid⁻¹` is the identity series. -/
theorem mul_id_unit3 :
    seriesComp (seriesConst (LinearMap.mul' ℚ U)) (seriesComp
      (seriesTensor (seriesConst LinearMap.id) (seriesConst (Algebra.linearMap ℚ U)))
      (seriesConst (rid ℚ U).symm.toLinearMap)) = seriesConst LinearMap.id := by
  simp only [QuantizationSanity.seriesTensor_const, QuantizationSanity.seriesComp_const]
  congr 1
  exact LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, Algebra.linearMap_apply, map_one,
      LinearMap.mul'_apply, mul_one]

/-- The antipode of `U(ℚ³)` is `-1` on generators. -/
theorem antipode_ιU3 (v : G3) : HopfAlgebra.antipode ℚ (ιU v) = -ιU v := by
  change UniversalEnvelopingAlgebra.antipode ℚ G3 _ = _
  simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]

/-- The antipode of the commutative algebra `U(ℚ³)`, as an algebra map. -/
def SA3 : U →ₐ[ℚ] U :=
  AlgHom.ofLinearMap (HopfAlgebra.antipode ℚ) HopfAlgebra.antipode_one
    (fun a b => by rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm])

/-- `SA3` is the antipode. -/
theorem SA3_apply (a : U) : SA3 a = HopfAlgebra.antipode ℚ a := rfl

/-- The antipode of `U(ℚ³)` is an involution. -/
theorem antipode_involutive3 :
    Function.Involutive (HopfAlgebra.antipode ℚ : U →ₗ[ℚ] U) := by
  have h : SA3.comp SA3 = AlgHom.id ℚ U := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun v => ?_
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      SA3_apply, antipode_ιU3, map_neg, neg_neg, AlgHom.id_apply]
  intro a
  simpa [SA3_apply] using congr($h a)

/-- The exponent `φ = x ∧ y ∧ z ∈ U ⊗ (U ⊗ U)` of the associator: the alternating sum of the
six permutations of `x ⊗ y ⊗ z`. -/
def phi3 : U ⊗[ℚ] (U ⊗[ℚ] U) :=
  ιU xG3 ⊗ₜ (ιU yG3 ⊗ₜ ιU zG3) - ιU yG3 ⊗ₜ (ιU xG3 ⊗ₜ ιU zG3) -
    ιU xG3 ⊗ₜ (ιU zG3 ⊗ₜ ιU yG3) + ιU zG3 ⊗ₜ (ιU xG3 ⊗ₜ ιU yG3) +
    ιU yG3 ⊗ₜ (ιU zG3 ⊗ₜ ιU xG3) - ιU zG3 ⊗ₜ (ιU yG3 ⊗ₜ ιU xG3)

/-- The undeformed QUE algebra `U(ℚ³)⟦h⟧`: `μ, η, Δ, ε` those of `U(ℚ³)`. -/
def undeformed3 : QUEAlgebra ℚ G3 :=
  (exists_que_const ℚ G3).choose

/-- The structure maps of `undeformed3` are those of `U(ℚ³)`, constant in `h`. -/
theorem undeformed3_spec : undeformed3.mul = seriesConst (LinearMap.mul' ℚ U) ∧
    undeformed3.unit = seriesConst (Algebra.linearMap ℚ U) ∧
    undeformed3.comul = seriesConst Coalgebra.comul ∧
    undeformed3.counit = seriesConst Coalgebra.counit :=
  (exists_que_const ℚ G3).choose_spec

/-- The unit of `U(ℚ³)⟦h⟧`, as the element `1`. -/
theorem unit_eq_el3 :
    seriesConst (Algebra.linearMap ℚ U) = el (fun n => coeff n (1 : PowerSeries U)) := by
  rw [seriesConst_eq_el]
  refine el_congr fun n => ?_
  rw [coeff_one]
  simp

/-- `1 ⊗ exp(h c) = exp(h (1 ⊗ c))`, coefficientwise. -/
theorem sum_one_left3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 (1 : PowerSeries U) ⊗ₜ[ℚ] coeff p.2 (E c) =
      coeff n (E ((1 : U) ⊗ₜ[ℚ] c)) := by
  rw [sum_ad_left n (fun i j => coeff i (1 : PowerSeries U) ⊗ₜ[ℚ] coeff j (E c))
    (fun i j hi => by simp [coeff_one, hi])]
  simp only [coeff_zero_eq_constantCoeff, map_one]
  exact coeff_E_fun (fun x => (1 : U) ⊗ₜ[ℚ] x) Algebra.TensorProduct.includeRight
    (fun x => (Algebra.TensorProduct.includeRight_apply x).symm) c n

/-- `exp(h c) ⊗ 1 = exp(h (c ⊗ 1))`, coefficientwise. -/
theorem sum_one_right3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (n : ℕ) :
    ∑ p ∈ antidiagonal n, coeff p.1 (E c) ⊗ₜ[ℚ] coeff p.2 (1 : PowerSeries U) =
      coeff n (E (c ⊗ₜ[ℚ] (1 : U))) := by
  rw [sum_ad_right n (fun i j => coeff i (E c) ⊗ₜ[ℚ] coeff j (1 : PowerSeries U))
    (fun i j hj => by simp [coeff_one, hj])]
  simp only [coeff_zero_eq_constantCoeff, map_one]
  exact coeff_E_fun (fun x => x ⊗ₜ[ℚ] (1 : U)) Algebra.TensorProduct.includeLeft
    (fun x => (Algebra.TensorProduct.includeLeft_apply x).symm) c n

/-- `(id ⊗ id ⊗ Δ)` commutes with the coefficients of `exp(h c)`. -/
theorem F1_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul)
      (coeff j (E c)) = coeff j (E (TensorProduct.map LinearMap.id
        (TensorProduct.map LinearMap.id Coalgebra.comul) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (AlgHom.id ℚ U)
    (Algebra.TensorProduct.map (AlgHom.id ℚ U) (Bialgebra.comulAlgHom ℚ U))) ?_ c j
  have h : (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id Coalgebra.comul) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] _) = (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (AlgHom.id ℚ U) (Bialgebra.comulAlgHom ℚ U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `(Δ ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem F2_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map Coalgebra.comul LinearMap.id (coeff j (E c)) =
      coeff j (E (TensorProduct.map Coalgebra.comul LinearMap.id c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U)
    (AlgHom.id ℚ (U ⊗[ℚ] U))) ?_ c j
  have h : (TensorProduct.map Coalgebra.comul LinearMap.id :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] (U ⊗[ℚ] U) ⊗[ℚ] (U ⊗[ℚ] U)) =
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U)
        (AlgHom.id ℚ (U ⊗[ℚ] U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- The associativity map commutes with the coefficients of `exp(h c)`. -/
theorem F3_E3 (c : (U ⊗[ℚ] U) ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.assoc ℚ U U (U ⊗[ℚ] U) (coeff j (E c)) =
      coeff j (E (TensorProduct.assoc ℚ U U (U ⊗[ℚ] U) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U (U ⊗[ℚ] U)).toAlgHom ?_ c j
  intro x; rfl

/-- `(id ⊗ Δ ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem F4_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id)
      (coeff j (E c)) = coeff j (E (TensorProduct.map LinearMap.id
        (TensorProduct.map Coalgebra.comul LinearMap.id) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.map (AlgHom.id ℚ U)
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U) (AlgHom.id ℚ U))) ?_ c j
  have h : (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.comul LinearMap.id) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] _) = (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U) (AlgHom.id ℚ U))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `id ⊗ assoc` commutes with the coefficients of `exp(h c)`. -/
theorem F5_E3 (c : U ⊗[ℚ] ((U ⊗[ℚ] U) ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U) (coeff j (E c)) =
      coeff j (E (TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U) c)) := by
  refine coeff_E_fun _ (Algebra.TensorProduct.congr AlgEquiv.refl
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U)).toAlgHom ?_ c j
  have h : ((TensorProduct.congr (LinearEquiv.refl ℚ U)
      (TensorProduct.assoc ℚ U U U)).toLinearMap : U ⊗[ℚ] ((U ⊗[ℚ] U) ⊗[ℚ] U) →ₗ[ℚ] _) =
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U)).toAlgHom.toLinearMap := by
    ext a b c d; simp
  exact fun x => LinearMap.congr_fun h x

/-- The reassociation `(U ⊗ (U ⊗ U)) ⊗ U ≃ U ⊗ (U ⊗ (U ⊗ U))` commutes with the coefficients of
`exp(h c)`. -/
theorem F6_E3 (c : (U ⊗[ℚ] (U ⊗[ℚ] U)) ⊗[ℚ] U) (j : ℕ) :
    (TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)) (coeff j (E c)) =
      coeff j (E ((TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)) c)) := by
  refine coeff_E_fun _ ((Algebra.TensorProduct.assoc ℚ ℚ ℚ U (U ⊗[ℚ] U) U).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl
      (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U))).toAlgHom ?_ c j
  have h : ((TensorProduct.assoc ℚ U (U ⊗[ℚ] U) U ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl ℚ U) (TensorProduct.assoc ℚ U U U)).toLinearMap :
      (U ⊗[ℚ] (U ⊗[ℚ] U)) ⊗[ℚ] U →ₗ[ℚ] _) =
      ((Algebra.TensorProduct.assoc ℚ ℚ ℚ U (U ⊗[ℚ] U) U).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl
          (Algebra.TensorProduct.assoc ℚ ℚ ℚ U U U))).toAlgHom.toLinearMap := by
    ext a b c d; simp
  exact fun x => LinearMap.congr_fun h x

/-- `(id ⊗ ε ⊗ id)` commutes with the coefficients of `exp(h c)`. -/
theorem G1_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id)
        (coeff j (E c))) = coeff j (E (TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id) c))) := by
  refine coeff_E_fun (fun x => TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id) x))
    ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.lid ℚ U)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U) (AlgHom.id ℚ U)))) ?_ c j
  have h : ((TensorProduct.congr (LinearEquiv.refl ℚ U) (lid ℚ U)).toLinearMap ∘ₗ
      (TensorProduct.map LinearMap.id (TensorProduct.map Coalgebra.counit LinearMap.id)) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U ⊗[ℚ] U) =
      ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.lid ℚ U)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℚ U)
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ U)
          (AlgHom.id ℚ U)))).toLinearMap := by
    ext a b c; simp
  exact fun x => LinearMap.congr_fun h x

/-- `X¹ ⊗ X² ⊗ X³ ↦ X¹ S(X²) X³` commutes with the coefficients of `exp(h c)`. -/
theorem H5_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) (coeff j (E c))) =
    coeff j (E (LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) c))) := by
  refine coeff_E_fun (fun x => LinearMap.mul' ℚ U (TensorProduct.map LinearMap.id
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) x))
    ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U)
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA3 (AlgHom.id ℚ U)))))
    ?_ c j
  have h : (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map (HopfAlgebra.antipode ℚ) LinearMap.id) : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U) =
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U)
      ((Algebra.TensorProduct.lmul' ℚ).comp
        (Algebra.TensorProduct.map SA3 (AlgHom.id ℚ U))))).toLinearMap := by
    ext a b c; simp [SA3_apply]
  exact fun x => LinearMap.congr_fun h x

/-- `X̄¹ ⊗ X̄² ⊗ X̄³ ↦ S(X̄¹) X̄² S(X̄³)` commutes with the coefficients of `exp(h c)`. -/
theorem H6_E3 (c : U ⊗[ℚ] (U ⊗[ℚ] U)) (j : ℕ) :
    LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ) (LinearMap.mul' ℚ U ∘ₗ
      TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) (coeff j (E c))) =
    coeff j (E (LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) c))) := by
  refine coeff_E_fun (fun x => LinearMap.mul' ℚ U (TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) x))
    ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA3
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map (AlgHom.id ℚ U) SA3))))
    ?_ c j
  have h : (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map (HopfAlgebra.antipode ℚ)
      (LinearMap.mul' ℚ U ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℚ)) :
      U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] U) =
      ((Algebra.TensorProduct.lmul' ℚ).comp (Algebra.TensorProduct.map SA3
      ((Algebra.TensorProduct.lmul' ℚ).comp
        (Algebra.TensorProduct.map (AlgHom.id ℚ U) SA3)))).toLinearMap := by
    ext a b c; simp [SA3_apply]
  exact fun x => LinearMap.congr_fun h x

/-- Non-degenerate witness (`g = ℚ³` abelian, so `Φ` is central): the
quasi-Hopf QUE algebra `U(ℚ³)⟦h⟧` (basis `x, y, z`) with the usual product, unit, coproduct and
counit, the associator `Φ = exp(h φ)`, `φ = x ∧ y ∧ z`, `Φ⁻¹ = exp(-h φ)`, and the antipode
`(S, 1, 1)` with `S` the antipode of `U(ℚ³)`. Not the source's model (no `t`, no `R`, and `Φ` is
not a Drinfeld associator). The alternation of `Φ₁ = φ` is not zero
(`quasiHopfQUE_assoc3_alt`), and the alternation kills the coboundaries of the cobar complex
(`Alt_comp_dC3`), so the term is not a twist of `Φ = 1` (not proved here).
`comul_comul` holds for every `Φ`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def quasiHopfQUE_assoc3 : QuasiHopfQUEAlgebra ℚ G3 where
  __ := undeformed3
  assoc := el (fun n => coeff n (E phi3))
  assocInv := el (fun n => coeff n (E (-phi3)))
  assoc_zero := by
    refine LinearMap.ext_ring ?_
    simp only [el, E, LinearMap.toSpanSingleton_apply_one, coeff_zero_eq_constantCoeff_apply,
      Algebra.linearMap_apply, map_one]
    exact constantCoeff_rescale_exp phi3
  assoc_inv := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
    dsimp only
    rw [hm, hu]
    simp only [seriesTensor_const, seriesComp_const, tensor_el, const_comp_el]
    rw [seriesConst_eq_el]
    constructor <;> refine el_congr fun n => ?_ <;>
      simp only [map_sum, m3_mul3, ← coeff_mul, E_add, neg_add_cancel, add_neg_cancel, E_zero,
        coeff_one] <;> split_ifs <;> simp [Algebra.TensorProduct.one_def]
  comul_comul := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
    dsimp only
    rw [hm, hc]
    simp only [seriesTensor_const, seriesComp_const, QuantizationQH.seriesTensor_const_left,
      QuantizationQH.seriesTensor_const_right, const_comp, comp_const]
    funext n
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul]
    rw [m3_tmul3, m3_tmul3, mul_comm]
    congr 1
    exact (Coalgebra.coassoc_apply a).symm
  pentagon := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
    dsimp only
    rw [hm, hu, hc, unit_eq_el3]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el, tensor_el]
    refine el_congr fun n => ?_
    simp only [map_sum, m4_mul3, F1_E3, F2_E3, F3_E3, F4_E3, F5_E3, F6_E3, LinearEquiv.coe_coe,
      sum_one_left3, sum_one_right3, ← coeff_mul, E_add]
    congr 2
    simp only [phi3, map_sub, map_add, TensorProduct.map_tmul, LinearMap.id_apply, comul_ι3,
      TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.assoc_tmul, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    abel
  assoc_counit := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
    rw [he, hu]
    simp only [seriesTensor_const, seriesComp_const, const_comp_el]
    rw [seriesConst_eq_el]
    refine el_congr fun n => ?_
    simp only [LinearEquiv.coe_coe, G1_E3]
    have h0 : ∀ c : U ⊗[ℚ] U, c = 0 → coeff n (E c) = if n = 0 then
        (TensorProduct.map (Algebra.linearMap ℚ U) (Algebra.linearMap ℚ U) ∘ₗ
          (lid ℚ ℚ).symm.toLinearMap) 1 else 0 := by
      rintro c rfl
      rw [E_zero, coeff_one]
      simp [Algebra.TensorProduct.one_def]
    apply h0
    simp only [phi3, map_sub, map_add, TensorProduct.map_tmul, LinearMap.id_apply, counit_ι3,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, sub_self, add_zero]
  exists_antipode := by
    obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
    refine ⟨seriesConst (HopfAlgebra.antipode ℚ), seriesConst (Algebra.linearMap ℚ U),
      seriesConst (Algebra.linearMap ℚ U), ?_⟩
    dsimp only
    rw [hm, hu, hc, he]
    simp only [mul_id_unit3, seriesComp_id_left]
    have h0 : ∀ (n : ℕ) (c : U), c = 0 → coeff n (E c) = if n = 0 then
        (Algebra.linearMap ℚ U) 1 else 0 := by
      rintro n c rfl
      rw [E_zero, coeff_one]
      simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
    · simp only [seriesComp_const]
      congr 1
      exact LinearMap.ext_ring (by simp)
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact HopfAlgebra.mul_antipode_rTensor_comul
    · simp only [seriesTensor_const, seriesComp_const]
      congr 1
      exact HopfAlgebra.mul_antipode_lTensor_comul
    · simp only [seriesTensor_const, seriesComp_const, const_comp_el]
      rw [seriesConst_eq_el]
      refine el_congr fun n => ?_
      simp only [H5_E3]
      apply h0
      simp only [phi3, map_sub, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.mul'_apply, antipode_ιU3]
      ring
    · simp only [seriesTensor_const, seriesComp_const, const_comp_el]
      rw [seriesConst_eq_el]
      refine el_congr fun n => ?_
      simp only [H6_E3]
      apply h0
      simp only [phi3, map_neg, map_sub, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.comp_apply, LinearMap.mul'_apply, antipode_ιU3]
      ring
    · simpa [seriesConst] using antipode_involutive3.bijective

/-- Identification of `quasiHopfQUE_assoc3`: `μ, η, Δ, ε` are those of `U(ℚ³)` (constant in
`h`), and the `n`-th coefficients of `Φ` and `Φ⁻¹` are those of `exp(± h φ)`, `φ = x ∧ y ∧ z`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc3_spec :
    quasiHopfQUE_assoc3.mul = seriesConst (LinearMap.mul' ℚ U) ∧
    quasiHopfQUE_assoc3.unit = seriesConst (Algebra.linearMap ℚ U) ∧
    quasiHopfQUE_assoc3.comul = seriesConst Coalgebra.comul ∧
    quasiHopfQUE_assoc3.counit = seriesConst Coalgebra.counit ∧
    (∀ n, quasiHopfQUE_assoc3.assoc n 1 = coeff n (E phi3)) ∧
    ∀ n, quasiHopfQUE_assoc3.assocInv n 1 = coeff n (E (-phi3)) := by
  obtain ⟨hm, hu, hc, he⟩ := undeformed3_spec
  exact ⟨hm, hu, hc, he, fun n => by simp [quasiHopfQUE_assoc3, el],
    fun n => by simp [quasiHopfQUE_assoc3, el]⟩

/-- The coefficient of `h` in the associator of `quasiHopfQUE_assoc3` is `φ = x ∧ y ∧ z`. -/
theorem quasiHopfQUE_assoc3_assoc_one : quasiHopfQUE_assoc3.assoc 1 1 = phi3 := by
  rw [quasiHopfQUE_assoc3_spec.2.2.2.2.1]
  simp [E, ← Algebra.TensorProduct.one_def]

/-- The linear functional `a ⊗ b ⊗ c ↦ a(1, 0, 0) b(0, 1, 0) c(0, 0, 1)` on `U ⊗ (U ⊗ U)`
(evaluation of polynomials in `x, y, z`). -/
def ev3' : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evU3 1 0 0).toLinearMap
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (evU3 0 1 0).toLinearMap (evU3 0 0 1).toLinearMap)

/-- `ev3' (Alt φ) = 6` for `φ = x ∧ y ∧ z`. -/
theorem ev3'_Alt_phi3 : ev3' (Alt phi3) = 6 := by
  simp only [ev3', phi3, map_sub, map_add, Alt_tmul, LinearMap.comp_apply,
    TensorProduct.map_tmul, AlgHom.toLinearMap_apply, evU3_x, evU3_y, evU3_z,
    LinearMap.mul'_apply]
  norm_num

/-- The differential `d f = 1 ⊗ f - (Δ ⊗ id) f + (id ⊗ Δ) f - f ⊗ 1` of the cobar complex of
`U(ℚ³)`, from `U ⊗ U` to `U ⊗ (U ⊗ U)`. -/
def dC3 : U ⊗[ℚ] U →ₗ[ℚ] U ⊗[ℚ] (U ⊗[ℚ] U) :=
  TensorProduct.map (Algebra.linearMap ℚ U) LinearMap.id ∘ₗ
      (lid ℚ (U ⊗[ℚ] U)).symm.toLinearMap -
    (TensorProduct.assoc ℚ U U U).toLinearMap ∘ₗ TensorProduct.map Coalgebra.comul LinearMap.id +
    TensorProduct.map LinearMap.id Coalgebra.comul -
    (TensorProduct.assoc ℚ U U U).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Algebra.linearMap ℚ U) ∘ₗ
      (rid ℚ (U ⊗[ℚ] U)).symm.toLinearMap

/-- `Alt` kills `(Δ ⊗ id)(a ⊗ b)`, `Δ` being cocommutative. -/
theorem Alt_comul_left3 (a b : U) :
    Alt (TensorProduct.assoc ℚ U U U (Coalgebra.comul a ⊗ₜ[ℚ] b)) = 0 := by
  refine eq_zero_of_eq_neg ?_
  have h := LinearMap.congr_fun Alt_comp_P12 (TensorProduct.assoc ℚ U U U
    (Coalgebra.comul a ⊗ₜ[ℚ] b))
  have hP : P12 (TensorProduct.assoc ℚ U U U (Coalgebra.comul a ⊗ₜ[ℚ] b)) =
      TensorProduct.assoc ℚ U U U (Coalgebra.comul a ⊗ₜ[ℚ] b) := by
    conv_rhs => rw [← comul_comm3 a]
    simp only [P12, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      TensorProduct.map_tmul, LinearMap.id_apply]
  rw [LinearMap.comp_apply, hP, LinearMap.neg_apply] at h
  exact h

/-- `Alt` kills `(id ⊗ Δ)(a ⊗ b)`, `Δ` being cocommutative. -/
theorem Alt_comul_right3 (a b : U) :
    Alt (a ⊗ₜ[ℚ] Coalgebra.comul b) = 0 := by
  refine eq_zero_of_eq_neg ?_
  have h := LinearMap.congr_fun Alt_comp_P23 (a ⊗ₜ[ℚ] Coalgebra.comul b)
  have hP : P23 (a ⊗ₜ[ℚ] Coalgebra.comul b) = a ⊗ₜ[ℚ] Coalgebra.comul b := by
    conv_rhs => rw [← comul_comm3 b]
    simp only [P23, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]
  rw [LinearMap.comp_apply, hP, LinearMap.neg_apply] at h
  exact h

/-- `Alt ∘ d = 0` on `U(ℚ³) ⊗ U(ℚ³)`: the alternation of the coefficient of `h` in an
associator does not change under a twist `J = 1 + h j + ⋯`, which changes that coefficient by
`d j` (not proved here). -/
theorem Alt_comp_dC3 : (Alt : U ⊗[ℚ] (U ⊗[ℚ] U) →ₗ[ℚ] _) ∘ₗ dC3 = 0 := by
  refine TensorProduct.ext' fun a b => ?_
  have hc : Alt ((1 : U) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b)) = Alt (a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] (1 : U))) := by
    rw [← LinearMap.congr_fun Alt_comp_cyc ((1 : U) ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b))]
    simp only [LinearMap.comp_apply, P12_tmul, P23_tmul]
  simp only [dC3, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_symm_apply, TensorProduct.rid_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, Algebra.linearMap_apply, map_one,
    TensorProduct.assoc_tmul, map_sub, map_add, Alt_comul_left3, Alt_comul_right3,
    LinearMap.zero_apply, hc]
  abel

/-- Separation by the twist invariant `Alt(Φ₁)`: it is not zero at `quasiHopfQUE_assoc3`, and it
is zero at the associator on `U(ℚ²)` of `QHAssoc.quasiHopfQUE_assoc` (where `∧³ℚ² = 0`).
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc3_alt :
    Alt (quasiHopfQUE_assoc3.assoc 1 1) ≠ 0 ∧ Alt (QHAssoc.quasiHopfQUE_assoc.assoc 1 1) = 0 := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := ev3'_Alt_phi3
    rw [← quasiHopfQUE_assoc3_assoc_one, h0, map_zero] at h1
    norm_num at h1
  · rw [QHAssoc.quasiHopfQUE_assoc_assoc_one.1]
    simp only [QHAssoc.phi, map_sub, Alt_tmul]
    abel

/-- A remark of the source after Def. 5.12.5, at the term (not a first theorem): a quasi-Hopf
algebra can have a coassociative coproduct and still have `Φ ≠ 1`. At `quasiHopfQUE_assoc3`
the coproduct is coassociative and the alternation of the associator's `h`-coefficient is not
zero (Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.12, printed p. 111, pdf p. 128).
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem quasiHopfQUE_assoc3_coassoc :
    seriesComp (seriesConst (TensorProduct.assoc ℚ U U U).toLinearMap)
      (seriesComp (seriesTensor quasiHopfQUE_assoc3.comul (seriesConst LinearMap.id))
        quasiHopfQUE_assoc3.comul) =
      seriesComp (seriesTensor (seriesConst LinearMap.id) quasiHopfQUE_assoc3.comul)
        quasiHopfQUE_assoc3.comul ∧
    Alt (quasiHopfQUE_assoc3.assoc 1 1) ≠ 0 := by
  refine ⟨?_, quasiHopfQUE_assoc3_alt.1⟩
  rw [quasiHopfQUE_assoc3_spec.2.2.1]
  simp only [seriesTensor_const, seriesComp_const]
  congr 1
  exact Coalgebra.coassoc

/-- `ℚ³` as an abelian Lie ring, so that the type of `quasiHopfQUE_assoc3` elaborates where this
namespace is opened. -/
scoped instance instLieRingG3 : LieRing G3 := LieRing.ofAssociativeRing

/-- `ℚ³` as an abelian Lie algebra over `ℚ`, so that the type of `quasiHopfQUE_assoc3` elaborates
where this namespace is opened. -/
scoped instance instLieAlgebraG3 : LieAlgebra ℚ G3 := LieAlgebra.ofAssociativeAlgebra

end QHAssoc3

end QuantizationSanity

namespace QuantizationSanity

open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace Realisation

section Sequences

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

/-- The value of a sequence of linear maps, read as a map `V⟦h⟧ → W⟦h⟧`, on a sequence of
elements, read as an element of `V⟦h⟧`: the term of index `n` is the sum of `F i (x j)` over
`i + j = n`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def seqApply (F : ℕ → V →ₗ[k] W) (x : ℕ → V) : ℕ → W :=
  fun n => ∑ p ∈ Finset.antidiagonal n, F p.1 (x p.2)

variable (k) in
/-- The tensor product of two sequences of elements, read as the element `x ⊗ y` of
`(V ⊗ W)⟦h⟧`: the term of index `n` is the sum of `x i ⊗ y j` over `i + j = n`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def seqTensor (x : ℕ → V) (y : ℕ → W) : ℕ → V ⊗[k] W :=
  fun n => ∑ p ∈ Finset.antidiagonal n, x p.1 ⊗ₜ[k] y p.2

/-- Multiplication by `h` on sequences of elements: the sequence `0, x 0, x 1, …`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def seqShift (x : ℕ → V) : ℕ → V
  | 0 => 0
  | n + 1 => x n

/-- Reindexing a sum over `(a + b) + c = n` as a sum over `a + (b + c) = n`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem sum_assoc {M : Type*} [AddCommMonoid M] (n : ℕ) (T : ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, T q.1 q.2 p.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, T p.1 q.1 q.2 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y => ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    subst h2; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    subst h2; rfl
  · intro _ _; rfl

/-- Reindexing a sum over `(a + b) + (c + d) = n` as a sum over `(a + c) + (b + d) = n`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem sum_interchange {M : Type*} [AddCommMonoid M] (n : ℕ) (T : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, ∑ q ∈ Finset.antidiagonal p.1,
        T q.1 q.2 r.1 r.2 =
      ∑ u ∈ Finset.antidiagonal n, ∑ w ∈ Finset.antidiagonal u.2, ∑ v ∈ Finset.antidiagonal u.1,
        T v.1 w.1 v.2 w.2 := by
  simp only [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨(x.2.2.1 + x.2.1.1, x.2.2.2 + x.2.1.2), (x.2.2.2, x.2.1.2), (x.2.2.1, x.2.1.1)⟩)
    (fun y => ⟨(y.2.2.1 + y.2.1.1, y.2.2.2 + y.2.1.2), (y.2.2.2, y.2.1.2), (y.2.2.1, y.2.1.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at h ⊢
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2; subst h3; rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h2; subst h3; rfl
  · intro _ _; rfl

/-- The composite of two sequences of linear maps acts on sequences of elements as the
composite of the two actions.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_seriesComp (F : ℕ → W →ₗ[k] X) (G : ℕ → V →ₗ[k] W) (x : ℕ → V) :
    seqApply (seriesComp F G) x = seqApply F (seqApply G x) := by
  funext n
  simp only [seqApply, seriesComp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  exact sum_assoc n fun a b c => F a (G b (x c))

/-- The tensor product of two sequences of linear maps sends `x ⊗ y` to the tensor product of
the two values.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_seriesTensor (F : ℕ → V →ₗ[k] W) (G : ℕ → V' →ₗ[k] W') (x : ℕ → V)
    (y : ℕ → V') :
    seqApply (seriesTensor F G) (seqTensor k x y) = seqTensor k (seqApply F x) (seqApply G y) := by
  funext n
  simp only [seqApply, seqTensor, seriesTensor, LinearMap.sum_apply, map_sum,
    TensorProduct.map_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact sum_interchange n fun a b c d => F a (x c) ⊗ₜ[k] G b (y d)

/-- The sequence of a single linear map acts term by term.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_seriesConst (f : V →ₗ[k] W) (x : ℕ → V) :
    seqApply (seriesConst f) x = fun n => f (x n) := by
  funext n
  rw [seqApply, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp [seriesConst]
  · rintro ⟨i, j⟩ hb hne
    have hi : i ≠ 0 := fun hi => hne (by simp_all)
    simp [seriesConst, hi]

/-- The value of a sequence of linear maps on a constant sequence.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_single (F : ℕ → V →ₗ[k] W) (v : V) :
    seqApply F (Pi.single 0 v) = fun n => F n v := by
  funext n
  rw [seqApply, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have hj : j ≠ 0 := fun hj => hne (by simp_all)
    simp [hj]

/-- The associator of the tensor product sends `(x ⊗ y) ⊗ z` to `x ⊗ (y ⊗ z)`, for sequences.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem assoc_seqTensor (x : ℕ → V) (y : ℕ → W) (z : ℕ → X) (n : ℕ) :
    TensorProduct.assoc k V W X (seqTensor k (seqTensor k x y) z n) =
      seqTensor k x (seqTensor k y z) n := by
  simp only [seqTensor, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.assoc_tmul]
  exact sum_assoc n fun a b c => x a ⊗ₜ[k] (y b ⊗ₜ[k] z c)

/-- The tensor product of a constant sequence with a sequence.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqTensor_single_left (v : V) (y : ℕ → W) :
    seqTensor k (Pi.single 0 v) y = fun n => v ⊗ₜ[k] y n := by
  funext n
  rw [seqTensor, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have hi : i ≠ 0 := fun hi => hne (by simp_all)
    simp [hi]

/-- The tensor product of a sequence with a constant sequence.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqTensor_single_right (x : ℕ → V) (w : W) :
    seqTensor k x (Pi.single 0 w) = fun n => x n ⊗ₜ[k] w := by
  funext n
  rw [seqTensor, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have hj : j ≠ 0 := fun hj => hne (by simp_all)
    simp [hj]

/-- A sequence of linear maps commutes with multiplication by `h`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_seqShift (F : ℕ → V →ₗ[k] W) (x : ℕ → V) :
    seqApply F (seqShift x) = seqShift (seqApply F x) := by
  funext n
  rcases n with _ | n
  · simp [seqApply, seqShift]
  · simp [seqApply, seqShift, Finset.Nat.sum_antidiagonal_succ']

/-- Multiplication by `h` in the first factor of a tensor product of sequences.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqTensor_seqShift_left (x : ℕ → V) (y : ℕ → W) :
    seqTensor k (seqShift x) y = seqShift (seqTensor k x y) := by
  funext n
  rcases n with _ | n
  · simp [seqTensor, seqShift]
  · simp [seqTensor, seqShift, Finset.Nat.sum_antidiagonal_succ]

/-- Multiplication by `h` in the second factor of a tensor product of sequences.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqTensor_seqShift_right (x : ℕ → V) (y : ℕ → W) :
    seqTensor k x (seqShift y) = seqShift (seqTensor k x y) := by
  funext n
  rcases n with _ | n
  · simp [seqTensor, seqShift]
  · simp [seqTensor, seqShift, Finset.Nat.sum_antidiagonal_succ']

end Sequences

section Algebra

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  (A : QuasiHopfQUEAlgebra k g)
  (x y z : ℕ → UniversalEnvelopingAlgebra k g)

/-- The product of two elements of `U(g)⟦h⟧`, given as sequences of elements of `U(g)`, for the
multiplication of the quasi-Hopf QUE algebra `A`: the term of index `n` of `x * y` is the sum of
`μ_i (x_j ⊗ y_l)` over `i + j + l = n`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def seqMul : ℕ → UniversalEnvelopingAlgebra k g :=
  seqApply A.mul (seqTensor k x y)

/-- The unit element of `U(g)⟦h⟧` for the quasi-Hopf QUE algebra `A`: the sequence `η_n (1)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
def seqOne : ℕ → UniversalEnvelopingAlgebra k g := fun n => A.unit n 1

/-- The product that a quasi-Hopf QUE algebra puts on `U(g)⟦h⟧` is associative.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_assoc : seqMul A (seqMul A x y) z = seqMul A x (seqMul A y z) := by
  have h := congrArg (fun F => seqApply F (seqTensor k (seqTensor k x y) z)) A.mul_assoc
  simp only [seqApply_seriesComp, seqApply_seriesConst, LinearEquiv.coe_coe] at h
  rw [seqApply_seriesTensor,
    show (fun n => TensorProduct.assoc k _ _ _ (seqTensor k (seqTensor k x y) z n)) =
      seqTensor k x (seqTensor k y z) from funext (assoc_seqTensor x y z),
    seqApply_seriesTensor, seqApply_seriesConst, seqApply_seriesConst] at h
  exact h

/-- The unit of a quasi-Hopf QUE algebra is a left unit of its product on `U(g)⟦h⟧`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqOne_seqMul : seqMul A (seqOne A) x = x := by
  have h := congrArg (fun F => seqApply F (seqTensor k (Pi.single 0 (1 : k)) x)) A.unit_mul
  simp only [seqApply_seriesComp, seqApply_seriesTensor, seqApply_single] at h
  simp only [seqApply_seriesConst, seqTensor_single_left, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul, LinearMap.id_coe, id_eq] at h
  exact h

/-- The unit of a quasi-Hopf QUE algebra is a right unit of its product on `U(g)⟦h⟧`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_seqOne : seqMul A x (seqOne A) = x := by
  have h := congrArg (fun F => seqApply F (seqTensor k x (Pi.single 0 (1 : k)))) A.mul_unit
  simp only [seqApply_seriesComp, seqApply_seriesTensor, seqApply_single] at h
  simp only [seqApply_seriesConst, seqTensor_single_right, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul, LinearMap.id_coe, id_eq] at h
  exact h

/-- Modulo `h`, the product that a quasi-Hopf QUE algebra puts on `U(g)⟦h⟧` is the product of
`U(g)`, and its unit is `1`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_apply_zero : seqMul A x y 0 = x 0 * y 0 ∧ seqOne A 0 = 1 := by
  simp [seqMul, seqOne, seqApply, seqTensor, A.mul_zero, A.unit_zero]

/-- The term of index `1` of a product in `U(g)⟦h⟧` involves the term `μ₁` of the multiplication
of the quasi-Hopf QUE algebra.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_apply_one :
    seqMul A x y 1 = x 0 * y 1 + x 1 * y 0 + A.mul 1 (x 0 ⊗ₜ[k] y 0) := by
  simp [seqMul, seqApply, seqTensor, Finset.Nat.antidiagonal_succ, A.mul_zero]

/-- The product that a quasi-Hopf QUE algebra puts on `U(g)⟦h⟧` is linear in each argument.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_smul_add (c : k) :
    seqMul A (c • x + y) z = c • seqMul A x z + seqMul A y z ∧
      seqMul A z (c • x + y) = c • seqMul A z x + seqMul A z y := by
  constructor <;> funext n <;>
    simp [seqMul, seqApply, seqTensor, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', Finset.sum_add_distrib, Finset.smul_sum]

/-- The product that a quasi-Hopf QUE algebra puts on `U(g)⟦h⟧` commutes with multiplication by
`h` in each argument, so that it is bilinear over `k⟦h⟧`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqMul_seqShift :
    seqMul A (seqShift x) y = seqShift (seqMul A x y) ∧
      seqMul A x (seqShift y) = seqShift (seqMul A x y) := by
  simp [seqMul, seqTensor_seqShift_left, seqTensor_seqShift_right, seqApply_seqShift]

/-- For the undeformed multiplication, the algebra `U(g)⟦h⟧` of a quasi-Hopf QUE algebra is the
ring of formal power series over `U(g)`.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem mk_seqMul_of_mul_eq_seriesConst
    (hA : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))) :
    PowerSeries.mk (seqMul A x y) = PowerSeries.mk x * PowerSeries.mk y := by
  ext n
  simp [seqMul, hA, seqApply_seriesConst, seqTensor, PowerSeries.coeff_mul]

/-- The comultiplication of a quasi-Hopf QUE algebra is multiplicative on `U(g)⟦h⟧`: it sends the
product of `x` and `y` to the product of `Δ(x)` and `Δ(y)` in the tensor square.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem seqApply_comul_seqMul :
    seqApply A.comul (seqMul A x y) = seqApply (seriesTensor A.mul A.mul) fun n =>
      TensorProduct.tensorTensorTensorComm k _ _ _ _
        (seqTensor k (seqApply A.comul x) (seqApply A.comul y) n) := by
  have h := congrArg (fun F => seqApply F (seqTensor k x y)) A.comul_mul
  simp only [seqApply_seriesComp, seqApply_seriesTensor, seqApply_seriesConst,
    LinearEquiv.coe_coe] at h
  exact h

/-- The counit of a quasi-Hopf QUE algebra is multiplicative on `U(g)⟦h⟧`, with values in the ring
`k⟦h⟧` of formal power series.
Catalogue: qt-def-quasi-hopf-que-algebra. -/
theorem mk_seqApply_counit_seqMul :
    PowerSeries.mk (seqApply A.counit (seqMul A x y)) =
      PowerSeries.mk (seqApply A.counit x) * PowerSeries.mk (seqApply A.counit y) := by
  have h := congrArg (fun F => seqApply F (seqTensor k x y)) A.counit_mul
  simp only [seqApply_seriesComp, seqApply_seriesTensor, seqApply_seriesConst,
    LinearEquiv.coe_coe] at h
  ext n
  simpa [seqMul, seqTensor, PowerSeries.coeff_mul] using congrFun h n

end Algebra

end Realisation

end QuantizationSanity

namespace QuantizationSanity

/-- The space of primitive elements of `U(g)`: the `a` with `Δ₀(a) = a ⊗ 1 + 1 ⊗ a`, for the
comultiplication `Δ₀` of `U(g)`.
Catalogue: qt-con-cobracket. -/
def primitiveElements (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g] :
    Submodule k (UniversalEnvelopingAlgebra k g) :=
  LinearMap.ker ((Coalgebra.comul : UniversalEnvelopingAlgebra k g →ₗ[k] _) -
    ((TensorProduct.mk k _ _).flip 1 + TensorProduct.mk k _ _ 1))

/-- Membership in the space of primitive elements of `U(g)`.
Catalogue: qt-con-cobracket. -/
theorem mem_primitiveElements_iff {k : Type u} [CommRing k] {g : Type v} [LieRing g]
    [LieAlgebra k g] {a : UniversalEnvelopingAlgebra k g} :
    a ∈ primitiveElements k g ↔ Coalgebra.comul (R := k) a = a ⊗ₜ[k] 1 + 1 ⊗ₜ[k] a := by
  simp [primitiveElements, sub_eq_zero]

/-- The elements of `g` are primitive in `U(g)`.
Catalogue: qt-con-cobracket. -/
theorem ι_mem_primitiveElements {k : Type u} [CommRing k] {g : Type v} [LieRing g]
    [LieAlgebra k g] (x : g) : UniversalEnvelopingAlgebra.ι k x ∈ primitiveElements k g :=
  mem_primitiveElements_iff.2 (QuasiHopfQUEAlgebra.comul_ι_eq k g x)

/-- Over a field, the cobracket of a quantized universal enveloping algebra takes its values
in `P ⊗ P`, where `P` is the space of primitive elements of `U(g)`. The space `P` contains
`g` (`ι_mem_primitiveElements`); that it is no larger in characteristic `0`, which would give
the source's `g ⊗ g`, is not proved here.
Catalogue: qt-con-cobracket. -/
theorem cobracket_mem_range_primitiveElements {K : Type u} [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] (A : QUEAlgebra K L) (x : L) :
    A.cobracket x ∈ LinearMap.range
      (TensorProduct.map (primitiveElements K L).subtype (primitiveElements K L).subtype) := by
  set d : UniversalEnvelopingAlgebra K L →ₗ[K] _ := Coalgebra.comul -
    ((TensorProduct.mk K (UniversalEnvelopingAlgebra K L) (UniversalEnvelopingAlgebra K L)).flip 1 +
      TensorProduct.mk K _ _ 1) with hd
  change A.cobracket x ∈ LinearMap.range
    (TensorProduct.map (LinearMap.ker d).subtype (LinearMap.ker d).subtype)
  have h1 : d.rTensor (UniversalEnvelopingAlgebra K L) (A.cobracket x) = 0 := by
    rw [hd, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact map_comul_cobracket K L A x
  have h2 : d.lTensor (UniversalEnvelopingAlgebra K L) (A.cobracket x) = 0 := by
    rw [hd, LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
    exact map_id_comul_cobracket K L A x
  obtain ⟨π, hπ⟩ := (LinearMap.ker d).subtype.exists_leftInverse_of_injective
    (LinearMap.ker d).ker_subtype
  have e1 : ∀ b : UniversalEnvelopingAlgebra K L ⊗[K] LinearMap.ker d,
      TensorProduct.map (LinearMap.ker d).subtype (LinearMap.ker d).subtype (π.rTensor _ b) =
        ((LinearMap.ker d).subtype ∘ₗ π).rTensor _ ((LinearMap.ker d).subtype.lTensor _ b) := by
    intro b
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q => simp
  obtain ⟨a, ha⟩ := (Module.Flat.rTensor_exact (UniversalEnvelopingAlgebra K L)
    (LinearMap.exact_subtype_ker_map d) (A.cobracket x)).1 h1
  obtain ⟨b, hb⟩ := (Module.Flat.lTensor_exact (UniversalEnvelopingAlgebra K L)
    (LinearMap.exact_subtype_ker_map d) (A.cobracket x)).1 h2
  refine ⟨π.rTensor _ b, ?_⟩
  rw [e1, hb, ← ha, ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, hπ, LinearMap.comp_id]

end QuantizationSanity
