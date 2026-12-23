import Canon.Algebra.Lie.Bialgebra.Quantization.Hom
import Canon.Algebra.Lie.Bialgebra.Quantization.Sanity
import Canon.Algebra.Lie.Bialgebra.Quantization.Widening.Agreement
import Canon.Lemmas.Hopf.Antipode
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Tests for morphisms of QUE algebras

Examples: the identity, composites, and `U(f)` between undeformed QUE algebras for every
homomorphism `f` of Lie algebras, and for abelian `g` the morphism induced by `x ↦ (1 + h) x`,
which has a term of index `1`. Non-examples: zero, twice the identity, the identity changed in
order one, and the antipode of a noncommutative enveloping algebra, which respects everything but
the multiplication. A morphism
is multiplicative, unital and comultiplicative in order zero, and respects the cobrackets.
-/

noncomputable section

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open QuantizationSanity (seriesComp_const seriesTensor_const seriesComp_id_left exists_que_const)
open QuantizationAgreement (seriesTensor_seriesComp seriesComp_assoc)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v w

namespace QuantizationHomSanity

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {g' : Type w} [LieRing g'] [LieAlgebra k g']

theorem comp_id_right {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (F : ℕ → V →ₗ[k] W) : seriesComp F (seriesConst LinearMap.id) = F := by
  funext n
  simp only [seriesComp, seriesConst]
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : j ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem const_comp {V W X : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    [AddCommMonoid X] [Module k X] (f : W →ₗ[k] X) (G : ℕ → V →ₗ[k] W) (n : ℕ) :
    seriesComp (seriesConst f) G n = f ∘ₗ G n := by
  simp only [seriesComp, seriesConst]
  rw [Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : i ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

theorem comp_const {V W X : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    [AddCommMonoid X] [Module k X] (F : ℕ → W →ₗ[k] X) (f : V →ₗ[k] W) (n : ℕ) :
    seriesComp F (seriesConst f) n = F n ∘ₗ f := by
  simp only [seriesComp, seriesConst]
  rw [Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hb hne
    have : j ≠ 0 := fun hi => hne (by simp_all)
    simp [Pi.single_eq_of_ne this]

/-- **Example.** The identity is a morphism of every QUE algebra. -/
theorem isHom_id (A : QUEAlgebra k g) : A.IsHom A (seriesConst LinearMap.id) where
  map_mul := by
    rw [seriesComp_id_left, seriesTensor_const, TensorProduct.map_id, comp_id_right]
  map_unit := seriesComp_id_left _
  map_comul := by
    rw [seriesTensor_const, TensorProduct.map_id, seriesComp_id_left, comp_id_right]
  map_counit := comp_id_right _

theorem counit_ι (x : g) :
    Coalgebra.counit (R := k) (UniversalEnvelopingAlgebra.ι k x) = 0 := by
  change UniversalEnvelopingAlgebra.counitAlgHom k g (UniversalEnvelopingAlgebra.ι k x) = 0
  rw [UniversalEnvelopingAlgebra.counitAlgHom, UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- The enveloping algebra is not trivial: its counit takes `1` to `1`. -/
theorem one_ne_zero' [Nontrivial k] : (1 : UniversalEnvelopingAlgebra k g) ≠ 0 := fun h =>
  one_ne_zero (α := k) (by simpa using congrArg (Coalgebra.counit (R := k)) h)

/-- **Example.** A homomorphism `f` of Lie algebras gives the morphism `U(f)` of the undeformed
QUE algebras. -/
theorem exists_isHom_lift (f : g →ₗ⁅k⁆ g') :
    ∃ (A : QUEAlgebra k g) (A' : QUEAlgebra k g'), A.IsHom A' (seriesConst
      (UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp f)).toLinearMap) := by
  obtain ⟨A, hm, hu, hc, he⟩ := exists_que_const k g
  obtain ⟨A', hm', hu', hc', he'⟩ := exists_que_const k g'
  set φ := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp f) with hφ
  refine ⟨A, A', ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hm, hm', seriesTensor_const, seriesComp_const, seriesComp_const]
    congr 1
    exact TensorProduct.ext' fun x y => by simp
  · rw [hu, hu', seriesComp_const]
    congr 1
    exact LinearMap.ext_ring (by simp)
  · rw [hc, hc', seriesTensor_const, seriesComp_const, seriesComp_const]
    congr 1
    have h : (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom k _) =
        (Bialgebra.comulAlgHom k _).comp φ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      simp [hφ, QuasiHopfQUEAlgebra.comul_ι_eq, UniversalEnvelopingAlgebra.lift_ι_apply,
        -UniversalEnvelopingAlgebra.ι_apply]
    exact LinearMap.ext fun a => congr($h a)
  · rw [he, he', seriesComp_const]
    congr 1
    have h : (Bialgebra.counitAlgHom k _).comp φ = Bialgebra.counitAlgHom k _ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      ext x
      simp [hφ, counit_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
        -UniversalEnvelopingAlgebra.ι_apply]
    exact LinearMap.ext fun a => congr($h a)

/-- **Property.** In order zero a morphism is a homomorphism of bialgebras of enveloping algebras:
multiplicative, unital, and compatible with comultiplication and counit. -/
theorem isHom_zero {A : QUEAlgebra k g} {A' : QUEAlgebra k g'}
    {F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'}
    (h : A.IsHom A' F) :
    (∀ a b, F 0 (a * b) = F 0 a * F 0 b) ∧ F 0 1 = 1 ∧
      TensorProduct.map (F 0) (F 0) ∘ₗ A.comul 0 = A'.comul 0 ∘ₗ F 0 ∧
      A'.counit 0 ∘ₗ F 0 = A.counit 0 := by
  refine ⟨fun a b => ?_, ?_, ?_, ?_⟩
  · simpa [seriesComp, seriesTensor, A.mul_zero, A'.mul_zero] using
      congr($(h.map_mul) 0 (a ⊗ₜ b))
  · simpa [seriesComp, A.unit_zero, A'.unit_zero] using congr($(h.map_unit) 0 1)
  · simpa [seriesComp, seriesTensor] using congr($(h.map_comul) 0)
  · simpa [seriesComp] using congr($(h.map_counit) 0)

/-- **Non-examples.** Zero is no morphism, and twice the identity is none. -/
theorem not_isHom_zero [Nontrivial k] (A : QUEAlgebra k g) (A' : QUEAlgebra k g') :
    ¬ A.IsHom A' 0 ∧ ¬ A'.IsHom A' (seriesConst ((2 : k) • LinearMap.id)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero' (k := k) (g := g') (by simpa using (isHom_zero h).2.1.symm)
  · have h2 := congrArg (Coalgebra.counit (R := k)) (isHom_zero h).2.1
    simp [seriesConst, two_smul] at h2

/-- **Property.** The composite of two morphisms is a morphism. -/
theorem isHom_comp {g'' : Type*} [LieRing g''] [LieAlgebra k g''] {A : QUEAlgebra k g}
    {A' : QUEAlgebra k g'} {A'' : QUEAlgebra k g''}
    {F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'}
    {G : ℕ → UniversalEnvelopingAlgebra k g' →ₗ[k] UniversalEnvelopingAlgebra k g''}
    (hF : A.IsHom A' F) (hG : A'.IsHom A'' G) : A.IsHom A'' (seriesComp G F) where
  map_mul := by
    rw [seriesTensor_seriesComp, seriesComp_assoc, hF.map_mul, ← seriesComp_assoc, hG.map_mul,
      seriesComp_assoc]
  map_unit := by rw [seriesComp_assoc, hF.map_unit, hG.map_unit]
  map_comul := by
    rw [seriesTensor_seriesComp, seriesComp_assoc, hF.map_comul, ← seriesComp_assoc, hG.map_comul,
      seriesComp_assoc]
  map_counit := by rw [← seriesComp_assoc, hG.map_counit, hF.map_counit]

/-- **Non-example in order one.** On the undeformed QUE algebra the series `(1 + h) id` agrees
with the identity in order zero and is no morphism. -/
theorem exists_not_isHom_id_add [Nontrivial k] :
    ∃ A : QUEAlgebra k g, A.IsHom A (seriesConst LinearMap.id) ∧
      ¬ A.IsHom A (fun n => if n ≤ 1 then LinearMap.id else 0) := by
  obtain ⟨A, -, hu, -⟩ := exists_que_const k g
  refine ⟨A, isHom_id A, fun h => ?_⟩
  have h1 := congr($(h.map_unit) 1 1)
  simp [seriesComp, Finset.Nat.antidiagonal_succ, seriesConst, hu] at h1
  exact one_ne_zero' h1

/-- **Property.** A morphism whose term of index `0` extends `f` carries the cobracket of the
source to that of the target: its classical limit is a morphism of Lie bialgebras. -/
theorem cobracket_map_of_isHom {A : QUEAlgebra k g} {A' : QUEAlgebra k g'}
    {F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g'}
    (h : A.IsHom A' F) (f : g →ₗ⁅k⁆ g')
    (hf : ∀ x, F 0 (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k (f x))
    (x : g) : TensorProduct.map (F 0) (F 0) (A.cobracket x) = A'.cobracket (f x) := by
  have hs : ∀ z, TensorProduct.comm k _ _ (A.comul 0 z) = A.comul 0 z := fun z => by
    rw [A.comul_zero]; exact Coalgebra.comm_comul k z
  have hs' : ∀ z, TensorProduct.comm k _ _ (A'.comul 0 z) = A'.comul 0 z := fun z => by
    rw [A'.comul_zero]; exact Coalgebra.comm_comul k z
  have h1 := congr($(h.map_comul) 1 (UniversalEnvelopingAlgebra.ι k x))
  simp [seriesComp, seriesTensor, Finset.Nat.antidiagonal_succ, hf,
    -UniversalEnvelopingAlgebra.ι_apply] at h1
  have hτ := congrArg (TensorProduct.comm k (UniversalEnvelopingAlgebra k g')
    (UniversalEnvelopingAlgebra k g')) h1
  simp only [map_add, ← TensorProduct.map_comm, hs, hs'] at hτ
  simp only [QUEAlgebra.cobracket, LinearMap.comp_apply, LinearMap.sub_apply, map_sub,
    LieHom.coe_toLinearMap, LinearEquiv.coe_coe]
  linear_combination (norm := abel) h1 - hτ

section Scaling

open PowerSeries (C X coeff mapAlgHom)
open Algebra.TensorProduct (includeLeft includeRight)

/-- **Example with a term of index `1`.** For abelian `g` the algebra map `x ↦ (1 + h) x` is an
automorphism of the undeformed QUE algebra, and its term of index `1` is the identity on `g`. -/
theorem exists_isHom_scaling (hab : ∀ x y : g, ⁅x, y⁆ = 0) :
    ∃ (A : QUEAlgebra k g)
      (F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g),
      A.IsHom A F ∧ ∀ x : g, F 0 (UniversalEnvelopingAlgebra.ι k x) =
          UniversalEnvelopingAlgebra.ι k x ∧
        F 1 (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k x := by
  obtain ⟨A, hm, hu, hc, he⟩ := exists_que_const k g
  set u := (1 + X : PowerSeries (UniversalEnvelopingAlgebra k g))
  have hι : ∀ x y : g, UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y =
      UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := fun x y => by
    have h := LieHom.map_lie (UniversalEnvelopingAlgebra.ι k) x y
    rw [hab, map_zero, LieRing.of_associative_ring_bracket] at h
    exact sub_eq_zero.1 h.symm
  let f : g →ₗ⁅k⁆ PowerSeries (UniversalEnvelopingAlgebra k g) :=
    { toFun := fun x => u * C (UniversalEnvelopingAlgebra.ι k x)
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun c x => by
        ext n
        simp [PowerSeries.coeff_mul_C]
      map_lie' := fun {x y} => by
        have hu' : ∀ z, Commute u z := fun z =>
          (Commute.one_left z).add_left (PowerSeries.commute_X z).symm
        rw [hab, map_zero, map_zero, mul_zero, LieRing.of_associative_ring_bracket, eq_comm,
          sub_eq_zero]
        exact ((((hu' _).mul_right (hu' _)).mul_left (Commute.mul_right (hu' _).symm
          (by rw [Commute, SemiconjBy, ← map_mul, hι, map_mul])))).eq }
  set φ := UniversalEnvelopingAlgebra.lift k f with hφ
  let F : ℕ → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g := fun n =>
    (coeff n).restrictScalars k ∘ₗ φ.toLinearMap
  have hFι : ∀ (n : ℕ) (x : g), F n (UniversalEnvelopingAlgebra.ι k x) =
      coeff n (u * C (UniversalEnvelopingAlgebra.ι k x)) := fun n x => by
    simp [F, hφ, f, UniversalEnvelopingAlgebra.lift_ι_apply, -UniversalEnvelopingAlgebra.ι_apply]
  let Ψ : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :=
    Algebra.TensorProduct.lift ((mapAlgHom includeLeft).comp φ) ((mapAlgHom includeRight).comp φ)
      fun a b => PowerSeries.ext fun n => by
        simp only [AlgHom.comp_apply, PowerSeries.coeff_mul, PowerSeries.mapAlgHom_apply,
          PowerSeries.coeff_map]
        rw [← Finset.Nat.sum_antidiagonal_swap]
        simp
  have hΨ : ∀ n t, coeff n (Ψ t) = seriesTensor F F n t := fun n t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [Ψ]
      erw [Algebra.TensorProduct.lift_tmul]
      simp [seriesTensor, F, PowerSeries.coeff_mul, PowerSeries.mapAlgHom_apply]
  refine ⟨A, F, ⟨?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · rw [hm]
    funext n
    rw [comp_const, const_comp]
    exact TensorProduct.ext' fun a b => by simp [F, seriesTensor, PowerSeries.coeff_mul, map_sum]
  · rw [hu]
    funext n
    refine LinearMap.ext_ring ?_
    rw [comp_const]
    rcases n with _ | n <;> simp [F, seriesConst, PowerSeries.coeff_one]
  · rw [hc]
    funext n
    rw [comp_const, const_comp]
    have h : Ψ.comp (Bialgebra.comulAlgHom k _) =
        (mapAlgHom (Bialgebra.comulAlgHom k _)).comp φ := by
      apply UniversalEnvelopingAlgebra.hom_ext
      refine LieHom.ext fun x => ?_
      simp [Ψ, hφ, f, u, QuasiHopfQUEAlgebra.comul_ι_eq, UniversalEnvelopingAlgebra.lift_ι_apply,
        mul_add, PowerSeries.mapAlgHom_apply, -UniversalEnvelopingAlgebra.ι_apply]
    exact LinearMap.ext fun a => by
      simpa [hΨ, F, PowerSeries.mapAlgHom_apply] using congr(coeff n ($h a))
  · rw [he]
    funext n
    rw [const_comp]
    have h : (mapAlgHom (Bialgebra.counitAlgHom k _)).comp φ =
        (Algebra.ofId k (PowerSeries k)).comp (Bialgebra.counitAlgHom k _) := by
      apply UniversalEnvelopingAlgebra.hom_ext
      refine LieHom.ext fun x => ?_
      simp [hφ, f, u, counit_ι, UniversalEnvelopingAlgebra.lift_ι_apply,
        PowerSeries.mapAlgHom_apply, -UniversalEnvelopingAlgebra.ι_apply]
    refine LinearMap.ext fun a => ?_
    have h' := congr(coeff n ($h a))
    rcases n with _ | n <;>
      simpa [F, seriesConst, PowerSeries.mapAlgHom_apply, PowerSeries.algebraMap_apply] using h'
  · rw [hFι]
    simp [u, -UniversalEnvelopingAlgebra.ι_apply]
  · rw [hFι]
    simp [u, PowerSeries.coeff_mul_C, -UniversalEnvelopingAlgebra.ι_apply]

end Scaling

section Antipode

/-- The Lie algebra of `2 × 2` rational matrices. -/
abbrev L : Type := Matrix (Fin 2) (Fin 2) ℚ

/-- **Non-example.** The antipode of `U(gl₂)` respects unit, comultiplication and counit of the
undeformed QUE algebra, but reverses products: it is no morphism. -/
theorem not_isHom_antipode (A : QUEAlgebra ℚ L) :
    ¬ A.IsHom A (seriesConst (HopfAlgebra.antipode ℚ)) := fun h => by
  let φ : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] L :=
    UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : L →ₗ⁅ℚ⁆ L)
  let x : L := !![0, 1; 0, 0]
  let y : L := !![0, 0; 1, 0]
  have h1 := congrArg φ ((isHom_zero h).1 (UniversalEnvelopingAlgebra.ι ℚ x)
    (UniversalEnvelopingAlgebra.ι ℚ y))
  simp only [seriesConst, Pi.single_eq_same, HopfAlgebra.antipode_mul_antidistrib, map_mul] at h1
  have hS : ∀ z : L, φ (HopfAlgebra.antipode ℚ (UniversalEnvelopingAlgebra.ι ℚ z)) = -z := by
    intro z
    rw [show HopfAlgebra.antipode ℚ (UniversalEnvelopingAlgebra.ι ℚ z) =
      UniversalEnvelopingAlgebra.antipode ℚ L (UniversalEnvelopingAlgebra.ι ℚ z) from rfl]
    simp [φ, UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]
  rw [hS, hS] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp [x, y, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Antipode

section Square

/-- The map `z ↦ z (ι 1)²` on the one-dimensional Lie algebra. -/
def squareLieHom : ℚ →ₗ⁅ℚ⁆ UniversalEnvelopingAlgebra ℚ ℚ :=
  { LinearMap.toSpanSingleton ℚ _
      (UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) * UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ)) with
    map_lie' := fun {x y} => by
      rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, mul_comm x y,
        sub_self]
      simp only [LinearMap.toFun_eq_coe, map_zero, LinearMap.toSpanSingleton_apply,
        smul_mul_smul_comm, mul_comm x y, sub_self] }

/-- **Non-example.** On `U(ℚ) = ℚ[x]` the algebra map `x ↦ x²` respects products, unit and
counit, but not the comultiplication: it is no morphism. -/
theorem not_isHom_square (A : QUEAlgebra ℚ ℚ) :
    ¬ A.IsHom A (seriesConst
      (UniversalEnvelopingAlgebra.lift ℚ squareLieHom).toLinearMap) := fun h => by
  let φ : UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] ℚ :=
    UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)
  set x := UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) with hx
  have hφ : φ x = 1 := by
    simp [φ, hx, UniversalEnvelopingAlgebra.lift_ι_apply, -UniversalEnvelopingAlgebra.ι_apply]
  have hsq : UniversalEnvelopingAlgebra.lift ℚ squareLieHom x = x * x := by
    rw [hx, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact one_smul ℚ _
  have hΔ : UniversalEnvelopingAlgebra.lift ℚ (UniversalEnvelopingAlgebra.primitiveLieHom ℚ ℚ) x =
      x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] x := by
    rw [hx, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have h1 := LinearMap.congr_fun (isHom_zero h).2.2.1 x
  simp only [seriesConst, Pi.single_eq_same, A.comul_zero, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, hsq] at h1
  replace h1 : TensorProduct.map (UniversalEnvelopingAlgebra.lift ℚ squareLieHom).toLinearMap
      (UniversalEnvelopingAlgebra.lift ℚ squareLieHom).toLinearMap
      (UniversalEnvelopingAlgebra.lift ℚ (UniversalEnvelopingAlgebra.primitiveLieHom ℚ ℚ) x) =
      UniversalEnvelopingAlgebra.lift ℚ (UniversalEnvelopingAlgebra.primitiveLieHom ℚ ℚ) (x * x) :=
    h1
  simp only [map_mul, hΔ, map_add, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, hsq, map_one,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h1
  have h2 := congrArg (fun t => LinearMap.mul' ℚ ℚ (Algebra.TensorProduct.map φ φ t)) h1
  simp [hφ] at h2

end Square

end QuantizationHomSanity

end
