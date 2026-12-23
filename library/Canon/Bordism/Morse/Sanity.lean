/-
Tests for adapted Morse functions, slicings and the operator of a Morse decomposition.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.Bordism.DiscQuartic
import Canon.Lemmas.Bordism.ElementarySlab
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Bordism.MorseAdapted
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.MorseStateSum
import Canon.Lemmas.Bordism.MorseTorus
import Canon.Lemmas.Bordism.MorseTwoLevels
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.Bordism.TrivialCobordism
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.MorseScalar

/-!
# Tests for `Canon.Bordism.Morse`

* The operator of a slab (`morseOperator.cospan`): the unit, the counit, the product and the
  coproduct of the four elementary cobordisms, the identity and the permutations on unions of
  cylinders, cylinders next to a pair of pants, and independence of the conventions.
* Adapted Morse functions: values on the boundary and in the interior, critical values, the
  height function of a cylinder, and functions on a cylinder that are not adapted: constants,
  `t / 2` and `(1 + t) / 2` (wrong values on one end), `3 t² - 2 t³` (critical points on the
  boundary) and `4 (t - 1/2)³ + 1/2` (degenerate critical points).
* Slicings: levels, slabs and circles; the slicing of the height function of a cylinder.
* The operator of a cylinder: for every adapted Morse function without critical points and every
  slicing it is the permutation of the tensor factors given by the two orderings.
* Critical points and slabs: a slicing has as many slabs as the function has critical points, and
  these are finite in number.
* Elementary cobordisms: with one slab the operator is the operator of the pattern of the
  bordism; on a connected bordism it is the unit, the counit, the product or the coproduct
  according to the numbers of circles of the two ends.
* Time reversal: `1 - f` is adapted to the reversed bordism.
* The disc: the function `(1 + ‖z‖²) / 2` of the standard disc is an adapted Morse function with
  one critical point, of index `0`; its operator is the unit, and the operator of the reversed
  function on the reversed disc is the counit.  On the disc, the reversed disc and the two pairs
  of pants, every adapted Morse function with one critical point gives the unit, the counit, the
  product and the coproduct.
* A saddle: each of the two pairs of pants has an adapted Morse function with exactly one critical
  point, which is neither a local minimum nor a local maximum and has index `1`.
* Every Morse function: on the disc, the reversed disc, the two pairs of pants and the cylinders,
  every adapted Morse function, with any number of critical points, and every slicing of it give
  the unit, the counit, the product, the coproduct and the permutation of the factors.
* Two slabs: the union of two discs has an adapted Morse function with two critical points; its
  slicings have two slabs and its operator is `1 ↦ 1 ⊗ 1`.
* A degenerate critical point on a surface: on the standard disc the function `(1 + ‖z‖⁴) / 2`
  has every property of an adapted Morse function but one, its critical point is degenerate.
* The forms of the slabs: the circles of every level are homeomorphic to the circle; each slab
  is a union of cylinders except for the component of its critical point, which is a disc with
  outgoing boundary, a disc with incoming boundary or a pair of pants according to the index
  `0`, `2` or `1`; the number of circles goes up by one at index `0`, down by one at index `2`,
  and up or down by one at index `1`.  A function with two critical points has two slabs.
* The sphere: the disc glued with the disc with incoming boundary has an adapted Morse function
  with a minimum and a maximum; one circle lies between its two slabs and its operator is the
  multiplication by `ε (1)`.
* A birth followed by a merge: a connected bordism with a slab that is not connected; the
  operator, computed from the components of the slabs, is the identity of `C`, and the minimum
  lies in no component of the first slab that is attached to an incoming circle.
* The handle: the reversed pair of pants glued with the pair of pants has an adapted Morse
  function with two saddles; for every Morse function its operator is the product after the
  coproduct, which for the dual numbers sends `1` to `2 ε` and is not the identity: the operator
  sees the genus.
* The torus: the closed surface glued from the disc, the two pairs of pants and the disc with
  incoming boundary has an adapted Morse function with a minimum, two saddles and a maximum;
  its slicings have four slabs, with one, two and one circles between them, and its operator is
  the multiplication by `ε (μ (Δ 1))`, which is the rank of `C` when `C` is a free module.
* Time reversal and the adjoint: the operator of the reversed bordism is the adjoint of the
  operator of the bordism for the Frobenius pairing of the tensor powers of `C`.
-/

namespace BordismB

namespace MorseSanity

open scoped Manifold ContDiff TensorProduct
open morseOperator

section Cospan

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
variable {P : Type*} {m m' : ℕ}

/-- The operator of a slab on a pure tensor.  Let `A` be the set of the components that meet an
incoming but no outgoing circle, `F K` the set of the incoming circles of the component `K`,
`S` the set of the outgoing circles that are the first of their component, and `B` the set of
the pairs `b' < b` of outgoing circles of one component with `b'` the first.  The value is the
product of the scalars `ε (∏ a ∈ F K, x a)` for `K ∈ A`, of the pure tensor with
`∏ a ∈ F K, x a` at the first outgoing circle of each component `K` and `1` elsewhere, and of
the copairings `Δ 1` placed at the pairs of `B`. -/
theorem cospan_tprod_eq (inc : Fin m → P) (out : Fin m' → P) (x : Fin m → C)
    (A : Finset P) (F : P → Finset (Fin m)) (S : Finset (Fin m')) (B : Finset (Fin m' × Fin m'))
    (hA : ∀ K, K ∈ A ↔ (∃ a, inc a = K) ∧ ∀ b, out b ≠ K)
    (hF : ∀ K a, a ∈ F K ↔ inc a = K)
    (hS : ∀ b, b ∈ S ↔ ∀ b', b' < b → out b' ≠ out b)
    (hB : ∀ r, r ∈ B ↔ r.1 ∈ S ∧ r.1 < r.2 ∧ out r.1 = out r.2) :
    cospan k C inc out (PiTensorProduct.tprod k x) =
      (∏ K ∈ A, Coalgebra.counit (R := k) (∏ a ∈ F K, x a)) •
        (PiTensorProduct.tprod k (fun b => if b ∈ S then ∏ a ∈ F (out b), x a else 1) *
          ∏ r ∈ B, copairAt k C r.1 r.2) := by
  classical
  have hfib : ∀ K, fiberProd C inc x K = ∏ a ∈ F K, x a := fun K =>
    Finset.prod_congr (Finset.ext fun a => by simp [hF]) fun _ _ => rfl
  have hfirst : ∀ b, IsFirst out b ↔ b ∈ S := fun b => (hS b).symm
  rw [cospan, PiTensorProduct.lift.tprod]
  change cospanFun k C inc out x = _
  unfold cospanFun
  congr 1
  · exact Finset.prod_congr (Finset.ext fun K => by simp [hA, Set.mem_range]) fun K _ => by
      rw [hfib]
  · congr 1
    · congr 1
      funext b
      simp only [hfirst, hfib]
    · exact Finset.prod_congr (Finset.ext fun r => by simp [hB, hfirst]) fun _ _ => rfl

/-- When the outgoing circles lie in pairwise different components of the slab, the operator
multiplies the entries of the incoming circles of each component, puts the product at the
outgoing circle of the component, and applies the counit to it when there is none. -/
theorem cospan_tprod_of_injective [DecidableEq P] (inc : Fin m → P) (out : Fin m' → P)
    (hout : Function.Injective out) (x : Fin m → C) :
    cospan k C inc out (PiTensorProduct.tprod k x) =
      (∏ K ∈ (Finset.univ.image inc).filter (fun K => ∀ b, out b ≠ K),
          Coalgebra.counit (R := k) (∏ a ∈ Finset.univ.filter (fun a => inc a = K), x a)) •
        PiTensorProduct.tprod k
          (fun b => ∏ a ∈ Finset.univ.filter (fun a => inc a = out b), x a) := by
  rw [cospan_tprod_eq k C inc out x ((Finset.univ.image inc).filter (fun K => ∀ b, out b ≠ K))
    (fun K => Finset.univ.filter (fun a => inc a = K)) Finset.univ ∅ (fun K => by simp)
    (fun K a => by simp) (fun b => by simpa using fun b' hb' h => hb'.ne (hout h))
    (fun r => by simpa using fun h h' => h.ne (hout h'))]
  simp

/-- A union of cylinders: when every component of the slab contains exactly one incoming and one
outgoing circle, the operator permutes the tensor factors, the factor of an incoming circle going
to the position of the outgoing circle of its component. -/
theorem cospan_eq_reindex (inc : Fin m → P) (out : Fin m' → P) (σ : Fin m ≃ Fin m')
    (hout : Function.Injective out) (h : ∀ a, out (σ a) = inc a) :
    cospan k C inc out = (PiTensorProduct.reindex k (fun _ => C) σ).toLinearMap := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  have hinc : ∀ b a, inc a = out b ↔ a = σ.symm b := by
    intro b a
    rw [← h a, hout.eq_iff, Equiv.eq_symm_apply]
  have hrange : (Finset.univ.image inc).filter (fun K => ∀ b, out b ≠ K) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun K hK hb => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
    exact hb (σ a) (h a)
  simp only [LinearMap.compMultilinearMap_apply, cospan_tprod_of_injective k C inc out hout,
    hrange, Finset.prod_empty, one_smul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  congr 1
  funext b
  simp [hinc, Finset.filter_eq']

/-- The operator of a cylinder is the identity. -/
theorem cospan_id (inc : Fin m → P) (hinc : Function.Injective inc) :
    cospan k C inc inc = LinearMap.id := by
  rw [cospan_eq_reindex k C inc inc (_root_.Equiv.refl _) hinc fun _ => rfl]
  ext x
  simp

/-- A disc with outgoing boundary gives the unit `k → C`, `1 ↦ 1`. -/
theorem cospan_unit :
    cospan k C (![] : Fin 0 → Fin 1) ![0] (PiTensorProduct.tprod k ![]) =
      PiTensorProduct.tprod k ![1] := by
  rw [cospan_tprod_eq k C _ _ _ ∅ (fun _ => ∅) {0} ∅ (by decide) (by decide) (by decide)
    (by decide)]
  simp only [Finset.prod_empty, one_smul, mul_one]
  exact congrArg _ (funext fun b => by fin_cases b; simp)

/-- A disc with incoming boundary gives the counit `C → k`. -/
theorem cospan_counit (x : C) :
    cospan k C ![0] (![] : Fin 0 → Fin 1) (PiTensorProduct.tprod k ![x]) =
      Coalgebra.counit (R := k) x • PiTensorProduct.tprod k ![] := by
  rw [cospan_tprod_eq k C _ _ _ {0} (fun _ => {0}) ∅ ∅ (by decide) (by decide) (by decide)
    (by decide)]
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, Matrix.cons_val_fin_one]
  exact congrArg _ (congrArg _ (funext fun b => b.elim0))

/-- A pair of pants with two incoming circles and one outgoing circle gives the product. -/
theorem cospan_mul (x y : C) :
    cospan k C ![0, 0] (![0] : Fin 1 → Fin 1) (PiTensorProduct.tprod k ![x, y]) =
      PiTensorProduct.tprod k ![x * y] := by
  rw [cospan_tprod_eq k C _ _ _ ∅ (fun _ => Finset.univ) {0} ∅ (by decide) (by decide)
    (by decide) (by decide)]
  simp only [Finset.prod_empty, one_smul, mul_one]
  exact congrArg _ (funext fun b => by fin_cases b; simp [Fin.prod_univ_two])

/-- A pair of pants with two incoming circles and one outgoing circle, next to a cylinder that
crosses it: the first and the third factor are multiplied, and the second factor goes to the
first position. -/
theorem cospan_mul_cylinder (x y z : C) :
    cospan k C ![0, 1, 0] (![1, 0] : Fin 2 → Fin 2) (PiTensorProduct.tprod k ![x, y, z]) =
      PiTensorProduct.tprod k ![y, x * z] := by
  rw [cospan_tprod_eq k C _ _ _ ∅ ![{0, 2}, {1}] Finset.univ ∅ (by decide) (by decide)
    (by decide) (by decide)]
  simp only [Finset.prod_empty, one_smul, mul_one]
  exact congrArg _ (funext fun b => by fin_cases b <;> simp)

/-- The copairing `Δ 1 = ∑ φᵢ ⊗ ψᵢ`, placed at two positions `b'` and `b`, is the sum of the
pure tensors with `φᵢ` at `b'`, `ψᵢ` at `b` and `1` elsewhere. -/
theorem copairAt_eq_sum {ι : Type*} (s : Finset ι) (φ ψ : ι → C)
    (h : Coalgebra.comul (R := k) (1 : C) = ∑ i ∈ s, φ i ⊗ₜ[k] ψ i) (b' b : Fin m') :
    copairAt k C b' b =
      ∑ i ∈ s, PiTensorProduct.tprod k (Pi.mulSingle b' (φ i) * Pi.mulSingle b (ψ i)) := by
  classical
  unfold copairAt
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  rfl

/-- A pair of pants with one incoming circle and two outgoing circles gives
`x ↦ ∑ x φᵢ ⊗ ψᵢ`, where `Δ 1 = ∑ φᵢ ⊗ ψᵢ`. -/
theorem cospan_comul_of_comul_one {ι : Type*} (s : Finset ι) (φ ψ : ι → C)
    (h : Coalgebra.comul (R := k) (1 : C) = ∑ i ∈ s, φ i ⊗ₜ[k] ψ i) (x : C) :
    cospan k C ![0] (![0, 0] : Fin 2 → Fin 1) (PiTensorProduct.tprod k ![x]) =
      ∑ i ∈ s, PiTensorProduct.tprod k ![x * φ i, ψ i] := by
  rw [cospan_tprod_eq k C _ _ _ ∅ (fun _ => {0}) {0} {(0, 1)} (by decide) (by decide)
    (by decide) (by decide)]
  simp only [Finset.prod_empty, one_smul, Finset.prod_singleton, copairAt_eq_sum k C s φ ψ h,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (funext fun b => by fin_cases b <;> simp)

/-- The source's form of the operator of a pair of pants with one incoming and two outgoing
circles: for bases `φᵢ` and `φⁱ` of a commutative Frobenius algebra with `θ (φᵢ φʲ) = δᵢⱼ` it
is `x ↦ ∑ x φᵢ ⊗ φⁱ`. -/
theorem cospan_comul_of_basis [FrobeniusAlgebra k C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ φ' : Module.Basis ι k C)
    (h : ∀ i j, Coalgebra.counit (R := k) (φ i * φ' j) = if i = j then 1 else 0) (x : C) :
    cospan k C ![0] (![0, 0] : Fin 2 → Fin 1) (PiTensorProduct.tprod k ![x]) =
      ∑ i, PiTensorProduct.tprod k ![x * φ i, φ' i] := by
  have h₁ : ∀ a : C, ∑ i, (Coalgebra.counit (R := k) (a * φ i)) • φ' i = a := by
    intro a
    conv_rhs => rw [← φ'.sum_repr a]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    calc Coalgebra.counit (R := k) (a * φ i)
        = Coalgebra.counit (R := k) ((∑ j, φ'.repr a j • φ' j) * φ i) := by rw [φ'.sum_repr]
      _ = ∑ j, φ'.repr a j * Coalgebra.counit (R := k) (φ i * φ' j) := by
        simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
          mul_comm (φ' _) (φ i)]
      _ = φ'.repr a i := by simp [h]
  have h₂ := FrobeniusAlgebra.comul_apply_of_copairing (R := k) Finset.univ φ φ' h₁ 1
  simp only [one_mul] at h₂
  exact cospan_comul_of_comul_one k C Finset.univ φ φ' h₂ x

/-- The operator of a pair of pants with one incoming and two outgoing circles is the coproduct
of the Frobenius algebra, read in the two tensor factors. -/
theorem cospan_comul [FrobeniusAlgebra k C] (x : C) :
    cospan k C ![0] (![0, 0] : Fin 2 → Fin 1) (PiTensorProduct.tprod k ![x]) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)
        (Coalgebra.comul (R := k) x) := by
  obtain ⟨S, hS⟩ := FrobeniusAlgebra.exists_comul_one_eq_sum k C
  rw [cospan_comul_of_comul_one k C S Prod.fst Prod.snd hS.symm,
    FrobeniusAlgebra.comul_eq_sum_mul_tmul S Prod.fst Prod.snd hS, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (funext fun b => by fin_cases b <;> simp)

/-- The two outgoing circles of a pair of pants play the same role when `C` is a commutative
Frobenius algebra: exchanging the two tensor factors does not change the value.  So the choice
of the first outgoing circle of a component in the definition of the operator is harmless. -/
theorem reindex_swap_cospan_comul [FrobeniusAlgebra k C] (x : C) :
    PiTensorProduct.reindex k (fun _ : Fin 2 => C) (Equiv.swap 0 1)
        (cospan k C ![0] (![0, 0] : Fin 2 → Fin 1) (PiTensorProduct.tprod k ![x])) =
      cospan k C ![0] (![0, 0] : Fin 2 → Fin 1) (PiTensorProduct.tprod k ![x]) := by
  have hco : Coalgebra.IsCocomm k C := FrobeniusAlgebra.isCocomm
  set L : C ⊗[k] C →ₗ[k] ⨂[k]^2 C := (Algebra.TensorProduct.productMap
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)).toLinearMap with hL
  have key : (PiTensorProduct.reindex k (fun _ : Fin 2 => C) (Equiv.swap 0 1)).toLinearMap ∘ₗ L =
      L ∘ₗ (TensorProduct.comm k C C).toLinearMap := by
    refine TensorProduct.ext' fun a b => ?_
    simp only [hL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      AlgHom.toLinearMap_apply, Algebra.TensorProduct.productMap_apply_tmul,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      TensorProduct.comm_tmul]
    erw [PiTensorProduct.reindex_tprod]
    exact congrArg _ (funext fun c => by fin_cases c <;> simp [mul_comm])
  rw [cospan_comul]
  have := LinearMap.congr_fun key (Coalgebra.comul (R := k) x)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Coalgebra.comm_comul] at this
  exact this

/-- The operator of a slab depends only on the pattern in which its circles lie in its
components, not on the names of the components. -/
theorem cospan_comp_injective {P' : Type*} (inc : Fin m → P) (out : Fin m' → P) (g : P → P')
    (hg : Function.Injective g) :
    cospan k C (g ∘ inc) (g ∘ out) = cospan k C inc out := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  simp only [LinearMap.compMultilinearMap_apply]
  rw [cospan_tprod_eq k C inc out x
      ((Finset.univ.image inc).filter (fun K => ∀ b, out b ≠ K))
      (fun K => Finset.univ.filter (fun a => inc a = K))
      (Finset.univ.filter (fun b => ∀ b', b' < b → out b' ≠ out b))
      (Finset.univ.filter (fun r : Fin m' × Fin m' =>
        (∀ b', b' < r.1 → out b' ≠ out r.1) ∧ r.1 < r.2 ∧ out r.1 = out r.2))
      (fun K => by simp) (fun K a => by simp) (fun b => by simp) (fun r => by simp),
    cospan_tprod_eq k C (g ∘ inc) (g ∘ out) x
      (((Finset.univ.image inc).filter (fun K => ∀ b, out b ≠ K)).image g)
      (fun K' => Finset.univ.filter (fun a => g (inc a) = K'))
      (Finset.univ.filter (fun b => ∀ b', b' < b → out b' ≠ out b))
      (Finset.univ.filter (fun r : Fin m' × Fin m' =>
        (∀ b', b' < r.1 → out b' ≠ out r.1) ∧ r.1 < r.2 ∧ out r.1 = out r.2))
      (fun K' => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply]
        constructor
        · rintro ⟨K, ⟨⟨a, rfl⟩, hK⟩, rfl⟩
          exact ⟨⟨a, rfl⟩, fun b hb => hK b (hg hb)⟩
        · rintro ⟨⟨a, rfl⟩, hK⟩
          exact ⟨inc a, ⟨⟨a, rfl⟩, fun b hb => hK b (congrArg g hb)⟩, rfl⟩)
      (fun K' a => by simp) (fun b => by simp [hg.eq_iff]) (fun r => by simp [hg.eq_iff]),
    Finset.prod_image fun K _ K' _ h => hg h]
  simp [hg.eq_iff]

/-- Gluing a disc with outgoing boundary to one leg of a pair of pants with two incoming
circles gives a cylinder: the unit of `C` is a unit for the product. -/
theorem cospan_mul_cospan_unit (x : C) :
    cospan k C ![0, 0] (![0] : Fin 1 → Fin 1)
        (cospan k C (![1] : Fin 1 → Fin 2) ![0, 1] (PiTensorProduct.tprod k ![x])) =
      PiTensorProduct.tprod k ![x] := by
  have h : cospan k C (![1] : Fin 1 → Fin 2) ![0, 1] (PiTensorProduct.tprod k ![x]) =
      PiTensorProduct.tprod k ![1, x] := by
    rw [cospan_tprod_eq k C _ _ _ ∅ ![∅, {0}] Finset.univ ∅ (by decide) (by decide)
      (by decide) (by decide)]
    simp only [Finset.prod_empty, one_smul, mul_one]
    exact congrArg _ (funext fun b => by fin_cases b <;> simp)
  rw [h, cospan_mul, one_mul]

end Cospan

section Concrete

/-- For the Frobenius algebra `ℚ × ℚ`, with `Δ 1 = e₁ ⊗ e₁ + e₂ ⊗ e₂`, the operator of a pair
of pants with two outgoing circles sends the idempotent `e₁` to `e₁ ⊗ e₁`. -/
theorem cospan_comul_prod :
    cospan ℚ (ℚ × ℚ) ![0] (![0, 0] : Fin 2 → Fin 1)
        (PiTensorProduct.tprod ℚ ![((1 : ℚ), (0 : ℚ))]) =
      PiTensorProduct.tprod ℚ ![((1 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))] := by
  have h : Coalgebra.comul (R := ℚ) (1 : ℚ × ℚ) =
      ∑ i : Fin 2, (![((1 : ℚ), (0 : ℚ)), (0, 1)] : Fin 2 → ℚ × ℚ) i ⊗ₜ[ℚ]
        (![((1 : ℚ), (0 : ℚ)), (0, 1)] : Fin 2 → ℚ × ℚ) i := by
    simp [Fin.sum_univ_two, Prod.comul_apply]
  have h0 : PiTensorProduct.tprod ℚ (![((0 : ℚ), (0 : ℚ)), (0, 1)] : Fin 2 → ℚ × ℚ) = 0 :=
    (PiTensorProduct.tprod ℚ).map_coord_zero 0 (by simp)
  rw [cospan_comul_of_comul_one ℚ (ℚ × ℚ) Finset.univ _ _ h, Fin.sum_univ_two]
  simp [h0]

end Concrete

section Adapted

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} (f : AdaptedMorseFunction W)

/-- An adapted Morse function vanishes on the incoming boundary. -/
theorem apply_inCollar_eq_zero (p : EuclideanHalfSpace 1 × M.carrier) (hp : p.1.1 0 = 0) :
    f.toFun (W.inCollar p) = 0 := by
  have h : W.inCollar p ∈ f.toFun ⁻¹' {0} := by
    rw [f.preimage_zero]
    exact ⟨p, hp, rfl⟩
  exact h

/-- An adapted Morse function takes the value `1` on the outgoing boundary. -/
theorem apply_outCollar_eq_one (p : EuclideanHalfSpace 1 × N.carrier) (hp : p.1.1 0 = 0) :
    f.toFun (W.outCollar p) = 1 := by
  have h : W.outCollar p ∈ f.toFun ⁻¹' {1} := by
    rw [f.preimage_one]
    exact ⟨p, hp, rfl⟩
  exact h

/-- The boundary of the bordism is the union of the level sets of an adapted Morse function at
`0` and at `1`. -/
theorem boundary_eq_preimage :
    (𝓡∂ (m + 1)).boundary W.carrier = f.toFun ⁻¹' {0} ∪ f.toFun ⁻¹' {1} := by
  rw [W.boundary_eq, f.preimage_zero, f.preimage_one]

/-- An adapted Morse function takes its values strictly between `0` and `1` exactly at the
interior points of the bordism. -/
theorem apply_mem_Ioo_iff (x : W.carrier) :
    f.toFun x ∈ Set.Ioo (0 : ℝ) 1 ↔ (𝓡∂ (m + 1)).IsInteriorPoint x := by
  have hb : (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ f.toFun x = 0 ∨ f.toFun x = 1 := by
    have h := Set.ext_iff.1 (boundary_eq_preimage f) x
    exact h
  have h01 := f.mem_Icc x
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, hb, not_or, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.1.ne', h.2.ne⟩, fun h => ⟨lt_of_le_of_ne h01.1 (Ne.symm h.1),
    lt_of_le_of_ne h01.2 h.2⟩⟩

/-- The critical values of an adapted Morse function lie strictly between `0` and `1`. -/
theorem apply_mem_Ioo_of_isCriticalPoint {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x) : f.toFun x ∈ Set.Ioo (0 : ℝ) 1 :=
  (apply_mem_Ioo_iff f x).2 (f.isInteriorPoint x hx)

/-- The points of the boundary are not critical points of an adapted Morse function. -/
theorem not_isCriticalPoint_of_isBoundaryPoint {x : W.carrier}
    (hx : (𝓡∂ (m + 1)).IsBoundaryPoint x) :
    ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x := fun h =>
  ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1 (f.isInteriorPoint x h) hx

/-- Each critical level of an adapted Morse function contains exactly one critical point. -/
theorem subsingleton_critical_level (c : ℝ) :
    {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x ∧ f.toFun x = c}.Subsingleton :=
  fun _ hx _ hy => f.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)

/-- An adapted Morse function is continuous. -/
theorem continuous_toFun : Continuous f.toFun := f.contMDiff_toFun.continuous

end Adapted

section Cylinder

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-- The height function `(t, x) ↦ t` of the cylinder `[0, 1] × M` is a Morse function adapted to
the cylinder; it has no critical point. -/
noncomputable def cylinderMorse : AdaptedMorseFunction (cylinder M) where
  toFun := cylinderHeight M
  contMDiff_toFun := contMDiff_cylinderHeight M
  preimage_zero := cylinderHeight_preimage_zero M
  preimage_one := cylinderHeight_preimage_one M
  mem_Icc := cylinderHeight_mem_Icc M
  nondegenerate := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)
  isInteriorPoint := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)
  injOn := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)

/-- The height function of a cylinder has no critical point. -/
theorem not_isCriticalPoint_cylinderMorse (x : (cylinder M).carrier) :
    ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (cylinderMorse M).toFun x :=
  not_isCriticalPoint_cylinderHeight M x

/-- A constant function on a nonempty cylinder is not an adapted Morse function. -/
theorem not_exists_adaptedMorseFunction_const [Nonempty M.carrier] (c : ℝ) :
    ¬ ∃ f : AdaptedMorseFunction (cylinder M), ∀ x, f.toFun x = c := by
  rintro ⟨f, hf⟩
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have h0 := apply_inCollar_eq_zero f (Manifold.halfLineMk 0, y) (by simp [Manifold.halfLineMk])
  have h1 := apply_outCollar_eq_one f (Manifold.halfLineMk 0, y) (by simp [Manifold.halfLineMk])
  rw [hf] at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-- Half the height function of a nonempty cylinder is not an adapted Morse function: it does
not reach the value `1` on the outgoing boundary. -/
theorem not_exists_adaptedMorseFunction_half [Nonempty M.carrier] :
    ¬ ∃ f : AdaptedMorseFunction (cylinder M), ∀ x, f.toFun x = cylinderHeight M x / 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have h1 := apply_outCollar_eq_one f (Manifold.halfLineMk 0, y) (by simp [Manifold.halfLineMk])
  have h2 := (cylinderHeight_mem_Icc M ((cylinder M).outCollar (Manifold.halfLineMk 0, y))).2
  rw [hf] at h1
  linarith

/-- Half the height function plus one half, `(1 + t) / 2`, is not an adapted Morse function on a
nonempty cylinder, although it is smooth without critical points and takes the value `1` exactly
on the outgoing boundary: it does not vanish on the incoming boundary. -/
theorem not_exists_adaptedMorseFunction_half_add [Nonempty M.carrier] :
    ¬ ∃ f : AdaptedMorseFunction (cylinder M), ∀ x, f.toFun x = (1 + cylinderHeight M x) / 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have h0 := apply_inCollar_eq_zero f (Manifold.halfLineMk 0, y) (by simp [Manifold.halfLineMk])
  have h2 := (cylinderHeight_mem_Icc M ((cylinder M).inCollar (Manifold.halfLineMk 0, y))).1
  rw [hf] at h0
  linarith

/-- The function `3 t² - 2 t³` of the height `t` of a nonempty cylinder is not an adapted Morse
function, although it is smooth with the right level sets at `0` and `1`: the points of the
boundary are critical. -/
theorem not_exists_adaptedMorseFunction_smoothstep [Nonempty M.carrier] :
    ¬ ∃ f : AdaptedMorseFunction (cylinder M),
      ∀ x, f.toFun x = 3 * cylinderHeight M x ^ 2 - 2 * cylinderHeight M x ^ 3 := by
  rintro ⟨f, hf⟩
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  set x := (cylinder M).inCollar (Manifold.halfLineMk 0, y) with hx
  have hx0 : cylinderHeight M x = 0 := by
    have : x ∈ cylinderHeight M ⁻¹' {0} := by
      rw [cylinderHeight_preimage_zero]
      exact ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    exact this
  have hfun : f.toFun = (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) ∘ cylinderHeight M := funext hf
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3)
      (3 * (2 * t) - 2 * (3 * t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (2 * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
    exact h1.sub h2
  have hcrit : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x := by
    rw [hfun]
    refine (isCriticalPoint_comp_cylinderHeight_iff M x (hg _)).2 ?_
    rw [hx0]
    norm_num
  refine not_isCriticalPoint_of_isBoundaryPoint f ?_ hcrit
  have : x ∈ (𝓡∂ (m + 1)).boundary (cylinder M).carrier := by
    rw [(cylinder M).boundary_eq]
    exact Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩
  exact this

/-- The function `4 (t - 1/2)³ + 1/2` of the height `t` of a nonempty cylinder is not an adapted
Morse function, although it is smooth with the right level sets at `0` and `1` and all its
critical points are interior: the points at height `1/2` are critical and the Hessian vanishes
there.  Over a one-point manifold this is the only clause that fails. -/
theorem not_exists_adaptedMorseFunction_cubic [Nonempty M.carrier] :
    ¬ ∃ f : AdaptedMorseFunction (cylinder M),
      ∀ x, f.toFun x = 4 * (cylinderHeight M x - 1 / 2) ^ 3 + 1 / 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨y⟩ := ‹Nonempty M.carrier›
  have hfun : f.toFun = (fun t : ℝ => 4 * (t - 1 / 2) ^ 3 + 1 / 2) ∘ cylinderHeight M := funext hf
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 4 * (t - 1 / 2) ^ 3 + 1 / 2)
      (4 * (3 * (t - 1 / 2) ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3) (3 * (t - 1 / 2) ^ 2) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).fun_pow 3
    exact (h1.const_mul (4 : ℝ)).add_const (1 / 2 : ℝ)
  have hg2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 4 * (3 * (t - 1 / 2) ^ 2))
      (4 * (3 * (2 * (t - 1 / 2)))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).fun_pow 2
    exact (h1.const_mul (3 : ℝ)).const_mul (4 : ℝ)
  have hderiv : deriv (fun t : ℝ => 4 * (t - 1 / 2) ^ 3 + 1 / 2) =
      fun t : ℝ => 4 * (3 * (t - 1 / 2) ^ 2) := funext fun t => (hg t).deriv
  set x := (cylinderDiffeomorph M).symm (⟨1 / 2, by norm_num, by norm_num⟩, y) with hx
  have hx2 : cylinderHeight M x = 1 / 2 := cylinderHeight_symm_apply M _ _
  have hcrit : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x := by
    rw [hfun]
    refine (isCriticalPoint_comp_cylinderHeight_iff M _ (hg _)).2 ?_
    rw [hx2]
    norm_num
  have hnd := f.nondegenerate x hcrit
  rw [hfun] at hnd
  refine Manifold.not_isNondegenerateCriticalPoint_comp
    ((contMDiff_cylinderHeight M x).of_le (by decide)) ?_ ?_ ?_ hnd
  · exact ContDiff.contDiffAt (by fun_prop)
  · rw [(hg _).deriv, hx2]
    norm_num
  · rw [hderiv, (hg2 _).deriv, hx2]
    norm_num

end Cylinder

section Slicing

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- A slicing has at least one slab. -/
theorem slabs_pos : 0 < s.slabs := by
  rcases Nat.eq_zero_or_pos s.slabs with h | h
  · have h0 : (0 : Fin (s.slabs + 1)) = Fin.last s.slabs := by
      ext
      simp [h]
    have := s.level_zero
    rw [h0, s.level_last] at this
    exact absurd this one_ne_zero
  · exact h

/-- The levels of a slicing lie in `[0, 1]`. -/
theorem level_mem_Icc (i : Fin (s.slabs + 1)) : s.level i ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← s.level_zero]
    exact s.strictMono_level.monotone (Fin.zero_le i)
  · rw [← s.level_last]
    exact s.strictMono_level.monotone (Fin.le_last i)

/-- When the Morse function has no critical point, a slicing has exactly one slab. -/
theorem slabs_eq_one_of_forall_not_isCriticalPoint
    (h : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) : s.slabs = 1 := by
  rcases s.existsUnique_critical ⟨0, slabs_pos s⟩ with ⟨x, hx, -⟩ | h1
  · exact absurd hx.1 (h x)
  · exact h1.1

/-- When the Morse function has a critical point, each slab of a slicing contains exactly one
critical point, and it lies between the two levels of the slab. -/
theorem existsUnique_isCriticalPoint_slab
    (h : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) :
    ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ x ∈ s.slab i := by
  rcases s.existsUnique_critical i with ⟨x, hx, hu⟩ | h1
  · refine ⟨x, ⟨hx.1, hx.2.1.le, hx.2.2.le⟩, fun y hy => hu y ⟨hy.1, ?_⟩⟩
    exact ⟨lt_of_le_of_ne hy.2.1 (Ne.symm (s.regular y hy.1 _)),
      lt_of_le_of_ne hy.2.2 (s.regular y hy.1 _)⟩
  · obtain ⟨x, hx⟩ := h
    exact absurd hx (h1.2 x)

/-- The circles of a level lie in the level set. -/
theorem circle_subset (i : Fin (s.slabs + 1)) (a : Fin (s.count i)) :
    s.circle i a ⊆ f.toFun ⁻¹' {s.level i} := by
  have h : s.circle i a ∈ Set.range (s.circle i) := ⟨a, rfl⟩
  rw [s.range_circle] at h
  obtain ⟨x, -, hS⟩ := h
  rw [hS]
  exact connectedComponentIn_subset _ _

/-- The circles of a level cover the level set. -/
theorem iUnion_circle (i : Fin (s.slabs + 1)) :
    ⋃ a, s.circle i a = f.toFun ⁻¹' {s.level i} := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun a => circle_subset s i a) fun x hx => ?_
  have h : connectedComponentIn (f.toFun ⁻¹' {s.level i}) x ∈ Set.range (s.circle i) := by
    rw [s.range_circle]
    exact ⟨x, hx, rfl⟩
  obtain ⟨a, ha⟩ := h
  exact Set.mem_iUnion.2 ⟨a, ha ▸ mem_connectedComponentIn hx⟩

/-- The circles of a level are connected. -/
theorem isConnected_circle (i : Fin (s.slabs + 1)) (a : Fin (s.count i)) :
    IsConnected (s.circle i a) := by
  have h : s.circle i a ∈ Set.range (s.circle i) := ⟨a, rfl⟩
  rw [s.range_circle] at h
  obtain ⟨x, hx, hS⟩ := h
  rw [hS]
  exact isConnected_connectedComponentIn_iff.2 hx

/-- Different circles of a level are disjoint. -/
theorem disjoint_circle (i : Fin (s.slabs + 1)) {a b : Fin (s.count i)} (hab : a ≠ b) :
    Disjoint (s.circle i a) (s.circle i b) := by
  rw [Set.disjoint_left]
  intro z hza hzb
  have ha : s.circle i a ∈ Set.range (s.circle i) := ⟨a, rfl⟩
  have hb : s.circle i b ∈ Set.range (s.circle i) := ⟨b, rfl⟩
  rw [s.range_circle] at ha hb
  obtain ⟨x, -, hx⟩ := ha
  obtain ⟨y, -, hy⟩ := hb
  rw [hx] at hza
  rw [hy] at hzb
  exact hab (s.injective_circle i (by
    rw [hx, hy, connectedComponentIn_eq hza, connectedComponentIn_eq hzb]))

/-- A circle of the lower level of a slab lies in the component of the slab attached to it. -/
theorem circle_subset_incoming (i : Fin s.slabs) (a : Fin (s.count i.castSucc)) :
    s.circle i.castSucc a ⊆ s.incoming i a := by
  intro x hx
  have hxl : f.toFun x = s.level i.castSucc := circle_subset s _ a hx
  refine Set.mem_iUnion₂.2 ⟨x, hx, mem_connectedComponentIn ?_⟩
  exact ⟨hxl.ge, hxl.le.trans (s.strictMono_level.monotone (Fin.castSucc_le_succ i))⟩

/-- The component of a slab attached to a circle of its lower level lies in the slab. -/
theorem incoming_subset_slab (i : Fin s.slabs) (a : Fin (s.count i.castSucc)) :
    s.incoming i a ⊆ s.slab i :=
  Set.iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _

/-- A circle of the upper level of a slab lies in the component of the slab attached to it. -/
theorem circle_subset_outgoing (i : Fin s.slabs) (b : Fin (s.count i.succ)) :
    s.circle i.succ b ⊆ s.outgoing i b := by
  intro x hx
  have hxl : f.toFun x = s.level i.succ := circle_subset s _ b hx
  refine Set.mem_iUnion₂.2 ⟨x, hx, mem_connectedComponentIn ?_⟩
  exact ⟨(s.strictMono_level.monotone (Fin.castSucc_le_succ i)).trans hxl.ge, hxl.le⟩

end Slicing

section CylinderSlicing

variable (M : ClosedOrientedManifold 1) {p : ℕ}

/-- The slicing of the height function of a cylinder over a closed oriented `1`-manifold `M`,
for two enumerations of the components of `M`: the single slab is the whole cylinder, between
the levels `0` and `1`, and the circles of the two levels are the components of the two ends in
the given orders. -/
noncomputable def cylinderSlicing (oin oout : Fin p ≃ ConnectedComponents M.carrier) :
    (cylinderMorse M).Slicing oin oout where
  slabs := 1
  level := ![0, 1]
  strictMono_level := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  level_zero := rfl
  level_last := rfl
  regular := fun x hx => absurd hx (not_isCriticalPoint_cylinderHeight M x)
  existsUnique_critical := fun _ => Or.inr ⟨rfl, not_isCriticalPoint_cylinderHeight M⟩
  count := fun _ => p
  circle := fun i a =>
    cylinderSlice M ((![0, 1] : Fin 2 → ℝ) i) ((![oin, oout] : Fin 2 → Fin p ≃ _) i a)
  injective_circle := fun i =>
    (cylinderSlice_injective M (by fin_cases i <;> simp)).comp
      ((![oin, oout] : Fin 2 → Fin p ≃ _) i).injective
  range_circle := fun i =>
    range_cylinderSlice M (by fin_cases i <;> simp) ((![oin, oout] : Fin 2 → Fin p ≃ _) i)
  count_zero := rfl
  count_last := rfl
  circle_zero := fun a => cylinderSlice_zero M (oin a)
  circle_last := fun b => cylinderSlice_one M (oout b)

variable {M} {q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents M.carrier}

/-- **The operator of a cylinder.**  For every adapted Morse function without critical points
on the cylinder over a closed oriented `1`-manifold `M`, and every slicing of it, the operator
is the permutation of the tensor factors: the factor of a component of the incoming boundary
goes to the position of the same component in the outgoing boundary. -/
theorem morseOperator_cylinder {f : AdaptedMorseFunction (cylinder M)}
    (hf : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (s : f.Slicing oin oout)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] :
    morseOperator s k C =
      (PiTensorProduct.reindex k (fun _ => C) (oin.trans oout.symm)).toLinearMap := by
  have h1 := slabs_eq_one_of_forall_not_isCriticalPoint s hf
  obtain ⟨slabs, level, hmono, h0, hlast, hreg, hex, count, circle, hinj, hrange, hc0, hcl,
    hcirc0, hcircl⟩ := s
  dsimp only at h1
  subst h1
  subst hc0
  subst hcl
  have hslab : f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)) = Set.univ := by
    have h0' : level (Fin.castSucc 0) = 0 := h0
    have h1' : level (Fin.succ 0) = 1 := hlast
    rw [h0', h1']
    exact Set.eq_univ_of_forall f.mem_Icc
  have hin : ∀ a : Fin (count 0), morseOperator.componentsMeeting
      (f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)))
      (circle (Fin.castSucc 0) a) = cylinderTube M (oin a) := by
    intro a
    rw [hslab]
    have := hcirc0 a
    simp only [Fin.cast_eq_self] at this
    change (⋃ x ∈ circle 0 a, connectedComponentIn Set.univ x) = _
    rw [this, ← cylinderSlice_zero, biUnion_connectedComponentIn_cylinderSlice M (by simp)]
  have hout : ∀ b : Fin (count (Fin.last 1)), morseOperator.componentsMeeting
      (f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)))
      (circle (Fin.succ 0) b) = cylinderTube M (oout b) := by
    intro b
    rw [hslab]
    have := hcircl b
    simp only [Fin.cast_eq_self] at this
    change (⋃ x ∈ circle (Fin.last 1) b, connectedComponentIn Set.univ x) = _
    rw [this, ← cylinderSlice_one, biUnion_connectedComponentIn_cylinderSlice M (by simp)]
  have hcospan := cospan_eq_reindex k C (fun a => cylinderTube M (oin a))
    (fun b => cylinderTube M (oout b)) (oin.trans oout.symm)
    ((cylinderTube_injective M).comp oout.injective) (fun a => by simp)
  rw [← hcospan, ← funext hin, ← funext hout]
  simp only [morseOperator, AdaptedMorseFunction.Slicing.partialOperator, finCongr_refl,
    PiTensorProduct.reindex_refl]
  rfl

/-- The operator of the slicing `cylinderSlicing` of the height function of a cylinder is the
permutation of the tensor factors that matches the two enumerations of the components. -/
theorem morseOperator_cylinderSlicing (oin oout : Fin p ≃ ConnectedComponents M.carrier)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] :
    morseOperator (cylinderSlicing M oin oout) k C =
      (PiTensorProduct.reindex k (fun _ => C) (oin.trans oout.symm)).toLinearMap :=
  morseOperator_cylinder (not_isCriticalPoint_cylinderMorse M) _ k C

/-- With the same enumeration of the components at both ends, the operator of a cylinder is the
identity. -/
theorem morseOperator_cylinder_self {o : Fin p ≃ ConnectedComponents M.carrier}
    {f : AdaptedMorseFunction (cylinder M)}
    (hf : ∀ x, ¬ Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (s : f.Slicing o o)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] :
    morseOperator s k C = LinearMap.id := by
  rw [morseOperator_cylinder hf s k C]
  ext x
  simp

end CylinderSlicing

section SlicingCount

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- Every critical value lies strictly between the two levels of exactly one slab. -/
theorem exists_slab_of_isCriticalPoint {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) :
    ∃ i : Fin s.slabs, f.toFun x ∈ Set.Ioo (s.level i.castSucc) (s.level i.succ) := by
  classical
  have hx01 := apply_mem_Ioo_of_isCriticalPoint f hx
  set S : Finset (Fin (s.slabs + 1)) := Finset.univ.filter (fun j => s.level j < f.toFun x)
    with hS
  have h0 : (0 : Fin (s.slabs + 1)) ∈ S := by
    rw [hS, Finset.mem_filter, s.level_zero]
    exact ⟨Finset.mem_univ _, hx01.1⟩
  set j := S.max' ⟨0, h0⟩ with hj
  have hjS : j ∈ S := Finset.max'_mem _ _
  have hjlt : s.level j < f.toFun x := (Finset.mem_filter.1 hjS).2
  have hjne : j ≠ Fin.last s.slabs := by
    rintro h
    rw [h, s.level_last] at hjlt
    exact absurd hjlt (not_lt.2 hx01.2.le)
  have hjlt' : (j : ℕ) < s.slabs := lt_of_le_of_ne (Fin.le_last j) (fun h => hjne (Fin.ext h))
  refine ⟨⟨j, hjlt'⟩, ?_, ?_⟩
  · exact hjlt
  · by_contra hnot
    have hle : s.level (Fin.succ ⟨j, hjlt'⟩) ≤ f.toFun x := not_lt.1 hnot
    have hlt : s.level (Fin.succ ⟨j, hjlt'⟩) < f.toFun x :=
      lt_of_le_of_ne hle (Ne.symm (s.regular x hx _))
    have hmem : Fin.succ ⟨j, hjlt'⟩ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
    have := Finset.le_max' S _ hmem
    rw [← hj] at this
    exact absurd this (not_le.2 (Fin.lt_def.2 (by simp)))

/-- The intervals between consecutive levels are disjoint. -/
theorem eq_of_mem_Ioo_level {t : ℝ} {i j : Fin s.slabs}
    (hi : t ∈ Set.Ioo (s.level i.castSucc) (s.level i.succ))
    (hj : t ∈ Set.Ioo (s.level j.castSucc) (s.level j.succ)) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : s.level i.succ ≤ s.level j.castSucc :=
      s.strictMono_level.monotone (Fin.le_def.2 (by simpa using Nat.succ_le_of_lt h))
    exact absurd (hi.2.trans_le this) (not_lt.2 hj.1.le)
  · have : s.level j.succ ≤ s.level i.castSucc :=
      s.strictMono_level.monotone (Fin.le_def.2 (by simpa using Nat.succ_le_of_lt h))
    exact absurd (hj.2.trans_le this) (not_lt.2 hi.1.le)

/-- **The number of slabs is the number of critical points**, when the Morse function has a
critical point: the critical values are `c₁ < ⋯ < cₙ` and there are `n` slabs. -/
theorem card_isCriticalPoint_eq_slabs (h : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) :
    Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} = s.slabs := by
  have ex : ∀ i : Fin s.slabs, ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      f.toFun x ∈ Set.Ioo (s.level i.castSucc) (s.level i.succ) := by
    intro i
    rcases s.existsUnique_critical i with h1 | h1
    · exact h1
    · obtain ⟨x, hx⟩ := h
      exact absurd hx (h1.2 x)
  choose Φ hΦ hΦu using ex
  have hbij : Function.Bijective
      (fun i => (⟨Φ i, (hΦ i).1⟩ : {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x})) := by
    constructor
    · intro i j hij
      have hij' : Φ i = Φ j := congrArg Subtype.val hij
      exact eq_of_mem_Ioo_level s (hΦ i).2 (hij' ▸ (hΦ j).2)
    · rintro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := exists_slab_of_isCriticalPoint s hx
      exact ⟨i, Subtype.ext (hΦu i x ⟨hx, hi⟩).symm⟩
  rw [← Nat.card_congr (_root_.Equiv.ofBijective _ hbij), Nat.card_fin]

include s in
/-- An adapted Morse function with a slicing has finitely many critical points. -/
theorem finite_isCriticalPoint :
    {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x}.Finite := by
  by_cases h : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x
  · have hcard := card_isCriticalPoint_eq_slabs s h
    have hpos : 0 < Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} := by
      rw [hcard]
      exact slabs_pos s
    exact (Nat.finite_of_card_ne_zero hpos.ne' :
      Finite {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x})
  · have : {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => h ⟨x, hx⟩
    rw [this]
    exact Set.finite_empty

/-- When the Morse function has exactly one critical point, a slicing has exactly one slab. -/
theorem slabs_eq_one_of_existsUnique_isCriticalPoint
    (h : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) : s.slabs = 1 := by
  obtain ⟨x, hx, hu⟩ := h
  rw [← card_isCriticalPoint_eq_slabs s ⟨x, hx⟩]
  have : Unique {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} :=
    ⟨⟨⟨x, hx⟩⟩, fun y => Subtype.ext (hu y y.2)⟩
  exact Nat.card_unique

end SlicingCount

section OneSlab

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- **The operator of an elementary cobordism.**  For a slicing with one slab the operator is
the operator of the pattern in which the circles of the two ends lie in the components of the
bordism. -/
theorem morseOperator_of_slabs_eq_one (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] :
    morseOperator s k C = cospan k C
      (fun a => componentsMeeting Set.univ
        (W.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a}))
      (fun b => componentsMeeting Set.univ
        (W.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b})) := by
  obtain ⟨slabs, level, hmono, h0, hlast, hreg, hex, count, circle, hinj, hrange, hc0, hcl,
    hcirc0, hcircl⟩ := s
  dsimp only at h1
  subst h1
  subst hc0
  subst hcl
  have hslab : f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)) = Set.univ := by
    have h0' : level (Fin.castSucc 0) = 0 := h0
    have h1' : level (Fin.succ 0) = 1 := hlast
    rw [h0', h1']
    exact Set.eq_univ_of_forall f.mem_Icc
  have hin : ∀ a : Fin (count 0), componentsMeeting
      (f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)))
      (circle (Fin.castSucc 0) a) = componentsMeeting Set.univ
        (W.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a}) := by
    intro a
    rw [hslab]
    have := hcirc0 a
    simp only [Fin.cast_eq_self] at this
    rw [← this]
    rfl
  have hout : ∀ b : Fin (count (Fin.last 1)), componentsMeeting
      (f.toFun ⁻¹' Set.Icc (level (Fin.castSucc 0)) (level (Fin.succ 0)))
      (circle (Fin.succ 0) b) = componentsMeeting Set.univ
        (W.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b}) := by
    intro b
    rw [hslab]
    have := hcircl b
    simp only [Fin.cast_eq_self] at this
    rw [← this]
    rfl
  rw [← funext hin, ← funext hout]
  simp only [morseOperator, AdaptedMorseFunction.Slicing.partialOperator, finCongr_refl,
    PiTensorProduct.reindex_refl]
  rfl

/-- In a connected space, the union of the components that meet a non-empty set is the whole
space. -/
theorem componentsMeeting_univ_of_nonempty {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {A : Set X} (hA : A.Nonempty) : componentsMeeting Set.univ A = Set.univ := by
  unfold componentsMeeting
  simp only [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.biUnion_const hA _

/-- **The operator of a connected elementary cobordism.**  When the bordism is connected, the
operator of a slicing with one slab is the operator of the pattern with a single component: the
entries of all incoming circles are multiplied, and the product is sent to the outgoing
circles. -/
theorem morseOperator_of_slabs_eq_one_of_connected [ConnectedSpace W.carrier]
    (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C] :
    morseOperator s k C = cospan k C (fun _ : Fin p => ()) (fun _ : Fin q => ()) := by
  rw [morseOperator_of_slabs_eq_one s h1]
  have hin : ∀ a : Fin p, componentsMeeting Set.univ
      (W.inCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a}) = Set.univ := by
    intro a
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (oin a)
    exact componentsMeeting_univ_of_nonempty
      ⟨_, (Manifold.halfLineMk 0, y), ⟨Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy⟩, rfl⟩
  have hout : ∀ b : Fin q, componentsMeeting Set.univ
      (W.outCollar '' {z | z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b}) = Set.univ := by
    intro b
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe (oout b)
    exact componentsMeeting_univ_of_nonempty
      ⟨_, (Manifold.halfLineMk 0, y), ⟨Manifold.halfLineCoord_mk_of_nonneg le_rfl, hy⟩, rfl⟩
  rw [funext hin, funext hout]
  exact cospan_comp_injective k C (fun _ => ()) (fun _ => ())
    (fun _ : Unit => (Set.univ : Set W.carrier)) (fun _ _ _ => rfl)

variable [ConnectedSpace W.carrier]
  (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C]

/-- **Index 0.**  A connected bordism without incoming circle and with one outgoing circle, cut
in one slab (a disc with outgoing boundary): the operator is the unit `k → C`, `1 ↦ 1`. -/
theorem morseOperator_unit {oin : Fin 0 ≃ ConnectedComponents M.carrier}
    {oout : Fin 1 ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun _ => 1 := by
  rw [morseOperator_of_slabs_eq_one_of_connected s h1,
    cospan_tprod_eq k C _ _ _ ∅ (fun _ => ∅) {0} ∅ (by decide) (by decide) (by decide)
      (by decide)]
  simp only [Finset.prod_empty, one_smul, mul_one]
  exact congrArg _ (funext fun b => by fin_cases b; simp)

/-- **Index 2.**  A connected bordism with one incoming circle and without outgoing circle, cut
in one slab (a disc with incoming boundary): the operator is the counit `C → k`. -/
theorem morseOperator_counit {oin : Fin 1 ≃ ConnectedComponents M.carrier}
    {oout : Fin 0 ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Coalgebra.counit (R := k) (x 0) • PiTensorProduct.tprod k isEmptyElim := by
  rw [morseOperator_of_slabs_eq_one_of_connected s h1,
    cospan_tprod_eq k C _ _ _ {()} (fun _ => {0}) ∅ ∅ (by decide) (by decide) (by decide)
      (by decide)]
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton]
  exact congrArg _ (congrArg _ (funext fun b => b.elim0))

/-- **Index 1, two incoming circles.**  A connected bordism with two incoming circles and one
outgoing circle, cut in one slab (a pair of pants): the operator is the product `C ⊗ C → C`. -/
theorem morseOperator_mul {oin : Fin 2 ≃ ConnectedComponents M.carrier}
    {oout : Fin 1 ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (x : Fin 2 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun _ => x 0 * x 1 := by
  rw [morseOperator_of_slabs_eq_one_of_connected s h1,
    cospan_tprod_eq k C _ _ _ ∅ (fun _ => Finset.univ) {0} ∅ (by decide) (by decide)
      (by decide) (by decide)]
  simp only [Finset.prod_empty, one_smul, mul_one]
  exact congrArg _ (funext fun b => by fin_cases b; simp [Fin.prod_univ_two])

/-- **Index 1, two outgoing circles.**  A connected bordism with one incoming circle and two
outgoing circles, cut in one slab (a pair of pants): the operator is the coproduct of the
Frobenius algebra `C`, the map `φ ↦ ∑ φ φᵢ ⊗ φⁱ`, read in the two tensor factors. -/
theorem morseOperator_comul
    {oin : Fin 1 ≃ ConnectedComponents M.carrier}
    {oout : Fin 2 ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) (h1 : s.slabs = 1)
    (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)
        (Coalgebra.comul (R := k) (x 0)) := by
  rw [morseOperator_of_slabs_eq_one_of_connected s h1, ← cospan_comul k C (x 0),
    ← cospan_comp_injective k C ![0] (![0, 0] : Fin 2 → Fin 1) (fun _ : Fin 1 => ())
      (fun _ _ _ => Subsingleton.elim _ _)]
  congr 1
  exact congrArg _ (funext fun a => by fin_cases a; rfl)

end OneSlab

section Reverse

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}

/-- **Reversing the direction of time.**  If `f` is a Morse function adapted to the bordism `W`
from `M` to `N`, then `1 - f` is a Morse function adapted to the reversed bordism, from `N` to
`M`. -/
noncomputable def reverseMorse (f : AdaptedMorseFunction W) : AdaptedMorseFunction W.reverse where
  toFun := fun x => 1 - f.toFun x
  contMDiff_toFun := contMDiff_const.sub f.contMDiff_toFun
  preimage_zero := by
    refine Eq.trans ?_ f.preimage_one
    ext x
    change 1 - f.toFun x = 0 ↔ f.toFun x = 1
    constructor <;> intro h <;> linarith
  preimage_one := by
    refine Eq.trans ?_ f.preimage_zero
    ext x
    change 1 - f.toFun x = 1 ↔ f.toFun x = 0
    constructor <;> intro h <;> linarith
  mem_Icc := fun x => ⟨sub_nonneg.2 (f.mem_Icc x).2, sub_le_self _ (f.mem_Icc x).1⟩
  nondegenerate := fun x hx =>
    (Manifold.isNondegenerateCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1).2
      (f.nondegenerate x ((Manifold.isCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1).1 hx))
  isInteriorPoint := fun x hx =>
    f.isInteriorPoint x ((Manifold.isCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1).1 hx)
  injOn := fun x hx y hy hxy =>
    f.injOn ((Manifold.isCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1).1 hx)
      ((Manifold.isCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1).1 hy) (by simpa using hxy)

/-- The critical points of the reversed Morse function are those of the function. -/
theorem isCriticalPoint_reverseMorse_iff (f : AdaptedMorseFunction W) (x : W.carrier) :
    Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (reverseMorse f).toFun x ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f.toFun x :=
  Manifold.isCriticalPoint_const_sub_iff (I := 𝓡∂ (m + 1)) 1

end Reverse

section Disc

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- **A Morse function with a critical point of index 0.**  On a bordism `W` with the standard
disc model `ι`, the function `x ↦ (1 + ‖ι x‖²) / 2` is an adapted Morse function: it is `1`
exactly on the boundary circle, it is never `0` (the incoming end is empty), and its only
critical point, the centre, is a non-degenerate minimum. -/
noncomputable def discMorse (h : IsStandardDisc W ι) : AdaptedMorseFunction W where
  toFun := fun x => (1 + ‖ι x‖ ^ 2) / 2
  contMDiff_toFun := (SecondDerivative.contDiff_half_norm_sq 1).contMDiff.comp h.1.2.1
  preimage_zero := by
    have h1 : (fun x => (1 + ‖ι x‖ ^ 2) / 2) ⁻¹' {0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => by
        have hx' : (1 + ‖ι x‖ ^ 2) / 2 = 0 := hx
        nlinarith [sq_nonneg ‖ι x‖]
    rw [h1, Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
      (ClosedOrientedManifold.empty 1).carrier | p.1.1 0 = 0}, Set.image_empty]
  preimage_one := by
    ext x
    rw [← norm_eq_one_iff_of_isStandardDisc h x]
    change (1 + ‖ι x‖ ^ 2) / 2 = 1 ↔ ‖ι x‖ = 1
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (ι x)) two_ne_zero]
    constructor <;> intro hx <;> linarith
  mem_Icc := fun x => by
    have h1 := norm_le_one_of_isStandardDisc h x
    have h0 := norm_nonneg (ι x)
    constructor <;> nlinarith
  nondegenerate := fun x hx => by
    have h0 : ι x = 0 := (isCriticalPoint_half_norm_sq_iff h x).1 hx
    refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp (I := 𝓡∂ 2)
      (g := fun z : ℂ => (1 + ‖z‖ ^ 2) / 2)
      (isInteriorPoint_of_isStandardDisc h (by simp [h0]))
      (h.1.2.1.contMDiffAt.of_le ENat.LEInfty.out) (h.1.preserves x).bijective_mfderiv
      (SecondDerivative.contDiff_half_norm_sq 1).contDiffAt ?_ (fun w hw => ⟨w, ?_⟩)
      Filter.EventuallyEq.rfl
    · rw [SecondDerivative.fderiv_half_norm_sq, h0]
      exact map_zero _
    · rw [SecondDerivative.fderiv_fderiv_half_norm_sq, innerSL_apply_apply]
      exact fun h' => hw (inner_self_eq_zero.1 h')
  isInteriorPoint := fun x hx =>
    isInteriorPoint_of_isStandardDisc h
      (by simp [(isCriticalPoint_half_norm_sq_iff h x).1 hx])
  injOn := fun x hx y hy _ =>
    h.1.1 (((isCriticalPoint_half_norm_sq_iff h x).1 hx).trans
      ((isCriticalPoint_half_norm_sq_iff h y).1 hy).symm)

/-- The level set at `1` of the Morse function of the standard disc, the boundary circle, is
connected. -/
theorem isConnected_preimage_one_discMorse (h : IsStandardDisc W ι) :
    IsConnected ((discMorse h).toFun ⁻¹' {1}) := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  rw [(discMorse h).preimage_one, W.image_outCollar_zero]
  exact isConnected_range (W.continuous_outCollar.comp (Continuous.prodMk_right _))

/-- **A slicing with a critical slab.**  The slicing of the Morse function of the standard
disc: one slab, the whole disc, between the levels `0` and `1`; the level `0` has no circle and
the level `1` has one circle, the boundary. -/
noncomputable def discSlicing (h : IsStandardDisc W ι)
    (oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) : (discMorse h).Slicing oin oout where
  slabs := 1
  level := ![0, 1]
  strictMono_level := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  level_zero := rfl
  level_last := rfl
  regular := fun x hx i => by
    have h0 : ι x = 0 := (isCriticalPoint_half_norm_sq_iff h x).1 hx
    have hv : (discMorse h).toFun x = 1 / 2 := by
      change (1 + ‖ι x‖ ^ 2) / 2 = 1 / 2
      rw [h0]
      simp
    rw [hv]
    fin_cases i <;> norm_num
  existsUnique_critical := fun i => Or.inl (by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
      have h0 : (0 : ℂ) ∈ Set.range ι := by
        rw [h.2.1]
        simp
      exact h0
    have hv : (discMorse h).toFun x₀ = 1 / 2 := by
      change (1 + ‖ι x₀‖ ^ 2) / 2 = 1 / 2
      rw [hx₀]
      simp
    refine ⟨x₀, ⟨(isCriticalPoint_half_norm_sq_iff h x₀).2 hx₀, ?_⟩, fun y hy =>
      h.1.1 (((isCriticalPoint_half_norm_sq_iff h y).1 hy.1).trans hx₀.symm)⟩
    rw [hv]
    fin_cases i
    norm_num)
  count := ![0, 1]
  circle := fun _ _ => (discMorse h).toFun ⁻¹' {1}
  injective_circle := fun i => by
    fin_cases i
    · exact Function.injective_of_subsingleton (α := Fin 0) _
    · exact Function.injective_of_subsingleton (α := Fin 1) _
  range_circle := fun i => by
    fin_cases i
    · have h1 : Set.range (fun _ : Fin 0 => (discMorse h).toFun ⁻¹' {1}) = ∅ :=
        Set.range_eq_empty _
      refine h1.trans (Set.eq_empty_of_forall_notMem ?_).symm
      rintro S ⟨x, hx, -⟩
      have hx' : (1 + ‖ι x‖ ^ 2) / 2 = 0 := hx
      nlinarith [sq_nonneg ‖ι x‖]
    · have hc := isConnected_preimage_one_discMorse h
      have h1 : Set.range (fun _ : Fin 1 => (discMorse h).toFun ⁻¹' {1}) =
          {(discMorse h).toFun ⁻¹' {1}} := Set.range_const
      refine h1.trans ?_
      ext S
      constructor
      · rintro rfl
        obtain ⟨x, hx⟩ := hc.nonempty
        exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact hc.isPreconnected.connectedComponentIn hx
  count_zero := rfl
  count_last := rfl
  circle_zero := fun a => a.elim0
  circle_last := fun b => by
    have : ConnectedSpace circle.carrier := connectedSpace_circle
    have hset : {z : EuclideanHalfSpace 1 × circle.carrier |
        z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oout b} = {z | z.1.1 0 = 0} := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, Subsingleton.elim _ _⟩⟩
    rw [hset]
    exact (discMorse h).preimage_one

/-- **The operator of the disc is the unit.**  For every slicing of the Morse function of the
standard disc, the operator is the unit `k → C`, `1 ↦ 1`. -/
theorem morseOperator_discMorse (h : IsStandardDisc W ι)
    {oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : (discMorse h).Slicing oin oout)
    (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
    [FrobeniusAlgebra k C]
    (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun _ => 1 := by
  have : ConnectedSpace W.carrier := h.connectedSpace
  refine morseOperator_unit k C s (slabs_eq_one_of_existsUnique_isCriticalPoint s ?_) x
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  exact ⟨x₀, (isCriticalPoint_half_norm_sq_iff h x₀).2 hx₀, fun y hy =>
    h.1.1 (((isCriticalPoint_half_norm_sq_iff h y).1 hy).trans hx₀.symm)⟩

/-- **Index `0`.**  The critical point of the Morse function of the standard disc, the disc
with outgoing boundary, has index `0`. -/
theorem morseIndex_discMorse (h : IsStandardDisc W ι) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) (discMorse h).toFun x) :
    Manifold.morseIndexB (𝓡∂ 2) (discMorse h).toFun x = 0 :=
  morseIndex_half_norm_sq_of_isStandardDisc h ((isCriticalPoint_half_norm_sq_iff h x).1 hx)

/-- **Index `2`.**  The critical point of the reversed Morse function of the standard disc, on
the disc with incoming boundary, has index `2`. -/
theorem morseIndex_reverseMorse_discMorse (h : IsStandardDisc W ι) {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) (reverseMorse (discMorse h)).toFun x) :
    Manifold.morseIndexB (𝓡∂ 2) (reverseMorse (discMorse h)).toFun x = 2 :=
  morseIndex_one_sub_half_norm_sq_of_isStandardDisc h
    ((isCriticalPoint_half_norm_sq_iff h x).1 ((isCriticalPoint_reverseMorse_iff _ x).1 hx))

/-- The only critical point of the reversed Morse function of the standard disc is the centre. -/
theorem isCriticalPoint_reverseMorse_discMorse_iff (h : IsStandardDisc W ι) (x : W.carrier) :
    Manifold.IsCriticalPoint (𝓡∂ 2) (reverseMorse (discMorse h)).toFun x ↔ ι x = 0 :=
  (isCriticalPoint_reverseMorse_iff (discMorse h) x).trans (isCriticalPoint_half_norm_sq_iff h x)

/-- The slicing of the reversed Morse function `(1 - ‖ι x‖²) / 2` of the standard disc, on the
reversed disc (the disc with incoming boundary): one slab between the levels `0` and `1`; the
level `0` has one circle, the boundary, and the level `1` has none. -/
noncomputable def capSlicing (h : IsStandardDisc W ι)
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :
    (reverseMorse (discMorse h)).Slicing oin oout where
  slabs := 1
  level := ![0, 1]
  strictMono_level := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  level_zero := rfl
  level_last := rfl
  regular := fun x hx i => by
    have h0 : ι x = 0 := (isCriticalPoint_reverseMorse_discMorse_iff h x).1 hx
    have hv : (reverseMorse (discMorse h)).toFun x = 1 / 2 := by
      change 1 - (1 + ‖ι x‖ ^ 2) / 2 = 1 / 2
      rw [h0]
      simp
      norm_num
    rw [hv]
    fin_cases i <;> norm_num
  existsUnique_critical := fun i => Or.inl (by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
      have h0 : (0 : ℂ) ∈ Set.range ι := by
        rw [h.2.1]
        simp
      exact h0
    have hv : (reverseMorse (discMorse h)).toFun x₀ = 1 / 2 := by
      change 1 - (1 + ‖ι x₀‖ ^ 2) / 2 = 1 / 2
      rw [hx₀]
      simp
      norm_num
    refine ⟨x₀, ⟨(isCriticalPoint_reverseMorse_discMorse_iff h x₀).2 hx₀, ?_⟩, fun y hy =>
      h.1.1 (((isCriticalPoint_reverseMorse_discMorse_iff h y).1 hy.1).trans hx₀.symm)⟩
    rw [hv]
    fin_cases i
    norm_num)
  count := ![1, 0]
  circle := fun _ _ => (discMorse h).toFun ⁻¹' {1}
  injective_circle := fun i => by
    fin_cases i
    · exact Function.injective_of_subsingleton (α := Fin 1) _
    · exact Function.injective_of_subsingleton (α := Fin 0) _
  range_circle := fun i => by
    have hpre : (reverseMorse (discMorse h)).toFun ⁻¹' {0} = (discMorse h).toFun ⁻¹' {1} := by
      ext x
      change 1 - (discMorse h).toFun x = 0 ↔ (discMorse h).toFun x = 1
      constructor <;> intro hx <;> linarith
    fin_cases i
    · have hc := isConnected_preimage_one_discMorse h
      have h1 : Set.range (fun _ : Fin 1 => (discMorse h).toFun ⁻¹' {1}) =
          {(discMorse h).toFun ⁻¹' {1}} := Set.range_const
      refine h1.trans ?_
      change _ = {S | ∃ x, (reverseMorse (discMorse h)).toFun x = 0 ∧
        S = connectedComponentIn ((reverseMorse (discMorse h)).toFun ⁻¹' {0}) x}
      rw [hpre]
      ext S
      constructor
      · rintro rfl
        obtain ⟨x, hx⟩ := hc.nonempty
        have hx0 : x ∈ (reverseMorse (discMorse h)).toFun ⁻¹' {0} := by
          rw [hpre]
          exact hx
        exact ⟨x, hx0, (hc.isPreconnected.connectedComponentIn hx).symm⟩
      · rintro ⟨x, hx, rfl⟩
        have hx1 : x ∈ (reverseMorse (discMorse h)).toFun ⁻¹' {0} := hx
        rw [hpre] at hx1
        exact hc.isPreconnected.connectedComponentIn hx1
    · have h1 : Set.range (fun _ : Fin 0 => (discMorse h).toFun ⁻¹' {1}) = ∅ :=
        Set.range_eq_empty _
      refine h1.trans (Set.eq_empty_of_forall_notMem ?_).symm
      rintro S ⟨x, hx, -⟩
      have hx' : 1 - (1 + ‖ι x‖ ^ 2) / 2 = 1 := hx
      nlinarith [sq_nonneg ‖ι x‖]
  count_zero := rfl
  count_last := rfl
  circle_zero := fun a => by
    have : ConnectedSpace circle.carrier := connectedSpace_circle
    have hset : {z : EuclideanHalfSpace 1 × circle.carrier |
        z.1.1 0 = 0 ∧ ConnectedComponents.mk z.2 = oin a} = {z | z.1.1 0 = 0} := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, Subsingleton.elim _ _⟩⟩
    rw [hset]
    exact (discMorse h).preimage_one
  circle_last := fun b => b.elim0

end Disc

section Elementary

variable (k : Type*) (C : Type*) [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- The disc has an adapted Morse function with exactly one critical point, and it has a
slicing. -/
theorem exists_adaptedMorseFunction_disc
    (oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ f : AdaptedMorseFunction disc,
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧ Nonempty (f.Slicing oin oout) := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  exact ⟨discMorse h, ⟨x₀, (isCriticalPoint_half_norm_sq_iff h x₀).2 hx₀, fun y hy =>
    h.1.1 (((isCriticalPoint_half_norm_sq_iff h y).1 hy).trans hx₀.symm)⟩,
    ⟨discSlicing h oin oout⟩⟩

/-- The disc with incoming boundary has an adapted Morse function with exactly one critical
point, and it has a slicing. -/
theorem exists_adaptedMorseFunction_cap
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :
    ∃ f : AdaptedMorseFunction cap,
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) ∧ Nonempty (f.Slicing oin oout) := by
  obtain ⟨ι, h⟩ := disc_spec
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  exact ⟨reverseMorse (discMorse h),
    ⟨x₀, (isCriticalPoint_reverseMorse_discMorse_iff h x₀).2 hx₀, fun y hy =>
      h.1.1 (((isCriticalPoint_reverseMorse_discMorse_iff h y).1 hy).trans hx₀.symm)⟩,
    ⟨capSlicing h oin oout⟩⟩

/-- **The disc with outgoing boundary gives the unit.**  For every adapted Morse function on the
disc with exactly one critical point, and every slicing of it, the operator is the unit
`k → C`, `1 ↦ 1`. -/
theorem morseOperator_disc {f : AdaptedMorseFunction disc}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun _ => 1 := by
  have : ConnectedSpace disc.carrier := connectedSpace_disc
  exact morseOperator_unit k C s (slabs_eq_one_of_existsUnique_isCriticalPoint s hf) x

/-- **The disc with incoming boundary gives the counit.**  For every adapted Morse function on
the disc with incoming boundary with exactly one critical point, and every slicing of it, the
operator is the counit `C → k`. -/
theorem morseOperator_cap {f : AdaptedMorseFunction cap}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    (s : f.Slicing oin oout) (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Coalgebra.counit (R := k) (x 0) • PiTensorProduct.tprod k isEmptyElim := by
  have : ConnectedSpace cap.carrier := connectedSpace_cap
  exact morseOperator_counit k C s (slabs_eq_one_of_existsUnique_isCriticalPoint s hf) x

/-- **The pair of pants with two incoming circles gives the product.**  For every adapted Morse
function on the pair of pants with exactly one critical point, and every slicing of it, the
operator is the product `C ⊗ C → C`. -/
theorem morseOperator_pants {f : AdaptedMorseFunction pants}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (x : Fin 2 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun _ => x 0 * x 1 := by
  have : ConnectedSpace pants.carrier := connectedSpace_pants
  exact morseOperator_mul k C s (slabs_eq_one_of_existsUnique_isCriticalPoint s hf) x

/-- **The pair of pants with two outgoing circles gives the coproduct.**  For every adapted
Morse function on the pair of pants with one incoming and two outgoing circles with exactly one
critical point, and every slicing of it, the operator is the coproduct of the Frobenius algebra
`C`, the map `φ ↦ ∑ φ φᵢ ⊗ φⁱ`, read in the two tensor factors. -/
theorem morseOperator_copants {f : AdaptedMorseFunction copants}
    (hf : ∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier} (s : f.Slicing oin oout)
    (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)
        (Coalgebra.comul (R := k) (x 0)) := by
  have : ConnectedSpace copants.carrier := connectedSpace_copants
  exact morseOperator_comul k C s (slabs_eq_one_of_existsUnique_isCriticalPoint s hf) x

end Elementary

section Saddle

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- **A saddle.**  The pair of pants has an adapted Morse function with exactly one critical
point, which is neither a local minimum nor a local maximum and has index `1`; this function has
a slicing for any enumerations of the circles of the two ends. -/
theorem exists_adaptedMorseFunction_pants
    (oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier)
    (oout : Fin 1 ≃ ConnectedComponents circle.carrier) :
    ∃ (f : AdaptedMorseFunction pants) (p : pants.carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p) ∧ ¬ IsLocalMin f.toFun p ∧
        ¬ IsLocalMax f.toFun p ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun p = 1 ∧
        Nonempty (f.Slicing oin oout) := by
  obtain ⟨F, p, σ, hF, hcrit, -, hmin, hmax, -⟩ :=
    exists_isMorseOn_pants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction (by rw [hcrit]; exact Set.injOn_singleton _ _)
  refine ⟨f, p, fun x => ?_, hmin, hmax, ?_, f.nonempty_slicing oin oout⟩
  · exact Set.ext_iff.1 hcrit x
  · exact hF.morseIndex_eq_one_of_not_isLocalMin (hcrit ▸ rfl) hmin hmax

/-- The pair of pants with two outgoing circles has an adapted Morse function with exactly one
critical point, which is neither a local minimum nor a local maximum and has index `1`; this
function has a slicing for any enumerations of the circles of the two ends. -/
theorem exists_adaptedMorseFunction_copants
    (oin : Fin 1 ≃ ConnectedComponents circle.carrier)
    (oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier) :
    ∃ (f : AdaptedMorseFunction copants) (p : copants.carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p) ∧ ¬ IsLocalMin f.toFun p ∧
        ¬ IsLocalMax f.toFun p ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun p = 1 ∧
        Nonempty (f.Slicing oin oout) := by
  obtain ⟨F, p, hF, hcrit, -, hmin, hmax⟩ :=
    exists_isMorseOn_copants (a := 0) (c := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction (by rw [hcrit]; exact Set.injOn_singleton _ _)
  refine ⟨f, p, fun x => ?_, hmin, hmax, ?_, f.nonempty_slicing oin oout⟩
  · exact Set.ext_iff.1 hcrit x
  · exact hF.morseIndex_eq_one_of_not_isLocalMin (hcrit ▸ rfl) hmin hmax

/-- **Distinct critical values.**  A normalised Morse function with a critical point, taken on
each of two copies of a bordism, is not an adapted Morse function on their disjoint union,
although it is smooth with the right level sets and its critical points are interior and
non-degenerate: the two copies of the critical point have the same value. -/
theorem not_exists_adaptedMorseFunction_sumElim_self {F : W.carrier → ℝ} (hF : IsMorseOn W F 0 1)
    (hc : (criticalSet W F).Nonempty) :
    ¬ ∃ f : AdaptedMorseFunction (W.sum W), f.toFun = Sum.elim F F := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hc
  have h1 : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (Sum.inl x) := by
    rw [hf]
    exact (isCriticalPoint_sumElim_inl hF.contMDiff hF.contMDiff x).2 hx
  have h2 : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun (Sum.inr x) := by
    rw [hf]
    exact (isCriticalPoint_sumElim_inr hF.contMDiff hF.contMDiff x).2 hx
  have h3 := f.injOn h1 h2 (by rw [hf]; rfl)
  exact Sum.inl_ne_inr h3

end Saddle

section AnyMorseFunction

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **The cylinder, for every Morse function.**  For every adapted Morse function on the
cylinder over a closed oriented `1`-manifold `M`, whatever its critical points, and every
slicing of it, the operator is the permutation of the tensor factors that matches the two
enumerations of the components of `M`. -/
theorem morseOperator_cylinder_any {M : ClosedOrientedManifold 1} {p : ℕ}
    {oin oout : Fin p ≃ ConnectedComponents M.carrier} {f : AdaptedMorseFunction (cylinder M)}
    (s : f.Slicing oin oout) :
    morseOperator s k C =
      (PiTensorProduct.reindex k (fun _ => C) (oin.trans oout.symm)).toLinearMap := by
  rw [morseOperator_eq_morseOperator genusData k C s (cylinderSlicing M oin oout)]
  exact morseOperator_cylinderSlicing oin oout k C

/-- **The disc, for every Morse function.**  For every adapted Morse function on the disc,
whatever the number of its critical points, and every slicing of it, the operator is the unit
`k → C`, `1 ↦ 1`. -/
theorem morseOperator_disc_any {f : AdaptedMorseFunction disc}
    {oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k fun _ => 1 := by
  obtain ⟨f₀, hf₀, ⟨s₀⟩⟩ := exists_adaptedMorseFunction_disc oin oout
  rw [morseOperator_eq_morseOperator genusData k C s s₀]
  exact morseOperator_disc k C hf₀ s₀ x

/-- **The disc with incoming boundary, for every Morse function.**  For every adapted Morse
function on the disc with incoming boundary and every slicing of it, the operator is the counit
`C → k`. -/
theorem morseOperator_cap_any {f : AdaptedMorseFunction cap}
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    (s : f.Slicing oin oout) (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Coalgebra.counit (R := k) (x 0) • PiTensorProduct.tprod k isEmptyElim := by
  obtain ⟨f₀, hf₀, ⟨s₀⟩⟩ := exists_adaptedMorseFunction_cap oin oout
  rw [morseOperator_eq_morseOperator genusData k C s s₀]
  exact morseOperator_cap k C hf₀ s₀ x

/-- **The pair of pants, for every Morse function.**  For every adapted Morse function on the
pair of pants with two incoming circles, whatever the number of its critical points, and every
slicing of it, the operator is the product `C ⊗ C → C`. -/
theorem morseOperator_pants_any {f : AdaptedMorseFunction pants}
    {oin : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier}
    {oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (x : Fin 2 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun _ => x 0 * x 1 := by
  obtain ⟨f₀, p₀, hcrit, -, -, -, ⟨s₀⟩⟩ := exists_adaptedMorseFunction_pants oin oout
  rw [morseOperator_eq_morseOperator genusData k C s s₀]
  exact morseOperator_pants k C ⟨p₀, (hcrit p₀).2 rfl, fun y hy => (hcrit y).1 hy⟩ s₀ x

/-- **The pair of pants with two outgoing circles, for every Morse function.**  For every
adapted Morse function on the pair of pants with one incoming and two outgoing circles and every
slicing of it, the operator is the coproduct of the Frobenius algebra `C`, read in the two
tensor factors. -/
theorem morseOperator_copants_any {f : AdaptedMorseFunction copants}
    {oin : Fin 1 ≃ ConnectedComponents circle.carrier}
    {oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier} (s : f.Slicing oin oout)
    (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 0)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => C) 1)
        (Coalgebra.comul (R := k) (x 0)) := by
  obtain ⟨f₀, p₀, hcrit, -, -, -, ⟨s₀⟩⟩ := exists_adaptedMorseFunction_copants oin oout
  rw [morseOperator_eq_morseOperator genusData k C s s₀]
  exact morseOperator_copants k C ⟨p₀, (hcrit p₀).2 rfl, fun y hy => (hcrit y).1 hy⟩ s₀ x

end AnyMorseFunction

section TwoSlabs

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **A slicing with two slabs.**  The disjoint union of two discs has an adapted Morse function
with exactly two critical points, at the levels `1/3` and `2/3`.  Every slicing of it has two
slabs: a circle is born in the first disc, then a circle is born in the second disc next to the
cylinder over the first circle.  Its operator, the composite of the operators of the two slabs,
is `k → C ⊗ C`, `1 ↦ 1 ⊗ 1`. -/
theorem exists_adaptedMorseFunction_two_slabs :
    ∃ (f : AdaptedMorseFunction (disc.sum disc)) (p₁ p₂ : (disc.sum disc).carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p₁ ∨ x = p₂) ∧
      f.toFun p₁ = 1 / 3 ∧ f.toFun p₂ = 2 / 3 ∧
      ∀ (oin : Fin 0 ≃ ConnectedComponents
          ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1)).carrier)
        (oout : Fin 2 ≃ ConnectedComponents (circle.sum circle).carrier),
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 2 ∧
          ∀ x : Fin 0 → C, morseOperator s k C (PiTensorProduct.tprod k x) =
            PiTensorProduct.tprod k fun _ => 1 := by
  obtain ⟨F₁, q₁, hF₁, hc₁, hv₁, -⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 1 / 3) (t := 1) (by norm_num) (by norm_num)
  obtain ⟨F₂, q₂, hF₂, hc₂, hv₂, -⟩ :=
    exists_isMorseOn_disc (a := 0) (c := 2 / 3) (t := 1) (by norm_num) (by norm_num)
  have hcrit : criticalSet (disc.sum disc) (Sum.elim F₁ F₂) = {Sum.inl q₁, Sum.inr q₂} := by
    rw [criticalSet_sum hF₁ hF₂, hc₁, hc₂, Set.image_singleton, Set.image_singleton]
    rfl
  have hne : (Sum.inl q₁ : disc.carrier ⊕ disc.carrier) ≠ Sum.inr q₂ := Sum.inl_ne_inr
  have hinj : Set.InjOn (Sum.elim F₁ F₂) (criticalSet (disc.sum disc) (Sum.elim F₁ F₂)) := by
    rw [hcrit]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      rw [hv₁, hv₂] at hxy
      norm_num at hxy
    · simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      rw [hv₁, hv₂] at hxy
      norm_num at hxy
    · rfl
  obtain ⟨f, hf⟩ := (hF₁.sum hF₂).exists_adaptedMorseFunction hinj
  have hcrit' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔
      x = Sum.inl q₁ ∨ x = Sum.inr q₂ := by
    intro x
    rw [hf]
    exact Set.ext_iff.1 hcrit x
  refine ⟨f, Sum.inl q₁, Sum.inr q₂, hcrit', ?_, ?_, fun oin oout =>
    ⟨f.nonempty_slicing oin oout, fun s => ⟨?_, fun x => ?_⟩⟩⟩
  · rw [hf]
    exact hv₁
  · rw [hf]
    exact hv₂
  · rw [← card_isCriticalPoint_eq_slabs s ⟨Sum.inl q₁, (hcrit' _).2 (Or.inl rfl)⟩]
    have h2 : {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} = {Sum.inl q₁, Sum.inr q₂} :=
      Set.ext hcrit'
    have h3 : Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} =
        Set.ncard {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} := rfl
    rw [h3, h2]
    exact Set.ncard_pair hne
  · have := connectedSpace_circle
    have := connectedSpace_disc
    let _ : Unique (ConnectedComponents circle.carrier) :=
      uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
    let _ : Unique (ConnectedComponents disc.carrier) := Classical.choice (nonempty_unique _)
    have hE : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
      ConnectedComponents.surjective_coe.isEmpty
    have hdisc : ∀ e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier → C,
        stateSumMap genusData k C disc (PiTensorProduct.tprod k e) =
          PiTensorProduct.tprod k fun _ => 1 := by
      intro e
      unfold stateSumMap
      rw [FrobeniusAlgebra.stateSum_tprod_of_unique, genusData.genus_disc, pow_zero, one_mul,
        Finset.univ_eq_empty, Finset.prod_empty]
    have hsum := LinearMap.congr_fun (stateSumMap_sum genusData k C disc disc)
      (PiTensorProduct.tprod k isEmptyElim ⊗ₜ[k] PiTensorProduct.tprod k isEmptyElim)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      TensorProduct.map_tmul, hdisc, stateSumTensorEquiv_tmul_tprod] at hsum
    have hin : (fun c : ConnectedComponents ((ClosedOrientedManifold.empty 1).sum
        (ClosedOrientedManifold.empty 1)).carrier => x (oin.symm c)) =
        fun c => Sum.elim (isEmptyElim : _ → C) (isEmptyElim : _ → C)
          (ClosedOrientedManifold.componentsSumEquiv _ _ c) :=
      funext fun c => (oin.symm c).elim0
    rw [morseOperator_eq_stateSumMap genusData k C s]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      PiTensorProduct.reindex_tprod]
    rw [hin, hsum, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
    exact congrArg _ (funext fun i => by
      rcases h : ClosedOrientedManifold.componentsSumEquiv circle circle (oout i) with c | c <;>
        simp [h])

end TwoSlabs

section Quartic

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- **Every clause but non-degeneracy.**  On a bordism `W` with the standard disc model `ι`
the function `x ↦ (1 + ‖ι x‖⁴) / 2` is smooth with values in `[0, 1]`, it is never `0` (the
incoming end is empty), it is `1` exactly on the boundary circle, its only critical point is
the centre of the disc, an interior point, and so its critical values are distinct. -/
theorem quartic_clauses (h : IsStandardDisc W ι) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (1 + ‖ι x‖ ^ 4) / 2) ∧
      (fun x => (1 + ‖ι x‖ ^ 4) / 2) ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} ∧
      (fun x => (1 + ‖ι x‖ ^ 4) / 2) ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} ∧
      (∀ x, (1 + ‖ι x‖ ^ 4) / 2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃! x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x) ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x →
        (𝓡∂ 2).IsInteriorPoint x) ∧
      Set.InjOn (fun x => (1 + ‖ι x‖ ^ 4) / 2)
        {x | Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x} := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, ι x = 0 := by
    have h0 : (0 : ℂ) ∈ Set.range ι := by
      rw [h.2.1]
      simp
    exact h0
  refine ⟨contMDiff_half_norm_pow_four h, half_norm_pow_four_preimage_zero ι,
    half_norm_pow_four_preimage_one h, half_norm_pow_four_mem_Icc h,
    ⟨x₀, (isCriticalPoint_half_norm_pow_four_iff h x₀).2 hx₀, fun y hy =>
      h.1.1 (((isCriticalPoint_half_norm_pow_four_iff h y).1 hy).trans hx₀.symm)⟩,
    fun x hx => isInteriorPoint_of_isStandardDisc h
      (by simp [(isCriticalPoint_half_norm_pow_four_iff h x).1 hx]),
    fun x hx y hy _ => h.1.1 (((isCriticalPoint_half_norm_pow_four_iff h x).1 hx).trans
      ((isCriticalPoint_half_norm_pow_four_iff h y).1 hy).symm)⟩

/-- **A degenerate critical point on a surface.**  On a bordism with the standard disc model
`ι` the function `x ↦ (1 + ‖ι x‖⁴) / 2` is not an adapted Morse function: its second derivative
at the centre of the disc vanishes.  By `quartic_clauses` it has every other property of an
adapted Morse function, so this test sees the non-degeneracy of the critical points alone. -/
theorem not_exists_adaptedMorseFunction_quartic (h : IsStandardDisc W ι) :
    ¬ ∃ f : AdaptedMorseFunction W, f.toFun = fun x => (1 + ‖ι x‖ ^ 4) / 2 := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx, -⟩ := (quartic_clauses h).2.2.2.2.1
  rw [← hf] at hx
  have hnd := f.nondegenerate x hx
  rw [hf] at hnd
  exact not_isNondegenerateCriticalPoint_half_norm_pow_four h x hnd

end Quartic

section Forms

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : AdaptedMorseFunction W}
  {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout)

/-- **The circles of a level are circles.**  Every circle of every level of a slicing is
homeomorphic to the circle. -/
theorem nonempty_circle_homeomorph (i : Fin (s.slabs + 1)) (a : Fin (s.count i)) :
    Nonempty (s.circle i a ≃ₜ Circle) :=
  s.nonempty_circle_homeomorph i a

/-- **The four forms of a slab.**  When the Morse function has a critical point, each slab of a
slicing is an elementary cobordism: it contains one critical point `x`, strictly between its two
levels, and it is a union of cylinders except for the component of `x`, which is a disc with
outgoing boundary if the index of `x` is `0`, a disc with incoming boundary if it is `2`, and
one of the two pairs of pants if it is `1`. -/
theorem exists_isElementaryOfIndex (h : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    (i : Fin s.slabs) :
    ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ∧ x ∈ s.slab i ∧
      IsElementaryOfIndex f (s.level i.castSucc) (s.level i.succ) x
        (Manifold.morseIndexB (𝓡∂ 2) f.toFun x) := by
  obtain ⟨x, hx⟩ := s.exists_isElementaryOfIndex h i
  exact ⟨x, hx.2.2.1, Set.Ioo_subset_Icc_self hx.2.2.2.1, hx⟩

/-- **One circle more or one circle less.**  Let `x` be a critical point in the `i`-th slab of
a slicing.  If `x` has index `0`, the upper level of the slab has one circle more than the lower
level; if it has index `2`, one circle less; if it has index `1`, one more or one less. -/
theorem count_succ_of_isCriticalPoint {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x) (i : Fin s.slabs) (hxi : x ∈ s.slab i) :
    (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 0 → s.count i.succ = s.count i.castSucc + 1) ∧
      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 2 → s.count i.succ + 1 = s.count i.castSucc) ∧
      (Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1 →
        s.count i.succ = s.count i.castSucc + 1 ∨ s.count i.succ + 1 = s.count i.castSucc) := by
  obtain ⟨y, hy, hyi, -, -, -, -, -, -, hform⟩ := exists_isElementaryOfIndex s ⟨x, hx⟩ i
  obtain rfl : y = x :=
    (existsUnique_isCriticalPoint_slab s ⟨x, hx⟩ i).unique ⟨hy, hyi⟩ ⟨hx, hxi⟩
  have hcount := s.count_succ_of_isElementaryBetween i y
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rcases hform with ⟨-, h⟩ | ⟨hk, -⟩ | ⟨hk, -⟩
    · exact hcount.1 h
    · omega
    · omega
  · rcases hform with ⟨hk, -⟩ | ⟨-, h⟩ | ⟨hk, -⟩
    · omega
    · exact hcount.2.1 h
    · omega
  · rcases hform with ⟨hk, -⟩ | ⟨hk, -⟩ | ⟨-, h | h⟩
    · omega
    · omega
    · exact Or.inr (hcount.2.2.1 h)
    · exact Or.inl (hcount.2.2.2 h)

/-- The numbers of circles of two consecutive levels of a slicing of a function with a critical
point differ by one. -/
theorem count_succ_eq_or (h : ∃ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    (i : Fin s.slabs) :
    s.count i.succ = s.count i.castSucc + 1 ∨ s.count i.succ + 1 = s.count i.castSucc := by
  obtain ⟨x, hx, hxi, -, -, -, -, -, -, hform⟩ := exists_isElementaryOfIndex s h i
  have hcount := s.count_succ_of_isElementaryBetween i x
  rcases hform with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩
  · exact Or.inl (hcount.1 h)
  · exact Or.inr (hcount.2.1 h)
  · exact Or.inr (hcount.2.2.1 h)
  · exact Or.inl (hcount.2.2.2 h)

/-- **Two critical points, two slabs.**  If the Morse function has exactly two critical points
`x₁` and `x₂`, with `f x₁ < f x₂`, then every slicing has two slabs, the first containing `x₁`
and the second `x₂`. -/
theorem slabs_eq_two_of_isCriticalPoint_iff {x₁ x₂ : W.carrier}
    (hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = x₁ ∨ x = x₂)
    (hlt : f.toFun x₁ < f.toFun x₂) :
    s.slabs = 2 ∧ ∀ i : Fin s.slabs, ((i : ℕ) = 0 → x₁ ∈ s.slab i) ∧
      ((i : ℕ) = 1 → x₂ ∈ s.slab i) := by
  have hne : x₁ ≠ x₂ := fun h => by
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have h1 : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x₁ := (hcrit x₁).2 (Or.inl rfl)
  have h2 : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x₂ := (hcrit x₂).2 (Or.inr rfl)
  have hslabs : s.slabs = 2 := by
    rw [← card_isCriticalPoint_eq_slabs s ⟨x₁, h1⟩]
    have h3 : {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} = {x₁, x₂} := Set.ext hcrit
    have h4 : Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} =
        Set.ncard {x | Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} := rfl
    rw [h4, h3]
    exact Set.ncard_pair hne
  obtain ⟨i₁, hi₁⟩ := exists_slab_of_isCriticalPoint s h1
  obtain ⟨i₂, hi₂⟩ := exists_slab_of_isCriticalPoint s h2
  have hi₁' : x₁ ∈ s.slab i₁ := ⟨hi₁.1.le, hi₁.2.le⟩
  have hi₂' : x₂ ∈ s.slab i₂ := ⟨hi₂.1.le, hi₂.2.le⟩
  have hlt' : i₁ < i₂ := by
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · exact h
    · exfalso
      subst h
      exact hne ((existsUnique_isCriticalPoint_slab s ⟨x₁, h1⟩ i₁).unique ⟨h1, hi₁'⟩ ⟨h2, hi₂'⟩)
    · exfalso
      have h5 : s.level i₂.succ ≤ s.level i₁.castSucc :=
        s.strictMono_level.monotone (Fin.le_def.2 (by simpa using Nat.succ_le_of_lt h))
      linarith [hi₂.2, hi₁.1]
  have hv₁ : (i₁ : ℕ) = 0 := by
    have := i₂.isLt
    have : (i₁ : ℕ) < (i₂ : ℕ) := hlt'
    omega
  have hv₂ : (i₂ : ℕ) = 1 := by
    have := i₂.isLt
    have : (i₁ : ℕ) < (i₂ : ℕ) := hlt'
    omega
  refine ⟨hslabs, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain rfl : i = i₁ := Fin.ext (hi.trans hv₁.symm)
    exact hi₁'
  · obtain rfl : i = i₂ := Fin.ext (hi.trans hv₂.symm)
    exact hi₂'

end Forms

section Sphere

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **The sphere.**  The disc glued with the disc with incoming boundary, a closed surface, has
an adapted Morse function with exactly two critical points: a minimum `p` of index `0` on the
level `1/4` and a maximum `q` of index `2` on the level `3/4`.  Every slicing of it has two
slabs, with one circle on the level between them, and its operator `k → k`, the composite of the
unit and the counit, is the multiplication by `ε (1)`. -/
theorem exists_adaptedMorseFunction_sphere :
    ∃ (f : AdaptedMorseFunction (glue disc cap)) (p q : (glue disc cap).carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q) ∧
      f.toFun p = 1 / 4 ∧ f.toFun q = 3 / 4 ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun p = 0 ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun q = 2 ∧
      ∀ oin oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier,
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 2 ∧
          (∀ i : Fin s.slabs, (i : ℕ) = 0 → s.count i.succ = 1) ∧
          ∀ x : Fin 0 → C, morseOperator s k C (PiTensorProduct.tprod k x) =
            Coalgebra.counit (R := k) (1 : C) • PiTensorProduct.tprod k isEmptyElim := by
  obtain ⟨F, p, q, hF, hcrit, hFp, hFq, hmin, hmax⟩ := exists_isMorseOn_glue_disc_cap
  have hp : p ∈ criticalSet (glue disc cap) F := by
    rw [hcrit]
    exact Or.inl rfl
  have hq : q ∈ criticalSet (glue disc cap) F := by
    rw [hcrit]
    exact Or.inr rfl
  have hinj : Set.InjOn F (criticalSet (glue disc cap) F) := by
    rw [hcrit]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rfl
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction hinj
  have hcrit' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q :=
    fun x => Set.ext_iff.1 hcrit x
  have hi0 := hF.morseIndex_eq_zero_of_isLocalMin hp hmin
  refine ⟨f, p, q, hcrit', hFp, hFq, hi0, hF.morseIndex_eq_two_of_isLocalMax hq hmax,
    fun oin oout => ⟨f.nonempty_slicing oin oout, fun s => ?_⟩⟩
  obtain ⟨hslabs, hmem⟩ := slabs_eq_two_of_isCriticalPoint_iff s hcrit'
    (by rw [hFp, hFq]; norm_num)
  refine ⟨hslabs, fun i hi => ?_, fun x => ?_⟩
  · have h1 := (count_succ_of_isCriticalPoint s ((hcrit' p).2 (Or.inl rfl)) i
      ((hmem i).1 hi)).1 hi0
    have h2 : i.castSucc = 0 := Fin.ext (by simpa using hi)
    rw [h1, h2, s.count_zero]
  · have := connectedSpace_circle
    have := connectedSpace_disc
    let _ : Unique (ConnectedComponents circle.carrier) :=
      uniqueOfSubsingleton (ConnectedComponents.mk (1 : Circle))
    let _ : Unique (ConnectedComponents disc.carrier) := Classical.choice (nonempty_unique _)
    have hdisc : ∀ e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier → C,
        stateSumMap genusData k C disc (PiTensorProduct.tprod k e) =
          PiTensorProduct.tprod k fun _ => 1 := by
      intro e
      unfold stateSumMap
      rw [FrobeniusAlgebra.stateSum_tprod_of_unique, genusData.genus_disc, pow_zero, one_mul,
        Finset.univ_eq_empty, Finset.prod_empty]
    have hcap : stateSumMap genusData k C cap (PiTensorProduct.tprod k fun _ => (1 : C)) =
        Coalgebra.counit (R := k) (1 : C) • PiTensorProduct.tprod k fun c => isEmptyElim c := by
      have h1 := LinearMap.congr_fun (counit_comp_stateSumCircleEquiv genusData k C)
        (PiTensorProduct.tprod k fun _ => (1 : C))
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1
      rw [stateSumCircleEquiv_tprod _ default, LinearEquiv.eq_symm_apply,
        stateSumUnitEquiv_apply] at h1
      exact h1.symm
    have hcomp := stateSumMap_comp genusData k C (isGluing_glue disc cap)
    rw [morseOperator_eq_stateSumMap genusData k C s, ← hcomp]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      PiTensorProduct.reindex_tprod, hdisc, hcap, map_smul]
    rw [PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
    exact congrArg _ (congrArg _ (funext fun i => i.elim0))

end Sphere

section BirthMerge

universe u

open ClosedOrientedManifold

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- The cylinder over the circle, with its incoming end read through the identification
`∅ ⊔ S¹ ≃ S¹`, is connected. -/
theorem connectedSpace_birth_merge :
    ConnectedSpace ((cylinder circle).relabelIn (emptySum circle)
      (preserves_emptySum circle)).carrier := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact (cylinderDiffeomorph circle).toHomeomorph.symm.surjective.connectedSpace
    (cylinderDiffeomorph circle).toHomeomorph.symm.continuous

/-- **A birth followed by a merge: the components of a slab, not of the bordism.**  The cylinder
over the circle, its incoming end read through `∅ ⊔ S¹ ≃ S¹`, is connected, and it has an
adapted Morse function with exactly two critical points: a minimum `p` of index `0` on the level
`1/4` and a saddle `q` of index `1` on the level `3/4`.  Every slicing of it has two slabs.  The
first slab is not connected: a disc is born next to the cylinder over the incoming circle, so
that the level between the two slabs has two circles, and the component of the first slab
attached to the incoming circle does not contain `p`.  The second slab is a pair of pants that
merges the two circles.  The operator of the slicing, the composite `μ ∘ (η ⊗ id)`, is the
identity of `C`. -/
theorem exists_adaptedMorseFunction_birth_merge :
    ∃ (f : AdaptedMorseFunction ((cylinder circle).relabelIn (emptySum circle)
        (preserves_emptySum circle)))
      (p q : ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q) ∧
      f.toFun p = 1 / 4 ∧ f.toFun q = 3 / 4 ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun p = 0 ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun q = 1 ∧
      ∀ (oin : Fin 1 ≃ ConnectedComponents ((ClosedOrientedManifold.empty 1).sum circle).carrier)
        (oout : Fin 1 ≃ ConnectedComponents circle.carrier),
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 2 ∧
          (∀ i : Fin s.slabs, (i : ℕ) = 0 → ¬ IsPreconnected (s.slab i) ∧
            s.count i.succ = 2 ∧ ∀ a, p ∉ s.incoming i a) ∧
          ∀ x : Fin 1 → C,
            morseOperator s k C (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k x := by
  obtain ⟨F, p, q, hF, hcrit, hFp, hFq, hmin, hnmin, hnmax⟩ := exists_isMorseOn_birth_merge
  have hp : p ∈ criticalSet _ F := by
    rw [hcrit]
    exact Or.inl rfl
  have hq : q ∈ criticalSet _ F := by
    rw [hcrit]
    exact Or.inr rfl
  have hinj : Set.InjOn F (criticalSet _ F) := by
    rw [hcrit]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rfl
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction hinj
  have hcrit' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q :=
    fun x => Set.ext_iff.1 hcrit x
  have hi0 := hF.morseIndex_eq_zero_of_isLocalMin hp hmin
  refine ⟨f, p, q, hcrit', hFp, hFq, hi0, hF.morseIndex_eq_one_of_not_isLocalMin hq hnmin hnmax,
    fun oin oout => ⟨f.nonempty_slicing oin oout, fun s => ?_⟩⟩
  obtain ⟨hslabs, hmem⟩ := slabs_eq_two_of_isCriticalPoint_iff s hcrit'
    (by rw [hFp, hFq]; norm_num)
  have hpc : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun p := (hcrit' p).2 (Or.inl rfl)
  refine ⟨hslabs, fun i hi => ?_, fun x => ?_⟩
  · -- the component of the minimum in the first slab is a disc: it does not meet the level `0`
    have hpi : p ∈ s.slab i := (hmem i).1 hi
    have h0 : i.castSucc = 0 := Fin.ext (by simpa using hi)
    have key : ∀ z ∈ connectedComponentIn (s.slab i) p, f.toFun z ≠ 0 := by
      obtain ⟨y, hy, hyi, -, -, -, -, -, -, hform⟩ := exists_isElementaryOfIndex s ⟨p, hpc⟩ i
      obtain rfl : y = p :=
        (existsUnique_isCriticalPoint_slab s ⟨p, hpc⟩ i).unique ⟨hy, hyi⟩ ⟨hpc, hpi⟩
      rw [hi0] at hform
      rcases hform with ⟨-, -, ⟨e, he, -⟩, -⟩ | ⟨h2, -⟩ | ⟨h1, -⟩
      · have hempty : disc.inCollar '' {z | z.1.1 0 = 0} = ∅ := by
          rw [Set.image_eq_empty]
          exact Set.eq_empty_of_forall_notMem fun z _ => z.2.elim
        rw [hempty, Set.image_eq_empty] at he
        intro z hz hz0
        refine Set.eq_empty_iff_forall_notMem.1 he ⟨z, hz⟩ ?_
        change f.toFun z = s.level i.castSucc
        rw [hz0, h0, s.level_zero]
      · omega
      · omega
    refine ⟨fun hconn => ?_, ?_, fun a ha => ?_⟩
    · have hz := apply_inCollar_eq_zero f (Manifold.halfLineMk 0, Sum.inr (1 : Circle))
        (by simp [Manifold.halfLineMk])
      refine key _ ?_ hz
      rw [hconn.connectedComponentIn hpi]
      change f.toFun _ ∈ Set.Icc (s.level i.castSucc) (s.level i.succ)
      rw [hz, h0, s.level_zero]
      have := s.strictMono_level (Fin.castSucc_lt_succ (i := i))
      rw [h0, s.level_zero] at this
      exact ⟨le_rfl, this.le⟩
    · rw [(count_succ_of_isCriticalPoint s hpc i hpi).1 hi0, h0, s.count_zero]
    · obtain ⟨z, hz, hpz⟩ := Set.mem_iUnion₂.1 ha
      have hz0 : f.toFun z = 0 := by
        have := circle_subset s _ a hz
        rwa [Set.mem_preimage, Set.mem_singleton_iff, h0, s.level_zero] at this
      have hzs : z ∈ s.slab i := by
        by_contra hzs
        rw [connectedComponentIn_eq_empty hzs] at hpz
        exact hpz
      refine key z ?_ hz0
      rw [← connectedComponentIn_eq hpz]
      exact mem_connectedComponentIn hzs
  · have hE := (ofDiffeo_equiv_relabelIn_cylinder (emptySum circle) (preserves_emptySum circle))
    rw [morseOperator_eq_stateSumMap genusData k C s, ← stateSumMap_eq_of_equiv genusData k C hE,
      stateSumMap_ofDiffeo]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      PiTensorProduct.reindex_tprod]
    rw [PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod]
    exact congrArg _ (funext fun i => congrArg x (Subsingleton.elim _ _))

/-- **The minimum is born outside the incoming component.**  The cylinder over the circle, its
incoming end read through `∅ ⊔ S¹ ≃ S¹`, is connected (`connectedSpace_birth_merge`), and it has
an adapted Morse function with a critical point `p` such that every slicing has two slabs and no
component of the first slab that is attached to an incoming circle contains `p`: the circles of a
slab are grouped by the components of the slab, not by those of the bordism. -/
theorem exists_adaptedMorseFunction_birth_merge_incoming :
    ∃ (f : AdaptedMorseFunction ((cylinder circle).relabelIn (emptySum circle)
        (preserves_emptySum circle)))
      (p : ((cylinder circle).relabelIn (emptySum circle) (preserves_emptySum circle)).carrier),
      Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun p ∧
      ∀ (oin : Fin 1 ≃ ConnectedComponents ((ClosedOrientedManifold.empty 1).sum circle).carrier)
        (oout : Fin 1 ≃ ConnectedComponents circle.carrier),
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 2 ∧
          ∀ i : Fin s.slabs, (i : ℕ) = 0 → ∀ a, p ∉ s.incoming i a := by
  have hfrob := FrobeniusAlgebra.self ℤ
  obtain ⟨f, p, q, hcrit, -, -, -, -, h⟩ := exists_adaptedMorseFunction_birth_merge ℤ ℤ
  exact ⟨f, p, (hcrit p).2 (Or.inl rfl), fun oin oout => ⟨(h oin oout).1, fun s =>
    ⟨((h oin oout).2 s).1, fun i hi => (((h oin oout).2 s).2.1 i hi).2.2⟩⟩⟩

end BirthMerge

/-! ### The handle -/

section Handle

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **The operator of the handle, for every Morse function.**  The reversed pair of pants glued
with the pair of pants is a surface of genus one from the circle to the circle.  For every
adapted Morse function on it and every slicing, the operator `C → C` is the product after the
coproduct: for dual bases `φᵢ`, `φⁱ` of `C` it sends `x` to `∑ᵢ x φᵢ φⁱ`. -/
theorem morseOperator_handle_any {f : AdaptedMorseFunction (glue copants pants)}
    {oin oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout)
    (x : Fin 1 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun _ => LinearMap.mul' k C (Coalgebra.comul (R := k) (x 0)) := by
  have := connectedSpace_circle
  -- the state sum of the handle is the product after the coproduct
  have hsum : ∀ y : ⨂[k] _ : ConnectedComponents circle.carrier, C,
      stateSumCircleEquiv k C (stateSumMap genusData k C (glue copants pants) y) =
        LinearMap.mul' k C (Coalgebra.comul (R := k) (stateSumCircleEquiv k C y)) := by
    intro y
    have h1 := LinearMap.congr_fun (comul_comp_stateSumCircleEquiv genusData k C) y
    have h2 := LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_pants genusData k C)
      ((stateSumTensorEquiv k C circle circle).symm (stateSumMap genusData k C copants y))
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply] at h1 h2
    rw [← stateSumMap_comp genusData k C (isGluing_glue copants pants), LinearMap.comp_apply,
      h2, ← h1]
  rw [morseOperator_eq_stateSumMap genusData k C s]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    PiTensorProduct.reindex_tprod]
  rw [LinearEquiv.symm_apply_eq, PiTensorProduct.reindex_tprod,
    ← (stateSumCircleEquiv k C).injective.eq_iff, hsum,
    stateSumCircleEquiv_tprod _ (oin 0), stateSumCircleEquiv_tprod _ (oin 0),
    Equiv.symm_apply_apply]

/-- **The handle: two saddles.**  The reversed pair of pants glued with the pair of pants has
an adapted Morse function with exactly two critical points, both of index `1`: on the level
`1 / 4` the circle splits in two, on the level `3 / 4` the two circles merge.  Every slicing of
it has two slabs, with two circles on the level between them, and its operator is the product
after the coproduct. -/
theorem exists_adaptedMorseFunction_handle :
    ∃ (f : AdaptedMorseFunction (glue copants pants)) (p q : (glue copants pants).carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q) ∧
      f.toFun p = 1 / 4 ∧ f.toFun q = 3 / 4 ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun p = 1 ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun q = 1 ∧
      ∀ oin oout : Fin 1 ≃ ConnectedComponents circle.carrier,
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 2 ∧
          (∀ i : Fin s.slabs, (i : ℕ) = 0 → s.count i.succ = 2) ∧
          ∀ x : Fin 1 → C, morseOperator s k C (PiTensorProduct.tprod k x) =
            PiTensorProduct.tprod k fun _ =>
              LinearMap.mul' k C (Coalgebra.comul (R := k) (x 0)) := by
  obtain ⟨F, p, q, hF, hcrit, hFp, hFq, hminp, hmaxp, hminq, hmaxq⟩ :=
    exists_isMorseOn_glue_copants_pants
  have hp : p ∈ criticalSet (glue copants pants) F := by
    rw [hcrit]
    exact Or.inl rfl
  have hq : q ∈ criticalSet (glue copants pants) F := by
    rw [hcrit]
    exact Or.inr rfl
  have hinj : Set.InjOn F (criticalSet (glue copants pants) F) := by
    rw [hcrit]
    rintro x (rfl | rfl) y (rfl | rfl) hxy
    · rfl
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rw [hFp, hFq] at hxy
      norm_num at hxy
    · rfl
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction hinj
  have hcrit' : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p ∨ x = q :=
    fun x => Set.ext_iff.1 hcrit x
  have hip := hF.morseIndex_eq_one_of_not_isLocalMin hp hminp hmaxp
  have hiq := hF.morseIndex_eq_one_of_not_isLocalMin hq hminq hmaxq
  refine ⟨f, p, q, hcrit', hFp, hFq, hip, hiq, fun oin oout =>
    ⟨f.nonempty_slicing oin oout, fun s => ?_⟩⟩
  obtain ⟨hslabs, -⟩ := slabs_eq_two_of_isCriticalPoint_iff s hcrit'
    (by rw [hFp, hFq]; norm_num)
  refine ⟨hslabs, fun i hi => ?_, morseOperator_handle_any k C s⟩
  -- the first slab has a critical point of index `1` and one circle on its lower level, so
  -- it cannot have the form of the pair of pants with two incoming circles
  obtain ⟨x, hx, hform⟩ := s.exists_isElementaryBetween ⟨p, f.nondegenerate p hp⟩ i
  have hix : Manifold.morseIndexB (𝓡∂ 2) f.toFun x = 1 := by
    rcases (hcrit' x).1 hx.2.1 with rfl | rfl
    · exact hip
    · exact hiq
  have h0 : s.count i.castSucc = 1 := by
    rw [show i.castSucc = 0 from Fin.ext (by simpa using hi)]
    exact s.count_zero
  rcases hform with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩
  · rw [hix] at h
    norm_num at h
  · rw [hix] at h
    norm_num at h
  · have hle := (s.card_le_count i h).1
    rw [card_connectedComponents_circle_sum_circle, h0] at hle
    norm_num at hle
  · rw [(s.count_succ_of_isElementaryBetween i x).2.2.2 h, h0]

/-- **The operator sees the genus.**  For the dual numbers `ℚ[ε]`, with the coefficient of `ε`
as counit, the operator of the handle sends `1` to `2 ε`, for every adapted Morse function and
every slicing. -/
theorem morseOperator_handle_dualNumber {f : AdaptedMorseFunction (glue copants pants)}
    {oin oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout) :
    @morseOperator _ _ _ f _ _ oin oout s ℚ (DualNumber ℚ) _ _ _ (Frobenius.dualNumberCoalgebra ℚ)
        (FrobeniusAlgebra.of_copairing _ _ _ _ _ _) (PiTensorProduct.tprod ℚ fun _ => 1) =
      PiTensorProduct.tprod ℚ fun _ => 2 • (DualNumber.eps : DualNumber ℚ) := by
  let _ := Frobenius.dualNumberCoalgebra ℚ
  have : FrobeniusAlgebra ℚ (DualNumber ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  rw [morseOperator_handle_any ℚ (DualNumber ℚ) s]
  exact congrArg _ (funext fun _ => Frobenius.mul'_comul_one_dualNumber ℚ)

/-- For the dual numbers the operator of the handle is not the identity, the operator of the
cylinder over the circle: the operator of a Morse decomposition depends on the genus. -/
theorem morseOperator_handle_dualNumber_ne_id {f : AdaptedMorseFunction (glue copants pants)}
    {oin oout : Fin 1 ≃ ConnectedComponents circle.carrier} (s : f.Slicing oin oout) :
    @morseOperator _ _ _ f _ _ oin oout s ℚ (DualNumber ℚ) _ _ _
      (Frobenius.dualNumberCoalgebra ℚ) (FrobeniusAlgebra.of_copairing _ _ _ _ _ _) ≠
        LinearMap.id := by
  intro h
  have h1 := morseOperator_handle_dualNumber s
  rw [h, LinearMap.id_apply] at h1
  have h2 := congrArg (PiTensorProduct.subsingletonEquiv (R := ℚ)
    (s := fun _ : Fin 1 => DualNumber ℚ) 0) h1
  rw [PiTensorProduct.subsingletonEquiv_apply_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod] at h2
  have h3 := congrArg TrivSqZeroExt.fst h2
  simp at h3

end Handle

/-! ### The torus -/

section Torus

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]
  [FrobeniusAlgebra k C]

/-- **The slabs follow the critical values.**  If `x` and `y` are critical points in the slabs
`i` and `j` of a slicing and `f x < f y`, then `i < j`. -/
theorem slab_lt_of_apply_lt {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : AdaptedMorseFunction W} {p q : ℕ} {oin : Fin p ≃ ConnectedComponents M.carrier}
    {oout : Fin q ≃ ConnectedComponents N.carrier} (s : f.Slicing oin oout) {x y : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x)
    (hy : Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun y) {i j : Fin s.slabs} (hxi : x ∈ s.slab i)
    (hyj : y ∈ s.slab j) (hlt : f.toFun x < f.toFun y) : i < j := by
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · exfalso
    subst h
    have hxy := (existsUnique_isCriticalPoint_slab s ⟨x, hx⟩ i).unique ⟨hx, hxi⟩ ⟨hy, hyj⟩
    rw [hxy] at hlt
    exact lt_irrefl _ hlt
  · exfalso
    have h5 : s.level j.succ ≤ s.level i.castSucc :=
      s.strictMono_level.monotone (Fin.le_def.2 (by simpa using Nat.succ_le_of_lt h))
    linarith [hyj.2, hxi.1]

/-- **The operator of the torus, for every Morse function.**  The closed surface glued from the
disc, the reversed pair of pants, the pair of pants and the disc with incoming boundary is a
torus.  For every adapted Morse function on it and every slicing, the operator `k → k` is the
multiplication by `ε (μ (Δ 1))`: the unit, then the coproduct, the product and the counit. -/
theorem morseOperator_torus_any
    {f : AdaptedMorseFunction (glue (glue disc (glue copants pants)) cap)}
    {oin oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    (s : f.Slicing oin oout) (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      Coalgebra.counit (R := k) (LinearMap.mul' k C (Coalgebra.comul (R := k) (1 : C))) •
        PiTensorProduct.tprod k isEmptyElim := by
  -- the state sums of the four pieces
  have hdisc := LinearMap.congr_fun (stateSumCircleEquiv_comp_stateSumMap_disc genusData k C)
    (1 : k)
  have hcap := fun y => LinearMap.congr_fun (counit_comp_stateSumCircleEquiv genusData k C) y
  have hcop := fun y => LinearMap.congr_fun (comul_comp_stateSumCircleEquiv genusData k C) y
  have hpants := fun y => LinearMap.congr_fun
    (stateSumCircleEquiv_comp_stateSumMap_pants genusData k C)
    ((stateSumTensorEquiv k C circle circle).symm y)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Algebra.linearMap_apply, map_one, LinearEquiv.apply_symm_apply] at hdisc hcap hcop hpants
  -- the state sum of the torus
  have hsum : stateSumMap genusData k C (glue (glue disc (glue copants pants)) cap)
      (stateSumUnitEquiv k C 1) =
      stateSumUnitEquiv k C
        (Coalgebra.counit (R := k) (LinearMap.mul' k C (Coalgebra.comul (R := k) (1 : C)))) := by
    rw [← stateSumMap_comp genusData k C (isGluing_glue (glue disc (glue copants pants)) cap),
      ← stateSumMap_comp genusData k C (isGluing_glue disc (glue copants pants)),
      ← stateSumMap_comp genusData k C (isGluing_glue copants pants)]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← (stateSumUnitEquiv k C).symm_apply_eq, ← hcap, hpants, ← hcop, hdisc]
  rw [morseOperator_eq_stateSumMap genusData k C s]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    PiTensorProduct.reindex_tprod]
  have hx : (PiTensorProduct.tprod k fun i => x (oin.symm i)) = stateSumUnitEquiv k C 1 := by
    rw [stateSumUnitEquiv_apply, one_smul]
    exact congrArg _ (funext fun c => isEmptyElim c)
  rw [hx, hsum, stateSumUnitEquiv_apply, map_smul, PiTensorProduct.reindex_symm,
    PiTensorProduct.reindex_tprod]
  exact congrArg _ (congrArg _ (funext fun i => i.elim0))

/-- **The torus: the rank of the algebra.**  If the commutative Frobenius algebra `C` is free
as a module, the operator of the torus is the multiplication by the rank of `C`, for every
adapted Morse function and every slicing. -/
theorem morseOperator_torus_finrank [Module.Free k C]
    {f : AdaptedMorseFunction (glue (glue disc (glue copants pants)) cap)}
    {oin oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
    (s : f.Slicing oin oout) (x : Fin 0 → C) :
    morseOperator s k C (PiTensorProduct.tprod k x) =
      (Module.finrank k C : k) • PiTensorProduct.tprod k isEmptyElim := by
  rw [morseOperator_torus_any k C s x, FrobeniusAlgebra.counit_mul'_comul_one_eq_finrank]

/-- **The torus: four critical points, four slabs.**  The torus has an adapted Morse function
with exactly four critical points: a minimum of index `0` on the level `1 / 8`, two saddles of
index `1` on the levels `3 / 8` and `5 / 8`, and a maximum of index `2` on the level `7 / 8`.
Every slicing of it has four slabs; the levels between them consist of one circle, two circles
and one circle; and its operator is the multiplication by `ε (μ (Δ 1))`. -/
theorem exists_adaptedMorseFunction_torus :
    ∃ (f : AdaptedMorseFunction (glue (glue disc (glue copants pants)) cap))
      (p₀ p₁ p₂ p₃ : (glue (glue disc (glue copants pants)) cap).carrier),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x ↔ x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃) ∧
      f.toFun p₀ = 1 / 8 ∧ f.toFun p₁ = 3 / 8 ∧ f.toFun p₂ = 5 / 8 ∧ f.toFun p₃ = 7 / 8 ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun p₀ = 0 ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun p₁ = 1 ∧
      Manifold.morseIndexB (𝓡∂ 2) f.toFun p₂ = 1 ∧ Manifold.morseIndexB (𝓡∂ 2) f.toFun p₃ = 2 ∧
      ∀ oin oout : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier,
        Nonempty (f.Slicing oin oout) ∧ ∀ s : f.Slicing oin oout, s.slabs = 4 ∧
          (∀ i : Fin s.slabs, ((i : ℕ) = 0 → s.count i.succ = 1) ∧
            ((i : ℕ) = 1 → s.count i.succ = 2) ∧ ((i : ℕ) = 2 → s.count i.succ = 1)) ∧
          ∀ x : Fin 0 → C, morseOperator s k C (PiTensorProduct.tprod k x) =
            Coalgebra.counit (R := k) (LinearMap.mul' k C (Coalgebra.comul (R := k) (1 : C))) •
              PiTensorProduct.tprod k isEmptyElim := by
  obtain ⟨F, p₀, p₁, p₂, p₃, hF, hcrit, hF₀, hF₁, hF₂, hF₃, hmin₀, hmin₁, hmax₁, hmin₂, hmax₂,
    hmax₃⟩ := exists_isMorseOn_torus
  have hmem : ∀ x, x ∈ criticalSet (glue (glue disc (glue copants pants)) cap) F ↔
      x = p₀ ∨ x = p₁ ∨ x = p₂ ∨ x = p₃ := fun x => by
    rw [hcrit]
    rfl
  have hp₀ := (hmem p₀).2 (Or.inl rfl)
  have hp₁ := (hmem p₁).2 (Or.inr (Or.inl rfl))
  have hp₂ := (hmem p₂).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hp₃ := (hmem p₃).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hval : ∀ x, x ∈ criticalSet (glue (glue disc (glue copants pants)) cap) F →
      (x = p₀ ∧ F x = 1 / 8) ∨ (x = p₁ ∧ F x = 3 / 8) ∨ (x = p₂ ∧ F x = 5 / 8) ∨
        (x = p₃ ∧ F x = 7 / 8) := fun x hx => by
    rcases (hmem x).1 hx with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, hF₀⟩
    · exact Or.inr (Or.inl ⟨rfl, hF₁⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hF₂⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hF₃⟩))
  have hinj : Set.InjOn F (criticalSet (glue (glue disc (glue copants pants)) cap) F) := by
    intro x hx y hy hxy
    rcases hval x hx with ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ | ⟨rfl, hvx⟩ <;>
      rcases hval y hy with ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ | ⟨rfl, hvy⟩ <;>
      first
        | rfl
        | (exfalso; rw [hvx, hvy] at hxy; norm_num at hxy)
  obtain ⟨f, rfl⟩ := hF.exists_adaptedMorseFunction hinj
  have hi₀ := hF.morseIndex_eq_zero_of_isLocalMin hp₀ hmin₀
  have hi₁ := hF.morseIndex_eq_one_of_not_isLocalMin hp₁ hmin₁ hmax₁
  have hi₂ := hF.morseIndex_eq_one_of_not_isLocalMin hp₂ hmin₂ hmax₂
  have hi₃ := hF.morseIndex_eq_two_of_isLocalMax hp₃ hmax₃
  refine ⟨f, p₀, p₁, p₂, p₃, hmem, hF₀, hF₁, hF₂, hF₃, hi₀, hi₁, hi₂, hi₃, fun oin oout =>
    ⟨f.nonempty_slicing oin oout, fun s => ?_⟩⟩
  -- the slabs of the four critical points
  obtain ⟨i₀, hi₀'⟩ := exists_slab_of_isCriticalPoint s hp₀
  obtain ⟨i₁, hi₁'⟩ := exists_slab_of_isCriticalPoint s hp₁
  obtain ⟨i₂, hi₂'⟩ := exists_slab_of_isCriticalPoint s hp₂
  obtain ⟨i₃, hi₃'⟩ := exists_slab_of_isCriticalPoint s hp₃
  have hs₀ : p₀ ∈ s.slab i₀ := ⟨hi₀'.1.le, hi₀'.2.le⟩
  have hs₁ : p₁ ∈ s.slab i₁ := ⟨hi₁'.1.le, hi₁'.2.le⟩
  have hs₂ : p₂ ∈ s.slab i₂ := ⟨hi₂'.1.le, hi₂'.2.le⟩
  have hs₃ : p₃ ∈ s.slab i₃ := ⟨hi₃'.1.le, hi₃'.2.le⟩
  have h01 : i₀ < i₁ := slab_lt_of_apply_lt s hp₀ hp₁ hs₀ hs₁ (by rw [hF₀, hF₁]; norm_num)
  have h12 : i₁ < i₂ := slab_lt_of_apply_lt s hp₁ hp₂ hs₁ hs₂ (by rw [hF₁, hF₂]; norm_num)
  have h23 : i₂ < i₃ := slab_lt_of_apply_lt s hp₂ hp₃ hs₂ hs₃ (by rw [hF₂, hF₃]; norm_num)
  -- four critical points, hence four slabs
  have hslabs : s.slabs = 4 := by
    have h3 := i₃.isLt
    have h01' : (i₀ : ℕ) < i₁ := h01
    have h12' : (i₁ : ℕ) < i₂ := h12
    have h23' : (i₂ : ℕ) < i₃ := h23
    have hle : s.slabs ≤ 4 := by
      rw [← card_isCriticalPoint_eq_slabs s ⟨p₀, hp₀⟩]
      have h4 : Nat.card {x // Manifold.IsCriticalPoint (𝓡∂ 2) f.toFun x} =
          Set.ncard (criticalSet _ f.toFun) := Nat.card_coe_set_eq _
      rw [h4, hcrit]
      exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
          (Nat.succ_le_succ (Set.ncard_singleton _).le)))))
    omega
  have hv₀ : (i₀ : ℕ) = 0 := by
    have := i₃.isLt
    have : (i₀ : ℕ) < i₁ := h01
    have : (i₁ : ℕ) < i₂ := h12
    have : (i₂ : ℕ) < i₃ := h23
    omega
  have hv₁ : (i₁ : ℕ) = 1 := by
    have := i₃.isLt
    have : (i₀ : ℕ) < i₁ := h01
    have : (i₁ : ℕ) < i₂ := h12
    have : (i₂ : ℕ) < i₃ := h23
    omega
  have hv₂ : (i₂ : ℕ) = 2 := by
    have := i₃.isLt
    have : (i₀ : ℕ) < i₁ := h01
    have : (i₁ : ℕ) < i₂ := h12
    have : (i₂ : ℕ) < i₃ := h23
    omega
  have hv₃ : (i₃ : ℕ) = 3 := by
    have := i₃.isLt
    have : (i₀ : ℕ) < i₁ := h01
    have : (i₁ : ℕ) < i₂ := h12
    have : (i₂ : ℕ) < i₃ := h23
    omega
  -- one circle above the minimum
  have hc₁ : s.count i₀.succ = 1 := by
    rw [(count_succ_of_isCriticalPoint s hp₀ i₀ hs₀).1 hi₀,
      show i₀.castSucc = 0 from Fin.ext (by simpa using hv₀), s.count_zero]
  -- one circle below the maximum
  have hc₃ : s.count i₂.succ = 1 := by
    have h := (count_succ_of_isCriticalPoint s hp₃ i₃ hs₃).2.1 hi₃
    rw [show i₃.succ = Fin.last s.slabs from Fin.ext (by simp [hv₃, hslabs]), s.count_last,
      show i₃.castSucc = i₂.succ from Fin.ext (by simp [hv₃, hv₂])] at h
    exact h.symm
  -- two circles above the first saddle: a pair of pants with two incoming circles does not
  -- fit on the one circle below it
  have hc₂ : s.count i₁.succ = 2 := by
    obtain ⟨x, hx, hform⟩ := s.exists_isElementaryBetween ⟨p₀, f.nondegenerate p₀ hp₀⟩ i₁
    have hxs : x ∈ s.slab i₁ := by
      rcases hform with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
    obtain rfl : x = p₁ :=
      (existsUnique_isCriticalPoint_slab s ⟨p₀, hp₀⟩ i₁).unique
        ⟨hx.2.1, hxs⟩ ⟨hp₁, hs₁⟩
    have h0 : s.count i₁.castSucc = 1 := by
      rw [show i₁.castSucc = i₀.succ from Fin.ext (by simp [hv₁, hv₀]), hc₁]
    rcases hform with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h | h⟩
    · rw [hi₁] at h
      norm_num at h
    · rw [hi₁] at h
      norm_num at h
    · have hle := (s.card_le_count i₁ h).1
      rw [card_connectedComponents_circle_sum_circle, h0] at hle
      norm_num at hle
    · rw [(s.count_succ_of_isElementaryBetween i₁ x).2.2.2 h, h0]
  refine ⟨hslabs, fun i => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩,
    morseOperator_torus_any k C s⟩
  · rw [show i = i₀ from Fin.ext (hi.trans hv₀.symm), hc₁]
  · rw [show i = i₁ from Fin.ext (hi.trans hv₁.symm), hc₂]
  · rw [show i = i₂ from Fin.ext (hi.trans hv₂.symm), hc₃]

end Torus

/-! ### Time reversal -/

section TimeReversal

universe u

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C] [Coalgebra k C]

/-- The tensor power of the counit does not depend on the indexing of the tensor factors. -/
theorem counitPow_reindex {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (T : ⨂[k] _ : I, C) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) J
        (PiTensorProduct.reindex k (fun _ => C) e T) =
      FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) I T := by
  have h : FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) J ∘ₗ
      (PiTensorProduct.reindex k (fun _ => C) e).toLinearMap =
      FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) I := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, PiTensorProduct.reindex_tprod, FrobeniusAlgebra.counitPow_tprod]
    exact Equiv.prod_comp e.symm fun i => Coalgebra.counit (R := k) (a i)
  exact LinearMap.congr_fun h T

omit [Coalgebra k C] in
/-- Reindexing the tensor factors respects the product of the tensor power. -/
theorem reindex_mul {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (S T : ⨂[k] _ : I, C) :
    PiTensorProduct.reindex k (fun _ => C) e (S * T) =
      PiTensorProduct.reindex k (fun _ => C) e S * PiTensorProduct.reindex k (fun _ => C) e T := by
  have h : ∀ a : I → C, (PiTensorProduct.reindex k (fun _ => C) e).toLinearMap ∘ₗ
      LinearMap.mulLeft k (PiTensorProduct.tprod k a) =
      LinearMap.mulLeft k (PiTensorProduct.reindex k (fun _ => C) e (PiTensorProduct.tprod k a)) ∘ₗ
        (PiTensorProduct.reindex k (fun _ => C) e).toLinearMap := by
    intro a
    refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.mulLeft_apply, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.reindex_tprod]
    rfl
  induction S using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    have h1 := LinearMap.congr_fun (h a) T
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply] at h1
    rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h1]
  | add S₁ S₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]

/-- The Frobenius pairing of a pure tensor with a reindexed tensor is the pairing before the
reindexing. -/
theorem counitPow_tprod_mul_reindex_symm {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (b : I → C) (T : ⨂[k] _ : J, C) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) I (PiTensorProduct.tprod k b *
        (PiTensorProduct.reindex k (fun _ => C) e).symm T) =
      FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) J
        (PiTensorProduct.tprod k (fun j => b (e.symm j)) * T) := by
  rw [← counitPow_reindex k C e, reindex_mul, LinearEquiv.apply_symm_apply,
    PiTensorProduct.reindex_tprod]

variable [FrobeniusAlgebra k C] {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- **The state sum of the reversed bordism is the adjoint.**  For the Frobenius pairing
`⟨S, T⟩ = ε^{⊗n} (S T)` of the tensor powers of `C`, the state sum of the reversed bordism is
the adjoint of the state sum of the bordism. -/
theorem counitPow_mul_stateSumMap_reverse (G : GenusData) (W : BordismB M N)
    (a : ConnectedComponents M.carrier → C) (c : ConnectedComponents N.carrier → C) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) (ConnectedComponents N.carrier)
        (PiTensorProduct.tprod k c * stateSumMap G k C W (PiTensorProduct.tprod k a)) =
      FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) (ConnectedComponents M.carrier)
        (PiTensorProduct.tprod k a * stateSumMap G k C W.reverse (PiTensorProduct.tprod k c)) := by
  have hg : G.genus W.reverse = G.genus W := funext fun d => G.genus_reverse W d
  unfold stateSumMap
  rw [FrobeniusAlgebra.counitPow_mul_stateSum, FrobeniusAlgebra.counitPow_mul_stateSum, hg]
  refine Finset.prod_congr rfl fun d _ => congrArg _ ?_
  rw [mul_assoc, mul_assoc]
  exact congrArg _ (mul_comm _ _)

/-- **Time reversal gives the adjoint.**  Let `s` be a slicing of an adapted Morse function on
a two-dimensional bordism `W` and `s'` a slicing of an adapted Morse function on the reversed
bordism, with the same orderings of the components of the two ends.  Then the operator of `s'`
is the adjoint of the operator of `s` for the Frobenius pairing `⟨S, T⟩ = ε^{⊗n} (S T)` of the
tensor powers of `C`: `⟨y, U x⟩ = ⟨x, U' y⟩`. -/
theorem counitPow_mul_morseOperator_reverse {f : AdaptedMorseFunction W}
    {f' : AdaptedMorseFunction W.reverse} {p q : ℕ}
    {oin : Fin p ≃ ConnectedComponents M.carrier} {oout : Fin q ≃ ConnectedComponents N.carrier}
    (s : f.Slicing oin oout) (s' : f'.Slicing oout oin) (x : Fin p → C) (y : Fin q → C) :
    FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) (Fin q)
        (PiTensorProduct.tprod k y * morseOperator s k C (PiTensorProduct.tprod k x)) =
      FrobeniusAlgebra.counitPow (Coalgebra.counit : C →ₗ[k] k) (Fin p)
        (PiTensorProduct.tprod k x * morseOperator s' k C (PiTensorProduct.tprod k y)) := by
  rw [morseOperator_eq_stateSumMap genusData k C s, morseOperator_eq_stateSumMap genusData k C s']
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    PiTensorProduct.reindex_tprod]
  rw [counitPow_tprod_mul_reindex_symm, counitPow_tprod_mul_reindex_symm]
  exact counitPow_mul_stateSumMap_reverse k C genusData W _ _

end TimeReversal

end MorseSanity

end BordismB
