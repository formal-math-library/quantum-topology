/-
The legs of a universal R-matrix span finite-dimensional subspaces closed under the structure maps.
-/
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.RMatrix
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# A finite-dimensional Hopf subalgebra with a given ribbon structure

Let `H` be a Hopf algebra over a field, of any dimension, with a universal R-matrix `R`. Each of
the two spans of legs of `R` is a finite-dimensional subalgebra closed under the coproduct and
the antipode (Radford, Minimal quasitriangular Hopf algebras), and their product is a subalgebra.
With a ribbon element adjoined it stays finite-dimensional.

## Main results

* `Export.HopfLegs.exists_finite_hopfSubalgebra`: a finite-dimensional Hopf subalgebra containing
  the legs of `R` and the ribbon element.
-/

noncomputable section

open TensorProduct HopfAlgebra Coalgebra

namespace Export.HopfLegs

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Contraction of the second leg of a two-tensor by a linear form. -/
def contractSnd (f : Module.Dual k H) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H

/-- Contraction of the first leg of a two-tensor by a linear form. -/
def contractFst (f : Module.Dual k H) : H ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H

/-- Contraction of the second leg of a pure tensor. -/
@[simp] theorem contractSnd_tmul (f : Module.Dual k H) (a b : H) :
    contractSnd f (a ⊗ₜ b) = f b • a := by simp [contractSnd]

/-- Contraction of the first leg of a pure tensor. -/
@[simp] theorem contractFst_tmul (f : Module.Dual k H) (a b : H) :
    contractFst f (a ⊗ₜ b) = f a • b := by simp [contractFst]

/-- The span of the first legs of a two-tensor. -/
def fstLegs (R : H ⊗[k] H) : Submodule k H :=
  Submodule.span k (Set.range fun f => contractSnd f R)

/-- The span of the second legs of a two-tensor. -/
def sndLegs (R : H ⊗[k] H) : Submodule k H :=
  Submodule.span k (Set.range fun f => contractFst f R)

/-- The span of the first legs is finite-dimensional. -/
theorem fg_fstLegs (R : H ⊗[k] H) : (fstLegs R).FG := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  refine Submodule.FG.of_le (Submodule.fg_span (s.finite_toSet.image Prod.fst))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  simp only [hs, map_sum, contractSnd_tmul]
  exact Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)

/-- The span of the second legs is finite-dimensional. -/
theorem fg_sndLegs (R : H ⊗[k] H) : (sndLegs R).FG := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  refine Submodule.FG.of_le (Submodule.fg_span (s.finite_toSet.image Prod.snd))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨f, rfl⟩
  simp only [hs, map_sum, contractFst_tmul]
  exact Submodule.sum_mem _ fun p hp =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)

/-- A two-tensor that all contractions of the second leg kill is zero. -/
theorem eq_zero_of_contractSnd {X : H ⊗[k] H} (h : ∀ f, contractSnd f X = 0) : X = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k H
  have e : ∀ (Y : H ⊗[k] H) i, TensorProduct.equivFinsuppOfBasisRight b Y i =
      contractSnd (b.coord i) Y := fun Y i => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w => simp
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [e, h, map_zero, Finsupp.zero_apply]

/-- A two-tensor that all contractions of the first leg kill is zero. -/
theorem eq_zero_of_contractFst {X : H ⊗[k] H} (h : ∀ f, contractFst f X = 0) : X = 0 := by
  refine (TensorProduct.comm k H H).injective ((eq_zero_of_contractSnd fun f => ?_).trans
    (map_zero _).symm)
  rw [← h f]
  clear h
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | tmul u w => simp

/-- A two-tensor is a finite sum of pure tensors of its legs. -/
theorem exists_sum_legs (R : H ⊗[k] H) : ∃ (m : ℕ) (a b : Fin m → H),
    (∀ j, a j ∈ fstLegs R) ∧ (∀ j, b j ∈ sndLegs R) ∧ R = ∑ j, a j ⊗ₜ b j := by
  classical
  obtain ⟨p, hp⟩ := (fstLegs R).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨q, hq⟩ := (sndLegs R).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let P : H →ₗ[k] H := (fstLegs R).subtype ∘ₗ p
  let Q : H →ₗ[k] H := (sndLegs R).subtype ∘ₗ q
  have hP : P.rTensor H R = R := sub_eq_zero.1 <| eq_zero_of_contractSnd fun f => by
    have e : ∀ Y : H ⊗[k] H, contractSnd f (P.rTensor H Y) = P (contractSnd f Y) := fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | tmul u w => simp
    have hm : contractSnd f R ∈ fstLegs R := Submodule.subset_span ⟨f, rfl⟩
    rw [map_sub, e, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨_, hm⟩)
  have hQ : Q.lTensor H R = R := sub_eq_zero.1 <| eq_zero_of_contractFst fun f => by
    have e : ∀ Y : H ⊗[k] H, contractFst f (Q.lTensor H Y) = Q (contractFst f Y) := fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | tmul u w => simp
    have hm : contractFst f R ∈ sndLegs R := Submodule.subset_span ⟨f, rfl⟩
    rw [map_sub, e, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hq ⟨_, hm⟩)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h : R = TensorProduct.map P Q R := by
    rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hP, hQ]
  refine ⟨s.card, fun j => P (s.equivFin.symm j).1.1, fun j => Q (s.equivFin.symm j).1.2,
    fun j => Submodule.coe_mem _, fun j => Submodule.coe_mem _, h.trans ?_⟩
  conv_lhs => rw [hs]
  rw [map_sum]
  exact (Finset.sum_coe_sort s (fun p => P p.1 ⊗ₜ[k] Q p.2)).symm.trans
    (s.equivFin.symm.sum_comp fun p => P p.1.1 ⊗ₜ[k] Q p.1.2).symm

variable {R : H ⊗[k] H}

/-- A leg is a contraction. -/
theorem exists_contractSnd_eq {x : H} (hx : x ∈ fstLegs R) : ∃ f, contractSnd f R = x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, by simp [contractSnd]⟩
  | add y z _ _ hy hz =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hz
    exact ⟨f + g, by simp [contractSnd, LinearMap.lTensor_add]⟩
  | smul c y _ hy =>
    obtain ⟨f, rfl⟩ := hy
    exact ⟨c • f, by simp [contractSnd, LinearMap.lTensor_smul]⟩

/-- A second leg is a contraction. -/
theorem exists_contractFst_eq {x : H} (hx : x ∈ sndLegs R) : ∃ f, contractFst f R = x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, by simp [contractFst]⟩
  | add y z _ _ hy hz =>
    obtain ⟨f, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hz
    exact ⟨f + g, by simp [contractFst, LinearMap.rTensor_add]⟩
  | smul c y _ hy =>
    obtain ⟨f, rfl⟩ := hy
    exact ⟨c • f, by simp [contractFst, LinearMap.rTensor_smul]⟩

/-- The contraction of one leg of a triple tensor by two linear forms. -/
def contractTwo (f g : Module.Dual k H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ g.lTensor H ∘ₗ
    ((contractSnd f).rTensor H)

/-- The contraction of two legs of a pure tensor. -/
@[simp] theorem contractTwo_tmul (f g : Module.Dual k H) (a b c : H) :
    contractTwo f g ((a ⊗ₜ b) ⊗ₜ c) = (g c * f b) • a := by
  simp [contractTwo, mul_smul]

/-- The contraction of the first two legs of a triple tensor. -/
def contractPair (f g : Module.Dual k H) : (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ (g ∘ₗ contractFst f).rTensor H

/-- The contraction of the first two legs of a pure tensor. -/
@[simp] theorem contractPair_tmul (f g : Module.Dual k H) (a b c : H) :
    contractPair f g ((a ⊗ₜ b) ⊗ₜ c) = (f a * g b) • c := by
  simp [contractPair]

/-- The product of two first legs is a first leg. -/
theorem mul_mem_fstLegs (hR : Hopf.IsUniversalRMatrix k R) {x y : H} (hx : x ∈ fstLegs R)
    (hy : y ∈ fstLegs R) : x * y ∈ fstLegs R := by
  obtain ⟨f, rfl⟩ := exists_contractSnd_eq hx
  obtain ⟨g, rfl⟩ := exists_contractSnd_eq hy
  refine Submodule.subset_span ⟨LinearMap.mul' k k ∘ₗ TensorProduct.map g f ∘ₗ comul, ?_⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h := congrArg (contractTwo g f) hR.comul_snd
  have e : ∀ Y : H ⊗[k] H, contractTwo g f ((TensorProduct.assoc k H H H).symm
      (comul.lTensor H Y)) =
      contractSnd (LinearMap.mul' k k ∘ₗ TensorProduct.map g f ∘ₗ comul) Y := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w =>
      rw [LinearMap.lTensor_tmul, contractSnd_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
      generalize comul (R := k) w = Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [tmul_add, hy, hz, add_smul]
      | tmul c d => simp [mul_comm]
  rw [e] at h
  refine h.trans ?_
  rw [hs]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Hopf.leg13_tmul, Hopf.leg12_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, contractTwo_tmul, contractSnd_tmul,
    smul_mul_smul_comm]

/-- The product of two second legs is a second leg. -/
theorem mul_mem_sndLegs (hR : Hopf.IsUniversalRMatrix k R) {x y : H} (hx : x ∈ sndLegs R)
    (hy : y ∈ sndLegs R) : x * y ∈ sndLegs R := by
  obtain ⟨f, rfl⟩ := exists_contractFst_eq hx
  obtain ⟨g, rfl⟩ := exists_contractFst_eq hy
  refine Submodule.subset_span ⟨LinearMap.mul' k k ∘ₗ TensorProduct.map f g ∘ₗ comul, ?_⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h := congrArg (contractPair f g) hR.comul_fst
  have e : ∀ Y : H ⊗[k] H, contractPair f g (comul.rTensor H Y) =
      contractFst (LinearMap.mul' k k ∘ₗ TensorProduct.map f g ∘ₗ comul) Y := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w =>
      rw [LinearMap.rTensor_tmul, contractFst_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
      generalize comul (R := k) u = Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [add_tmul, hy, hz, add_smul]
      | tmul c d => simp
  rw [e] at h
  refine h.trans ?_
  rw [hs]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Hopf.leg13_tmul, Hopf.leg23_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, contractPair_tmul, contractFst_tmul,
    smul_mul_smul_comm]

/-- One is a first and a second leg. -/
theorem one_mem_legs (hR : Hopf.IsUniversalRMatrix k R) :
    (1 : H) ∈ fstLegs R ∧ (1 : H) ∈ sndLegs R :=
  ⟨Submodule.subset_span ⟨counit, hR.rid_counit_lTensor⟩,
    Submodule.subset_span ⟨counit, hR.lid_counit_rTensor⟩⟩

/-- The image in `H ⊗ H` of the tensor square of a subspace. -/
def squareSpan (p : Submodule k H) : Submodule k (H ⊗[k] H) :=
  LinearMap.range (TensorProduct.map p.subtype p.subtype)

/-- A pure tensor of two members lies in the tensor square. -/
theorem tmul_mem_squareSpan {p : Submodule k H} {a b : H} (ha : a ∈ p) (hb : b ∈ p) :
    a ⊗ₜ b ∈ squareSpan p :=
  ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩

/-- A linear condition on the tensor square is checked on pure tensors of members. -/
theorem squareSpan_induction {p : Submodule k H} {X : H ⊗[k] H} (hX : X ∈ squareSpan p)
    {C : H ⊗[k] H → Prop} (hz : C 0) (ha : ∀ Y Z, C Y → C Z → C (Y + Z))
    (ht : ∀ a ∈ p, ∀ b ∈ p, C (a ⊗ₜ b)) : C X := by
  obtain ⟨Y, rfl⟩ := hX
  induction Y using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add y z hy hz' => rw [map_add]; exact ha _ _ hy hz'
  | tmul a b => exact ht _ a.2 _ b.2

/-- The coproduct of a first leg is a two-tensor of first legs. -/
theorem comul_mem_fstLegs (hR : Hopf.IsUniversalRMatrix k R) {x : H} (hx : x ∈ fstLegs R) :
    comul x ∈ squareSpan (fstLegs R) := by
  obtain ⟨f, rfl⟩ := exists_contractSnd_eq hx
  obtain ⟨m, a, b, ha, -, hs⟩ := exists_sum_legs R
  let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.rid k (H ⊗[k] H)).toLinearMap ∘ₗ f.lTensor (H ⊗[k] H)
  have e : ∀ Y : H ⊗[k] H, L (comul.rTensor H Y) = comul (contractSnd f Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w => simp [L]
  rw [← e, hR.comul_fst]
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
    Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) =>
      Submodule.smul_mem _ (f (b i * b j)) (tmul_mem_squareSpan (ha i) (ha j)) using 1
  rw [congrArg (Hopf.leg13 k) hs, congrArg (Hopf.leg23 k) hs]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Hopf.leg13_tmul, Hopf.leg23_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp [L]
  exact Finset.sum_comm

/-- The coproduct of a second leg is a two-tensor of second legs. -/
theorem comul_mem_sndLegs (hR : Hopf.IsUniversalRMatrix k R) {x : H} (hx : x ∈ sndLegs R) :
    comul x ∈ squareSpan (sndLegs R) := by
  obtain ⟨f, rfl⟩ := exists_contractFst_eq hx
  obtain ⟨m, a, b, -, hb, hs⟩ := exists_sum_legs R
  let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H := (contractFst f).rTensor H
  have e : ∀ Y : H ⊗[k] H, L ((TensorProduct.assoc k H H H).symm (comul.lTensor H Y)) =
      comul (contractFst f Y) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w =>
      rw [LinearMap.lTensor_tmul, contractFst_tmul, map_smul]
      generalize comul (R := k) w = Z
      induction Z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [tmul_add, hy, hz]
      | tmul c d => simp [L, smul_tmul']
  rw [← e, hR.comul_snd]
  convert Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) =>
    Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) =>
      Submodule.smul_mem _ (f (a i * a j)) (tmul_mem_squareSpan (hb j) (hb i)) using 1
  rw [congrArg (Hopf.leg13 k) hs, congrArg (Hopf.leg12 k) hs]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Hopf.leg13_tmul, Hopf.leg12_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp [L, smul_tmul']
  exact Finset.sum_comm

/-- A finite-dimensional subspace contained in its image is carried onto itself. -/
theorem map_eq_of_le_map {p : Submodule k H} (hp : p.FG) {φ : H →ₗ[k] H} (h : p ≤ p.map φ) :
    p.map φ = p := by
  have := Module.Finite.iff_fg.2 hp
  exact (Submodule.eq_of_le_of_finrank_le h (Submodule.finrank_map_le φ p)).symm

/-- The antipode permutes the first legs and the second legs. -/
theorem map_antipode_legs (hR : Hopf.IsUniversalRMatrix k R) :
    (fstLegs R).map (antipode k) = fstLegs R ∧ (sndLegs R).map (antipode k) = sndLegs R := by
  have hSS := hR.map_antipode
  refine ⟨map_eq_of_le_map (fg_fstLegs R) fun x hx => ?_,
    map_eq_of_le_map (fg_sndLegs R) fun x hx => ?_⟩
  · obtain ⟨f, rfl⟩ := exists_contractSnd_eq hx
    refine ⟨contractSnd (f ∘ₗ antipode k) R, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    conv_rhs => rw [← hSS]
    clear hSS hR hx
    induction R using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w => simp
  · obtain ⟨f, rfl⟩ := exists_contractFst_eq hx
    refine ⟨contractFst (f ∘ₗ antipode k) R, Submodule.subset_span ⟨_, rfl⟩, ?_⟩
    conv_rhs => rw [← hSS]
    clear hSS hR hx
    induction R using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | tmul u w => simp

/-- Second legs move past first legs. -/
theorem sndLegs_mul_fstLegs_le (hR : Hopf.IsUniversalRMatrix k R) :
    sndLegs R * fstLegs R ≤ fstLegs R * sndLegs R := by
  refine Submodule.mul_le.2 fun y hy x hx => ?_
  obtain ⟨f, rfl⟩ := exists_contractFst_eq hy
  obtain ⟨m, a, b, -, hb, hs⟩ := exists_sum_legs R
  let σ : H →ₗ[k] H :=
    (LinearEquiv.ofBijective (antipode k) hR.antipode_bijective).symm.toLinearMap
  have hσ : ∀ z, antipode k (σ z) = z :=
    fun z => (LinearEquiv.ofBijective (antipode k) hR.antipode_bijective).apply_symm_apply z
  -- `1 ⊗ x = ∑ Δ(x₂) (σ x₁ ⊗ 1)`
  let T : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ (TensorProduct.comm k H H).toLinearMap ∘ₗ
    σ.rTensor H
  have hT : T ∘ₗ comul = Algebra.linearMap k H ∘ₗ counit := by
    refine LinearMap.ext fun z => hR.antipode_bijective.1 ?_
    have e : ∀ Y, antipode k (T Y) = LinearMap.mul' k H ((antipode k).lTensor H Y) := fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | tmul u w => simp [T, antipode_mul_antidistrib, hσ]
    rw [LinearMap.comp_apply, e, mul_antipode_lTensor_comul_apply, LinearMap.comp_apply,
      Algebra.linearMap_apply, Hopf.antipode_algebraMap]
  let Ψ : H ⊗[k] H →ₗ[k] H ⊗[k] H := LinearMap.mul' k (H ⊗[k] H) ∘ₗ
    TensorProduct.map comul ((TensorProduct.mk k H H).flip 1 ∘ₗ σ) ∘ₗ
      (TensorProduct.comm k H H).toLinearMap
  have hΨ : Ψ (comul x) = (1 : H) ⊗ₜ x := by
    have e : ∀ Y, Ψ Y = T.rTensor H ((TensorProduct.assoc k H H H).symm (comul.lTensor H Y)) := by
      intro Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | tmul p q =>
        simp only [Ψ, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
          LinearMap.flip_apply, TensorProduct.mk_apply]
        generalize comul (R := k) q = Z
        induction Z using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp [tmul_add, add_mul, hy, hz]
        | tmul c d => simp [T]
    rw [e, Coalgebra.coassoc_symm_apply, ← LinearMap.rTensor_comp_apply, hT,
      LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have key : contractFst f R * x = contractFst f (R * Ψ (comul x)) := by
    have e : ∀ Y : H ⊗[k] H, contractFst f Y * x = contractFst f (Y * (1 : H) ⊗ₜ x) := fun Y => by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp [add_mul, hy, hz]
      | tmul u w => simp
    rw [hΨ, e]
  rw [key]
  refine squareSpan_induction (C := fun Y => contractFst f (R * Ψ Y) ∈ fstLegs R * sndLegs R)
    (comul_mem_fstLegs hR hx) (by simp) (fun Y Z hY hZ => by
      simpa [mul_add] using Submodule.add_mem _ hY hZ) fun p _ q hq => ?_
  have e : R * Ψ (p ⊗ₜ q) = TensorProduct.comm k H H (comul q) * R * (σ p ⊗ₜ 1) := by
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [← mul_assoc, hR.mul_comul]
  rw [e]
  refine squareSpan_induction (C := fun Y =>
      contractFst f (TensorProduct.comm k H H Y * R * (σ p ⊗ₜ 1)) ∈ fstLegs R * sndLegs R)
    (comul_mem_fstLegs hR hq) (by simp) (fun Y Z hY hZ => by
      simpa [add_mul] using Submodule.add_mem _ hY hZ) fun c hc d _ => ?_
  rw [congrArg (fun Z => TensorProduct.comm k H H (c ⊗ₜ d) * Z * (σ p ⊗ₜ 1)) hs]
  simp only [TensorProduct.comm_tmul, Finset.mul_sum, Finset.sum_mul, map_sum,
    Algebra.TensorProduct.tmul_mul_tmul, contractFst_tmul, mul_one]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.mul_mem_mul hc (hb j))

/-- An injective map out of a finite-dimensional algebra reflects units. -/
theorem isUnit_of_map {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [Module.Finite k A] {f : A →ₐ[k] B} (hf : Function.Injective f) {x : A}
    (hx : IsUnit (f x)) : IsUnit x := by
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft k x)).1
    (fun y z h => hf (hx.mul_left_cancel (by rw [← map_mul, ← map_mul]; exact congrArg f h))) 1
  have h : x * w = 1 := hw
  refine isUnit_iff_exists.2 ⟨w, h, hf (hx.mul_left_cancel ?_)⟩
  rw [← map_mul, ← mul_assoc, h, one_mul, map_one, mul_one]

/-- In a finite-dimensional subalgebra a unit has its inverse. -/
theorem inv_mem_of_finite {A : Type*} [Ring A] [Algebra k A] (K : Subalgebra k A)
    (hK : (Subalgebra.toSubmodule K).FG) {u : Aˣ} (hu : (u : A) ∈ K) : ((u⁻¹ : Aˣ) : A) ∈ K := by
  have : Module.Finite k K := Module.Finite.iff_fg.2 hK
  obtain ⟨w, hw⟩ := isUnit_of_map (f := K.val) Subtype.val_injective (x := ⟨u, hu⟩) u.isUnit
  have h : (u : A) * ((w⁻¹).1 : K) = 1 := by
    simpa [hw] using congrArg Subtype.val w.mul_inv
  rw [Units.inv_eq_of_mul_eq_one_right h]
  exact (w⁻¹).1.2

variable {v : H}

/-- A finite-dimensional Hopf subalgebra contains the legs of the R-matrix and the ribbon
element. -/
theorem exists_finite_hopfSubalgebra (hv : Hopf.IsRibbonElement k R v) :
    ∃ K : Subalgebra k H, Module.Finite k K ∧ IsHopfSubalgebra K ∧ v ∈ K ∧
      R ∈ (Algebra.TensorProduct.map K.val K.val).range := by
  have hR := hv.toIsUniversalRMatrix
  set A := fstLegs R with hA
  set B := sndLegs R with hB
  set W := A * B with hW
  obtain ⟨h1A, h1B⟩ := one_mem_legs hR
  have hAW : A ≤ W := fun x hx => by simpa using Submodule.mul_mem_mul hx h1B
  have hBW : B ≤ W := fun x hx => by simpa using Submodule.mul_mem_mul h1A hx
  have hWW : W * W ≤ W :=
    calc W * W = A * (B * A) * B := by simp only [hW, mul_assoc]
      _ ≤ A * (A * B) * B :=
        mul_le_mul_left (mul_le_mul_right (sndLegs_mul_fstLegs_le hR) A) B
      _ = A * A * (B * B) := by simp only [mul_assoc]
      _ ≤ W := mul_le_mul' (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_fstLegs hR hx hy)
        (Submodule.mul_le.2 fun _ hx _ hy => mul_mem_sndLegs hR hx hy)
  set W' : Submodule k H := W ⊔ W.map (LinearMap.mulRight k v) with hW'
  have hmem : ∀ x ∈ W', ∃ a ∈ W, ∃ b ∈ W, x = a + b * v := fun x hx => by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨a, ha, b, hb, rfl⟩
  have hmk : ∀ a ∈ W, ∀ b ∈ W, a + b * v ∈ W' := fun a ha b hb =>
    Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have huW : Hopf.drinfeldElement k R ∈ W := by
    obtain ⟨m, a, b, ha, hb, hs⟩ := exists_sum_legs R
    rw [hs]
    simp only [Hopf.drinfeldElement, map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      LinearMap.mul'_apply]
    exact Submodule.sum_mem _ fun j _ => sndLegs_mul_fstLegs_le hR (Submodule.mul_mem_mul
      ((map_antipode_legs hR).2.le ⟨b j, hb j, rfl⟩) (ha j))
  have hSW : ∀ x ∈ W, antipode k x ∈ W := fun x hx => by
    refine Submodule.mul_induction_on hx (fun p hp q hq => ?_)
      fun p q hp hq => by rw [map_add]; exact W.add_mem hp hq
    rw [antipode_mul_antidistrib]
    exact sndLegs_mul_fstLegs_le hR (Submodule.mul_mem_mul
      ((map_antipode_legs hR).2.le ⟨q, hq, rfl⟩) ((map_antipode_legs hR).1.le ⟨p, hp, rfl⟩))
  have hvv : v * v ∈ W := by
    rw [hv.sq]
    exact hWW (Submodule.mul_mem_mul huW (hSW _ huW))
  have hW'W' : ∀ x y, x ∈ W' → y ∈ W' → x * y ∈ W' := fun x y hx hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem x hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hmem y hy
    have e : (a + b * v) * (c + d * v) =
        (a * c + b * d * (v * v)) + (a * d + b * c) * v := by
      simp only [mul_add, add_mul, ← mul_assoc, mul_assoc b v, hv.central c, hv.central d]
      abel
    rw [e]
    exact hmk _ (W.add_mem (hWW (Submodule.mul_mem_mul ha hc))
      (hWW (Submodule.mul_mem_mul (hWW (Submodule.mul_mem_mul hb hd)) hvv))) _
      (W.add_mem (hWW (Submodule.mul_mem_mul ha hd)) (hWW (Submodule.mul_mem_mul hb hc)))
  set K : Subalgebra k H :=
    W'.toSubalgebra (Submodule.mem_sup_left (hAW h1A)) hW'W' with hK
  have hfg : (Subalgebra.toSubmodule K).FG := by
    rw [hK, Submodule.toSubalgebra_toSubmodule]
    exact ((fg_fstLegs R).mul (fg_sndLegs R)).sup (((fg_fstLegs R).mul (fg_sndLegs R)).map _)
  have hWK : ∀ x ∈ W, x ∈ K := fun x hx =>
    Submodule.mem_toSubalgebra.2 (Submodule.mem_sup_left hx)
  have hvK : v ∈ K := Submodule.mem_toSubalgebra.2
    (Submodule.mem_sup_right ⟨1, hAW h1A, one_mul v⟩)
  set Q := (Algebra.TensorProduct.map K.val K.val).range with hQ
  have hQt : ∀ {a b : H}, a ∈ K → b ∈ K → a ⊗ₜ[k] b ∈ Q := fun {a b} ha hb =>
    ⟨(⟨a, ha⟩ : K) ⊗ₜ (⟨b, hb⟩ : K), rfl⟩
  have hsq : ∀ {p : Submodule k H}, (∀ x ∈ p, x ∈ K) → ∀ X ∈ squareSpan p, X ∈ Q :=
    fun hp X hX => squareSpan_induction hX (zero_mem _) (fun _ _ => add_mem)
      fun a ha b hb => hQt (hp a ha) (hp b hb)
  obtain ⟨m, a, b, ha, hb, hs⟩ := exists_sum_legs R
  have hRQ : R ∈ Q ∧ TensorProduct.comm k H H R ∈ Q := by
    rw [hs, map_sum]
    exact ⟨sum_mem fun j _ => hQt (hWK _ (hAW (ha j))) (hWK _ (hBW (hb j))),
      sum_mem fun j _ => hQt (hWK _ (hBW (hb j))) (hWK _ (hAW (ha j)))⟩
  have hΔW : ∀ x ∈ W, comul x ∈ Q := fun x hx =>
    Submodule.mul_induction_on hx (fun p hp q hq => by
      rw [Bialgebra.comul_mul]
      exact mul_mem (hsq (fun y hy => hWK y (hAW hy)) _ (comul_mem_fstLegs hR hp))
        (hsq (fun y hy => hWK y (hBW hy)) _ (comul_mem_sndLegs hR hq)))
      fun p q hp hq => by rw [map_add]; exact add_mem hp hq
  have hQfg : (Subalgebra.toSubmodule Q).FG := by
    have : Module.Finite k K := Module.Finite.iff_fg.2 hfg
    exact Module.Finite.iff_fg.1 (Module.Finite.range
      (Algebra.TensorProduct.map K.val K.val).toLinearMap)
  have hΔv : comul (R := k) v ∈ Q := by
    have hunit : IsUnit (TensorProduct.comm k H H R * R) :=
      ((hR.isUnit.map (Algebra.TensorProduct.comm k H H).toAlgHom)).mul hR.isUnit
    obtain ⟨u, hu⟩ := hunit
    rw [← u.mul_inv_cancel_right (comul v), hu, hv.comul_mul]
    exact mul_mem (hQt hvK hvK)
      (inv_mem_of_finite Q hQfg (hu ▸ mul_mem hRQ.2 hRQ.1))
  refine ⟨K, Module.Finite.iff_fg.2 hfg, ⟨fun x hx => ?_, fun x hx => ?_⟩, hvK, hRQ.1⟩ <;>
    obtain ⟨p, hp, q, hq, rfl⟩ := hmem x (Submodule.mem_toSubalgebra.1 hx)
  · rw [map_add, Bialgebra.comul_mul]
    exact add_mem (hΔW p hp) (mul_mem (hΔW q hq) hΔv)
  · rw [map_add, antipode_mul_antidistrib, hv.antipode_eq, hv.central]
    exact Submodule.mem_toSubalgebra.2 (hmk _ (hSW p hp) _ (hSW q hq))

end Export.HopfLegs

end
