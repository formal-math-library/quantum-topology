/-
Gauss sums and killing identities on a factor of a modular category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.FactorScalars

/-!
# Numerical identities on a factor

Let `C` be a braided multifusion category over an algebraically closed field with a ribbon
structure `θ`, `s` a factor of the unit object with non-degenerate S-matrix, `δ` the dimensions
read on `s` and `σ` the traces of double braidings read on `s`.  All sums run over all classes of
simple objects; the classes which `s` does not preserve contribute zero.

* `FactorScalars.kirby_eq`: `∑ⱼ δ j * σ (l, j)` is `D` at the class of `s` and zero elsewhere.
* `FactorScalars.globalDim_ne_zero`, `FactorScalars.gauss_mul_gauss`: `D ≠ 0` and `p⁺ p⁻ = D`.
* `FactorScalars.sum_twist_div_bubble`, `FactorScalars.sum_twist_bubble`: the sums that the
  Modularity and Anomaly relations need.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat

namespace BordismPresentation

namespace FactorScalars

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The dimension of an object read on a factor. -/
noncomputable def dimAt (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (X : C) : k :=
  s.scalar k (ribbonDim θ X)

/-- The trace of the double braiding of two objects read on a factor. -/
noncomputable def pairingAt (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (X Y : C) : k :=
  s.scalar k (sPairing θ X Y)

/-- The class of the underlying object of a factor. -/
noncomputable def unitClass (s : UnitFactor C) : SimpleClass C :=
  @SimpleClass.mk C _ _ (s.subobject : C) s.simple

omit [BraidedCategory C] [RightRigidCategory C] [Linear k C] in
/-- The representative of the class of a factor is its underlying object. -/
theorem nonempty_unitClass_iso (s : UnitFactor C) :
    Nonempty ((unitClass s).out ≅ (s.subobject : C)) :=
  @SimpleClass.nonempty_out_mk_iso C _ _ _ s.simple

variable [IsAlgClosed k] [IsMultifusion k C]

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] in
include k in
/-- Every factor preserves its class. -/
theorem unitClass_mem_simples (s : UnitFactor C) : unitClass s ∈ s.simples := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := s.simple
  exact (UnitFactor.mem_simples_iff s _).2 (UnitFactor.nonempty_tensor_self_iso (unit_bicone k) s)

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] in
include k in
/-- A factor preserves the class of no other factor. -/
theorem eq_of_unitClass_mem_simples {s s' : UnitFactor C} (h : unitClass s' ∈ s.simples) :
    s' = s := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact (UnitFactor.existsUnique_mem_simples (unit_bicone k) (unitClass s')).unique
    (unitClass_mem_simples k s') h

omit [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] in
/-- A simple object with a non-zero morphism to the unit object is a factor. -/
theorem exists_eq_unitClass {w : SimpleClass C} (hw : finrank k (w.out ⟶ 𝟙_ C) ≠ 0) :
    ∃ s' : UnitFactor C, w = unitClass s' := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨f, hf⟩ : ∃ f : w.out ⟶ 𝟙_ C, f ≠ 0 := by
    by_contra! h
    have : Subsingleton (w.out ⟶ 𝟙_ C) := ⟨fun a b => by rw [h a, h b]⟩
    exact hw (finrank_zero_of_subsingleton)
  have := mono_of_nonzero_from_simple hf
  refine ⟨UnitFactor.ofMono f, ?_⟩
  have := (UnitFactor.ofMono f).simple
  conv_lhs => rw [← SimpleClass.mk_out w]
  exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨(UnitFactor.ofMonoIso f).symm⟩

variable (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C)

omit [IsAlgClosed k] in
/-- The dimension on `s` of an object that `s` annihilates vanishes. -/
theorem dimAt_eq_zero_of_not_mem {i : SimpleClass C} (hi : i ∉ s.simples) :
    dimAt k θ s i.out = 0 :=
  scalar_ribbonTrace_eq_zero k θ s (isZero_tensor_of_not_mem k s hi) _

omit [IsAlgClosed k] in
/-- The double braiding with an object that `s` annihilates has trace zero on `s`. -/
theorem pairingAt_eq_zero_of_not_mem {i : SimpleClass C} (hi : i ∉ s.simples) (Y : C) :
    pairingAt k θ s i.out Y = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact scalar_ribbonTrace_eq_zero k θ s ((isZero_tensorObj_of_isZero_left
    (isZero_tensor_of_not_mem k s hi) Y).of_iso (α_ _ _ _).symm) _

omit [IsAlgClosed k] [IsMultifusion k C] in
/-- The pairing on a factor is symmetric. -/
theorem pairingAt_symm (X Y : C) : pairingAt k θ s X Y = pairingAt k θ s Y X :=
  congrArg (s.scalar k) (sPairing_symm θ X Y)

omit [IsAlgClosed k] [IsMultifusion k C] in
/-- The dimension on a factor of isomorphic objects. -/
theorem dimAt_congr {X Y : C} (e : X ≅ Y) : dimAt k θ s X = dimAt k θ s Y :=
  congrArg (s.scalar k) (ribbonDim_eq_of_iso θ e)

variable (hθ : IsRibbon θ)

include hθ in
/-- The dimension on a factor is multiplicative. -/
theorem dimAt_tensor (X Y : C) :
    dimAt k θ s (X ⊗ Y) = dimAt k θ s X * dimAt k θ s Y :=
  (congrArg (s.scalar k) (ribbonDim_tensor hθ.1 X Y)).trans (scalar_comp k s _ _)

omit [IsAlgClosed k] [IsMultifusion k C] in
include hθ in
/-- The dimension on a factor of a dual object. -/
theorem dimAt_dual (X : C) : dimAt k θ s (Xᘁ : C) = dimAt k θ s X :=
  congrArg (s.scalar k) (ribbonDim_rightDual hθ X)

variable [Fintype (SimpleClass C)]

include hθ in
/-- The dimension of a factor on itself is one, and it occurs once in the unit object. -/
theorem dimAt_unitClass :
    dimAt k θ s (unitClass s).out = 1 ∧ (finrank k ((unitClass s).out ⟶ 𝟙_ C) : k) = 1 := by
  have := IsLocallyFinite.hasKernels k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have h1 : dimAt k θ s (𝟙_ C) = 1 := by
    rw [dimAt, ribbonDim_unit θ (IsTwist.app_unit hθ.1), s.scalar_id k]
  have h2 : dimAt k θ s (𝟙_ C) =
      (finrank k ((unitClass s).out ⟶ 𝟙_ C) : k) * dimAt k θ s (unitClass s).out := by
    rw [dimAt, scalar_ribbonDim_eq_sum k θ s (𝟙_ C), Finset.sum_eq_single (unitClass s)]
    · rfl
    · intro w _ hw
      by_cases h0 : finrank k (w.out ⟶ 𝟙_ C) = 0
      · rw [h0, Nat.cast_zero, zero_mul]
      · obtain ⟨s', rfl⟩ := exists_eq_unitClass k h0
        have := dimAt_eq_zero_of_not_mem k θ s (i := unitClass s') fun h =>
          hw (congrArg unitClass (eq_of_unitClass_mem_simples k h))
        rw [dimAt] at this
        rw [this, mul_zero]
    · simp
  have hd0 : dimAt k θ s (unitClass s).out ≠ 0 := fun h => by
    rw [h, mul_zero, h1] at h2
    exact one_ne_zero h2
  have hd : dimAt k θ s (unitClass s).out = 1 := by
    obtain ⟨e⟩ := UnitFactor.nonempty_tensor_self_iso (unit_bicone k) s
    obtain ⟨u⟩ := nonempty_unitClass_iso (C := C) s
    have h := dimAt_congr k θ s ((u ⊗ᵢ u) ≪≫ e ≪≫ u.symm)
    rw [dimAt_tensor k θ s hθ] at h
    exact (mul_eq_left₀ hd0).1 h
  exact ⟨hd, by rw [hd, mul_one, h1] at h2; exact h2.symm⟩

include hθ in
/-- The row of a factor consists of the dimensions. -/
theorem pairingAt_unitClass_left (Y : C) :
    pairingAt k θ s (unitClass s).out Y = dimAt k θ s Y := by
  have h : dimAt k θ s Y = ∑ w : SimpleClass C,
      (finrank k (w.out ⟶ 𝟙_ C) : k) * pairingAt k θ s Y w.out := by
    rw [dimAt, ← sPairing_unit_right θ Y]
    exact scalar_sPairing_eq_sum k θ s Y (𝟙_ C)
  rw [h, Finset.sum_eq_single (unitClass s), (dimAt_unitClass k θ s hθ).2, one_mul,
    pairingAt_symm]
  · intro w _ hw
    by_cases h0 : finrank k (w.out ⟶ 𝟙_ C) = 0
    · rw [h0, Nat.cast_zero, zero_mul]
    · obtain ⟨s', rfl⟩ := exists_eq_unitClass k h0
      rw [pairingAt_symm, pairingAt_eq_zero_of_not_mem k θ s (i := unitClass s') (fun h =>
        hw (congrArg unitClass (eq_of_unitClass_mem_simples k h))), mul_zero]
  · simp

include hθ in
/-- Frobenius reciprocity against the dimensions:
`∑ⱼ δ j * dim Hom(w, j ⊗ Y) = δ w * δ Y`. -/
theorem sum_dimAt_mul_finrank (w : SimpleClass C) (Y : C) :
    ∑ j : SimpleClass C, dimAt k θ s j.out * (finrank k (w.out ⟶ j.out ⊗ Y) : k) =
      dimAt k θ s w.out * dimAt k θ s Y := by
  calc _ = ∑ j : SimpleClass C,
        (finrank k (j.out ⟶ w.out ⊗ (Yᘁ : C)) : k) * dimAt k θ s j.out :=
        Finset.sum_congr rfl fun j _ => by
          rw [finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k j.out Y (Yᘁ : C) w.out,
            mul_comm]
    _ = dimAt k θ s (w.out ⊗ (Yᘁ : C)) := (scalar_ribbonDim_eq_sum k θ s _).symm
    _ = _ := by rw [dimAt_tensor k θ s hθ, dimAt_dual k θ s hθ]

omit [Fintype (SimpleClass C)] in
include hθ in
/-- The pairings with a simple object are multiplicative. -/
theorem pairingAt_mul (l : SimpleClass C) (X Y : C) :
    pairingAt k θ s l.out (X ⊗ Y) * dimAt k θ s l.out =
      pairingAt k θ s l.out X * pairingAt k θ s l.out Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hV : ∀ f : l.out ⟶ l.out, ∃ c : k, f = c • 𝟙 l.out := fun f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k l.out) f).imp fun _ h => h.symm
  have h := congrArg (s.scalar k) (sPairing_tensor_comp_ribbonDim (k := k) hθ.1 l.out hV X Y)
  rw [scalar_comp k s, scalar_comp k s] at h
  exact h

/-- The sum of the pairings weighted by the dimensions. -/
noncomputable def kirby (l : SimpleClass C) : k :=
  ∑ j : SimpleClass C, dimAt k θ s j.out * pairingAt k θ s l.out j.out

/-- The dimension of a factor: the sum of the squares of the dimensions read on it. -/
noncomputable def globalDim : k :=
  ∑ j : SimpleClass C, dimAt k θ s j.out ^ 2

include hθ in
/-- The sum of the pairings weighted by the dimensions absorbs every pairing as a dimension. -/
theorem kirby_mul_pairingAt (l : SimpleClass C) (Y : C) :
    kirby k θ s l * pairingAt k θ s l.out Y =
      dimAt k θ s l.out * dimAt k θ s Y * kirby k θ s l := by
  calc kirby k θ s l * pairingAt k θ s l.out Y
      = ∑ j : SimpleClass C, dimAt k θ s j.out *
          (dimAt k θ s l.out * ∑ w : SimpleClass C,
            (finrank k (w.out ⟶ j.out ⊗ Y) : k) * pairingAt k θ s l.out w.out) := by
        rw [kirby, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := scalar_sPairing_eq_sum k θ s l.out (j.out ⊗ Y)
        rw [mul_assoc, ← pairingAt_mul k θ s hθ, mul_comm (pairingAt k θ s l.out (j.out ⊗ Y))]
        simp only [pairingAt] at h ⊢
        rw [h]
    _ = dimAt k θ s l.out * ∑ w : SimpleClass C, pairingAt k θ s l.out w.out *
          ∑ j : SimpleClass C,
            dimAt k θ s j.out * (finrank k (w.out ⟶ j.out ⊗ Y) : k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        simp only [sum_dimAt_mul_finrank k θ s hθ, kirby, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

variable (hs : ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate)

omit [IsAlgClosed k] in
include hs in
/-- A linear relation between the rows of the pairing has zero coefficients on the factor. -/
theorem eq_zero_of_sum_mul_pairingAt (v : SimpleClass C → k)
    (hv : ∀ j ∈ s.simples, ∑ i : SimpleClass C, v i * pairingAt k θ s i.out j.out = 0)
    {i : SimpleClass C} (hi : i ∈ s.simples) : v i = 0 := by
  classical
  obtain ⟨hfin, hnd⟩ := hs
  let _ := Fintype.ofFinite s.simples
  refine congrFun (Matrix.separatingLeft_iff_forall_vecMul_eq_zero.1 hnd.separatingLeft
    (fun a => v a.1) (funext fun j => ?_)) ⟨i, hi⟩
  refine Eq.trans ?_ (hv j.1 j.2)
  rw [← Finset.sum_subset (Finset.subset_univ s.simples.toFinset) fun a _ ha => by
    rw [pairingAt_eq_zero_of_not_mem k θ s (by simpa using ha), mul_zero],
    Finset.sum_set_coe (f := fun a => v a * pairingAt k θ s a.out j.1.out) s.simples |>.symm]
  rfl

include hθ hs in
/-- The dimension of a simple object on its factor is not zero. -/
theorem dimAt_ne_zero {i : SimpleClass C} (hi : i ∈ s.simples) : dimAt k θ s i.out ≠ 0 := by
  classical
  intro h0
  refine one_ne_zero (α := k) ?_
  have := eq_zero_of_sum_mul_pairingAt k θ s hs (Pi.single i 1) (fun j _ => ?_) hi
  · simp at this
  · rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
      (by simp), Pi.single_eq_same, one_mul]
    have h := pairingAt_mul k θ s hθ i j.out j.out
    rw [h0, mul_zero] at h
    exact mul_self_eq_zero.1 h.symm

include hθ hs in
/-- The killing identity: the weighted sum of the pairings is the dimension of the factor at its
unit and vanishes elsewhere. -/
theorem kirby_eq [DecidableEq (SimpleClass C)] (l : SimpleClass C) :
    kirby k θ s l = if l = unitClass s then globalDim k θ s else 0 := by
  split_ifs with hl
  · subst hl
    simp only [kirby, globalDim, pairingAt_unitClass_left k θ s hθ, sq]
  by_cases hmem : l ∈ s.simples
  swap
  · simp [kirby, pairingAt_eq_zero_of_not_mem k θ s hmem]
  by_contra hK
  refine one_ne_zero (α := k) ?_
  have := eq_zero_of_sum_mul_pairingAt k θ s hs
    (Pi.single l 1 - Pi.single (unitClass s) (dimAt k θ s l.out)) (fun j _ => ?_) hmem
  · simp [Pi.single_eq_of_ne hl] at this
  · have h : pairingAt k θ s l.out j.out = dimAt k θ s l.out * dimAt k θ s j.out :=
      mul_left_cancel₀ hK ((kirby_mul_pairingAt k θ s hθ l j.out).trans (mul_comm _ _))
    simp [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, h,
      pairingAt_unitClass_left k θ s hθ]

include hθ hs in
/-- The dimension of a factor is not zero. -/
theorem globalDim_ne_zero : globalDim k θ s ≠ 0 := by
  classical
  intro h0
  refine one_ne_zero (α := k) ?_
  rw [← (dimAt_unitClass k θ s hθ).1]
  refine eq_zero_of_sum_mul_pairingAt k θ s hs (fun i => dimAt k θ s i.out) (fun j _ => ?_)
    (unitClass_mem_simples k s)
  simp only [fun i : SimpleClass C => pairingAt_symm k θ s i.out j.out]
  rw [← kirby, kirby_eq k θ s hθ hs, h0, ite_self]

omit [Fintype (SimpleClass C)] in
include hθ in
/-- The twist is one on a factor. -/
theorem twistScalar_unitClass : twistScalar k θ (unitClass s).out = 1 := by
  obtain ⟨e⟩ := nonempty_unitClass_iso (C := C) s
  have := s.simple
  rw [twistScalar_eq_of_iso k θ e]
  have hbij := IsLocallyFinite.bijective_algebraMap_end k (s.subobject : C)
  refine TensorCat.smul_id_injective k (id_ne_zero_of_bijective_algebraMap hbij) ?_
  change twistScalar k θ (s.subobject : C) • 𝟙 _ = (1 : k) • 𝟙 _
  rw [twistScalar_smul_id k θ hbij, one_smul]
  have := IsLocallyFinite.hasKernels k C
  have h := θ.hom.naturality s.subobject.arrow
  simp only [Functor.id_obj, Functor.id_map, IsTwist.app_unit hθ.1, Category.comp_id] at h
  refine (cancel_mono s.subobject.arrow).1 (h.symm.trans (Category.id_comp _).symm)

omit [IsAlgClosed k] in
/-- The two Gauss sums as sums over all classes. -/
theorem gaussSum_eq :
    s.gaussSum k θ 1 =
        ∑ i : SimpleClass C, twistScalar k θ i.out * dimAt k θ s i.out ^ 2 ∧
      s.gaussSum k θ (-1) =
        ∑ i : SimpleClass C, (twistScalar k θ i.out)⁻¹ * dimAt k θ s i.out ^ 2 := by
  classical
  constructor <;>
  · rw [UnitFactor.gaussSum, finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s.simples
    · simp [hi, dimAt]
    · simp [hi, dimAt_eq_zero_of_not_mem k θ s hi]

include hθ in
/-- The twisted dimensions of the summands of a product of two simple objects sum to their twists
times their pairing. -/
theorem sum_finrank_twist_dimAt (X Y : C) (hX : Function.Bijective (algebraMap k (End X)))
    (hY : Function.Bijective (algebraMap k (End Y))) :
    ∑ w : SimpleClass C, (finrank k (w.out ⟶ X ⊗ Y) : k) *
        (twistScalar k θ w.out * dimAt k θ s w.out) =
      twistScalar k θ X * twistScalar k θ Y * pairingAt k θ s X Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine (scalar_trace_twist_eq_sum k θ s (X ⊗ Y)).symm.trans ?_
  rw [hθ.1.ribbonTrace_twist_tensor k hX hY, scalar_smul k s]
  rfl

include hθ hs in
/-- The product of the two Gauss sums of a factor is its dimension. -/
theorem gauss_mul_gauss :
    s.gaussSum k θ 1 * s.gaussSum k θ (-1) = globalDim k θ s := by
  classical
  have hbij := fun i : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k i.out
  have hrow : ∀ l : SimpleClass C, ∑ i : SimpleClass C,
      twistScalar k θ i.out * dimAt k θ s i.out * pairingAt k θ s l.out i.out =
      (twistScalar k θ l.out)⁻¹ * (dimAt k θ s l.out * s.gaussSum k θ 1) := by
    intro l
    rw [eq_inv_mul_iff_mul_eq₀ (twistScalar_out_ne_zero k θ l)]
    calc twistScalar k θ l.out * ∑ i : SimpleClass C,
          twistScalar k θ i.out * dimAt k θ s i.out * pairingAt k θ s l.out i.out
        = ∑ i : SimpleClass C, dimAt k θ s i.out * ∑ w : SimpleClass C,
            (finrank k (w.out ⟶ i.out ⊗ l.out) : k) *
              (twistScalar k θ w.out * dimAt k θ s w.out) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_finrank_twist_dimAt k θ s hθ _ _ (hbij i) (hbij l), pairingAt_symm]
          ring
      _ = ∑ w : SimpleClass C, twistScalar k θ w.out * dimAt k θ s w.out *
            ∑ i : SimpleClass C,
              dimAt k θ s i.out * (finrank k (w.out ⟶ i.out ⊗ l.out) : k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [(gaussSum_eq k θ s).1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by
            rw [sum_dimAt_mul_finrank k θ s hθ]; ring
  calc s.gaussSum k θ 1 * s.gaussSum k θ (-1)
      = ∑ l : SimpleClass C, dimAt k θ s l.out * ∑ i : SimpleClass C,
          twistScalar k θ i.out * dimAt k θ s i.out * pairingAt k θ s l.out i.out := by
        rw [(gaussSum_eq k θ s).2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hrow l]; ring
    _ = ∑ i : SimpleClass C, twistScalar k θ i.out * dimAt k θ s i.out * kirby k θ s i := by
        simp only [kirby, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
          rw [pairingAt_symm k θ s l.out i.out]; ring
    _ = _ := by
        simp [kirby_eq k θ s hθ hs, twistScalar_unitClass k θ s hθ, (dimAt_unitClass k θ s hθ).1]

include hθ in
/-- The twisted dimensions over the first factor of the morphisms to `l`. -/
theorem sum_twist_dimAt_finrank (l j : SimpleClass C) :
    ∑ i : SimpleClass C, twistScalar k θ i.out * dimAt k θ s i.out *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) =
      twistScalar k θ l.out * twistScalar k θ j.out *
        pairingAt k θ s l.out (j.outᘁ : C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hbij := fun i : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k i.out
  have := IsMultitensor.simple_of_exactPairing k j.out (j.outᘁ : C)
  have h := sum_finrank_twist_dimAt k θ s hθ l.out (j.outᘁ : C) (hbij l)
    (IsLocallyFinite.bijective_algebraMap_end k _)
  rw [hθ.twistScalar_rightDual k (hbij j)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finrank_hom_comm_multifusion k (i.out ⊗ j.out) l.out,
    finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k i.out j.out (j.outᘁ : C) l.out, mul_comm]

include hθ in
/-- The sum of the pairings with the duals, weighted by the dimensions. -/
theorem sum_dimAt_pairingAt_dual (l : SimpleClass C) :
    ∑ j : SimpleClass C, dimAt k θ s j.out * pairingAt k θ s l.out (j.outᘁ : C) =
      kirby k θ s l := by
  calc _ = ∑ j : SimpleClass C, dimAt k θ s j.out * ∑ w : SimpleClass C,
        (finrank k (w.out ⟶ (j.outᘁ : C)) : k) * pairingAt k θ s l.out w.out :=
        Finset.sum_congr rfl fun j _ => by
          congr 1
          exact scalar_sPairing_eq_sum k θ s l.out _
    _ = ∑ w : SimpleClass C, pairingAt k θ s l.out w.out *
          ∑ j : SimpleClass C, (finrank k (j.out ⟶ (w.outᘁ : C)) : k) *
            dimAt k θ s j.out := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun j _ => ?_
        have e1 : finrank k (w.out ⟶ (j.outᘁ : C)) = finrank k (j.out ⟶ (w.outᘁ : C)) := by
          rw [(Linear.homCongr k (Iso.refl w.out) (λ_ (j.outᘁ : C)).symm).finrank_eq,
            (Linear.homCongr k (Iso.refl j.out) (λ_ (w.outᘁ : C)).symm).finrank_eq,
            ← finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k w.out j.out _ (𝟙_ C),
            ← finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k j.out w.out _ (𝟙_ C),
            finrank_hom_tensor_comm k]
        rw [e1]
        ring
    _ = _ := Finset.sum_congr rfl fun w _ => by
        have hd := scalar_ribbonDim_eq_sum k θ s (w.outᘁ : C)
        rw [mul_comm (dimAt k θ s w.out), ← dimAt_dual k θ s hθ w.out]
        simp only [dimAt] at hd ⊢
        rw [hd]

include hθ in
/-- The sum of the pairs of classes weighted by a twist and an inverse twist is the twisted
weighted sum of the pairings. -/
theorem sum_twist_div_eq (l : SimpleClass C) :
    ∑ i : SimpleClass C, ∑ j : SimpleClass C, dimAt k θ s i.out * dimAt k θ s j.out *
        (twistScalar k θ i.out * (twistScalar k θ j.out)⁻¹) *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) =
      twistScalar k θ l.out * kirby k θ s l := by
  calc _ = ∑ j : SimpleClass C, dimAt k θ s j.out * (twistScalar k θ j.out)⁻¹ *
        ∑ i : SimpleClass C, twistScalar k θ i.out * dimAt k θ s i.out *
          (finrank k (i.out ⊗ j.out ⟶ l.out) : k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [← sum_dimAt_pairingAt_dual k θ s hθ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_twist_dimAt_finrank k θ s hθ]
        field_simp [twistScalar_out_ne_zero k θ j]

include hθ hs in
/-- The sum behind Modularity: twist on one factor, inverse twist on the other. -/
theorem sum_twist_div_bubble [DecidableEq (SimpleClass C)] (l : SimpleClass C) :
    ∑ i : SimpleClass C, ∑ j : SimpleClass C, dimAt k θ s i.out * dimAt k θ s j.out *
        (twistScalar k θ i.out * (twistScalar k θ j.out)⁻¹) *
        (finrank k (i.out ⊗ j.out ⟶ l.out) : k) =
      if l = unitClass s then globalDim k θ s else 0 := by
  rw [sum_twist_div_eq k θ s hθ, kirby_eq k θ s hθ hs]
  split_ifs with hl
  · rw [hl, twistScalar_unitClass k θ s hθ, one_mul]
  · rw [mul_zero]

include hθ in
/-- The sum behind Anomaly-freeness: twist on one factor. -/
theorem sum_twist_bubble :
    ∑ i : SimpleClass C, ∑ j : SimpleClass C, dimAt k θ s i.out * dimAt k θ s j.out *
        twistScalar k θ i.out * (finrank k (i.out ⊗ j.out ⟶ (unitClass s).out) : k) =
      s.gaussSum k θ 1 := by
  calc _ = ∑ j : SimpleClass C, dimAt k θ s j.out *
        ∑ i : SimpleClass C, twistScalar k θ i.out * dimAt k θ s i.out *
          (finrank k (i.out ⊗ j.out ⟶ (unitClass s).out) : k) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [(gaussSum_eq k θ s).1]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_twist_dimAt_finrank k θ s hθ, twistScalar_unitClass k θ s hθ,
          pairingAt_unitClass_left k θ s hθ, dimAt_dual k θ s hθ]
        ring

end FactorScalars

end BordismPresentation
