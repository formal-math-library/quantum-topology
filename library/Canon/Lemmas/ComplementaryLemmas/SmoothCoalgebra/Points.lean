import Canon.RingTheory.Coalgebra.Smooth
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.Flat.Basic

/-!
# The points of the cospectrum of a divided power coalgebra

The divided powers `m ⊗ ⋯ ⊗ m` of an element `m` of a flat module `M` are cut in two, in all ways,
by the comultiplication of the divided power coalgebra of `M`. So an element `s` of square zero of
an algebra gives the grouplike element `1 + s m`. If the cospectrum has a single point over the
dual numbers, then `M` is zero and the coalgebra is the ground ring.

## Main results

* `ComplementaryLemmas.SmoothCoalgebra.comul_power`: the comultiplication of a divided power.
* `ComplementaryLemmas.SmoothCoalgebra.isGroupLikeElem_one_add`: the points `1 + s m`.
* `ComplementaryLemmas.SmoothCoalgebra.bijective_counit`: a smooth coalgebra whose cospectrum has a single
  point over the dual numbers is the ground ring.
* `ComplementaryLemmas.SmoothCoalgebra.isSmooth_self`: the ground ring is a smooth coalgebra.
-/

universe u v

open Coalgebra TensorProduct DirectSum PiTensorProduct

noncomputable section

namespace ComplementaryLemmas.SmoothCoalgebra

variable {R : Type u} [CommRing R]

/-- The components of an element of the tensor square of a direct sum. -/
theorem component_directSum {N : ℕ → Type v} [∀ n, AddCommMonoid (N n)] [∀ n, Module R (N n)]
    (i : ℕ × ℕ) (z : (⨁ n, N n) ⊗[R] ⨁ n, N n) :
    component R (ℕ × ℕ) (fun i => N i.1 ⊗[R] N i.2) i (TensorProduct.directSum R R N N z) =
      TensorProduct.map (component R ℕ N i.1) (component R ℕ N i.2) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul z w =>
  induction z using DirectSum.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add z z' hz hz' => simp only [TensorProduct.add_tmul, map_add, hz, hz']
  | of c z =>
  induction w using DirectSum.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
  | of d w =>
    rw [← lof_eq_of R, ← lof_eq_of R, TensorProduct.directSum_lof_tmul_lof, TensorProduct.map_tmul]
    by_cases hi : (c, d) = i
    · subst hi
      rw [component.lof_self, component.lof_self, component.lof_self]
    · rw [component.of, dif_neg hi]
      rcases not_and_or.1 (fun h => hi (Prod.ext h.1 h.2)) with h | h
      · rw [component.of, dif_neg h, TensorProduct.zero_tmul]
      · rw [component.of R i.2 d, dif_neg h, TensorProduct.tmul_zero]

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The tensor powers of a flat module are flat. -/
theorem flat_tensorPower [Module.Flat R M] (n : ℕ) : Module.Flat R (⨂[R]^n M) := by
  induction n with
  | zero => exact .of_linearEquiv (isEmptyEquiv (Fin 0))
  | succ n ih =>
    have : Module.Flat R (⨂[R]^1 M) := .of_linearEquiv (subsingletonEquiv (0 : Fin 1))
    exact .of_linearEquiv (TensorPower.mulEquiv (R := R) (M := M) (n := n) (m := 1)).symm

/-- An element of the tensor square of the divided power module is determined by its components in
the tensor powers. -/
theorem eq_of_toTensorPower [Module.Flat R M]
    [∀ n, Module.Flat R (TensorPower.symmetricTensors R n M)]
    {x y : DividedPowerCoalgebra R M ⊗[R] DividedPowerCoalgebra R M}
    (h : ∀ a b, DividedPowerCoalgebra.toTensorPower R M a b x =
      DividedPowerCoalgebra.toTensorPower R M a b y) : x = y := by
  refine (TensorProduct.directSum R R (fun n => TensorPower.symmetricTensors R n M)
    fun n => TensorPower.symmetricTensors R n M).injective (DirectSum.ext_component R fun i => ?_)
  have := flat_tensorPower (R := R) (M := M) i.2
  refine Module.Flat.tensorProduct_mapIncl_injective_of_left
    (TensorPower.symmetricTensors R i.1 M) (TensorPower.symmetricTensors R i.2 M) ?_
  have key (z : DividedPowerCoalgebra R M ⊗[R] DividedPowerCoalgebra R M) :=
    congrArg (TensorProduct.mapIncl (TensorPower.symmetricTensors R i.1 M)
      (TensorPower.symmetricTensors R i.2 M))
        (component_directSum (N := fun n => TensorPower.symmetricTensors R n M) i z)
  have h' := h i.1 i.2
  rw [DividedPowerCoalgebra.toTensorPower, TensorProduct.map_comp] at h'
  exact (key x).trans (h'.trans (key y).symm)

/-- A pure tensor with equal factors is symmetric. -/
theorem tprod_mem_symmetricTensors (n : ℕ) (m : M) :
    tprod R (fun _ : Fin n => m) ∈ TensorPower.symmetricTensors R n M := by
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
  exact fun σ => LinearMap.mem_eqLocus.2 (reindex_tprod (s := fun _ : Fin n => M) σ fun _ => m)

/-- The divided power `m ⊗ ⋯ ⊗ m` with `n` factors. -/
def dividedPowerOf (n : ℕ) (m : M) : DividedPowerCoalgebra R M :=
  lof R ℕ _ n ⟨tprod R fun _ => m, tprod_mem_symmetricTensors n m⟩

/-- The homogeneous components of a divided power. -/
theorem component_dividedPowerOf (n a : ℕ) (m : M) :
    (component R ℕ _ a (dividedPowerOf n m : DividedPowerCoalgebra R M) : ⨂[R]^a M) =
      if n = a then tprod R fun _ => m else 0 := by
  rw [dividedPowerOf, component.of]
  split_ifs with h
  · subst h
    rfl
  · rfl

/-- Cutting `m ⊗ ⋯ ⊗ m` in two. -/
theorem mulEquiv_symm_tprod (a b : ℕ) (m : M) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := a) (m := b)).symm (tprod R fun _ => m) =
      tprod R (fun _ : Fin a => m) ⊗ₜ tprod R (fun _ : Fin b => m) := by
  rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  refine congrArg (tprod R) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left (fun _ : Fin a => m) (fun _ : Fin b => m) i).symm
  | right i => exact (Fin.append_right (fun _ : Fin a => m) (fun _ : Fin b => m) i).symm

section Coalgebra

variable {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
  (e : C ≃ₗ[R] DividedPowerCoalgebra R M)

/-- The comultiplication cuts a divided power in two, in all ways. -/
theorem comul_power [Module.Flat R M] [Module.Flat R C]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) (n : ℕ) (m : M) :
    comul (R := R) (e.symm (dividedPowerOf n m)) =
      ∑ p ∈ Finset.antidiagonal n,
        e.symm (dividedPowerOf p.1 m) ⊗ₜ e.symm (dividedPowerOf p.2 m) := by
  have := Module.Flat.directSum_iff.1 (Module.Flat.of_linearEquiv (R := R) e.symm)
  refine (TensorProduct.congr e e).injective (eq_of_toTensorPower fun a b => ?_)
  have hr : DividedPowerCoalgebra.toTensorPower R M a b (TensorProduct.congr e e
      (∑ p ∈ Finset.antidiagonal n,
        e.symm (dividedPowerOf p.1 m) ⊗ₜ e.symm (dividedPowerOf p.2 m))) =
        if n = a + b then tprod R (fun _ : Fin a => m) ⊗ₜ tprod R (fun _ : Fin b => m) else 0 := by
    have h (p : ℕ × ℕ) : DividedPowerCoalgebra.toTensorPower R M a b (TensorProduct.congr e e
        (e.symm (dividedPowerOf p.1 m) ⊗ₜ e.symm (dividedPowerOf p.2 m))) = if p = (a, b) then
          tprod R (fun _ : Fin a => m) ⊗ₜ tprod R (fun _ : Fin b => m) else 0 := by
      rw [TensorProduct.congr_tmul, e.apply_symm_apply, e.apply_symm_apply]
      refine (congrArg₂ (· ⊗ₜ ·) (component_dividedPowerOf p.1 a m)
        (component_dividedPowerOf p.2 b m)).trans ?_
      rcases p with ⟨i, j⟩
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]
    rw [map_sum, map_sum, Finset.sum_congr rfl fun p _ => h p, Finset.sum_ite_eq']
    simp [eq_comm]
  rw [hr]
  split_ifs with h
  · subst h
    exact (he.comul_lof a b _).trans (mulEquiv_symm_tprod a b m)
  · exact he.comul_lof_of_ne n a b (Ne.symm h) _

/-- The counit of the divided powers. -/
theorem counit_power (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) (n : ℕ) (m : M) :
    counit (R := R) (e.symm (dividedPowerOf n m)) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    exact (he.counit_lof_zero _).trans (isEmptyEquiv_apply_tprod _ _)
  · exact he.counit_lof_of_ne n h _

/-- An element `s` of square zero of an algebra and an element `m` of the module give a point of the
cospectrum of the divided power coalgebra. -/
theorem isGroupLikeElem_one_add [Module.Flat R M] [Module.Flat R C]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) {S : Type*} [CommRing S] [Algebra R S] {s : S}
    (hs : s * s = 0) (m : M) :
    IsGroupLikeElem S
      ((1 : S) ⊗ₜ[R] e.symm (dividedPowerOf 0 m) + s ⊗ₜ e.symm (dividedPowerOf 1 m)) := by
  have h (x y : S) (c d : C) : (x ⊗ₜ[R] c) ⊗ₜ[S] (y ⊗ₜ[R] d) =
      (x * y) • (((1 : S) ⊗ₜ[R] c) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] d)) := by
    rw [← TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨?_, ?_⟩
  · rw [map_add, TensorProduct.counit_tmul, TensorProduct.counit_tmul, counit_power e he,
      counit_power e he]
    simp
  · have h₀ : comul (R := R) (e.symm (dividedPowerOf 0 m)) =
        e.symm (dividedPowerOf 0 m) ⊗ₜ e.symm (dividedPowerOf 0 m) := by
      rw [comul_power e he, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have h₁ : comul (R := R) (e.symm (dividedPowerOf 1 m)) =
        e.symm (dividedPowerOf 0 m) ⊗ₜ e.symm (dividedPowerOf 1 m) +
          e.symm (dividedPowerOf 1 m) ⊗ₜ e.symm (dividedPowerOf 0 m) := by
      rw [comul_power e he]
      simp [Finset.Nat.antidiagonal_succ]
    rw [map_add, TensorProduct.comul_tmul, TensorProduct.comul_tmul, h₀, h₁]
    simp only [CommSemiring.comul_apply, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
      TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
    rw [h s s, hs, zero_smul, add_zero, h 1 s (e.symm (dividedPowerOf 1 m)),
      h s 1 (e.symm (dividedPowerOf 1 m)), one_mul, mul_one, add_assoc]
    exact congrArg _ (add_comm _ _)

/-- If the cospectrum of the divided power coalgebra of a flat module has a single point over the
dual numbers, then the module is zero. -/
theorem subsingleton_of_groupLike [Module.Flat R M] [Module.Flat R C]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e)
    [Subsingleton (GroupLike (DualNumber R) (DualNumber R ⊗[R] C))] : Subsingleton M := by
  let l : DualNumber R ⊗[R] C →ₗ[R] C :=
    TensorProduct.lid R C ∘ₗ (TrivSqZeroExt.sndHom R R).rTensor C
  have hl (m : M) : l (1 ⊗ₜ e.symm (dividedPowerOf 0 m) +
      DualNumber.eps ⊗ₜ e.symm (dividedPowerOf 1 m)) = e.symm (dividedPowerOf 1 m) := by
    simp [l]
  refine subsingleton_of_forall_eq 0 fun m => ?_
  have h (m : M) := isGroupLikeElem_one_add e he (DualNumber.eps_mul_eps (R := R)) m
  have hg : (⟨_, h m⟩ : GroupLike (DualNumber R) (DualNumber R ⊗[R] C)) = ⟨_, h 0⟩ :=
    Subsingleton.elim _ _
  have hp := ((hl m).symm.trans (congrArg (fun g => l (GroupLike.val g)) hg)).trans (hl 0)
  have ht := congrArg Subtype.val (congrArg (component R ℕ _ 1) (e.symm.injective hp))
  rw [component_dividedPowerOf, component_dividedPowerOf, if_pos rfl, if_pos rfl] at ht
  simpa using congrArg (subsingletonEquiv (0 : Fin 1)) ht

/-- The tensor powers of a zero module are zero, except the one without factors. -/
theorem subsingleton_tensorPower [Subsingleton M] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (⨂[R]^n M) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [(tprod R).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩ (Subsingleton.elim _ _), smul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- The divided power module of a zero module is the ground ring. -/
theorem eq_smul_dividedPowerOf [Subsingleton M] (z : DividedPowerCoalgebra R M) :
    z = isEmptyEquiv (Fin 0) (component R ℕ _ 0 z : ⨂[R]^0 M) • dividedPowerOf 0 0 := by
  refine DirectSum.ext_component R fun n => Subtype.ext ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_smul, Submodule.coe_smul, component_dividedPowerOf, if_pos rfl]
    refine (isEmptyEquiv (Fin 0)).injective ?_
    simp
  · have := subsingleton_tensorPower (R := R) (M := M) hn
    exact Subsingleton.elim _ _

/-- The divided power coalgebra of a zero module is the ground ring. -/
theorem bijective_counit_of_subsingleton [Subsingleton M]
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) :
    Function.Bijective (counit : C →ₗ[R] R) := by
  have h₁ : counit (R := R) (e.symm (dividedPowerOf 0 0)) = 1 := by
    rw [counit_power e he, if_pos rfl]
  have h (c : C) : counit (R := R) c • e.symm (dividedPowerOf 0 0) = c := by
    rw [← e.symm_apply_apply c, eq_smul_dividedPowerOf (e c), map_smul, map_smul, h₁, smul_eq_mul,
      mul_one]
  exact ⟨fun c d hcd => (h c).symm.trans ((congrArg (· • _) hcd).trans (h d)),
    fun r => ⟨r • e.symm (dividedPowerOf 0 0), by rw [map_smul, h₁, smul_eq_mul, mul_one]⟩⟩

end Coalgebra

/-- **A smooth coalgebra whose cospectrum has a single point over the dual numbers is the ground
ring.** -/
theorem bijective_counit {C : Type u} [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] (hC : IsSmooth R C)
    [Subsingleton (GroupLike (DualNumber R) (DualNumber R ⊗[R] C))] :
    Function.Bijective (counit : C →ₗ[R] R) := by
  obtain ⟨M, _, _, _, _, e, he⟩ := hC
  have := subsingleton_of_groupLike e he
  exact bijective_counit_of_subsingleton e he

section Dual

variable {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- If a coalgebra is the ground ring, so is its dual algebra. -/
theorem bijective_algebraMap_dual (h : Function.Bijective (counit : C →ₗ[R] R)) :
    Function.Bijective (algebraMap R (WithConv (C →ₗ[R] R))) := by
  obtain ⟨c, hc⟩ := h.2 1
  have ha (r : R) (d : C) : algebraMap R (WithConv (C →ₗ[R] R)) r d = r * counit (R := R) d := rfl
  refine ⟨fun r s hrs => ?_, fun f => ⟨f c, WithConv.ext (LinearMap.ext fun d => ?_)⟩⟩
  · have := congrArg (fun f : WithConv (C →ₗ[R] R) => f c) hrs
    rwa [ha, ha, hc, mul_one, mul_one] at this
  · have hd : counit (R := R) d • c = d := h.1 (by rw [map_smul, hc, smul_eq_mul, mul_one])
    exact (mul_comm _ _).trans ((map_smul f.ofConv _ _).symm.trans (congrArg f hd))

/-- If a coalgebra is the ground ring, then the topology of pointwise convergence on its dual is
discrete. -/
theorem discreteTopology_dual (h : Function.Bijective (counit : C →ₗ[R] R)) :
    letI : TopologicalSpace R := ⊥
    letI : TopologicalSpace (WithConv (C →ₗ[R] R)) :=
      .induced (fun f : WithConv (C →ₗ[R] R) => ⇑f.ofConv) inferInstance
    DiscreteTopology (WithConv (C →ₗ[R] R)) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (WithConv (C →ₗ[R] R)) :=
    .induced (fun f : WithConv (C →ₗ[R] R) => ⇑f.ofConv) inferInstance
  obtain ⟨c, hc⟩ := h.2 1
  have hf : Continuous fun f : WithConv (C →ₗ[R] R) => f c :=
    (continuous_apply c).comp continuous_induced_dom
  refine DiscreteTopology.of_continuous_injective hf fun f g hfg => ?_
  obtain ⟨r, rfl⟩ := (bijective_algebraMap_dual h).2 f
  obtain ⟨s, rfl⟩ := (bijective_algebraMap_dual h).2 g
  have ha (r : R) : algebraMap R (WithConv (C →ₗ[R] R)) r c = r * counit (R := R) c := rfl
  refine congrArg _ ?_
  simpa only [ha, hc, mul_one] using hfg

end Dual

/-- The unit is a grouplike element of the ground ring over every algebra. -/
theorem isGroupLikeElem_one_tmul_one (S : Type*) [CommRing S] [Algebra R S] :
    IsGroupLikeElem S ((1 : S) ⊗ₜ[R] (1 : R)) := by
  refine ⟨by rw [TensorProduct.counit_tmul]; simp, ?_⟩
  rw [TensorProduct.comul_tmul, CommSemiring.comul_apply, CommSemiring.comul_apply,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]

/-- The cospectrum of the ground ring is a point. -/
theorem subsingleton_groupLike_self (S : Type*) [CommRing S] [Algebra R S] :
    Subsingleton (GroupLike S (S ⊗[R] R)) := by
  have h (z : S ⊗[R] R) : counit (R := S) z = TensorProduct.rid R S z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul s r => rw [TensorProduct.counit_tmul, TensorProduct.rid_tmul]; rfl
  exact ⟨fun f g => GroupLike.val_injective ((TensorProduct.rid R S).injective (by
    rw [← h, ← h, f.2.counit_eq_one, g.2.counit_eq_one]))⟩

/-- The ground ring is the divided power module of the zero module. -/
def selfEquiv : R ≃ₗ[R] DividedPowerCoalgebra R PUnit.{u + 1} :=
  LinearEquiv.ofLinearMap (LinearMap.toSpanSingleton R _ (dividedPowerOf 0 0))
    ((isEmptyEquiv (Fin 0)).toLinearMap ∘ₗ (TensorPower.symmetricTensors R 0 _).subtype ∘ₗ
      component R ℕ _ 0)
    (LinearMap.ext fun z => (eq_smul_dividedPowerOf z).symm)
    (LinearMap.ext_ring (by simp [component_dividedPowerOf]))

/-- **The ground ring is a smooth coalgebra.** -/
theorem isSmooth_self : IsSmooth R R := by
  have key (z : DividedPowerCoalgebra R PUnit.{u + 1}) :
      TensorProduct.map selfEquiv.toLinearMap selfEquiv.toLinearMap
        (comul (R := R) ((selfEquiv (R := R)).symm z)) = dividedPowerOf 0 0 ⊗ₜ z := by
    rw [CommSemiring.comul_apply, TensorProduct.map_tmul]
    exact congrArg₂ _ (one_smul R _) (selfEquiv.apply_symm_apply z)
  let T (n : ℕ) := TensorPower.symmetricTensors R n PUnit.{u + 1}
  have h1 (x : T 0) : component R ℕ (fun n => T n) 0 (lof R ℕ (fun n => T n) 0 x) = x :=
    component.lof_self (M := fun n => T n) R 0 x
  have h0 (n a : ℕ) (h : n ≠ a) (x : T n) : component R ℕ (fun n => T n) a (lof R ℕ _ n x) = 0 := by
    rw [component.of, dif_neg h]
  refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, selfEquiv,
    fun a b x => ?_, fun n a b h x => ?_, fun x => ?_, fun n h x => ?_⟩
  · refine (congrArg _ (key _)).trans
      ((congrArg (· ⊗ₜ _) (component_dividedPowerOf 0 a 0)).trans ?_)
    by_cases h : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      have hx : (x : ⨂[R]^0 PUnit.{u + 1}) =
          isEmptyEquiv (Fin 0) (x : ⨂[R]^0 PUnit.{u + 1}) • tprod R fun _ => 0 :=
        (isEmptyEquiv (Fin 0)).injective (by simp)
      refine (congrArg (fun z : T 0 => _ ⊗ₜ[R] (z : ⨂[R]^0 PUnit.{u + 1})) (h1 x)).trans ?_
      rw [if_pos rfl, hx, TensorProduct.tmul_smul, ← mulEquiv_symm_tprod, ← map_smul]
    · have := subsingleton_tensorPower (R := R) (M := PUnit.{u + 1}) h
      obtain rfl : x = 0 := Subtype.ext (Subsingleton.elim _ _)
      simp
  · refine (congrArg _ (key _)).trans
      ((congrArg (· ⊗ₜ _) (component_dividedPowerOf 0 a 0)).trans ?_)
    split_ifs with ha
    · subst ha
      exact (congrArg (fun z : T b => _ ⊗ₜ[R] (z : ⨂[R]^b PUnit.{u + 1}))
        (h0 n b (by omega) x)).trans (TensorProduct.tmul_zero _ _)
    · exact TensorProduct.zero_tmul _ _
  · exact congrArg (fun z : T 0 => isEmptyEquiv (Fin 0) z.1) (h1 x)
  · exact (congrArg (fun z : T 0 => isEmptyEquiv (Fin 0) z.1) (h0 n 0 h x)).trans (map_zero _)

end ComplementaryLemmas.SmoothCoalgebra
