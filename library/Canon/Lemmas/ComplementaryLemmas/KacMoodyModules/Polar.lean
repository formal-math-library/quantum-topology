/-
The decomposition of an affine Kac-Moody algebra into polar and regular loops.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoodyModules.InducedSmooth
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Induced

/-!
# Polar and regular loops

The affine algebra `ĝ_κ` is the direct sum of two subalgebras: the polar loops `t⁻¹ g[t⁻¹]` and
`g[[t]] ⊕ k`.  The second maps to the enveloping algebra of `g` by `u ↦ u(0)`, and the induced
modules have the corresponding universal property.

## Main definitions

* `ComplementaryLemmas.KacMoodyModules.polarLoops`, `ComplementaryLemmas.KacMoodyModules.regularLoops`: the two
  subalgebras.
* `ComplementaryLemmas.KacMoodyModules.evalHom`: the homomorphism given by `u ↦ u(0)`.
* `ComplementaryLemmas.KacMoodyModules.inducedLift`: the universal property of induced modules.

## Main results

* `ComplementaryLemmas.KacMoodyModules.isCompl_polarLoops`: the decomposition.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody LieModule.Cohomology ComplementaryLemmas.Sugawara

noncomputable section

namespace ComplementaryLemmas.KacMoodyModules

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

variable (k g) in
/-- The polar part of a loop: the terms with negative powers of `t`. -/
def polarPart : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g :=
  (HahnSeries.truncLTLinearMap k (0 : ℤ)).rTensor g

/-- The polar part of a polar part is the polar part. -/
theorem polarPart_polarPart (u : formalLoopAlgebra k g) :
    polarPart k g (polarPart k g u) = polarPart k g u := by
  have h : HahnSeries.truncLTLinearMap k (0 : ℤ) ∘ₗ HahnSeries.truncLTLinearMap k (0 : ℤ) =
      (HahnSeries.truncLTLinearMap k (0 : ℤ) : LaurentSeries k →ₗ[k] LaurentSeries k) :=
    LinearMap.ext fun f => HahnSeries.ext <| funext fun m => by
      simp only [LinearMap.comp_apply, HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
      split_ifs <;> rfl
  rw [polarPart, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h]

/-- A property of loops that is additive holds for polar parts if it holds for the elements `f ⊗ x`
with `f` without terms of nonnegative index. -/
theorem polarPart_induction {P : formalLoopAlgebra k g → Prop} (zero : P 0)
    (add : ∀ u u', P u → P u' → P (u + u'))
    (tmul : ∀ (f : LaurentSeries k) (x : g), (∀ m, 0 ≤ m → f.coeff m = 0) → P (f ⊗ₜ[k] x))
    (u : formalLoopAlgebra k g) : P (polarPart k g u) := by
  induction u using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add u u' hu hu' => rw [map_add]; exact add _ _ hu hu'
  | tmul f x => exact tmul _ _ fun m hm => HahnSeries.coeff_truncLT_of_le hm _

/-- The loops without a pole are those whose polar part is zero. -/
theorem mem_congruence_zero {u : formalLoopAlgebra k g} :
    u ∈ FormalLoopAlgebra.congruence k g 0 ↔ polarPart k g u = 0 := by
  refine ⟨fun hu => congruence_induction (P := fun u => polarPart k g u = 0) (map_zero _)
    (fun u u' h h' => by rw [map_add, h, h', add_zero]) (fun f x hf => ?_) hu, fun h => ?_⟩
  · have h : HahnSeries.truncLTLinearMap k (0 : ℤ) f = 0 := HahnSeries.ext <| funext fun m => by
      rw [HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
      split_ifs with hm
      · exact hf m hm
      · rfl
    rw [polarPart, LinearMap.rTensor_tmul, h, TensorProduct.zero_tmul]
  · rw [← sub_zero u, ← h]
    clear h
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, sub_zero]; exact zero_mem _
    | add u u' hu hu' => rw [map_add, add_sub_add_comm]; exact add_mem hu hu'
    | tmul f x =>
      rw [polarPart, LinearMap.rTensor_tmul, ← TensorProduct.sub_tmul]
      refine tmul_mem_congruence _ _ fun m hm => ?_
      rw [HahnSeries.coeff_sub, HahnSeries.coe_truncLTLinearMap,
        HahnSeries.coeff_truncLT_of_lt (by exact_mod_cast hm), sub_self]

/-- The bracket of two polar parts is its own polar part. -/
theorem polarPart_lie (u u' : formalLoopAlgebra k g) :
    polarPart k g ⁅polarPart k g u, polarPart k g u'⁆ = ⁅polarPart k g u, polarPart k g u'⁆ := by
  refine polarPart_induction (P := fun u => polarPart k g ⁅u, polarPart k g u'⁆ =
    ⁅u, polarPart k g u'⁆) (by rw [loop_zero_lie, map_zero])
    (fun u u' h h' => by rw [loop_add_lie, map_add, h, h']) (fun f x hf => ?_) u
  refine polarPart_induction (P := fun u' => polarPart k g ⁅f ⊗ₜ[k] x, u'⁆ = ⁅f ⊗ₜ[k] x, u'⁆)
    (by rw [loop_lie_zero, map_zero])
    (fun u u' h h' => by rw [loop_lie_add, map_add, h, h']) (fun h y hh => ?_) u'
  rw [ExtendScalars.bracket_tmul, polarPart, LinearMap.rTensor_tmul]
  congr 1
  refine HahnSeries.ext <| funext fun m => ?_
  rw [HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
  split_ifs with hm
  · rfl
  · rw [HahnSeries.coeff_mul]
    refine (Finset.sum_eq_zero fun ij hij => ?_).symm
    rcases lt_or_ge ij.1 0 with h1 | h1
    · have := (Finset.mem_antidiagonal.1 hij).2.2
      rw [hh _ (by omega), mul_zero]
    · rw [hf _ h1, zero_mul]

/-- The constant term of a product of two series without a pole. -/
theorem coeff_mul_zero {f h : LaurentSeries k} (hf : ∀ m < 0, f.coeff m = 0)
    (hh : ∀ m < 0, h.coeff m = 0) : (f * h).coeff 0 = f.coeff 0 * h.coeff 0 := by
  have h1 : ((f - HahnSeries.C (f.coeff 0)) * h).coeff 0 = 0 := by
    refine coeff_mul_eq_zero (a := 1) (fun i hi => ?_) hh (by norm_num)
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
    · rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hi0,
        hf i (by omega), sub_self]
  rwa [sub_mul, HahnSeries.coeff_sub, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, sub_eq_zero] at h1

/-- The value of `u ↦ u(0)` on the bracket of two loops without a pole, which is again one. -/
theorem lie_mem_congruence_zero {u u' : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (hu' : u' ∈ FormalLoopAlgebra.congruence k g 0) :
    ⁅u, u'⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧ FormalLoopAlgebra.evalZero k g ⁅u, u'⁆ =
      ⁅FormalLoopAlgebra.evalZero k g u, FormalLoopAlgebra.evalZero k g u'⁆ := by
  refine congruence_induction (P := fun u => ⁅u, u'⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧
    FormalLoopAlgebra.evalZero k g ⁅u, u'⁆ =
      ⁅FormalLoopAlgebra.evalZero k g u, FormalLoopAlgebra.evalZero k g u'⁆)
    ⟨by rw [loop_zero_lie]; exact zero_mem _, by rw [loop_zero_lie, map_zero, zero_lie]⟩
    (fun u v hu hv => ⟨by rw [loop_add_lie]; exact add_mem hu.1 hv.1,
      by rw [loop_add_lie, map_add, map_add, add_lie, hu.2, hv.2]⟩) (fun f x hf => ?_) hu
  refine congruence_induction (P := fun u' => ⁅f ⊗ₜ[k] x, u'⁆ ∈ FormalLoopAlgebra.congruence k g 0 ∧
    FormalLoopAlgebra.evalZero k g ⁅f ⊗ₜ[k] x, u'⁆ =
      ⁅FormalLoopAlgebra.evalZero k g (f ⊗ₜ[k] x), FormalLoopAlgebra.evalZero k g u'⁆)
    ⟨by rw [loop_lie_zero]; exact zero_mem _, by rw [loop_lie_zero, map_zero, lie_zero]⟩
    (fun u v hu hv => ⟨by rw [loop_lie_add]; exact add_mem hu.1 hv.1,
      by rw [loop_lie_add, map_add, map_add, lie_add, hu.2, hv.2]⟩) (fun h y hh => ?_) hu'
  rw [ExtendScalars.bracket_tmul]
  refine ⟨tmul_mem_congruence _ _ fun m hm => coeff_mul_eq_zero hf hh (by omega), ?_⟩
  have h0 := coeff_mul_zero (by exact_mod_cast hf) (by exact_mod_cast hh)
  simp [FormalLoopAlgebra.evalZero, h0, mul_smul, smul_comm (h.coeff 0)]

variable [CharZero k] (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The value of the cocycle on two loops. -/
theorem equiv_cocycleMap_tmul (f h : LaurentSeries k) (x y : g) :
    TrivialLieModule.equiv k _ k (cocycleMap k g κ hκ hκs (f ⊗ₜ[k] x) (h ⊗ₜ[k] y)) =
      (LaurentSeries.eulerDerivation k f * h).coeff 0 * κ x y := by
  simp [cocycleMap, kacMoodyCocycle, LaurentSeries.residuePairing,
    LaurentSeries.constantPairing, mul_comm]

/-- The cocycle vanishes on polar parts. -/
theorem cocycleMap_polarPart (u u' : formalLoopAlgebra k g) :
    cocycleMap k g κ hκ hκs (polarPart k g u) (polarPart k g u') = 0 := by
  refine polarPart_induction (P := fun u => cocycleMap k g κ hκ hκs u (polarPart k g u') = 0)
    (by rw [map_zero, LinearMap.zero_apply])
    (fun u v hu hv => by rw [map_add, LinearMap.add_apply, hu, hv, add_zero]) (fun f x hf => ?_) u
  refine polarPart_induction (P := fun u' => cocycleMap k g κ hκ hκs (f ⊗ₜ[k] x) u' = 0)
    (map_zero _) (fun u v hu hv => by rw [map_add, hu, hv, add_zero]) (fun h y hh => ?_) u'
  refine (TrivialLieModule.equiv k _ k).injective ?_
  rw [equiv_cocycleMap_tmul, map_zero, HahnSeries.coeff_mul, Finset.sum_eq_zero, zero_mul]
  intro ij hij
  have := (Finset.mem_antidiagonal.1 hij).2.2
  rcases lt_or_ge ij.2 0 with h2 | h2
  · change (ij.1 : k) * f.coeff ij.1 * _ = 0
    rw [hf _ (by omega), mul_zero, zero_mul]
  · rw [hh _ h2, mul_zero]

variable {κ hκ hκs} in
/-- The cocycle vanishes on loops without a pole. -/
theorem cocycleMap_congruence_zero {u u' : formalLoopAlgebra k g}
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (hu' : u' ∈ FormalLoopAlgebra.congruence k g 0) :
    cocycleMap k g κ hκ hκs u u' = 0 := by
  refine congruence_induction (P := fun u => cocycleMap k g κ hκ hκs u u' = 0)
    (by rw [map_zero, LinearMap.zero_apply])
    (fun u v hu hv => by rw [map_add, LinearMap.add_apply, hu, hv, add_zero]) (fun f x hf => ?_) hu
  refine congruence_induction (P := fun u' => cocycleMap k g κ hκ hκs (f ⊗ₜ[k] x) u' = 0)
    (map_zero _) (fun u v hu hv => by rw [map_add, hu, hv, add_zero]) (fun h y hh => ?_) hu'
  refine (TrivialLieModule.equiv k _ k).injective ?_
  have hE : ∀ m < 1, (LaurentSeries.eulerDerivation k f).coeff m = 0 := fun m hm => by
    change (m : k) * f.coeff m = 0
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Int.cast_zero, zero_mul]
    · rw [hf m (by omega), mul_zero]
  rw [equiv_cocycleMap_tmul, map_zero,
    coeff_mul_eq_zero hE (by exact_mod_cast hh) (by norm_num), zero_mul]

/-- The loops in `t⁻¹ g[t⁻¹]` as a subalgebra of the affine algebra. -/
def polarLoops : LieSubalgebra k (FormalAffineKacMoody k g κ hκ hκs) where
  carrier := {z | ∃ u, z = ofProd _ (polarPart k g u, 0)}
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
    exact ⟨u + u', by rw [map_add, ← of_add, Prod.mk_add_mk, add_zero]⟩
  zero_mem' := ⟨0, by rw [map_zero]; rfl⟩
  smul_mem' := by
    rintro c _ ⟨u, rfl⟩
    exact ⟨c • u, by rw [map_smul, ← of_smul, Prod.smul_mk, smul_zero]⟩
  lie_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
    refine ⟨⁅polarPart k g u, polarPart k g u'⁆, ?_⟩
    rw [polarPart_lie, bracket_ofTwoCocycle]
    congr 1
    refine Prod.ext rfl ?_
    have := cocycleMap_polarPart κ hκ hκs u u'
    simpa using this

/-- The subalgebra `g[[t]] ⊕ k` of the affine algebra. -/
def regularLoops : LieSubalgebra k (FormalAffineKacMoody k g κ hκ hκs) where
  carrier := {z | ((ofProd _).symm z).1 ∈ FormalLoopAlgebra.congruence k g 0}
  add_mem' := fun h h' => (FormalLoopAlgebra.congruence k g 0).add_mem h h'
  zero_mem' := (FormalLoopAlgebra.congruence k g 0).zero_mem
  smul_mem' := fun c _ h => (FormalLoopAlgebra.congruence k g 0).smul_mem c h
  lie_mem' := fun h h' => (lie_mem_congruence_zero h h').1

variable {κ hκ hκs} in
/-- An element of the affine algebra lies in `g[[t]] ⊕ k` if its loop has no pole. -/
theorem mem_regularLoops {u : formalLoopAlgebra k g} {c : TrivialLieModule k _ k} :
    ofProd (kacMoodyCocycle k g κ hκ hκs) (u, c) ∈ regularLoops κ hκ hκs ↔
      u ∈ FormalLoopAlgebra.congruence k g 0 :=
  Iff.rfl

/-- The affine algebra is the direct sum of `t⁻¹ g[t⁻¹]` and `g[[t]] ⊕ k`. -/
theorem isCompl_polarLoops :
    IsCompl (polarLoops κ hκ hκs).toSubmodule (regularLoops κ hκ hκs).toSubmodule := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun z _ => ?_⟩
  · rintro _ ⟨u, rfl⟩ hu
    have h := mem_congruence_zero.1 (mem_regularLoops.1 hu)
    rw [polarPart_polarPart] at h
    rw [h]
    rfl
  · obtain ⟨⟨u, c⟩, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective z
    refine Submodule.mem_sup.2 ⟨ofProd _ (polarPart k g u, 0), ⟨u, rfl⟩,
      ofProd _ (u - polarPart k g u, c), mem_regularLoops.2 (mem_congruence_zero.2 ?_), ?_⟩
    · rw [map_sub, polarPart_polarPart, sub_self]
    · rw [← of_add, Prod.mk_add_mk, add_sub_cancel, zero_add]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [CharZero k] in
/-- Scalars do not change a commutator. -/
theorem lie_add_algebraMap {A : Type*} [Ring A] [Algebra k A] (a b : A) (r s : k) :
    ⁅a + algebraMap k A r, b + algebraMap k A s⁆ = ⁅a, b⁆ := by
  have h1 := Algebra.commutes r b
  have h2 := Algebra.commutes s a
  have h3 := Algebra.commutes r (algebraMap k A s)
  simp only [Ring.lie_def, mul_add, add_mul, h1, h2, h3]
  abel

/-- The linear map from the affine algebra to the enveloping algebra of `g` given by `u ↦ u(0)` and
by the scalars. -/
def evalLin : FormalAffineKacMoody k g κ hκ hκs →ₗ[k] UniversalEnvelopingAlgebra k g where
  toFun z := UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g ((ofProd _).symm z).1) +
    algebraMap k _ (TrivialLieModule.equiv k _ k ((ofProd _).symm z).2)
  map_add' z z' := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c z := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
      Algebra.algebraMap_eq_smul_one, smul_assoc]

/-- The homomorphism from `g[[t]] ⊕ k` to the enveloping algebra of `g`: the value of a loop at
`t = 0`, and the scalars. -/
def evalHom : regularLoops κ hκ hκs →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g where
  toLinearMap := evalLin κ hκ hκs ∘ₗ (regularLoops κ hκ hκs).toSubmodule.subtype
  map_lie' {z z'} := by
    obtain ⟨z, hz⟩ := z
    obtain ⟨z', hz'⟩ := z'
    obtain ⟨⟨u, c⟩, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective z
    obtain ⟨⟨u', c'⟩, rfl⟩ := (ofProd (kacMoodyCocycle k g κ hκ hκs)).surjective z'
    have h := lie_mem_congruence_zero (mem_regularLoops.1 hz) (mem_regularLoops.1 hz')
    have h0 := cocycleMap_congruence_zero (κ := κ) (hκ := hκ) (hκs := hκs)
      (mem_regularLoops.1 hz) (mem_regularLoops.1 hz')
    have hv (u : formalLoopAlgebra k g) (c : TrivialLieModule k (formalLoopAlgebra k g) k) :
        evalLin κ hκ hκs (ofProd _ (u, c)) = UniversalEnvelopingAlgebra.ι k
          (FormalLoopAlgebra.evalZero k g u) + algebraMap k _ (TrivialLieModule.equiv k _ k c) :=
      rfl
    have hb : ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (u, c),
        ofProd (kacMoodyCocycle k g κ hκ hκs) (u', c')⁆ =
          ofProd (kacMoodyCocycle k g κ hκ hκs) (⁅u, u'⁆, 0) := by
      rw [bracket_ofTwoCocycle]
      congr 1
      refine Prod.ext rfl ?_
      simpa [trivial_lie_zero] using h0
    change evalLin κ hκ hκs ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (u, c),
        ofProd (kacMoodyCocycle k g κ hκ hκs) (u', c')⁆ =
      ⁅evalLin κ hκ hκs (ofProd _ (u, c)), evalLin κ hκ hκs (ofProd _ (u', c'))⁆
    rw [hb, hv, hv, hv, h.2, map_zero, map_zero, add_zero, LieHom.map_lie, lie_add_algebraMap]

section Lift

variable {κ hκ hκs} {V : Type w} [AddCommGroup V] [Module (UniversalEnvelopingAlgebra k g) V]
  {N : Type*} [AddCommGroup N] [Module (Enveloping k g κ hκ hκs) N]

/-- The homomorphism from an induced module that extends a given map: on the representation of `g`
loops without a pole must act through their value at `t = 0`. -/
def inducedLift (f : V →+ N)
    (hf : ∀ u ∈ FormalLoopAlgebra.congruence k g 0, ∀ v, loop k g κ hκ hκs u • f v =
      f (UniversalEnvelopingAlgebra.ι k (FormalLoopAlgebra.evalZero k g u) • v))
    (hc : ∀ (c : k) v, algebraMap k (Enveloping k g κ hκ hκs) c • f v =
      f (algebraMap k (UniversalEnvelopingAlgebra k g) c • v)) :
    Induced k g κ hκ hκs V →ₗ[Enveloping k g κ hκ hκs] N :=
  Submodule.liftQ _ (TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton (Enveloping k g κ hκ hκs) (V →ₗ[ℤ] N) f.toIntLinearMap))
    (Submodule.span_le.2 (by
      rintro _ (⟨u, hu, v, rfl⟩ | ⟨c, v, rfl⟩)
      · simp [hf u hu v]
      · simp [hc c v]))

end Lift

end ComplementaryLemmas.KacMoodyModules
