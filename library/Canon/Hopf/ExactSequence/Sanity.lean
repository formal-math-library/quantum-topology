/-
Tests for short exact sequences of Hopf algebras.
-/
import Canon.Hopf.ExactSequence
import Canon.Lemmas.Hopf.ExactSequenceBorel
import Canon.Lemmas.Hopf.ExactSequenceModels
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.RingTheory.HopfAlgebra.Cohomology
import Mathlib.GroupTheory.Perm.Sign

/-!
# Tests for short exact sequences of Hopf algebras

* The trivial sequences `k → k → A → A → k` and `k → A → A → k → k`, and the other two choices
  of the ends, which fail.
* An extension of groups `1 → N → G → Q → 1` gives one, as for `A₃ → S₃ → {±1}`; the middle
  algebra is not commutative.
* The first end is determined by `π`, and `π` kills its augmentation ideal.
* A map that is not surjective, and the projection of Sweedler's algebra, whose coinvariants are
  not a Hopf subalgebra, are not part of one; nor is the restriction of functions from `GL₂` to
  the upper triangular matrices, whose coinvariants are the scalars though it is not injective.
* For commutative Hopf algebras this is the notion of `HopfAlgebra.IsShortExact`.
-/

noncomputable section

open TensorProduct Coalgebra

namespace Hopf.ExactSequenceSanity

open ExactSequenceModels

section General

variable {k A B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B]

/-- `k → k → A → A → k` is exact. -/
theorem isShortExact_bot_id : IsShortExact (⊥ : Subalgebra k A) (BialgHom.id k A) := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, Function.surjective_id, fun x => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
    rw [Bialgebra.comul_algebraMap]
    exact Subalgebra.algebraMap_mem _ c
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    exact Subalgebra.smul_mem _ (one_mem _) c
  · constructor
    · intro h
      rw [show x = 0 from h]
      exact zero_mem _
    · intro h
      induction h using Submodule.span_induction with
      | zero => rfl
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
      | mem w hw =>
        obtain ⟨a, y, hy, hε, rfl⟩ := hw
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hy
        have hc : c = 0 := by simpa using hε
        simp [hc]
  · ext x
    rw [BialgHom.mem_hopfKernel, Subalgebra.mem_toSubmodule, Algebra.mem_bot]
    constructor
    · intro h
      replace h : comul (R := k) x = x ⊗ₜ[k] (1 : A) := by
        rwa [show ((BialgHom.id k A : A →ₐc[k] A) : A →ₗ[k] A) = LinearMap.id from rfl,
          LinearMap.lTensor_id] at h
      refine ⟨counit (R := k) x, ?_⟩
      have h2 := rTensor_counit_comul (R := k) x
      rw [h, LinearMap.rTensor_tmul] at h2
      have h3 := congrArg (TensorProduct.lid k A) h2
      simpa [Algebra.algebraMap_eq_smul_one] using h3
    · rintro ⟨c, rfl⟩
      simp [Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul', Algebra.TensorProduct.one_def]

/-- `k → A → A → k → k` is exact. -/
theorem isShortExact_top_counit :
    IsShortExact (⊤ : Subalgebra k A) (Bialgebra.counitBialgHom k A) := by
  refine ⟨⟨fun x _ => ?_, fun _ _ => Algebra.mem_top⟩,
    fun c => ⟨algebraMap k A c, by simp⟩, fun x => ?_, ?_⟩
  · have hv : Function.Surjective (⊤ : Subalgebra k A).val := fun y => ⟨⟨y, Algebra.mem_top⟩, rfl⟩
    exact Algebra.TensorProduct.map_surjective (f := (⊤ : Subalgebra k A).val)
      (g := (⊤ : Subalgebra k A).val) hv hv _
  · constructor
    · exact fun h => Submodule.subset_span ⟨1, x, Algebra.mem_top, h, (one_mul x).symm⟩
    · intro h
      induction h using Submodule.span_induction with
      | zero => exact map_zero _
      | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
      | mem w hw =>
        obtain ⟨a, y, -, hε, rfl⟩ := hw
        simp [hε]
  · ext x
    simp only [BialgHom.mem_hopfKernel, Subalgebra.mem_toSubmodule, Algebra.mem_top, iff_true]
    exact lTensor_counit_comul x

/-- The first end of a short exact sequence is determined by the map. -/
theorem unique_left {K K' : Subalgebra k A} {π : A →ₐc[k] B} (h : IsShortExact K π)
    (h' : IsShortExact K' π) : K = K' :=
  Subalgebra.toSubmodule_injective (h.hopfKernel_eq.symm.trans h'.hopfKernel_eq)

/-- The map sends the first end to the scalars, through the counit. -/
theorem apply_of_mem {K : Subalgebra k A} {π : A →ₐc[k] B} (h : IsShortExact K π) {x : A}
    (hx : x ∈ K) : π x = algebraMap k B (counit x) := by
  have h0 : π (x - algebraMap k A (counit x)) = 0 :=
    (h.eq_zero_iff _).2 (Submodule.subset_span
      ⟨1, _, sub_mem hx (Subalgebra.algebraMap_mem _ _), by simp, (one_mul _).symm⟩)
  rwa [map_sub, sub_eq_zero, AlgHomClass.commutes] at h0

/-- `k → A → A → A → k` is not exact, and `k → k → A → k → k` is not, unless `A = k`. -/
theorem not_isShortExact_top_id {x : A} (hε : counit (R := k) x = 0) (hx : x ≠ 0) :
    ¬ IsShortExact (⊤ : Subalgebra k A) (BialgHom.id k A) ∧
      ¬ IsShortExact (⊥ : Subalgebra k A) (Bialgebra.counitBialgHom k A) := by
  refine ⟨fun h => hx ?_, fun h => hx ?_⟩
  · have := apply_of_mem h (Algebra.mem_top (R := k) (x := x))
    simpa [hε] using this
  · have h1 := unique_left h isShortExact_top_counit
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (h1 ▸ Algebra.mem_top (R := k) (x := x))
    have hc : c = 0 := by simpa using hε
    simp [hc]

end General

section Groups

variable {k : Type*} [Field k] {G Q : Type*} [Group G] [Group Q]

/-- An extension of groups gives a short exact sequence of group algebras. -/
theorem isShortExact_mapDomain {f : G →* Q} (hf : Function.Surjective f) :
    IsShortExact (MonoidAlgebra.mapDomainAlgHom k k f.ker.subtype).range
      (MonoidAlgebra.mapDomainBialgHom k f) := by
  refine ⟨⟨?_, ?_⟩, ?_, mapDomain_eq_zero_iff hf, hopfKernel_mapDomain f⟩
  · rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
    | single h r =>
      have hs : ∀ s : k, MonoidAlgebra.single (h : G) s ∈
          (MonoidAlgebra.mapDomainAlgHom k k f.ker.subtype).range :=
        fun s => single_mem_kerAlgebra (MonoidHom.mem_ker.1 h.2) s
      exact ⟨(⟨_, hs 1⟩ : (MonoidAlgebra.mapDomainAlgHom k k f.ker.subtype).range) ⊗ₜ ⟨_, hs r⟩,
        by simp [MonoidAlgebra.comul_single, MonoidAlgebra.lsingle_apply]⟩
  · rintro _ ⟨a, rfl⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b ha hb => simp only [map_add] at ha hb ⊢; exact add_mem ha hb
    | single h r => exact ⟨MonoidAlgebra.single h⁻¹ r, by simp⟩
  · intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      exact ⟨u + v, map_add _ _ _⟩
    | single q r =>
      obtain ⟨g, rfl⟩ := hf q
      exact ⟨MonoidAlgebra.single g r, by simp⟩

/-- `A₃ → S₃ → {±1}`: a short exact sequence with a middle algebra that is not commutative. -/
theorem isShortExact_sign :
    IsShortExact
      (MonoidAlgebra.mapDomainAlgHom ℚ ℚ (Equiv.Perm.sign (α := Fin 3)).ker.subtype).range
      (MonoidAlgebra.mapDomainBialgHom ℚ (Equiv.Perm.sign (α := Fin 3))) ∧
      ∃ a b : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)), a * b ≠ b * a := by
  refine ⟨isShortExact_mapDomain (Equiv.Perm.sign_surjective _), ?_⟩
  refine ⟨MonoidAlgebra.single (Equiv.swap 0 1) 1, MonoidAlgebra.single (Equiv.swap 1 2) 1,
    fun h => ?_⟩
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at h
  exact absurd (MonoidAlgebra.single_left_injective (mul_ne_zero one_ne_zero one_ne_zero) h)
    (by decide)

/-- A homomorphism of groups that is not surjective gives no short exact sequence. -/
theorem not_isShortExact_of_not_surjective {f : G →* Q} (hf : ¬ Function.Surjective f)
    (K : Subalgebra k (MonoidAlgebra k G)) :
    ¬ IsShortExact K (MonoidAlgebra.mapDomainBialgHom k f) := fun h =>
  not_surjective_mapDomain hf h.surjective

/-- So the algebra of the trivial group into that of a group of order two gives none. -/
theorem not_isShortExact_unit :
    ¬ IsShortExact (⊥ : Subalgebra ℚ (MonoidAlgebra ℚ PUnit.{1}))
      (MonoidAlgebra.mapDomainBialgHom ℚ (1 : PUnit.{1} →* C2)) :=
  not_isShortExact_of_not_surjective (fun h => by obtain ⟨a, ha⟩ := h gen; rw [MonoidHom.one_apply] at ha; exact absurd ha (by decide)) _

end Groups

/-- For the projection of Sweedler's algebra onto the algebra of the group of order two the
coinvariants are `span{1, g x}` and the kernel is generated by their augmentation ideal, but
`span{1, g x}` is not a Hopf subalgebra, so no short exact sequence ends with it. -/
theorem not_isShortExact_proj :
    ¬ IsShortExact oneGX ExactSequenceModels.proj := fun h => by
  have := (mem_oneGX.1 (h.isHopfSubalgebra.antipode_mem _ gx_mem_oneGX)).2
  simp at this

/-- Restricting functions from `GL₂` to the upper triangular matrices has the scalars as its
coinvariants and is surjective but not injective: `k → k → k[GL₂] → k[B] → k` is not exact. -/
theorem not_isShortExact_upper :
    ¬ IsShortExact (⊥ : Subalgebra ℚ (HopfPoint.GLTwo ℚ))
      (Bialgebra.Quotient.mkBialgHom (R := ℚ)
        (Ideal.span {(HopfPoint.GLTwo.x 1 0 : HopfPoint.GLTwo ℚ)})) := fun h => by
  have h0 := (h.eq_zero_iff (HopfPoint.GLTwo.x 1 0)).1
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
  exact HopfPoint.GLTwo.x_one_zero_ne_zero (((isShortExact_bot_id (k := ℚ)).eq_zero_iff _).2 h0)

section Commutative

universe u

variable {k A' A A'' : Type u} [Field k] [CommRing A'] [CommRing A] [CommRing A'']
  [HopfAlgebra k A'] [HopfAlgebra k A] [HopfAlgebra k A'']

/-- For commutative Hopf algebras this is `HopfAlgebra.IsShortExact`. -/
theorem isShortExact_iff (i : A' →ₐc[k] A) (π : A →ₐc[k] A'') :
    HopfAlgebra.IsShortExact i π ↔
      Function.Injective i ∧ IsShortExact (i : A' →ₐ[k] A).range π := by
  have hrange : Subalgebra.toSubmodule (i : A' →ₐ[k] A).range =
      LinearMap.range (i : A' →ₗ[k] A) := rfl
  have hspan : ∀ x, x ∈ Ideal.map i (RingHom.ker (Bialgebra.counitAlgHom k A')) ↔
      x ∈ Submodule.span k
        {w | ∃ a, ∃ y ∈ (i : A' →ₐ[k] A).range, counit (R := k) y = 0 ∧ w = a * y} := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span k
        {w | ∃ a, ∃ y ∈ (i : A' →ₐ[k] A).range, counit (R := k) y = 0 ∧ w = a * y}) ?_
        (zero_mem _) (fun _ _ _ _ => add_mem) (fun a z hz' hz => ?_) hx
      · rintro _ ⟨y, hy, rfl⟩
        exact Submodule.subset_span ⟨1, i y, ⟨y, rfl⟩,
          (CoalgHomClass.counit_comp_apply i y).trans hy, (one_mul _).symm⟩
      · clear hz'
        induction hz using Submodule.span_induction with
        | zero => rw [smul_zero]; exact zero_mem _
        | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
        | smul c u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ c hu
        | mem w hw =>
          obtain ⟨b, y, hy, hε, rfl⟩ := hw
          exact Submodule.subset_span ⟨a * b, y, hy, hε, by rw [smul_eq_mul, mul_assoc]⟩
    · intro hx
      induction hx using Submodule.span_induction with
      | zero => exact zero_mem _
      | add u v _ _ hu hv => exact add_mem hu hv
      | smul c u _ hu => exact Submodule.smul_of_tower_mem _ c hu
      | mem w hw =>
        obtain ⟨a, _, ⟨y, rfl⟩, hε, rfl⟩ := hw
        exact Ideal.mul_mem_left _ a (Ideal.mem_map_of_mem _
          ((CoalgHomClass.counit_comp_apply i y).symm.trans hε))
  constructor
  · intro h
    refine ⟨h.injective, ⟨?_, ?_⟩, h.surjective, fun x => ?_,
      h.range_eq_hopfKernel.symm.trans hrange.symm⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨Algebra.TensorProduct.map (i : A' →ₐ[k] A).rangeRestrict
        (i : A' →ₐ[k] A).rangeRestrict (comul a), ?_⟩
      refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply i a)
      generalize comul (R := k) a = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => rfl
      | add u v hu hv => simp only [map_add, hu, hv]
    · rintro _ ⟨a, rfl⟩
      exact ⟨HopfAlgebra.antipode k a, bialgHom_antipode i a⟩
    · rw [← hspan, ← h.ker_eq_map, RingHom.mem_ker]
  · rintro ⟨hi, h⟩
    refine ⟨hi, h.surjective, hrange.symm.trans h.hopfKernel_eq.symm, ?_⟩
    ext x
    rw [RingHom.mem_ker, h.eq_zero_iff, hspan]

end Commutative

end Hopf.ExactSequenceSanity

end
