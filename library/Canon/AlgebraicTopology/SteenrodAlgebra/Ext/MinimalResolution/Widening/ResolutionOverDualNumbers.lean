import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution
import Mathlib.Algebra.DualNumber

namespace MinimalResolutionWidening.ResolutionOverDualNumbers

open Finsupp

local notation "ε₃" => TrivSqZeroExt.fstHom (ZMod 3) (ZMod 3) (ZMod 3)

local notation "F₃" => Subalgebra.HopfQuotient (⊤ : Subalgebra (ZMod 3) (DualNumber (ZMod 3))) ε₃

local notation "G₁" => {g : ℕ // (g : ℕ∞) < 1}

def dualGen : G₁ := ⟨0, by simp⟩

theorem eq_dualGen (g : G₁) : g = dualGen :=
  Subtype.ext (by simpa [dualGen] using g.2)

theorem aug_ideal_apply {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
    {r : R} (hr : r ∈ (⊤ : Subalgebra k R).hopfQuotientIdeal ε) : ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

theorem mk_one_ne_zero : (Submodule.Quotient.mk 1 : F₃) ≠ 0 := by
  intro h
  have h1 := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  rw [map_one] at h1
  exact absurd h1 (by decide)

theorem mem_range_iff (f : G₁ →₀ DualNumber (ZMod 3)) :
    f ∈ LinearMap.range ((DualNumber.eps : DualNumber (ZMod 3)) •
      (LinearMap.id : (G₁ →₀ DualNumber (ZMod 3)) →ₗ[DualNumber (ZMod 3)]
        (G₁ →₀ DualNumber (ZMod 3)))) ↔ (f dualGen).fst = 0 := by
  have hex : ∀ r : DualNumber (ZMod 3), (∃ a, DualNumber.eps * a = r) ↔ r.fst = 0 := fun r =>
    ⟨fun ⟨a, ha⟩ => by rw [← ha]; simp,
      fun h => ⟨TrivSqZeroExt.inl r.snd, by ext <;> simp [h]⟩⟩
  have hf : f = single dualGen (f dualGen) :=
    Finsupp.ext fun g => by rw [eq_dualGen g, single_eq_same]
  rw [← hex]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h dualGen, by simp⟩
  · rintro ⟨a, ha⟩
    refine ⟨single dualGen a, ?_⟩
    rw [hf, ← ha]
    simp

theorem mem_ker_iff (f : G₁ →₀ DualNumber (ZMod 3)) :
    f ∈ LinearMap.ker ((DualNumber.eps : DualNumber (ZMod 3)) •
      (LinearMap.id : (G₁ →₀ DualNumber (ZMod 3)) →ₗ[DualNumber (ZMod 3)]
        (G₁ →₀ DualNumber (ZMod 3)))) ↔ (f dualGen).fst = 0 := by
  have heps : ∀ r : DualNumber (ZMod 3), DualNumber.eps * r = 0 ↔ r.fst = 0 := fun r =>
    ⟨fun h => by simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h,
      fun h => by ext <;> simp [h]⟩
  rw [LinearMap.mem_ker, ← heps]
  constructor
  · intro h
    simpa using DFunLike.congr_fun h dualGen
  · intro h
    refine Finsupp.ext fun g => ?_
    rw [eq_dualGen g]
    simpa using h

theorem mem_hopfQuotientIdeal_iff (r : DualNumber (ZMod 3)) :
    r ∈ (⊤ : Subalgebra (ZMod 3) (DualNumber (ZMod 3))).hopfQuotientIdeal ε₃ ↔ r.fst = 0 :=
  ⟨fun h => by simpa using aug_ideal_apply h,
    fun h => Submodule.subset_span ⟨Algebra.mem_top, by simpa using h⟩⟩

theorem eps_smul_hopfQuotient (q : F₃) : (DualNumber.eps : DualNumber (ZMod 3)) • q = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
  simp

def grading : ℕ → Submodule (ZMod 3) (DualNumber (ZMod 3))
  | 0 => Submodule.span (ZMod 3) {1}
  | 1 => Submodule.span (ZMod 3) {DualNumber.eps}
  | _ + 2 => ⊥

noncomputable def res : MinimalFreeResolution (ZMod 3) (DualNumber (ZMod 3)) ε₃ grading where
  rank _ := 1
  deg s _ := s
  deg_mono _ _ _ _ := le_rfl
  d _ := DualNumber.eps • LinearMap.id
  aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply dualGen
  aug_surjective q := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨single dualGen r, by simp⟩
  ker_aug := by
    ext f
    refine Iff.trans ?_ (mem_range_iff f).symm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lapply_apply,
      Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff]
  exact _ := by
    ext f
    exact (mem_ker_iff f).trans (mem_range_iff f).symm
  homogeneous s x y := by
    refine Or.inr ⟨Nat.le_succ s, ?_⟩
    rw [eq_dualGen x, eq_dualGen y, Nat.add_sub_cancel_left]
    show (DualNumber.eps : DualNumber (ZMod 3)) • (single dualGen (1 : DualNumber (ZMod 3))
      dualGen) ∈ grading 1
    rw [single_eq_same, smul_eq_mul, mul_one]
    exact Submodule.mem_span_singleton_self _
  aug_homogeneous _ := Or.inr rfl
  minimal _ φ := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      eps_smul_hopfQuotient, LinearMap.zero_apply]

theorem nonempty :
    Nonempty (MinimalFreeResolution (ZMod 3) (DualNumber (ZMod 3)) ε₃ grading) :=
  ⟨res⟩

theorem res_rank (s : ℕ) : res.rank s = 1 := rfl

theorem res_d_ne_zero (s : ℕ) : res.d s ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun (LinearMap.congr_fun h (single dualGen 1)) dualGen
  have h2 := congrArg TrivSqZeroExt.snd h1
  change ((DualNumber.eps : DualNumber (ZMod 3)) • single dualGen (1 : DualNumber (ZMod 3))
    dualGen).snd = (0 : DualNumber (ZMod 3)).snd at h2
  rw [single_eq_same, smul_eq_mul, mul_one] at h2
  exact absurd h2 (by simp)

theorem two_eq_zero_of_zmodTwo (S : Type*) [Ring S] [Algebra (ZMod 2) S] : (2 : S) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (algebraMap (ZMod 2) S) 2, h, map_zero]

theorem not_steenrodAlgebra : IsEmpty (DualNumber (ZMod 3) ≃+* SteenrodAlgebra 2) := by
  refine ⟨fun e => ?_⟩
  have h2 : (2 : DualNumber (ZMod 3)) = 0 :=
    e.injective (by rw [map_ofNat, map_zero, two_eq_zero_of_zmodTwo])
  have h3 := congrArg ε₃ h2
  rw [map_ofNat, map_zero] at h3
  exact absurd h3 (by decide)

theorem not_zmodTwo : IsEmpty (ZMod 3 ≃+* ZMod 2) := by
  refine ⟨fun e => ?_⟩
  have h2 : (2 : ZMod 3) = 0 := e.injective (by rw [map_ofNat, map_zero]; decide)
  exact absurd h2 (by decide)

end MinimalResolutionWidening.ResolutionOverDualNumbers
