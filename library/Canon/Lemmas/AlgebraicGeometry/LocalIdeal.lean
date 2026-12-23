import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# Ideals of conditions that are local on the spectrum

A condition on algebras over `A` that is local on the spectrum and is decided by an ideal on each
piece of a finite cover by basic opens is decided by an ideal of `A`.

## Main result

* `Algebra.exists_ideal_of_localizationSpan`
-/

universe u

namespace Algebra

variable {A : Type u} [CommRing A] {ι : Type*} [Finite ι] (g : ι → A)
  (C : ∀ (B : Type u) [CommRing B] [Algebra A B], Prop)

/-- **A local condition decided locally by ideals is decided by an ideal.** -/
theorem exists_ideal_of_localizationSpan (hg : Ideal.span (Set.range g) = ⊤)
    (hloc : ∀ (B : Type u) [CommRing B] [Algebra A B],
      C B ↔ ∀ i, C (Localization.Away (algebraMap A B (g i))))
    (hI : ∀ i, ∃ I : Ideal (Localization.Away (g i)), ∀ (B : Type u) [CommRing B] [Algebra A B]
      [Algebra (Localization.Away (g i)) B] [IsScalarTower A (Localization.Away (g i)) B],
      C B ↔ I ≤ RingHom.ker (algebraMap (Localization.Away (g i)) B)) :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra A B],
      C B ↔ I ≤ RingHom.ker (algebraMap A B) := by
  classical
  have := Fintype.ofFinite ι
  choose J hJ using hI
  -- the ideals agree on overlaps
  have vanish : ∀ i (B : Type u) [CommRing B] [Algebra A B], C B → IsUnit (algebraMap A B (g i)) →
      ∀ a, algebraMap A (Localization.Away (g i)) a ∈ J i → algebraMap A B a = 0 := by
    intro i B _ _ hB hu a ha
    let _ : Algebra (Localization.Away (g i)) B :=
      (IsLocalization.Away.lift (g i) (g := algebraMap A B) hu).toAlgebra
    have : IsScalarTower A (Localization.Away (g i)) B :=
      IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq (g i) hu x).symm
    rw [IsScalarTower.algebraMap_apply A (Localization.Away (g i)) B]
    exact (hJ i B).1 hB ha
  have overlap : ∀ i j (a : A), algebraMap A (Localization.Away (g i)) a ∈ J i →
      ∃ M : ℕ, algebraMap A (Localization.Away (g j)) (g i ^ M * a) ∈ J j := by
    intro i j a ha
    let L := Localization.Away (algebraMap A (Localization.Away (g j)) (g i))
    let K : Ideal L := (J j).map (algebraMap (Localization.Away (g j)) L)
    have hC : C (L ⧸ K) := by
      rw [hJ j]
      exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)
    have hu : IsUnit (Ideal.Quotient.mk K (algebraMap A L (g i))) := by
      rw [IsScalarTower.algebraMap_apply A (Localization.Away (g j)) L]
      exact (IsLocalization.Away.algebraMap_isUnit
        (algebraMap A (Localization.Away (g j)) (g i))).map (Ideal.Quotient.mk K)
    have h0 : algebraMap A (L ⧸ K) a = 0 := vanish i _ hC hu a ha
    rw [IsScalarTower.algebraMap_apply A L (L ⧸ K), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem,
      IsScalarTower.algebraMap_apply A (Localization.Away (g j)) L,
      IsLocalization.algebraMap_mem_map_algebraMap_iff
        (Submonoid.powers (algebraMap A (Localization.Away (g j)) (g i)))] at h0
    obtain ⟨_, ⟨M, rfl⟩, hM⟩ := h0
    exact ⟨M, by rw [map_mul, map_pow]; exact hM⟩
  refine ⟨⨅ i, (J i).comap (algebraMap A (Localization.Away (g i))), fun B _ _ => ?_⟩
  let B' := fun i => Localization.Away (algebraMap A B (g i))
  let θ : ∀ i, Localization.Away (g i) →+* B' i := fun i =>
    IsLocalization.Away.lift (g i) (g := algebraMap A (B' i)) (by
      rw [IsScalarTower.algebraMap_apply A B (B' i)]
      exact IsLocalization.Away.algebraMap_isUnit _)
  have hθ : ∀ i x, θ i (algebraMap A _ x) = algebraMap A (B' i) x :=
    fun i x => IsLocalization.Away.lift_eq (g i) _ x
  have hpiece : ∀ i, C (B' i) ↔ J i ≤ RingHom.ker (θ i) := fun i => by
    let _ : Algebra (Localization.Away (g i)) (B' i) := (θ i).toAlgebra
    have : IsScalarTower A (Localization.Away (g i)) (B' i) :=
      IsScalarTower.of_algebraMap_eq fun x => (hθ i x).symm
    exact hJ i (B' i)
  rw [hloc B, forall_congr' hpiece]
  constructor
  · intro h a ha
    have hzero : ∀ i, ∃ N : ℕ, g i ^ N • algebraMap A B a = 0 := fun i => by
      have h0 := h i ((Submodule.mem_iInf _).1 ha i)
      rw [RingHom.mem_ker, hθ, IsScalarTower.algebraMap_apply A B (B' i),
        IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A B (g i)))] at h0
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := h0
      exact ⟨N, by rw [Algebra.smul_def, map_pow]; exact hN⟩
    choose N hN using hzero
    let ann : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A B (algebraMap A B a))
    have hle : Ideal.span ((fun x => x ^ Finset.univ.sup N) '' Set.range g) ≤ ann := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      show g i ^ Finset.univ.sup N • algebraMap A B a = 0
      rw [← Nat.sub_add_cancel (Finset.le_sup (f := N) (Finset.mem_univ i)), pow_add, mul_smul,
        hN i, smul_zero]
    rw [Ideal.span_pow_eq_top _ hg] at hle
    have h1 : (1 : A) • algebraMap A B a = 0 := hle (Submodule.mem_top : (1 : A) ∈ ⊤)
    rwa [one_smul] at h1
  · intro h i x hx
    obtain ⟨N, a, hxa⟩ := IsLocalization.Away.surj (g i) x
    have ha : algebraMap A (Localization.Away (g i)) a ∈ J i := hxa ▸ Ideal.mul_mem_right _ _ hx
    choose M hM using fun j => overlap i j a ha
    have hmem : g i ^ Finset.univ.sup M * a ∈
        ⨅ j, (J j).comap (algebraMap A (Localization.Away (g j))) :=
      (Submodule.mem_iInf _).2 fun j => by
        rw [Ideal.mem_comap, ← Nat.sub_add_cancel (Finset.le_sup (f := M) (Finset.mem_univ j)),
          pow_add, mul_assoc, map_mul]
        exact Ideal.mul_mem_left _ _ (hM j)
    have h0 : θ i (algebraMap A _ (g i ^ Finset.univ.sup M * a)) = 0 := by
      rw [hθ, IsScalarTower.algebraMap_apply A B (B' i), RingHom.mem_ker.1 (h hmem), map_zero]
    have hu : IsUnit (θ i (algebraMap A _ (g i))) :=
      (IsLocalization.Away.algebraMap_isUnit (g i)).map (θ i)
    rw [RingHom.mem_ker]
    rw [map_mul, map_pow, ← hxa, map_mul, map_mul, map_pow, map_pow, mul_comm (θ i x),
      ← mul_assoc, ← pow_add] at h0
    exact (hu.pow _).mul_right_eq_zero.1 h0

end Algebra
