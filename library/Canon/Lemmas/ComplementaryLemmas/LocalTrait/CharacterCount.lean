import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.FDRep
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Counting representations

The finite-dimensional representations of a countable group over a field with at most continuum
many elements are told apart, up to isomorphism, by a real number. The product of countably many
groups of order two, without its topology, has too many characters for that. So its
finite-dimensional representations do not embed fully faithfully into a category whose objects are
told apart by a real number.

## Main results

* `ComplementaryLemmas.LocalTrait.exists_real_invariant`
* `ComplementaryLemmas.LocalTrait.isEmpty_fullyFaithful_of_real_invariant`
-/

open CategoryTheory Cardinal Module

noncomputable section

namespace ComplementaryLemmas.LocalTrait

/-- Two representations with the same matrices in some bases are isomorphic. -/
theorem nonempty_iso_of_toMatrix_eq {k H : Type} [Field k] [Group H] {V W : FDRep k H} {n : ℕ}
    (b : Basis (Fin n) k V) (b' : Basis (Fin n) k W)
    (h : ∀ g, LinearMap.toMatrix b b (V.ρ g) = LinearMap.toMatrix b' b' (W.ρ g)) :
    Nonempty (V ≅ W) := by
  let e : V ≃ₗ[k] W := b.equiv b' (Equiv.refl _)
  have he : ∀ i, e (b i) = b' i := fun i => b.equiv_apply i b' (Equiv.refl _)
  have hc : ∀ g, e.toLinearMap ∘ₗ V.ρ g = W.ρ g ∘ₗ e.toLinearMap := fun g => b.ext fun j => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
      ← b.sum_repr (V.ρ g (b j)), ← b'.sum_repr (W.ρ g (b' j)), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, he, ← LinearMap.toMatrix_apply, ← LinearMap.toMatrix_apply, h]
  exact ⟨Action.mkIso e.toFGModuleCatIso fun g => by ext v; exact LinearMap.congr_fun (hc g) v⟩

/-- The finite-dimensional representations of a countable group over a field with at most continuum
many elements are told apart, up to isomorphism, by a real number. -/
theorem exists_real_invariant (k H : Type) [Field k] [Group H] [Countable H]
    (hk : Cardinal.mk k ≤ 𝔠) :
    ∃ c : FDRep k H → ℝ, ∀ V W, c V = c W → Nonempty (V ≅ W) := by
  have hd : ∀ V : FDRep k H, ∃ x : Σ n : ℕ, H → Matrix (Fin n) (Fin n) k,
      ∃ b : Basis (Fin x.1) k V, ∀ g, LinearMap.toMatrix b b (V.ρ g) = x.2 g := fun V =>
    ⟨⟨_, fun g => LinearMap.toMatrix (finBasis k V) (finBasis k V) (V.ρ g)⟩, finBasis k V,
      fun _ => rfl⟩
  choose d hd using hd
  have hp : ∀ (α β : Type) [Countable α], Cardinal.mk β ≤ 𝔠 → Cardinal.mk (α → β) ≤ 𝔠 := by
    intro α β _ hβ
    rw [← power_def]
    exact (power_le_power_right hβ).trans
      ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans continuum_power_aleph0.le)
  have hc : Cardinal.mk (Σ n : ℕ, H → Matrix (Fin n) (Fin n) k) ≤ Cardinal.mk ℝ := by
    rw [mk_real, mk_sigma]
    refine (sum_le_sum _ (fun _ => 𝔠) fun n => hp _ _ (hp _ _ (hp _ _ hk))).trans ?_
    rw [sum_const', mk_nat, aleph0_mul_continuum]
  obtain ⟨i⟩ := hc
  refine ⟨fun V => i (d V), fun V W h => ?_⟩
  obtain ⟨b, hb⟩ := hd V
  have hW := hd W
  rw [← i.injective h] at hW
  obtain ⟨b', hb'⟩ := hW
  exact nonempty_iso_of_toMatrix_eq b b' fun g => (hb g).trans (hb' g).symm

/-- A vector space over the field of two elements with continuum many vectors has more than
continuum many linear forms. -/
theorem continuum_lt_mk_dual (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    (hV : Cardinal.mk V = 𝔠) :
    𝔠 < Cardinal.mk (V →ₗ[ZMod 2] ZMod 2) := by
  let b := Basis.ofVectorSpace (ZMod 2) V
  rw [← mk_congr (b.constr ℕ (M' := ZMod 2)).toEquiv, ← power_def]
  have h2 : Cardinal.mk (ZMod 2) = 2 := by simp
  suffices h : Cardinal.mk (Basis.ofVectorSpaceIndex (ZMod 2) V) = 𝔠 by
    rw [h, h2]
    exact cantor _
  have hι : Infinite (Basis.ofVectorSpaceIndex (ZMod 2) V) := by
    by_contra hf
    have := not_infinite_iff_finite.1 hf
    have : Finite V := by
      have := Module.Finite.of_basis b
      exact Module.finite_of_finite (ZMod 2)
    exact (lt_aleph0_of_finite V).not_ge (hV ▸ aleph0_le_continuum)
  rw [← hV, mk_congr b.repr.toEquiv, mk_finsupp_of_infinite, h2]
  exact (max_eq_left ((natCast_lt_aleph0 (n := 2)).le.trans (aleph0_le_mk _))).symm

/-- `x ↦ (-1)^x`, on the group of order two. -/
def signHom (k : Type) [Field k] : Multiplicative (ZMod 2) →* k where
  toFun x := if x.toAdd = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    have h : ∀ a b : ZMod 2, (a = 0 ∧ a + b = b) ∨ (b = 0 ∧ a + b = a) ∨
        (a ≠ 0 ∧ b ≠ 0 ∧ a + b = 0) := by decide
    rw [toAdd_mul]
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ := h x.toAdd y.toAdd
    · rw [h2, if_pos h1, one_mul]
    · rw [h2, if_pos h1, mul_one]
    · rw [h3, if_pos rfl, if_neg h1, if_neg h2, neg_mul_neg, one_mul]

/-- The product of countably many groups of order two has, without its topology, too many characters
for its finite-dimensional representations to embed fully faithfully into a category whose objects
are told apart, up to isomorphism, by a real number. -/
theorem isEmpty_fullyFaithful_of_real_invariant {k G : Type} [Field k] (hk : (2 : k) ≠ 0) [Group G]
    (e : G ≃* Multiplicative (ℕ → ZMod 2)) {D : Type*} [Category* D] (c : D → ℝ)
    (hc : ∀ K K', c K = c K' → Nonempty (K ≅ K')) (Φ : FDRep k G ⥤ D) :
    IsEmpty Φ.FullyFaithful := by
  refine ⟨fun hΦ => ?_⟩
  let χ (f : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2) : G →* k :=
    (signHom k).comp ((AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp e.toMonoidHom)
  let V (f : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2) : FDRep k G :=
    FDRep.of ((Algebra.lmul k k).toRingHom.toMonoidHom.comp (χ f))
  have hV : Function.Injective fun f => c (Φ.obj (V f)) := fun f f' h => by
    obtain ⟨i⟩ := hc _ _ h
    let j : V f ≅ V f' := hΦ.preimageIso i
    let u : k →ₗ[k] k := (FDRep.isoToLinearEquiv j).toLinearMap
    have hu : u 1 ≠ 0 := (FDRep.isoToLinearEquiv j).map_ne_zero_iff.2 one_ne_zero
    have hχ : ∀ g, χ f g = χ f' g := fun g => by
      have h1 : u (χ f g * 1) = χ f' g * u 1 := ConcreteCategory.congr_hom (j.hom.comm g) (1 : k)
      rw [← smul_eq_mul, map_smul, smul_eq_mul] at h1
      exact mul_right_cancel₀ hu h1
    have h2 : ∀ a b : ZMod 2, (if a = 0 then (1 : k) else -1) = (if b = 0 then 1 else -1) → a = b :=
      fun a b h => by
        have h3 : (1 : k) ≠ -1 := fun h => hk (by linear_combination h)
        have h4 : ∀ a b : ZMod 2, a = b ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) := by decide
        obtain h5 | ⟨h5, h6⟩ | ⟨h5, h6⟩ := h4 a b
        · exact h5
        · rw [if_pos h5, if_neg h6] at h
          exact absurd h h3
        · rw [if_neg h5, if_pos h6] at h
          exact absurd h.symm h3
    refine LinearMap.ext fun x => h2 _ _ ?_
    have h3 := hχ (e.symm (Multiplicative.ofAdd x))
    simp only [χ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h3
    exact h3
  have h1 : Cardinal.mk (ℕ → ZMod 2) = 𝔠 := by
    rw [← power_def, mk_nat, show Cardinal.mk (ZMod 2) = 2 by simp, two_power_aleph0]
  exact (continuum_lt_mk_dual _ h1).not_ge (mk_real ▸ mk_le_of_injective hV)

end ComplementaryLemmas.LocalTrait
