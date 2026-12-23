/-
Derivations of the Lie algebra of a compact group with values orthogonal to the centre are inner.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Elliptic
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Inner derivations

The trace form `tr (ad a ∘ ad b)` of the Lie algebra of a compact group is definite modulo the
centre.  So for a derivation `D` some `X` has `tr (D ∘ ad a) = tr (ad X ∘ ad a)` for all `a`, and
then `D - ad X` takes central values.  If the values of `D` are orthogonal to the centre, `D` is
`ad X`.

## Main results

* `Goldman.CompactErgodicity.exists_eq_structureForm_of_derivation`: such derivations are inner.
-/

open LieGroup LieGroup.ChartCalculus Module
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

/-- A skew operator whose square has trace zero is zero. -/
private theorem eq_zero_of_trace_mul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ x y, b x y = b y x)
    (hpos : ∀ x, x ≠ 0 → 0 < b x x) (T : V →ₗ[ℝ] V) (hT : ∀ x y, b (T x) y + b x (T y) = 0)
    (h : LinearMap.trace ℝ V (T ∘ₗ T) = 0) : T = 0 := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := fun x y => by simpa using hsym y x
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · simpa using (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by_contra fun hx' => (hpos x hx').ne' hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  let e := stdOrthonormalBasis ℝ V
  have hb : ∀ x, b (T x) (T x) = -b x (T (T x)) := fun x => by linarith [hT x (T x)]
  have hnonneg : ∀ x, 0 ≤ b x x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  rw [LinearMap.trace_eq_sum_inner (T ∘ₗ T) e] at h
  have h0 : ∑ i, b (T (e i)) (T (e i)) = 0 := by
    simp only [hb, Finset.sum_neg_distrib, neg_eq_zero]
    exact h
  refine e.toBasis.ext fun i => by_contra fun hne => ?_
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply] at hne
  exact (hpos _ hne).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnonneg _).1 h0 i
    (Finset.mem_univ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **Derivations are inner.**  A derivation of the structure form with values orthogonal to the
centre is the bracket with one vector. -/
theorem exists_eq_structureForm_of_derivation (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (D : E →ₗ[ℝ] E)
    (hD : ∀ a b, D (structureForm 𝓘(ℝ, E) G a b) =
      structureForm 𝓘(ℝ, E) G (D a) b + structureForm 𝓘(ℝ, E) G a (D b))
    (hperp : ∀ z ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G, ∀ a, Bc z (D a) = 0) :
    ∃ X, ∀ a, D a = structureForm 𝓘(ℝ, E) G X a := by
  set β := structureForm 𝓘(ℝ, E) G with hβ
  have hinv : ∀ d a b, Bc (β d a) b + Bc a (β d b) = 0 := structureForm_invariant 𝓘(ℝ, E) Bc hB
  have hswap : ∀ a b, β a b = -β b a := structureForm_swap 𝓘(ℝ, E) G
  have hjac : ∀ v a b, β v (β a b) = β (β v a) b + β a (β v b) := fun v a b =>
    structureForm_derivation v a b
  let ad : E →ₗ[ℝ] E →ₗ[ℝ] E := (β : E →L[ℝ] E →L[ℝ] E).toLinearMap₁₂
  have had : ∀ a c, ad a c = β a c := fun a c => rfl
  have hcomm : ∀ a b, ad (β a b) = ad a ∘ₗ ad b - ad b ∘ₗ ad a := fun a b =>
    LinearMap.ext fun c => by
      simp only [had, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hjac a b c]
      abel
  have hdef : ∀ a, LinearMap.trace ℝ E (ad a ∘ₗ ad a) = 0 → ad a = 0 := fun a h =>
    eq_zero_of_trace_mul_self (Bc.toLinearMap₁₂ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) hsym hpos (ad a)
      (fun x y => hinv a x y) h
  let Φ : E →ₗ[ℝ] Dual ℝ E := LinearMap.mk₂ ℝ (fun a b => LinearMap.trace ℝ E (ad a ∘ₗ ad b))
    (fun a a' b => by simp [LinearMap.add_comp]) (fun c a b => by simp [LinearMap.smul_comp])
    (fun a b b' => by simp [LinearMap.comp_add]) (fun c a b => by simp [LinearMap.comp_smul])
  have hΦ : ∀ a b, Φ a b = LinearMap.trace ℝ E (ad a ∘ₗ ad b) := fun a b => rfl
  have hker : ∀ a, a ∈ LinearMap.ker Φ → ad a = 0 := fun a ha =>
    hdef a (by rw [← hΦ, LinearMap.mem_ker.1 ha, LinearMap.zero_apply])
  -- the trace pairing with `D` is one of the inner ones
  let f : Dual ℝ E :=
    { toFun := fun a => LinearMap.trace ℝ E (D ∘ₗ ad a)
      map_add' := fun a b => by simp [LinearMap.comp_add]
      map_smul' := fun c a => by simp [LinearMap.comp_smul] }
  have hrange : LinearMap.range Φ = (LinearMap.ker Φ).dualAnnihilator := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      refine (Submodule.mem_dualAnnihilator _).2 fun b hb => ?_
      rw [hΦ, hker b hb]
      simp
    · have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker Φ)
      omega
  obtain ⟨X, hX⟩ : f ∈ LinearMap.range Φ := hrange ▸ (Submodule.mem_dualAnnihilator _).2
    fun a ha => by simp [f, hker a ha]
  refine ⟨X, fun a => ?_⟩
  -- the difference takes central values
  set D' : E →ₗ[ℝ] E := D - ad X with hD'
  have hD'der : ∀ b c, D' (β b c) = β (D' b) c + β b (D' c) := fun b c => by
    simp only [hD', LinearMap.sub_apply, had, hD, hjac X b c, map_sub, sub_apply]
    abel
  have htr : ∀ b, LinearMap.trace ℝ E (D' ∘ₗ ad b) = 0 := fun b => by
    rw [hD', LinearMap.sub_comp, map_sub, ← hΦ, hX]
    simp [f]
  have hbr : ad (D' a) = D' ∘ₗ ad a - ad a ∘ₗ D' := LinearMap.ext fun c => by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, had, hD'der]
    abel
  have hzero : ad (D' a) = 0 := by
    refine hker _ (LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_))
    have hcyc : LinearMap.trace ℝ E ((ad a ∘ₗ D') ∘ₗ ad b) =
        LinearMap.trace ℝ E (D' ∘ₗ ad b ∘ₗ ad a) := by
      rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    rw [hΦ, hbr, LinearMap.sub_comp, map_sub, hcyc, LinearMap.comp_assoc, ← map_sub,
      ← LinearMap.comp_sub, ← hcomm, htr, LinearMap.zero_apply]
  have hz : D' a ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G :=
    (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).2 fun c => by
      show β c (D' a) = 0
      rw [hswap, ← had, hzero, LinearMap.zero_apply, neg_zero]
  have h0 : D' a = 0 := by
    by_contra hne
    refine (hpos _ hne).ne' ?_
    nth_rw 2 [show D' a = D a - β X a from rfl]
    rw [map_sub, hperp _ hz a, zero_sub, neg_eq_zero]
    have h := hinv X (D' a) a
    rw [(Goldman.mem_centerSubmodule 𝓘(ℝ, E)).1 hz X] at h
    simpa using h
  exact sub_eq_zero.1 h0

end Goldman.CompactErgodicity
