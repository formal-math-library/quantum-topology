import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Exterior powers of a direct sum

The exterior power of degree `k` of a direct sum `V × W` is spanned by the products of an exterior
power of `V` and one of `W`, of degrees with sum `k`.

## Main definitions

* `ComplementaryLemmas.BundlePowers.wedgePair i j k`: the product of `⋀ⁱ V` and `⋀ʲ W` in `⋀ᵏ (V × W)`.

## Main results

* `ComplementaryLemmas.BundlePowers.iSup_range_wedgePair`: these products span.
-/

noncomputable section

open TensorProduct Finset

namespace ComplementaryLemmas.BundlePowers

variable {R : Type*} [CommRing R] {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- The product of an element of `⋀ⁱ V` and one of `⋀ʲ W` in the exterior algebra of `V × W`. -/
def wedge (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (i j : ℕ) : ⋀[R]^i V ⊗[R] ⋀[R]^j W →ₗ[R] ExteriorAlgebra R (V × W) :=
  LinearMap.mul' R _ ∘ₗ TensorProduct.map
    ((ExteriorAlgebra.map (LinearMap.inl R V W)).toLinearMap ∘ₗ Submodule.subtype _)
    ((ExteriorAlgebra.map (LinearMap.inr R V W)).toLinearMap ∘ₗ Submodule.subtype _)

/-- The product in the exterior algebra of pure tensors. -/
theorem wedge_tmul {i j : ℕ} (a : ⋀[R]^i V) (b : ⋀[R]^j W) :
    wedge R V W i j (a ⊗ₜ b) = ExteriorAlgebra.map (LinearMap.inl R V W) a *
      ExteriorAlgebra.map (LinearMap.inr R V W) b := rfl

/-- The product of two exterior products is an exterior product. -/
theorem wedge_ιMulti {i j k : ℕ} (h : i + j = k) (v : Fin i → V) (w : Fin j → W) :
    wedge R V W i j (exteriorPower.ιMulti R i v ⊗ₜ exteriorPower.ιMulti R j w) =
      ExteriorAlgebra.ιMulti R k fun l => Fin.append (fun a => (v a, (0 : W)))
        (fun b => ((0 : V), w b)) (Fin.cast h.symm l) := by
  subst h
  rw [wedge_tmul, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    ← List.prod_append]
  have h := congrArg (List.map (ExteriorAlgebra.ι R)) (List.ofFn_fin_append
    (fun a => (v a, (0 : W))) fun b => ((0 : V), w b))
  rw [List.map_append, List.map_ofFn, List.map_ofFn, List.map_ofFn] at h
  exact congrArg List.prod h.symm

/-- Linear maps respect the degree in the exterior algebra. -/
theorem map_mem_exteriorPower {i : ℕ} (f : V →ₗ[R] W) {a : ExteriorAlgebra R V}
    (ha : a ∈ ⋀[R]^i V) : ExteriorAlgebra.map f a ∈ ⋀[R]^i W := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨v, rfl⟩ := h
    rw [ExteriorAlgebra.map_apply_ιMulti]
    exact ExteriorAlgebra.ιMulti_range R i (Set.mem_range_self _)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The products lie in the exterior power of the sum of the degrees. -/
theorem wedge_mem {i j k : ℕ} (h : i + j = k) (u : ⋀[R]^i V ⊗[R] ⋀[R]^j W) :
    wedge R V W i j u ∈ ⋀[R]^k (V × W) := by
  subst h
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul a b =>
    rw [wedge_tmul, ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul (map_mem_exteriorPower _ a.2) (map_mem_exteriorPower _ b.2)
  | add u v hu hv => rw [map_add]; exact add_mem hu hv

/-- The product of `⋀ⁱ V` and `⋀ʲ W` in `⋀ᵏ (V × W)`, for `i + j = k`; zero for other degrees. -/
def wedgePair (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (i j k : ℕ) : ⋀[R]^i V ⊗[R] ⋀[R]^j W →ₗ[R] ⋀[R]^k (V × W) :=
  if h : i + j = k then (wedge R V W i j).codRestrict _ (wedge_mem h) else 0

/-- The product of two exterior products is an exterior product. -/
theorem wedgePair_ιMulti {i j k : ℕ} (h : i + j = k) (v : Fin i → V) (w : Fin j → W) :
    wedgePair R V W i j k (exteriorPower.ιMulti R i v ⊗ₜ exteriorPower.ιMulti R j w) =
      exteriorPower.ιMulti R k fun l => Fin.append (fun a => (v a, (0 : W)))
        (fun b => ((0 : V), w b)) (Fin.cast h.symm l) := by
  rw [wedgePair, dif_pos h]
  exact Subtype.ext (wedge_ιMulti h v w)

/-- A linear condition on `⋀ⁱ V ⊗ ⋀ʲ W` that holds for exterior products holds everywhere. -/
theorem wedge_induction {i j : ℕ} {p : ⋀[R]^i V ⊗[R] ⋀[R]^j W → Prop} (h₀ : p 0)
    (hadd : ∀ u v, p u → p v → p (u + v)) (hsmul : ∀ (c : R) u, p u → p (c • u))
    (h : ∀ v w, p (exteriorPower.ιMulti R i v ⊗ₜ exteriorPower.ιMulti R j w)) (u) : p u := by
  have hi (a : ⋀[R]^i V) : a ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R i)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  have hj (b : ⋀[R]^j W) : b ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R j)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction u using TensorProduct.induction_on with
  | zero => exact h₀
  | tmul a b =>
    induction hi a using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨v, rfl⟩ := ha
      induction hj b using Submodule.span_induction with
      | mem b hb => obtain ⟨w, rfl⟩ := hb; exact h v w
      | zero => rwa [tmul_zero]
      | add b c _ _ hb hc => rw [tmul_add]; exact hadd _ _ hb hc
      | smul c b _ hb => rw [tmul_smul]; exact hsmul c _ hb
    | zero => rwa [zero_tmul]
    | add a c _ _ ha hc => rw [add_tmul]; exact hadd _ _ ha hc
    | smul c a _ ha => rw [← smul_tmul']; exact hsmul c _ ha
  | add _ _ hu hv => exact hadd _ _ hu hv

/-- **The exterior power of a direct sum is spanned by products.** -/
theorem iSup_range_wedgePair (k : ℕ) :
    ⨆ p ∈ antidiagonal k, LinearMap.range (wedgePair R V W p.1 p.2 k) = ⊤ := by
  set S := ⨆ p ∈ antidiagonal k, LinearMap.range (wedgePair R V W p.1 p.2 k) with hS
  let P := Submodule.map (ExteriorAlgebra.map (LinearMap.inl R V W)).toLinearMap
    (LinearMap.range (ExteriorAlgebra.ι R (M := V)))
  let Q := Submodule.map (ExteriorAlgebra.map (LinearMap.inr R V W)).toLinearMap
    (LinearMap.range (ExteriorAlgebra.ι R (M := W)))
  have hswap (v : V) (w : W) : ExteriorAlgebra.map (LinearMap.inl R V W) (ExteriorAlgebra.ι R v) *
      ExteriorAlgebra.map (LinearMap.inr R V W) (ExteriorAlgebra.ι R w) =
      -(ExteriorAlgebra.map (LinearMap.inr R V W) (ExteriorAlgebra.ι R w) *
        ExteriorAlgebra.map (LinearMap.inl R V W) (ExteriorAlgebra.ι R v)) := by
    simp only [ExteriorAlgebra.map_apply_ι]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hPQ : Commute P Q := by
    refine le_antisymm (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ _ ⟨_, ⟨w, rfl⟩, rfl⟩
      exact hswap v w ▸ neg_mem (Submodule.mul_mem_mul ⟨_, ⟨w, rfl⟩, rfl⟩ ⟨_, ⟨v, rfl⟩, rfl⟩)
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩ _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact neg_eq_iff_eq_neg.2 (hswap v w) ▸
        neg_mem (Submodule.mul_mem_mul ⟨_, ⟨v, rfl⟩, rfl⟩ ⟨_, ⟨w, rfl⟩, rfl⟩)
  have hsum : LinearMap.range (ExteriorAlgebra.ι R (M := V × W)) ≤ P + Q := by
    rintro _ ⟨⟨v, w⟩, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, _, ⟨_, ⟨w, rfl⟩, rfl⟩, ?_⟩
    simp [← map_add]
  have hle : ⋀[R]^k (V × W) ≤ Submodule.map (Submodule.subtype _) S := by
    refine (pow_le_pow_left' hsum k).trans ?_
    rw [hPQ.add_pow']
    refine Finset.sum_induction _ (· ≤ Submodule.map (Submodule.subtype _) S)
      (fun _ _ h h' => sup_le h h') bot_le fun p hp => ?_
    have h : P ^ p.1 * Q ^ p.2 ≤ Submodule.map (Submodule.subtype _) S := by
      simp only [P, Q, ← Submodule.map_pow]
      refine Submodule.mul_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨wedgePair R V W p.1 p.2 k (⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩),
        Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hp ⟨_, rfl⟩), ?_⟩
      rw [wedgePair, dif_pos (mem_antidiagonal.1 hp)]
      rfl
    induction Nat.choose k p.1 with
    | zero => rw [zero_nsmul]; exact bot_le
    | succ n hn => rw [succ_nsmul]; exact sup_le hn h
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := hle x.2
  exact Subtype.ext hyx ▸ hy

end ComplementaryLemmas.BundlePowers
