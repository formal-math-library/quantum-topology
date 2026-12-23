import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Other.Proofs.Lemmas.Subfactor.TowerSpan
import Canon.Other.Proofs.Lemmas.Subfactor.TowerUnion
import Canon.Other.Proofs.Lemmas.Subfactor.TowerMarkov

/-!
# Bridge: a Jones tower of the other part of the library as a Jones tower of von Neumann algebras

The levels of a Jones tower of the other part of the library, inside their union and with the trace of the
union, form a Jones tower of any inclusion of factors of which the subfactor is a trace-preserving
copy.
-/

open scoped ComplexOrder

namespace Subfactor

universe u v

open Canon.FiniteVonNeumannAlgebra (tr)

/-- The levels of a Jones tower of the other part of the library have, inside the union, the algebraic
properties of a Jones tower. -/
theorem isAlgebraicJonesTower_union {M : Type u} [CStarAlgebra M]
    [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M] {P : Canon.Subfactor M}
    (T : P.JonesTower) (U : ℕ → StarSubalgebra ℂ T.Union) (e : ℕ → T.Union)
    (hU : ∀ j x, x ∈ U j ↔ ∃ X, T.toUnion j X = x) (he₀ : e 0 = 0)
    (he : ∀ n, e (n + 1) = T.toUnion (n + 2) (T.proj n)) :
    IsAlgebraicJonesTower U e T.unionTr := by
  have hlam : T.unionTr (e 1) = ((P.index.toReal⁻¹ : ℝ) : ℂ) := by
    have h := T.tr_incl_mul_proj 0 1
    rw [he, T.unionTr_toUnion]
    rwa [map_one, one_mul, Canon.FiniteVonNeumannAlgebra.tr_one, mul_one] at h
  have hlift : ∀ k (x : T.obj k), T.toUnion (k + 1) (T.incl k x) = T.toUnion k x := T.toUnion_incl
  refine ⟨fun k x hx => ?_, T.unionTr_one, fun k x _ y _ => T.unionTr_mul_comm x y,
    fun k x _ hx0 => ?_, he₀, fun k => ?_, fun k x hx => ?_, fun k => ?_, fun k x hx => ?_⟩
  · obtain ⟨X, rfl⟩ := (hU k x).1 hx
    exact (hU _ _).2 ⟨T.incl k X, hlift k X⟩
  · obtain ⟨hre, him⟩ := Complex.pos_iff.1 (T.unionTr_star_mul_self_pos x hx0)
    exact ⟨_, hre, Complex.ext rfl (by simp [← him])⟩
  · rw [he]
    exact (IsStarProjection.mk (T.isBasicConstruction k).proj_mul_self
      (T.isBasicConstruction k).proj_star).map (T.toUnion (k + 2))
  · obtain ⟨X, rfl⟩ := (hU _ _).1 hx
    obtain ⟨a, ha⟩ : ((T.sub k).condExp X : T.obj (k + 1)) ∈ Set.range (T.incl k) :=
      T.coe_sub k ▸ ((T.sub k).condExp X).2
    refine ⟨T.toUnion k a, (hU _ _).2 ⟨a, rfl⟩, fun z hz => ?_, ?_⟩
    · obtain ⟨Z, rfl⟩ := (hU _ _).1 hz
      have hZ : T.incl k Z ∈ T.sub k := by
        rw [← SetLike.mem_coe, T.coe_sub]; exact ⟨Z, rfl⟩
      rw [← hlift k a, ← hlift k Z, ← map_mul (T.toUnion (k + 1)), ← map_mul (T.toUnion (k + 1)),
        T.unionTr_toUnion, T.unionTr_toUnion,
        ha, Canon.FiniteVonNeumannAlgebra.tr_mul_comm,
        Canon.FiniteVonNeumannAlgebra.tr_mul_comm X]
      exact (T.sub k).trace_mul_condExp ⟨_, hZ⟩ X
    · rw [he, ← hlift k a, ← hlift (k + 1) X, ← hlift (k + 1) (T.incl k a), ha,
        ← map_mul, ← map_mul, ← map_mul, (T.isBasicConstruction k).proj_mul_ι_mul_proj X]
  · refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨X, rfl⟩ := (hU _ _).1 hx
      obtain ⟨Y, rfl⟩ := (hU _ _).1 hy
      refine (hU _ _).2 ⟨T.incl (k + 1) X * T.proj k * T.incl (k + 1) Y, ?_⟩
      rw [map_mul, map_mul, hlift, hlift, he]
    · obtain ⟨X, rfl⟩ := (hU _ _).1 hx
      obtain ⟨m, a, b, rfl⟩ := T.exists_sum_incl_mul_proj k X
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
        ⟨_, (hU _ _).2 ⟨a i, rfl⟩, _, (hU _ _).2 ⟨b i, rfl⟩, ?_⟩
      rw [map_mul, map_mul, hlift, hlift, he]
  · obtain ⟨X, rfl⟩ := (hU _ _).1 hx
    rw [hlam, he, ← hlift (k + 1) X, ← map_mul, T.unionTr_toUnion, T.unionTr_toUnion,
      T.tr_incl_mul_proj, T.tr_incl]

/-- If a subfactor of the other part of the library is a trace-preserving copy of an inclusion of factors
`N ⊆ M` of finite index, the levels of its Jones towers form Jones towers of `N ⊆ M`. -/
theorem exists_isJonesTower_union {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) {M' : Type v} [CStarAlgebra M']
    [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x)) (P : Canon.Subfactor M')
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) (T' : P.JonesTower) :
    ∃ (U : ℕ → StarSubalgebra ℂ T'.Union) (e' : ℕ → T'.Union),
      (∀ j x, x ∈ U j ↔ ∃ X, T'.toUnion j X = x) ∧
      (∀ n, e' (n + 1) = T'.toUnion (n + 2) (T'.proj n)) ∧
      IsJonesTower N M U e' T'.unionTr := by
  let e : ℕ → T'.Union := fun
    | 0 => 0
    | n + 1 => T'.toUnion (n + 2) (T'.proj n)
  have hU : ∀ j (x : T'.Union), x ∈ (T'.toUnion j).range ↔ ∃ X, T'.toUnion j X = x :=
    fun j x => Iff.rfl
  refine ⟨fun j => (T'.toUnion j).range, e, hU, fun n => rfl,
    isJonesTower_of_isAlgebraicJonesTower hN hM hNM hfin
      (isAlgebraicJonesTower_union T' _ e hU rfl fun n => rfl) ?_⟩
  let ι := (θ.symm.trans T'.iso₁).trans
    (StarAlgEquiv.ofInjective (T'.toUnion 1) (T'.toUnion_injective 1))
  have hι : ∀ x, (ι x : T'.Union) = T'.toUnion 1 (T'.iso₁ (θ.symm x)) := fun x => rfl
  refine ⟨ι, fun x => ?_, fun τ' hτ' x => ?_⟩
  · have h1 : T'.toUnion 1 (T'.iso₁ (θ.symm x)) ∈ (T'.toUnion 0).range ↔
        T'.iso₁ (θ.symm x) ∈ T'.sub 0 := by
      rw [hU, ← SetLike.mem_coe, T'.coe_sub]
      refine ⟨fun ⟨a, ha⟩ => ⟨a, T'.toUnion_injective 1 ?_⟩, fun ⟨a, ha⟩ => ⟨a, ?_⟩⟩
      · rw [T'.toUnion_incl, ha]
      · rw [← ha, T'.toUnion_incl]
    rw [hι, h1, T'.iso₁_mem_sub_iff, ← hP, θ.apply_symm_apply]
  · rw [hι, T'.unionTr_toUnion, T'.tr_iso₁, hθ, θ.apply_symm_apply]
    exact hτ'.eq_of_isFactor hM.1 hτ x.2 |>.symm ▸ rfl

end Subfactor
