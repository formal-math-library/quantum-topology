/-
Root vectors of positive level raise the weights of every representation.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Unipotent

/-!
# Raising operators and unipotent points

For a level `f : X → ℤ` on the characters of a torus the weights of level at least `n` give a
finite filtration of every representation.  A subspace of the Lie algebra that raises the level
generates a subgroup whose Lie algebra and whose points raise it as well: they act nilpotently and
unipotently.

## Main results

* `FDComod.act_sub_smul_mem_of_generatedIdeal`: the generated subgroup moves as the generators do.
* `FDComod.weightLevel`: the filtration.
* `FDComod.isNilpotent_of_forall_weightLevel`: operators that raise the level are nilpotent.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FDComod

section Shift

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {s : Submodule k (PointDerivation k H)} {M : FDComod k H} {W W' : Submodule k M}

/-- If a subspace of the Lie algebra maps `W` into `W' ≤ W`, a linear form on the subgroup that it
generates moves `W` only by `W'`, up to its value at `1`. -/
theorem act_sub_smul_mem_of_generatedIdeal (hle : W' ≤ W)
    (hs : ∀ ξ ∈ s, ∀ v ∈ W, M.lieAction ξ v ∈ W') (φ : H →ₗ[k] k)
    (hφ : ∀ a ∈ generatedIdeal s, φ a = 0) {v : M} (hv : v ∈ W) :
    act φ M v - φ 1 • v ∈ W' := by
  have key : ∀ ψ ∈ generatedDistributions s, ∀ w ∈ W,
      M.toRightComodule.convAction ψ w - ψ.ofConv 1 • w ∈ W' := by
    intro ψ hψ
    induction hψ using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ξ, hξ, rfl⟩ := hx
      intro w hw
      rw [ofConv_toConv, PointDerivation.toForm_one, zero_smul, sub_zero]
      exact hs ξ hξ w hw
    | algebraMap r =>
      intro w _
      rw [AlgHom.commutes, Module.algebraMap_end_apply, LinearMap.convAlgebraMap_apply]
      simp
    | add x y _ _ hx hy =>
      intro w hw
      rw [map_add, LinearMap.add_apply, ofConv_add, LinearMap.add_apply, add_smul,
        add_sub_add_comm]
      exact add_mem (hx w hw) (hy w hw)
    | mul x y _ _ hx hy =>
      intro w hw
      set u := M.toRightComodule.convAction y w - y.ofConv 1 • w
      have hu : u ∈ W' := hy w hw
      have hxu : M.toRightComodule.convAction x u ∈ W' := by
        simpa using add_mem (hx u (hle hu)) (W'.smul_mem (x.ofConv 1) hu)
      have h1 : (x * y).ofConv 1 = x.ofConv 1 * y.ofConv 1 := by
        simp [LinearMap.convMul_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      have he : M.toRightComodule.convAction (x * y) w - (x * y).ofConv 1 • w =
          M.toRightComodule.convAction x u +
            y.ofConv 1 • (M.toRightComodule.convAction x w - x.ofConv 1 • w) := by
        rw [map_mul, Module.End.mul_apply, h1, map_sub, map_smul]
        module
      exact he ▸ add_mem hxu (W'.smul_mem _ (hx w hw))
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro l hl
  have hf : coeffMap M l v - l v • (1 : H) ∈ generatedIdeal s := by
    refine (mem_generatedIdeal s).2 fun ψ hψ ↦ ?_
    have h := (Submodule.mem_dualAnnihilator l).1 hl _ (key ψ hψ v hv)
    rw [map_sub, map_smul, ← toConv_ofConv ψ, convAction_toRightComodule, apply_act,
      smul_eq_mul, mul_comm] at h
    rw [map_sub, map_smul, smul_eq_mul]
    exact h
  have h := hφ _ hf
  rw [map_sub, map_smul, smul_eq_mul] at h
  rw [map_sub, map_smul, apply_act, smul_eq_mul, mul_comm, h]

end Shift

section Level

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) (f : X → ℤ) (M : FDComod k H)

/-- The sum of the weight spaces of level at least `n`. -/
def weightLevel (n : ℤ) : Submodule k M :=
  ⨆ μ, ⨆ (_ : n ≤ f μ), weightSpace φ M μ

/-- A weight space lies in every level up to its own. -/
theorem weightSpace_le_weightLevel {μ : X} {n : ℤ} (h : n ≤ f μ) :
    weightSpace φ M μ ≤ weightLevel φ f M n :=
  le_iSup₂ (f := fun μ (_ : n ≤ f μ) ↦ weightSpace φ M μ) μ h

/-- The levels decrease. -/
theorem weightLevel_antitone {m n : ℤ} (h : m ≤ n) :
    weightLevel φ f M n ≤ weightLevel φ f M m :=
  iSup₂_le fun _ hμ ↦ weightSpace_le_weightLevel φ f M (h.trans hμ)

/-- The filtration by levels is finite. -/
theorem exists_weightLevel_eq_top_and_bot :
    ∃ (a : ℤ) (d : ℕ), weightLevel φ f M a = ⊤ ∧ weightLevel φ f M (a + d) = ⊥ := by
  obtain ⟨c, hc⟩ := ((finite_setOf_weightSpace_ne_bot φ M).image f).bddAbove
  obtain ⟨a, ha⟩ := ((finite_setOf_weightSpace_ne_bot φ M).image f).bddBelow
  refine ⟨a, (c + 1 - a).toNat, top_le_iff.1 ((iSup_weightSpace φ M).ge.trans ?_),
    eq_bot_iff.2 (iSup₂_le fun μ hμ ↦ ?_)⟩
  · refine iSup_le fun μ ↦ ?_
    by_cases h : weightSpace φ M μ = ⊥
    · rw [h]; exact bot_le
    · exact weightSpace_le_weightLevel φ f M (ha ⟨μ, h, rfl⟩)
  · by_contra h
    have := hc ⟨μ, fun hbot ↦ h hbot.le, rfl⟩
    omega

/-- An operator that raises the level is nilpotent. -/
theorem isNilpotent_of_forall_weightLevel {T : Module.End k M}
    (hT : ∀ n, ∀ v ∈ weightLevel φ f M n, T v ∈ weightLevel φ f M (n + 1)) : IsNilpotent T := by
  obtain ⟨a, d, hta, htd⟩ := exists_weightLevel_eq_top_and_bot φ f M
  have key : ∀ (j : ℕ), ∀ v ∈ weightLevel φ f M a, (T ^ j) v ∈ weightLevel φ f M (a + j) := by
    intro j
    induction j with
    | zero => intro v hv; simpa using hv
    | succ j ih =>
      intro v hv
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
      exact hT _ _ (ih v hv)
  refine ⟨d, LinearMap.ext fun v ↦ ?_⟩
  have h := key d v (hta ▸ Submodule.mem_top)
  rwa [htd, Submodule.mem_bot] at h

variable [CharZero k] [Module.Free ℤ X]

/-- A vector of weight `α` maps level `n` to level `n + 1` if `α` adds at least one to every
level. -/
theorem lieAction_mem_weightLevel {α : X} (hα : ∀ μ, f μ + 1 ≤ f (μ + α))
    {ξ : PointDerivation k H} (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l α • ξ) {n : ℤ} {v : M}
    (hv : v ∈ weightLevel φ f M n) : M.lieAction ξ v ∈ weightLevel φ f M (n + 1) := by
  refine (iSup₂_le fun μ hμ w hw ↦ ?_ : weightLevel φ f M n ≤
    (weightLevel φ f M (n + 1)).comap (M.lieAction ξ)) hv
  refine weightSpace_le_weightLevel φ f M (μ := μ + α) (by have := hα μ; omega)
    (M.mem_weightSpace_of_forall_torusLie fun l ↦ ?_)
  have h : M.lieAction ⁅torusLie φ l, ξ⁆ w = M.lieAction (torusLie φ l) (M.lieAction ξ w) -
      M.lieAction ξ (M.lieAction (torusLie φ l) w) := by
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply]
  rw [hξ, map_smul, LinearMap.smul_apply, M.lieAction_torusLie_of_mem hw, map_smul] at h
  rw [map_add, add_smul, h]
  abel

omit [CharZero k] [Module.Free ℤ X] in
/-- The Lie algebra of the torus keeps the levels. -/
theorem lieAction_torusLie_mem_weightLevel (l : X →+ k) {n : ℤ} {v : M}
    (hv : v ∈ weightLevel φ f M n) : M.lieAction (torusLie φ l) v ∈ weightLevel φ f M n :=
  (iSup₂_le fun μ hμ w hw ↦ (weightSpace_le_weightLevel φ f M hμ)
      (by rw [M.lieAction_torusLie_of_mem hw]; exact Submodule.smul_mem _ _ hw) :
    weightLevel φ f M n ≤ (weightLevel φ f M n).comap (M.lieAction (torusLie φ l))) hv

end Level

end FDComod

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- An element of the Lie algebra that acts as zero on all representations is zero. -/
theorem eq_zero_of_forall_lieAction_eq_zero {ξ : PointDerivation k H}
    (h : ∀ M : FDComod k H, M.lieAction ξ = 0) : ξ = 0 := by
  refine PointDerivation.ext fun a ↦ ?_
  obtain ⟨M, ha⟩ := FDComod.exists_mem_coeffSpan (k := k) a
  rw [map_zero, LinearMap.zero_apply]
  refine Submodule.iSup_induction _ (motive := fun b ↦ PointDerivation.toForm k H ξ b = 0) ha ?_
    (map_zero _) fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero]
  rintro η _ ⟨v, rfl⟩
  rw [← FDComod.apply_act, ← FDComod.lieAction_apply, h M, LinearMap.zero_apply, map_zero]

variable {X : Type w} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} [CharZero k]
  [Module.Free ℤ X]

omit [CharZero k] [Module.Free ℤ X] in
/-- If a torus vector plus a raising vector acts nilpotently on every representation, the torus
vector is zero. -/
theorem torusLie_eq_zero_of_isNilpotent (f : X → ℤ) {l : X →+ k} {u : PointDerivation k H}
    (hu : ∀ (M : FDComod k H) (n : ℤ), ∀ v ∈ FDComod.weightLevel φ f M n,
      M.lieAction u v ∈ FDComod.weightLevel φ f M (n + 1))
    (hnil : ∀ M : FDComod k H, IsNilpotent (M.lieAction (torusLie φ l + u))) :
    torusLie φ l = 0 := by
  refine eq_zero_of_forall_lieAction_eq_zero fun M ↦ ?_
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← FDComod.iSup_weightSpace φ M]
  refine iSup_le fun μ v hv ↦ ?_
  rw [LinearMap.mem_ker, M.lieAction_torusLie_of_mem hv]
  by_cases hv0 : v = 0
  · rw [hv0, smul_zero]
  set T := M.lieAction (torusLie φ l + u) with hT
  have hTapply : ∀ w, T w = M.lieAction (torusLie φ l) w + M.lieAction u w := fun w ↦ by
    rw [hT, map_add, LinearMap.add_apply]
  have hlev : v ∈ FDComod.weightLevel φ f M (f μ) :=
    FDComod.weightSpace_le_weightLevel φ f M le_rfl hv
  have key : ∀ j : ℕ, (T ^ j) v - l μ ^ j • v ∈ FDComod.weightLevel φ f M (f μ + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : T ((T ^ j) v - l μ ^ j • v) ∈ FDComod.weightLevel φ f M (f μ + 1) := by
        rw [hTapply]
        exact add_mem (FDComod.lieAction_torusLie_mem_weightLevel φ f M l ih)
          (FDComod.weightLevel_antitone φ f M (by omega) (hu M _ _ ih))
      have h2 : T v - l μ • v ∈ FDComod.weightLevel φ f M (f μ + 1) := by
        rw [hTapply, M.lieAction_torusLie_of_mem hv, add_sub_cancel_left]
        exact hu M _ v hlev
      have he : (T ^ (j + 1)) v - l μ ^ (j + 1) • v =
          T ((T ^ j) v - l μ ^ j • v) + l μ ^ j • (T v - l μ • v) := by
        rw [pow_succ', Module.End.mul_apply, pow_succ, map_sub, map_smul]
        module
      rw [he]
      exact add_mem h1 (Submodule.smul_mem _ _ h2)
  obtain ⟨N, hN⟩ := hnil M
  have hN' := key N
  rw [hN, LinearMap.zero_apply, zero_sub, neg_mem_iff] at hN'
  have hle : FDComod.weightLevel φ f M (f μ + 1) ≤
      ⨆ (ψ : X) (_ : ψ ≠ μ), FDComod.weightSpace φ M ψ :=
    iSup₂_le fun ψ hψ ↦ le_iSup₂ (f := fun ψ (_ : ψ ≠ μ) ↦ FDComod.weightSpace φ M ψ) ψ
      fun h ↦ by rw [h] at hψ; omega
  have h0 := (Submodule.disjoint_def.1 (FDComod.iSupIndep_weightSpace φ M μ)) _
    (Submodule.smul_mem _ _ hv) (hle hN')
  rw [(pow_eq_zero_iff'.1 ((smul_eq_zero.1 h0).resolve_right hv0)).1, zero_smul]

end HopfAlgebra
