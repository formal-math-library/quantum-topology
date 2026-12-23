/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Dimension
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.SimpleVertex

/-!
# The open cell of a Schubert variety

The orbit of `t^μ` under `N(k((t)))` meets the closure of the orbit of `t^μ` under arcs, `μ`
dominant, in the orbit under `N(k⟦t⟧)`.

The proof follows the chambers.  Let `w μ` be an extremal translation, `u` in `N` and in its
conjugate by `w`, and `α` a simple root in both systems.  If the part of `u` along `α` had a pole,
then the reflection of `α` would carry `u t^(w μ)` to the orbit of a vertex further than `w μ` in
the direction of the coroot of `α`, and the closure has no such vertex.  So this part is an arc,
and the reflection leads to the next chamber.

## Main results

* `RootPairing.Base.eq_zero_of_add_nsmul_mem_saturation`: extremal coweights have no neighbours
  further along a simple coroot.
* `HopfAlgebra.WeightRep.mem_unipotentGE_zero_of_mul_tpow_mem`: unipotent loops that keep `t^μ` in
  the closure are arcs.
* `HopfAlgebra.WeightRep.semiOrbit_inter_schubertUnion`: the intersection of the two orbits.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

/-- A reflected root takes the same value on the reflected coweight. -/
theorem RootPairing.root'_reflectionPerm_coreflection {ι M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (P : RootPairing ι ℤ M N) (j i : ι) (v : N) :
    P.root' (P.reflectionPerm j i) (P.coreflection j v) = P.root' i v := by
  refine (LinearMap.congr_fun (P.flip.coroot'_reflectionPerm (i := j) (j := i))
    (P.coreflection j v)).trans ?_
  change P.root' i (P.coreflection j (P.coreflection j v)) = _
  rw [RootPairing.coreflection_same]

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- If a simple root is non-negative on a Weyl conjugate of `μ`, then the saturation of `μ` has no
member further along its coroot. -/
theorem eq_zero_of_add_nsmul_mem_saturation {μ : N} {w : N ≃ₗ[ℤ] N} (hw : w ∈ b.coweightWeyl)
    {j : ι} (hj : j ∈ b.support) (h0 : 0 ≤ P.root' j (w μ)) {m : ℕ}
    (h : w μ + m • P.coroot j ∈ b.saturation μ) : m = 0 := by
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  have : IsAddTorsionFree N := .of_isTorsionFree ℤ N
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl (inv_mem hw)
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le h0
  have hinv : ∀ x, w⁻¹ (w x) = x := fun x => w.symm_apply_apply x
  have h1 : -(m • P.coroot (σ j)) ∈ b.corootCone := by
    have h1 := h _ (inv_mem hw)
    rwa [map_add, hinv, map_nsmul, ← (hσ j).1, sub_add_cancel_left] at h1
  have h2 : (c + m) • P.coroot (σ j) ∈ b.corootCone := by
    have h2 := h _ (mul_mem (inv_mem hw) (b.coreflection_mem_coweightWeyl hj))
    have he : P.coreflection j (w μ + m • P.coroot j) = w μ - (c + m) • P.coroot j := by
      rw [map_add, map_nsmul, coreflection_apply_self, coreflection_apply, hc]
      module
    change μ - w⁻¹ (P.coreflection j _) ∈ _ at h2
    rwa [he, map_sub, hinv, map_nsmul, ← (hσ j).1, sub_sub_cancel] at h2
  have h3 := b.eq_zero_of_mem_corootCone (v := (m * (c + m)) • P.coroot (σ j))
    (by rw [mul_smul]; exact nsmul_mem h2 m)
    (by rw [mul_comm, mul_smul, ← smul_neg]; exact nsmul_mem h1 _)
  have h4 := (smul_eq_zero_iff_left (P.flip.ne_zero (σ j))).1 h3
  rcases Nat.mul_eq_zero.1 h4 with h | h <;> omega

/-- The reflection of a simple root that is positive on `v` lowers the number of the positive
roots that are positive on `v`. -/
theorem ncard_coreflection_lt [Finite ι] [P.IsReduced] {j : ι} (hj : j ∈ b.support) {v : N}
    (hv : 0 < P.root' j v) :
    {i | b.IsPos i ∧ 0 < P.root' i (P.coreflection j v)}.ncard <
      {i | b.IsPos i ∧ 0 < P.root' i v}.ncard := by
  let := P.indexNeg
  rw [← Set.ncard_image_of_injective _ (P.reflectionPerm j).injective]
  refine Set.ncard_lt_ncard ⟨?_, fun h => ?_⟩
  · rintro _ ⟨i, ⟨hi, hiv⟩, rfl⟩
    have hij : i ≠ j := by
      rintro rfl
      rw [coreflection_apply, map_sub, map_smul, smul_eq_mul, root'_coroot_eq_pairing,
        pairing_same] at hiv
      omega
    refine ⟨hi.reflectionPerm hj hij, ?_⟩
    rwa [← P.root'_reflectionPerm_coreflection j, reflectionPerm_self]
  · obtain ⟨i, ⟨hi, -⟩, he⟩ := h ⟨b.isPos_of_mem_support hj, hv⟩
    refine (IsPos.neg_iff_not b j).1 ?_ (b.isPos_of_mem_support hj)
    have h1 := congrArg (P.reflectionPerm j) he
    rw [reflectionPerm_self] at h1
    rwa [indexNeg_neg, ← h1]

end RootPairing.Base

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- A representative of a reflection carries the subgroup of a coweight to that of the reflected
coweight. -/
theorem w_mul_mem_rootSubgroup [Infinite k] [D.P.IsReduced] (j : ι) {v : Y} {g : LoopGroup k H k}
    (hg : g ∈ D.rootSubgroup {i | 0 < D.P.root' i v}) :
    D.w j * g * (D.w j)⁻¹ ∈ D.rootSubgroup {i | 0 < D.P.root' i (D.P.coreflection j v)} := by
  refine (Subgroup.closure_le ((D.rootSubgroup {i | 0 < D.P.root' i (D.P.coreflection j v)}).comap
    (MulAut.conj (D.w j)).toMonoidHom)).2 ?_ hg
  rintro _ ⟨i, hi, a, rfl⟩
  obtain ⟨c, -, hc⟩ := D.exists_w_x D.exists_addMonoidHom_ne_zero j i
  change D.w j * D.x i a * (D.w j)⁻¹ ∈ D.rootSubgroup _
  rw [hc]
  refine D.x_mem_rootSubgroup ?_ _
  change 0 < D.P.root' _ _
  rwa [RootPairing.root'_reflectionPerm_coreflection]

/-- Conjugation by a representative of a reflection reflects the translations in the closure. -/
theorem w_mul_mul_tpow_mem_schubertUnion (b : D.P.Base) (j : ι) {μ y : Y} {g : LoopGroup k H k}
    (hg : g * D.tpow (ofAdd y) ∈ D.schubertUnion b μ) :
    D.w j * g * (D.w j)⁻¹ * D.tpow (ofAdd (D.P.coreflection j y)) ∈ D.schubertUnion b μ := by
  obtain ⟨ν, hν, hle, h⟩ := D.mul_mem_schubertUnion b (D.w_mem_range j) hg
  refine ⟨ν, hν, hle, ?_⟩
  convert D.mul_mem_arcCell h (inv_mem (D.w_mem_range j)) using 1
  have h1 : D.w j * D.tpow (ofAdd y) = D.tpow (ofAdd (D.P.coreflection j y)) * D.w j := D.w_tpow j y
  calc D.w j * g * (D.w j)⁻¹ * D.tpow (ofAdd (D.P.coreflection j y))
      = D.w j * g * (D.w j)⁻¹ * (D.tpow (ofAdd (D.P.coreflection j y)) * D.w j) *
          (D.w j)⁻¹ := by group
    _ = _ := by rw [← h1]; group

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ}
  (V : WeightRep D.torus n) (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι]
  [D.P.IsReduced] [Module.Finite ℤ X]

include V in
/-- The part along a simple root of a unipotent loop that keeps an extremal translation in the
closure is an arc, if the root is non-negative there. -/
theorem mem_degreeGE_of_mul_tpow_apply_mem (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) {w : Y ≃ₗ[ℤ] Y} (hw : w ∈ b.coweightWeyl) {j : ι}
    (hj : j ∈ b.support) (h0 : 0 ≤ D.P.root' j (w μ)) {u : LoopGroup k H k}
    (hu : u ∈ D.unipotentRest b j) {r : LaurentSeries k}
    (h : u * D.x j r * D.tpow (ofAdd (w μ)) ∈ D.schubertUnion b μ) : r ∈ degreeGE (k := k) 0 := by
  obtain ⟨m, -, hmem, hiff⟩ := D.exists_w_mul_mem_semiOrbit b hj
    (⟨u, hu, 1, one_mem _, (mul_one _).symm⟩ :
      u * D.x j r * D.tpow (ofAdd (w μ)) ∈ D.simpleCoset b j (w μ) r)
  refine (hiff 0 h0).2 (by_contra fun hm => ?_)
  have h1 := V.mem_saturation_of_tpow_mem b hsurj hμ (V.tpow_mem_schubertUnion b hsurj hμ hmem
    (D.mul_mem_schubertUnion b (D.w_mem_range j) h))
  have h2 := b.eq_zero_of_add_nsmul_mem_saturation hw hj h0 (m := m.natAbs) (by
    rwa [← natCast_zsmul, Int.natCast_natAbs, abs_of_neg (not_le.1 hm), neg_smul,
      ← sub_eq_add_neg])
  omega

include V in
/-- A unipotent loop that is also unipotent for the chamber of `w` and keeps the translation `w μ`
in the closure of the orbit of `μ` is an arc. -/
theorem mem_range_of_mul_tpow_apply_mem (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) {v : Y} (hv : ∀ i, b.IsPos i → 0 < D.P.root' i v)
    {w : Y ≃ₗ[ℤ] Y} (hw : w ∈ b.coweightWeyl) {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)
    (hu' : u ∈ D.rootSubgroup {i | 0 < D.P.root' i (w v)})
    (h : u * D.tpow (ofAdd (w μ)) ∈ D.schubertUnion b μ) :
    u ∈ (ArcGroup.toLoopGroup k H k).range := by
  let := D.P.indexNeg
  induction hn : {i | b.IsPos i ∧ 0 < D.P.root' i (w v)}.ncard
      using Nat.strongRecOn generalizing w u with
  | ind n ih =>
    by_cases hj : ∃ j ∈ b.support, 0 < D.P.root' j (w v)
    · obtain ⟨j, hj, hjv⟩ := hj
      have hjμ : 0 ≤ D.P.root' j (w μ) := by
        obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
        obtain ⟨i, rfl⟩ := σ.surjective j
        rw [(hσ i).2] at hjv ⊢
        refine b.root'_nonneg_of_isPos hμ (by_contra fun hi => ?_)
        have h1 := hv _ ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
        rw [RootPairing.indexNeg_neg, D.root'_opp_apply] at h1
        omega
      obtain ⟨u₁, hu₁, r, rfl⟩ := D.exists_mul_x_of_mem_loopUnipotent b hj hu
      -- the part along the simple root is an arc
      have hx : D.x j r ∈ (ArcGroup.toLoopGroup k H k).range := D.loopRoot_le_range le_rfl
        (D.x_mem_loopRoot (V.mem_degreeGE_of_mul_tpow_apply_mem b hsurj hμ hw hj hjμ hu₁ h))
      -- the rest goes to the next chamber
      obtain ⟨q, hq, hqe⟩ : ∃ q ∈ D.unipotentRest b j, u₁ * D.x j r = D.x j r * q :=
        ⟨_, D.x_unipotentRest b hj (-r) hu₁, by rw [← D.x_inv]; group⟩
      rw [hqe] at hu' h ⊢
      have hmem := ih _ (hn ▸ b.ncard_coreflection_lt hj hjv)
        (mul_mem (b.coreflection_mem_coweightWeyl hj) hw)
        (D.unipotentRest_le b j (D.w_unipotentRest b hj hq))
        (D.w_mul_mem_rootSubgroup j (by
          simpa using mul_mem (inv_mem (D.x_mem_rootSubgroup hjv r)) hu'))
        (D.w_mul_mul_tpow_mem_schubertUnion b j (by
          simpa [mul_assoc] using D.mul_mem_schubertUnion b (inv_mem hx) h)) rfl
      refine mul_mem hx ?_
      simpa [mul_assoc] using
        mul_mem (mul_mem (inv_mem (D.w_mem_range j)) hmem) (D.w_mem_range j)
    · push Not at hj
      have h1 : {i | 0 < D.P.root' i (w v)} ⊆ {i | ¬ b.IsPos i} := fun i hi hpos => by
        have h2 := b.root'_nonneg_of_isPos (x := -w v)
          (fun j hj' => by rw [map_neg]; exact neg_nonneg.2 (hj j hj')) hpos
        rw [map_neg] at h2
        have h3 : 0 < D.P.root' i (w v) := hi
        omega
      simpa using V.inv_mul_mem_range_of_mul_eq b hu (one_mem _) (one_mem _)
        (D.rootSubgroup_mono h1 hu') (show u * 1 = 1 * u by simp) 1

include V in
/-- A unipotent loop that keeps `t^μ` in the closure of its orbit under arcs is an arc. -/
theorem mem_unipotentGE_zero_of_mul_tpow_mem (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) {u : LoopGroup k H k} (hu : u ∈ D.loopUnipotent b)
    (h : u * D.tpow (ofAdd μ) ∈ D.schubertUnion b μ) : u ∈ D.unipotentGE b 0 := by
  obtain ⟨v, hv⟩ := b.exists_forall_root'_pos
  exact D.mem_unipotentGE_zero_of_mem_range b hu (V.mem_range_of_mul_tpow_apply_mem b hsurj hμ hv
    (one_mem _) hu (D.rootSubgroup_mono (S := {i | b.IsPos i}) hv hu) h)

include V in
/-- The semi-infinite orbit of `t^μ` meets the closure of the orbit under arcs in
`N(k⟦t⟧) t^μ`. -/
theorem semiOrbit_inter_schubertUnion (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) :
    D.semiOrbit b μ ∩ D.schubertUnion b μ = D.unipotentCell b μ := by
  refine Set.Subset.antisymm ?_ fun g hg => ⟨D.unipotentCell_subset_semiOrbit b μ hg,
    μ, hμ, by simp, D.unipotentCell_subset_arcCell b μ hg⟩
  rintro _ ⟨⟨u, hu, c, hc, rfl⟩, ν, hν, hle, hg⟩
  refine ⟨u, V.mem_unipotentGE_zero_of_mul_tpow_mem b hsurj hμ hu ⟨ν, hν, hle, ?_⟩, c, hc, rfl⟩
  simpa using D.mul_mem_arcCell hg (inv_mem hc)

end HopfAlgebra.WeightRep
