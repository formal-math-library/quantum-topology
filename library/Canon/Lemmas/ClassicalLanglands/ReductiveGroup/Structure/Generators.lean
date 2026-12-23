/-
Simple root vectors generate a Lie algebra with a root decomposition.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Semisimple
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Simple root vectors generate

Let a Lie algebra be a weighted representation of a based root datum, the operators `e i` being
the brackets with vectors `v i`, with lines for root spaces, the line of a simple root `αᵢ`
spanned by `v i`. A positive root `α` that is not simple has value `m > 0` on some simple coroot
`αᵢ^∨`, and the `m`th power of `e i` maps the line of `sᵢ α`, a positive root of smaller height,
onto that of `α`. So the `v i` generate all positive root spaces; with their negatives and the
weight space zero they generate everything.

## Main results

* `RootPairing.Base.WeightRep.wt_root_le_lieSpan`: the positive root spaces.
* `RootPairing.Base.WeightRep.lieSpan_eq_top`: the whole Lie algebra.
* `RootPairing.Base.WeightRep.lieSpan_eq_wt_zero_sup_pos`: weight zero and the positive roots.
-/

noncomputable section

open Set

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [P.IsReduced] {k : Type*} [Field k] [CharZero k] {b : P.Base} {L : Type*} [LieRing L]
  [LieAlgebra k L] [FiniteDimensional k L] (ρ : WeightRep k b L) {v : b.support → L}

/-- Brackets with the `v i` generate every positive root space. -/
theorem wt_root_le_lieSpan (hv : ∀ i x, ρ.e i x = ⁅v i, x⁆)
    (hline : ∀ j, ∀ x ∈ ρ.wt (P.root j), x ≠ 0 → ρ.wt (P.root j) ≤ Submodule.span k {x})
    (hsimple : ∀ i : b.support, ρ.wt (P.root i) ≤ Submodule.span k {v i}) {j : ι}
    (hj : b.IsPos j) :
    ρ.wt (P.root j) ≤ (LieSubalgebra.lieSpan k L (range v)).toSubmodule := by
  generalize hN : (b.height j).natAbs = N
  induction N using Nat.strongRecOn generalizing j with
  | ind N ih =>
    by_cases hbot : ρ.wt (P.root j) = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨i, hi, hpos⟩ := hj.exists_mem_support_pos_pairingIn
    by_cases hji : j = i
    · subst hji
      exact (hsimple ⟨j, hi⟩).trans ((Submodule.span_singleton_le_iff_mem _ _).2
        (LieSubalgebra.subset_lieSpan ⟨⟨j, hi⟩, rfl⟩))
    rw [P.zero_lt_pairingIn_iff'] at hpos
    have hpair : P.pairingIn ℤ j i = P.coroot' i (P.root j) := by
      rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]
      rfl
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
    rw [hpair] at hm hpos
    set l := P.reflectionPerm i j with hl
    have hroot : P.root l = P.root j + (-(m : ℤ)) • P.root i := by
      rw [hl, root_reflectionPerm, reflection_apply, hm, neg_smul, ← sub_eq_add_neg]
    have hlpos : b.IsPos l := hj.reflectionPerm hi hji
    have hheight : (b.height l).natAbs < N := by
      have h := b.height_add_zsmul hroot
      have h1 := b.height_one_of_mem_support hi
      have h2 : 0 < b.height l := hlpos
      have h3 : (0 : ℤ) < m := hm ▸ hpos
      rw [h1, smul_eq_mul] at h
      omega
    have hne : ρ.wt (P.root l) ≠ ⊥ := by
      rw [hl, root_reflectionPerm]
      exact ρ.wt_reflection_ne_bot ⟨i, hi⟩ (ρ.exists_e_pow_eq_zero _)
        (fun x => ρ.opposite.exists_e_pow_eq_zero _ x) hbot
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hval : P.coroot' i (-P.root l) = (m : ℤ) := by
      rw [map_neg, hroot, map_add, map_zsmul, hm, P.root_coroot'_eq_pairing, P.pairing_same,
        smul_eq_mul]
      ring
    obtain ⟨p, hp⟩ := ρ.opposite.exists_e_pow_eq_zero ⟨i, hi⟩ y
    have hey : (ρ.e ⟨i, hi⟩ ^ m) y ≠ 0 := fun h0 =>
      hy0 <| ρ.opposite.eq_zero_of_f_pow_apply ⟨i, hi⟩ (μ := -P.root l)
        (by show y ∈ ρ.wt (- -P.root l); rwa [neg_neg]) hp hval h0
    have hwt : (ρ.e ⟨i, hi⟩ ^ m) y ∈ ρ.wt (P.root j) := by
      have h := ρ.e_pow_mem ⟨i, hi⟩ hy m
      rwa [hroot, neg_smul, natCast_zsmul, neg_add_cancel_right] at h
    refine (hline j _ hwt hey).trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    have hy' := ih _ hheight hlpos rfl hy
    suffices ∀ q : ℕ, (ρ.e ⟨i, hi⟩ ^ q) y ∈ LieSubalgebra.lieSpan k L (range v) from this m
    intro q
    induction q with
    | zero => simpa using hy'
    | succ q hq =>
      rw [pow_succ', Module.End.mul_apply, hv]
      exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan ⟨⟨i, hi⟩, rfl⟩) hq

variable {w : b.support → L}

/-- The weight space zero and the `v i`, `w i` generate the Lie algebra when the other weights
are roots. -/
theorem lieSpan_eq_top (hv : ∀ i x, ρ.e i x = ⁅v i, x⁆) (hw : ∀ i x, ρ.f i x = ⁅w i, x⁆)
    (hline : ∀ j, ∀ x ∈ ρ.wt (P.root j), x ≠ 0 → ρ.wt (P.root j) ≤ Submodule.span k {x})
    (hsimple : ∀ i : b.support, ρ.wt (P.root i) ≤ Submodule.span k {v i})
    (hsimple' : ∀ i : b.support, ρ.wt (-P.root i) ≤ Submodule.span k {w i})
    (hsupp : ∀ μ, μ ≠ 0 → μ ∉ range P.root → ρ.wt μ = ⊥) :
    LieSubalgebra.lieSpan k L ((ρ.wt 0 : Set L) ∪ range v ∪ range w) = ⊤ := by
  set S := LieSubalgebra.lieSpan k L ((ρ.wt 0 : Set L) ∪ range v ∪ range w) with hS
  have hvS : LieSubalgebra.lieSpan k L (range v) ≤ S :=
    LieSubalgebra.lieSpan_mono fun x hx => .inl (.inr hx)
  have hwS : LieSubalgebra.lieSpan k L (range w) ≤ S :=
    LieSubalgebra.lieSpan_mono fun x hx => .inr hx
  suffices ∀ μ, ρ.wt μ ≤ S.toSubmodule by
    rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule, eq_top_iff, ← ρ.iSup_wt]
    exact iSup_le this
  intro μ
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact fun x hx => LieSubalgebra.subset_lieSpan (.inl (.inl hx))
  by_cases hr : μ ∈ range P.root
  swap
  · rw [hsupp μ hμ hr]
    exact bot_le
  obtain ⟨j, rfl⟩ := hr
  have hneg : ∀ i, -P.root i = P.root (P.reflectionPerm i i) := fun i => by
    rw [root_reflectionPerm, reflection_apply_self]
  rcases IsPos.or_neg b j with hj | hj
  · exact fun x hx => hvS (ρ.wt_root_le_lieSpan hv hline hsimple hj hx)
  · have h := ρ.opposite.wt_root_le_lieSpan (v := w) hw (fun i x hx hx0 => by
      change x ∈ ρ.wt (-P.root i) at hx
      change ρ.wt (-P.root i) ≤ _
      rw [hneg] at hx ⊢
      exact hline _ x hx hx0) hsimple' hj
    change ρ.wt (-P.root (P.reflectionPerm j j)) ≤ _ at h
    rw [← hneg j, neg_neg] at h
    exact fun x hx => hwS (h hx)

/-- The weight space zero and the `v i` generate the weight space zero and the positive root
spaces. -/
theorem lieSpan_eq_wt_zero_sup_pos (hv : ∀ i x, ρ.e i x = ⁅v i, x⁆)
    (hline : ∀ j, ∀ x ∈ ρ.wt (P.root j), x ≠ 0 → ρ.wt (P.root j) ≤ Submodule.span k {x})
    (hsimple : ∀ i : b.support, ρ.wt (P.root i) ≤ Submodule.span k {v i})
    (hmem : ∀ i : b.support, v i ∈ ρ.wt (P.root i))
    (hlie : ∀ μ ν, ∀ x ∈ ρ.wt μ, ∀ y ∈ ρ.wt ν, ⁅x, y⁆ ∈ ρ.wt (μ + ν))
    (hsupp : ∀ μ, μ ≠ 0 → μ ∉ range P.root → ρ.wt μ = ⊥) :
    (LieSubalgebra.lieSpan k L ((ρ.wt 0 : Set L) ∪ range v)).toSubmodule =
      ρ.wt 0 ⊔ ⨆ (j) (_ : b.IsPos j), ρ.wt (P.root j) := by
  set W := ρ.wt 0 ⊔ ⨆ (j) (_ : b.IsPos j), ρ.wt (P.root j) with hW
  have h0W : ρ.wt 0 ≤ W := le_sup_left
  have hposW : ∀ j, b.IsPos j → ρ.wt (P.root j) ≤ W := fun j hj =>
    le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
  refine le_antisymm ?_ (sup_le (fun x hx => LieSubalgebra.subset_lieSpan (.inl hx))
    (iSup₂_le fun j hj x hx => LieSubalgebra.lieSpan_mono (fun y hy => .inr hy)
      (ρ.wt_root_le_lieSpan hv hline hsimple hj hx)))
  -- The degrees zero and positive are closed under addition, so they form a subalgebra.
  have hclosed : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ ∈ W := by
    have hgen : W ≤ Submodule.span k {x | x ∈ ρ.wt 0 ∨ ∃ j, b.IsPos j ∧ x ∈ ρ.wt (P.root j)} :=
      sup_le (fun x hx => Submodule.subset_span (.inl hx))
        (iSup₂_le fun j hj x hx => Submodule.subset_span (.inr ⟨j, hj, hx⟩))
    intro x hx y hy
    have hx' := hgen hx
    have hy' := hgen hy
    clear hx hy
    induction hx', hy' using Submodule.span_induction₂ with
    | mem_mem a c ha hc =>
      rcases ha with ha | ⟨i, hi, ha⟩ <;> rcases hc with hc | ⟨j, hj, hc⟩
      · exact h0W (by simpa using hlie 0 0 a ha c hc)
      · exact hposW j hj (by simpa using hlie 0 _ a ha c hc)
      · exact hposW i hi (by simpa using hlie _ 0 a ha c hc)
      · have h := hlie _ _ a ha c hc
        by_cases hz : P.root i + P.root j = 0
        · exact h0W (hz ▸ h)
        by_cases hr : P.root i + P.root j ∈ range P.root
        · obtain ⟨l, hl⟩ := hr
          exact hposW l (hi.add hj hl) (hl ▸ h)
        · rw [hsupp _ hz hr, Submodule.mem_bot] at h
          rw [h]
          exact W.zero_mem
    | zero_left c _ => simp
    | zero_right a _ => simp
    | add_left a a' c _ _ _ h h' => rw [add_lie]; exact W.add_mem h h'
    | add_right a c c' _ _ _ h h' => rw [lie_add]; exact W.add_mem h h'
    | smul_left r a c _ _ h => rw [smul_lie]; exact W.smul_mem r h
    | smul_right r a c _ _ h => rw [lie_smul]; exact W.smul_mem r h
  let K : LieSubalgebra k L := { W with lie_mem' := fun hx hy => hclosed _ hx _ hy }
  have hK : LieSubalgebra.lieSpan k L ((ρ.wt 0 : Set L) ∪ range v) ≤ K :=
    LieSubalgebra.lieSpan_le.2 fun x hx => by
      rcases hx with hx | ⟨i, rfl⟩
      exacts [h0W hx, hposW i (b.isPos_of_mem_support i.2) (hmem i)]
  exact hK

end RootPairing.Base.WeightRep
