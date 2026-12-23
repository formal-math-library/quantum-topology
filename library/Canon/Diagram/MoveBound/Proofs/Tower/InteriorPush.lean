/-
A compact manifold pushed into its interior.
-/
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Ends
import Canon.Lemmas.TopManifold.BoundaryCollar
import Mathlib.Topology.Homotopy.Basic

/-!
# A compact manifold pushed into its interior

For a compact subset `K` of the interior of a compact manifold, the manifold embeds in its interior
below a short collar: the interior goes onto an open set holding `K`, the boundary misses `K`, and
the embedding is a homotopy inverse of the inclusion of the interior.

## Main results

* `LowDimensionalTopology.Tower.exists_interiorPush_around`: the embedding.
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

/-- **A compact manifold pushed into its interior**, around a compact subset of the interior. -/
theorem exists_interiorPush_around {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [CompactSpace M]
    (hM : IsTopologicalManifold n M) {K : Set ↥(univ \ boundary n M : Set M)} (hK : IsCompact K) :
    ∃ j : C(M, ↥(univ \ boundary n M : Set M)), IsClosedEmbedding j ∧
      K ⊆ j '' (univ \ boundary n M) ∧ Disjoint K (j '' boundary n M) ∧
      (∀ U : Set M, IsOpen U → U ⊆ univ \ boundary n M → IsOpen (j '' U)) ∧
      (ContinuousMap.id M).Homotopic ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(univ \ boundary n M : Set M), M)).comp j) ∧
      (ContinuousMap.id ↥(univ \ boundary n M : Set M)).Homotopic (j.comp
        ⟨Subtype.val, continuous_subtype_val⟩) := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, hkY, hop⟩ := exists_boundaryCollar hM
  have hKY : Disjoint (Subtype.val '' K) (boundary n M) := disjoint_left.2 fun _ ⟨x, _, h⟩ hb =>
    x.2.2 (h ▸ hb)
  obtain ⟨a, ha0, ha1, haK⟩ := Manifold3.GromovThurston.exists_height_le hk hk0
    (hK.image continuous_subtype_val) hKY
  set b : ℝ := (a : ℝ) / 2 with hb
  have hb0 : 0 < b := half_pos ha0
  have hba : b < a := half_lt_self ha0
  have hb1 : b < 1 := hba.trans ha1
  -- the motion of the heights, lifting the bottom to height `b`
  let φ : C(I × I, I) := ⟨fun z => ⟨z.1 + z.2 * b * (1 - z.1),
      add_nonneg z.1.2.1 (mul_nonneg (mul_nonneg z.2.2.1 hb0.le) (sub_nonneg.2 z.1.2.2)),
      by nlinarith [mul_le_one₀ z.2.2.2 hb0.le hb1.le, z.1.2.1, z.1.2.2, z.2.2.1]⟩,
    by fun_prop⟩
  obtain ⟨G, hGk, hGout⟩ := Manifold3.GromovThurston.exists_extend_collar hk hop φ fun s =>
    Subtype.ext (by simp [φ])
  have hG0 : ∀ x, G (x, 0) = x := fun x => by
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hGk]
      exact congrArg (fun r => k (q, r)) (Subtype.ext (by simp [φ]))
    · exact hGout x hx 0
  have hpos : ∀ q t, k (q, t) ∉ boundary n M ↔ (0 : ℝ) < t := fun q t => by
    constructor
    · exact fun h => lt_of_le_of_ne t.2.1 fun e => h (by
        rw [show t = 0 from Subtype.ext e.symm, hk0]; exact q.2)
    · exact fun h hq => h.ne' (by rw [hkY q t hq]; rfl)
  -- the interior stays in the interior, and at the end everything is there
  have hstay : ∀ x s, x ∉ boundary n M ∨ s = 1 → G (x, s) ∉ boundary n M := fun x s h => by
    by_cases hx : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hGk, hpos]
      show 0 < (t : ℝ) + s * b * (1 - t)
      rcases h with h | rfl
      · exact add_pos_of_pos_of_nonneg ((hpos q t).1 h)
          (mul_nonneg (mul_nonneg s.2.1 hb0.le) (sub_nonneg.2 t.2.2))
      · simp only [Icc.coe_one, one_mul]
        nlinarith [t.2.1, t.2.2]
    · rw [hGout x hx s]
      exact fun hb => hx ⟨(⟨x, hb⟩, 0), hk0 _⟩
  let X : Set M := univ \ boundary n M
  let j : C(M, X) := ⟨fun x => ⟨G (x, 1), mem_univ _, hstay x 1 (.inr rfl)⟩, by fun_prop⟩
  have hout : ∀ x ∉ range k, (j x : M) = x := fun x hx => hGout x hx 1
  have hin : ∀ q t, (j (k (q, t)) : M) = k (q, φ (t, 1)) := fun q t => hGk q t 1
  have hφ1 : ∀ t, (φ (t, 1) : ℝ) = t + b * (1 - t) := fun t => by simp [φ]
  have hinj : Function.Injective j := fun x y h => by
    have h' : (j x : M) = j y := congrArg Subtype.val h
    by_cases hx : x ∈ range k <;> by_cases hy : y ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      obtain ⟨⟨q', t'⟩, rfl⟩ := hy
      rw [hin, hin] at h'
      obtain ⟨hq, ht⟩ := Prod.mk_inj.1 (hk.injective h')
      have ht' := congrArg Subtype.val ht
      simp only [hφ1] at ht'
      rw [hq, show t = t' from Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hb1.ne')
        (by linarith))]
    · obtain ⟨⟨q, t⟩, rfl⟩ := hx
      rw [hin, hout y hy] at h'
      exact absurd ⟨_, h'⟩ hy
    · obtain ⟨⟨q, t⟩, rfl⟩ := hy
      rw [hin, hout x hx] at h'
      exact absurd ⟨_, h'.symm⟩ hx
    · rwa [hout x hx, hout y hy] at h'
  have hj : IsClosedEmbedding j := j.continuous.isClosedEmbedding hinj
  -- the image of the interior: what lies above height `b`
  have himg : j '' X = {x : X | (x : M) ∉ k '' {p | (p.2 : ℝ) ≤ b}} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨⟨q', t'⟩, ht', he⟩
      by_cases hxk : x ∈ range k
      · obtain ⟨⟨q, t⟩, rfl⟩ := hxk
        rw [hin] at he
        have hle : (φ (t, 1) : ℝ) ≤ b := (Prod.mk_inj.1 (hk.injective he)).2 ▸ ht'
        rw [hφ1] at hle
        nlinarith [(hpos q t).1 hx.2]
      · exact hxk (hout x hxk ▸ ⟨_, he⟩)
    · intro hy
      by_cases hyk : (y : M) ∈ range k
      · obtain ⟨⟨q, t⟩, he⟩ := hyk
        have ht : b < t := not_le.1 fun h => hy ⟨(q, t), h, he⟩
        let s : I := ⟨((t : ℝ) - b) / (1 - b), div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [t.2.2])⟩
        refine ⟨k (q, s), ⟨mem_univ _, (hpos q s).2 (div_pos (by linarith) (by linarith))⟩,
          Subtype.ext ?_⟩
        rw [hin, ← he]
        refine congrArg (fun r => k (q, r)) (Subtype.ext ?_)
        rw [hφ1]
        show ((t : ℝ) - b) / (1 - b) + b * (1 - ((t : ℝ) - b) / (1 - b)) = t
        field_simp [show (1 - b : ℝ) ≠ 0 by linarith]
        ring
      · exact ⟨y, y.2, Subtype.ext (hout y hyk)⟩
  have hopen : IsOpen (j '' X) := by
    rw [himg]
    exact ((hk.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)).isOpen_compl).preimage
      continuous_subtype_val
  refine ⟨j, hj, fun x hx => ?_, disjoint_left.2 ?_, fun U hU hUX => ?_, ⟨⟨⟨fun z => G (z.2, z.1),
    by fun_prop⟩, hG0, fun _ => rfl⟩⟩, ⟨⟨⟨fun z => ⟨G (z.2.1, z.1), mem_univ _,
    hstay _ _ (.inl z.2.2.2)⟩, by fun_prop⟩, fun x => Subtype.ext (hG0 _), fun _ => rfl⟩⟩⟩
  · rw [himg]
    rintro ⟨p, hp, he⟩
    exact absurd (haK p ⟨x, hx, he.symm⟩) (not_le.2 (hp.trans_lt hba))
  · rintro _ hx ⟨y, hy, rfl⟩
    refine absurd (haK (⟨y, hy⟩, φ (0, 1)) ⟨_, hx, ?_⟩) (not_le.2 ?_)
    · rw [← hin, hk0]
    · rw [hφ1]
      simpa using hba
  · obtain ⟨V, hV, rfl⟩ := hj.isInducing.isOpen_iff.1 hU
    rw [show j '' (j ⁻¹' V) = V ∩ j '' X from subset_antisymm
      (image_subset_iff.2 fun x hx => ⟨hx, mem_image_of_mem j (hUX hx)⟩)
      (fun y ⟨hy, x, _, he⟩ => ⟨x, show j x ∈ V from he ▸ hy, he⟩)]
    exact hV.inter hopen

end LowDimensionalTopology.Tower
