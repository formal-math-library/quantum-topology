/-
Motions of a bordism which extend motions of its ends.
-/
import Canon.Bordism.Ends
import Canon.DefectTQFT.RTDefect.Proofs.Marks.CircleMarks
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# The ends of a bordism and motions extended from them

The points of a bordism of given depths in its collars, and the motion of a bordism which near
each end is a given motion of that end at every depth and rests deeper inside.

## Main definitions and results

* `FieldTheoryResults.RTDefect.endZone V A`: the points of the collars with depth in `A`.
* `FieldTheoryResults.RTDefect.exists_endMotion`: the extended motion.
-/

open Set Filter Function Topology BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {m : ℕ} {M N : ClosedOrientedManifold m} (V : BordismB M N)

/-- The points of the two collars whose depth is in `A`. -/
def endZone (A : Set ℝ) : Set V.carrier :=
  V.inCollar '' {p | Manifold.halfLineCoord p.1 ∈ A} ∪
    V.outCollar '' {p | Manifold.halfLineCoord p.1 ∈ A}

variable {V} {A B : Set ℝ}

/-- The depth decides membership in the incoming collar. -/
@[simp]
theorem inCollar_mem_endZone (p : EuclideanHalfSpace 1 × M.carrier) :
    V.inCollar p ∈ endZone V A ↔ Manifold.halfLineCoord p.1 ∈ A := by
  refine ⟨fun h => ?_, fun h => .inl ⟨p, h, rfl⟩⟩
  rcases h with ⟨q, hq, e⟩ | ⟨q, -, e⟩
  · rwa [V.injective_inCollar e] at hq
  · exact absurd (mem_range_self p) (disjoint_left.1 V.disjoint_range.symm ⟨q, e⟩)

/-- The depth decides membership in the outgoing collar. -/
@[simp]
theorem outCollar_mem_endZone (p : EuclideanHalfSpace 1 × N.carrier) :
    V.outCollar p ∈ endZone V A ↔ Manifold.halfLineCoord p.1 ∈ A := by
  refine ⟨fun h => ?_, fun h => .inr ⟨p, h, rfl⟩⟩
  rcases h with ⟨q, -, e⟩ | ⟨q, hq, e⟩
  · exact absurd (mem_range_self p) (disjoint_left.1 V.disjoint_range ⟨q, e⟩)
  · rwa [V.injective_outCollar e] at hq

/-- Larger sets of depths give larger zones. -/
theorem endZone_mono (h : A ⊆ B) : endZone V A ⊆ endZone V B :=
  union_subset_union (image_mono fun _ hp => h hp) (image_mono fun _ hp => h hp)

/-- The incoming collar is an open embedding. -/
theorem isOpenEmbedding_inCollar (V : BordismB M N) : IsOpenEmbedding V.inCollar :=
  .of_continuous_injective_isOpenMap V.continuous_inCollar V.injective_inCollar
    V.isLocalDiffeomorph_inCollar.isLocalHomeomorph.isOpenMap

/-- The outgoing collar is an open embedding. -/
theorem isOpenEmbedding_outCollar (V : BordismB M N) : IsOpenEmbedding V.outCollar :=
  .of_continuous_injective_isOpenMap V.continuous_outCollar V.injective_outCollar
    V.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenMap

/-- An open set of depths gives an open zone. -/
theorem isOpen_endZone (hA : IsOpen A) : IsOpen (endZone V A) :=
  ((isOpenEmbedding_inCollar V).isOpenMap _
      (hA.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst))).union
    ((isOpenEmbedding_outCollar V).isOpenMap _
      (hA.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst)))

/-- The collar points up to a given depth form a compact set. -/
theorem isCompact_halfLineCoord_le (K : Type*) [TopologicalSpace K] [CompactSpace K] (b : ℝ) :
    IsCompact {p : EuclideanHalfSpace 1 × K | Manifold.halfLineCoord p.1 ≤ b} :=
  ((isCompact_Icc (a := (0 : ℝ)) (b := b)).image Manifold.continuous_halfLineMk).prod isCompact_univ
    |>.of_isClosed_subset (isClosed_le (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const) fun p hp =>
      ⟨⟨_, ⟨Manifold.halfLineCoord_nonneg p.1, hp⟩, Manifold.halfLineMk_coord p.1⟩, mem_univ _⟩

/-- A closed bounded set of depths gives a closed zone. -/
theorem isClosed_endZone (hA : IsClosed A) {b : ℝ} (hb : A ⊆ Iic b) : IsClosed (endZone V A) := by
  refine (IsCompact.union ?_ ?_).isClosed
  · exact ((isCompact_halfLineCoord_le M.carrier b).of_isClosed_subset
      (hA.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst))
      fun p hp => hb hp).image V.continuous_inCollar
  · exact ((isCompact_halfLineCoord_le N.carrier b).of_isClosed_subset
      (hA.preimage (Manifold.continuous_halfLineCoord.comp continuous_fst))
      fun p hp => hb hp).image V.continuous_outCollar

/-- The boundary is the zone of depth zero. -/
theorem boundary_eq_endZone : (𝓡∂ (m + 1)).boundary V.carrier = endZone V {0} :=
  V.boundary_eq

/-- A motion of a compact space carried along a collar: near the foot it is the motion at every
depth, and it rests beyond twice that depth. -/
theorem exists_motion_collar {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {j : EuclideanHalfSpace 1 × X → Y} (hj : IsOpenEmbedding j)
    (a : Motion X) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Motion Y, (∀ s p, Manifold.halfLineCoord p.1 ≤ ε →
        G.toHomeomorph s (j p) = j (p.1, a.toHomeomorph s p.2)) ∧
      ∀ s, ∀ y ∉ j '' {p | Manifold.halfLineCoord p.1 ≤ 2 * ε}, G.toHomeomorph s y = y := by
  let A : I × X ≃ I × X :=
    { toFun := fun q => (q.1, a.toHomeomorph q.1 q.2)
      invFun := fun q => (q.1, (a.toHomeomorph q.1).symm q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  let Φ : I × X ≃ₜ I × X := Continuous.homeoOfEquivCompactToT2 (f := A)
    (continuous_fst.prodMk a.continuous_uncurry)
  let φ : EuclideanHalfSpace 1 → I := fun t => Set.projIcc 0 1 zero_le_one
    (2 - Manifold.halfLineCoord t / ε)
  have hφ : Continuous φ := continuous_projIcc.comp
    (continuous_const.sub (Manifold.continuous_halfLineCoord.div_const ε))
  let r : I × (EuclideanHalfSpace 1 × X) ≃ₜ I × (EuclideanHalfSpace 1 × X) :=
    { toFun := fun q => (q.1, q.2.1, (Φ (q.1 * φ q.2.1, q.2.2)).2)
      invFun := fun q => (q.1, q.2.1, (Φ.symm (q.1 * φ q.2.1, q.2.2)).2)
      left_inv := fun q => by
        show (q.1, q.2.1, ((a.toHomeomorph _).symm (a.toHomeomorph _ q.2.2))) = q
        rw [Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        show (q.1, q.2.1, (a.toHomeomorph _ ((a.toHomeomorph _).symm q.2.2))) = q
        rw [Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp Φ.continuous).comp ((continuous_fst.mul
          (hφ.comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))))
      continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp Φ.symm.continuous).comp ((continuous_fst.mul
          (hφ.comp (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))) }
  have hrest : ∀ s (p : EuclideanHalfSpace 1 × X), 2 * ε ≤ Manifold.halfLineCoord p.1 →
      r (s, p) = (s, p) := fun s p hp => by
    have h0 : φ p.1 = 0 := by
      refine projIcc_of_le_left _ ?_
      rw [sub_nonpos, le_div_iff₀ hε]
      exact hp
    show (s, p.1, a.toHomeomorph (s * φ p.1) p.2) = _
    rw [h0, mul_zero, a.zero_apply]
  obtain ⟨G, hGj, hGout⟩ := Canon.exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) r
    (isCompact_univ.prod (isCompact_halfLineCoord_le X (2 * ε))) fun q hq =>
      hrest q.1 q.2 (le_of_not_ge fun h => hq ⟨mem_univ _, h⟩)
  have hout : ∀ s, ∀ y ∉ j '' {p | Manifold.halfLineCoord p.1 ≤ 2 * ε}, G (s, y) = (s, y) :=
    fun s y hy => hGout _ (by
      rintro ⟨⟨s', p⟩, ⟨-, hp⟩, e⟩
      exact hy ⟨p, hp, congrArg Prod.snd e⟩)
  have hin : ∀ s p, G (s, j p) = (s, j (r (s, p)).2) := fun s p => hGj (s, p)
  refine ⟨motionOfIsotopy G (fun q => ?_) fun y => ?_, fun s p hp => ?_,
    fun s y hy => congrArg Prod.snd (hout s y hy)⟩
  · by_cases hq : q.2 ∈ j '' {p | Manifold.halfLineCoord p.1 ≤ 2 * ε}
    · obtain ⟨p, -, hp⟩ := hq
      rw [show q = (q.1, j p) from Prod.ext rfl hp.symm, hin]
    · exact congrArg Prod.fst (hout q.1 q.2 hq)
  · by_cases hy : y ∈ j '' {p | Manifold.halfLineCoord p.1 ≤ 2 * ε}
    · obtain ⟨p, -, rfl⟩ := hy
      rw [hin]
      show ((0 : I), j (p.1, a.toHomeomorph (0 * φ p.1) p.2)) = _
      rw [zero_mul, a.zero_apply]
    · exact hout 0 y hy
  · have h1 : φ p.1 = 1 := by
      refine projIcc_of_right_le _ ?_
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hε]
      linarith
    show (G (s, j p)).2 = _
    rw [hin]
    show j (p.1, a.toHomeomorph (s * φ p.1) p.2) = _
    rw [h1, mul_one]

/-- **Motions of the ends extend**: near each end the extended motion is the given one at every
depth, it rests beyond twice that depth, and the boundary keeps its place as a set. -/
theorem exists_endMotion (V : BordismB M N) (a : Motion M.carrier) (b : Motion N.carrier) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ G : Motion V.carrier,
      (∀ s p, Manifold.halfLineCoord p.1 ≤ ε →
        G.toHomeomorph s (V.inCollar p) = V.inCollar (p.1, a.toHomeomorph s p.2)) ∧
      (∀ s p, Manifold.halfLineCoord p.1 ≤ ε →
        G.toHomeomorph s (V.outCollar p) = V.outCollar (p.1, b.toHomeomorph s p.2)) ∧
      (∀ s x, G.toHomeomorph s x ∈ (𝓡∂ (m + 1)).boundary V.carrier ↔
        x ∈ (𝓡∂ (m + 1)).boundary V.carrier) ∧
      ∀ s, ∀ y ∉ endZone V (Iic (2 * ε)), G.toHomeomorph s y = y := by
  obtain ⟨F, hF, hFout⟩ := exists_motion_collar (isOpenEmbedding_inCollar V) a hε
  obtain ⟨G, hG, hGout⟩ := exists_motion_collar (isOpenEmbedding_outCollar V) b hε
  have hi : ∀ s p, Manifold.halfLineCoord p.1 ≤ ε →
      (F.trans G).toHomeomorph s (V.inCollar p) = V.inCollar (p.1, a.toHomeomorph s p.2) := by
    intro s p hp
    show G.toHomeomorph s (F.toHomeomorph s (V.inCollar p)) = _
    rw [hF s p hp]
    exact hGout s _ fun h => disjoint_left.1 V.disjoint_range (mem_range_self _)
      (image_subset_range _ _ h)
  have ho : ∀ s p, Manifold.halfLineCoord p.1 ≤ ε →
      (F.trans G).toHomeomorph s (V.outCollar p) = V.outCollar (p.1, b.toHomeomorph s p.2) := by
    intro s p hp
    show G.toHomeomorph s (F.toHomeomorph s (V.outCollar p)) = _
    rw [hFout s _ fun h => disjoint_left.1 V.disjoint_range.symm (mem_range_self _)
      (image_subset_range _ _ h), hG s p hp]
  have h0 : ∀ {X : Type} (p : EuclideanHalfSpace 1 × X), Manifold.halfLineCoord p.1 ∈ ({0} : Set ℝ) →
      Manifold.halfLineCoord p.1 ≤ ε := fun p hp => (le_of_eq hp).trans hε.le
  refine ⟨F.trans G, hi, ho, fun s x => ?_, fun s y hy => ?_⟩
  swap
  · show G.toHomeomorph s (F.toHomeomorph s y) = y
    rw [hFout s y fun h => hy (.inl h)]
    exact hGout s y fun h => hy (.inr h)
  rw [boundary_eq_endZone]
  constructor
  · intro hx
    rcases hx with ⟨p, hp, e⟩ | ⟨p, hp, e⟩
    · have e' : V.inCollar p = (F.trans G).toHomeomorph s
          (V.inCollar (p.1, (a.toHomeomorph s).symm p.2)) := by
        rw [hi s (p.1, (a.toHomeomorph s).symm p.2) (h0 p hp)]; simp
      exact (((F.trans G).toHomeomorph s).injective (e'.symm.trans e)) ▸
        (inCollar_mem_endZone (p.1, (a.toHomeomorph s).symm p.2)).2 hp
    · have e' : V.outCollar p = (F.trans G).toHomeomorph s
          (V.outCollar (p.1, (b.toHomeomorph s).symm p.2)) := by
        rw [ho s (p.1, (b.toHomeomorph s).symm p.2) (h0 p hp)]; simp
      exact (((F.trans G).toHomeomorph s).injective (e'.symm.trans e)) ▸
        (outCollar_mem_endZone (p.1, (b.toHomeomorph s).symm p.2)).2 hp
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [hi s p (h0 p hp)]
      exact (inCollar_mem_endZone _).2 hp
    · rw [ho s p (h0 p hp)]
      exact (outCollar_mem_endZone _).2 hp

end FieldTheoryResults.RTDefect

end
