/-
What lies above the lower balls is kept when a bump is left out.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.UpperBall
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.Parabolic
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeErase
import Canon.Knot.StateSurfaceGuts.Proofs.Model.PrimeLabels

/-!
# The part above the lower balls without a bump

A parabolic point of the ball of a bump of a prime system is on a rectangle that ends at the disc
of the bump, so it is joined across the slab to the ball beyond.  Faces outside the bump are kept.
So a coloured set above stays above when the bump is left out.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBump.keepsAbove_erase`.

This file contains auxiliary lemmas only.
-/

open Set Metric Topology TopManifold
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {S S' C : Type*} {m : ℕ}
  {D : DiscSystem P (m + 1)} {i : Fin (m + 1)}

/-- **A coloured set stays above without a bump.** -/
theorem IsBump.keepsAbove_erase (hX : IsPared P) (hM : IsTopologicalManifold 3 X)
    {slot : (Σ l, Fin (D.sides l)) ≃ S} {down : Fin (m + 1) → Bool} (hi : D.IsBump i (down i))
    (hD : D.IsPrime) (hsep : ∀ l l', D.sideBall l (down l) ≠ D.sideBall l' (!down l'))
    {e : S' → S} (slot' : (Σ l, Fin ((D.erase hM hi).sides l)) ≃ S')
    (hslot : ∀ l j, e (slot' ⟨l, j⟩) = slot ⟨i.succAbove l, j⟩) {Z : Set X}
    {col : S → C} {hue : X → C} (hK : D.KeepsAbove slot down Z col hue) :
    (D.erase hM hi).KeepsAbove slot' (fun l => down (i.succAbove l)) Z (fun x => col (e x))
      hue := by
  classical
  obtain ⟨hmem, hjoin, Φ, hΦcol, hΦhue⟩ := hK
  have hcut : (D.erase hM hi).cut = D.cut ∪ D.closedSlab i := cut_erase hM hi
  have hball : ∀ l, (D.erase hM hi).sideBall l (down (i.succAbove l)) =
      D.sideBall (i.succAbove l) (down (i.succAbove l)) := fun l =>
    hi.sideBall_erase_of_notMem hM (hsep (i.succAbove l) i)
  have hmono : ∀ x, connectedComponentIn (parabolic P ∩ D.cut) x ⊆
      connectedComponentIn (parabolic P ∩ (D.erase hM hi).cut) x := fun x =>
    connectedComponentIn_mono x (inter_subset_inter_right _ (hcut ▸ subset_union_left))
  refine ⟨fun z hz => ⟨hcut ▸ Or.inl (hmem z hz).1,
      fun l hl => (hmem z hz).2 (i.succAbove l) ?_⟩,
    fun x hx hxlow => ?_, ?_⟩
  · exact (hball l).subset hl
  · -- up the slab of the bump
    have hslab : ∀ z t, t ∈ Icc (-1 : ℝ) 1 → D.slab i (z, t) ∈ parabolic P →
        D.slab i (z, t) ∈ connectedComponentIn (parabolic P ∩ (D.erase hM hi).cut) x →
        ∃ z ∈ Z, z ∈ connectedComponentIn (parabolic P ∩ (D.erase hM hi).cut) x := by
      intro z t ht hzp hzx
      have hall : ∀ u, D.slab i (z, u) ∈ parabolic P := fun u =>
        (slab_mem_parabolic_iff i _).2 ((slab_mem_parabolic_iff i (z, t)).1 hzp :)
      obtain ⟨w, hw, hwy⟩ := hjoin (D.side i (!down i) z)
        ⟨hall _, range_side_subset_cut i _ ⟨z, rfl⟩⟩ fun l hl => hsep l i
          ((connectedComponentIn_eq hl).trans (connectedComponentIn_side i (!down i) z))
      refine ⟨w, hw, ?_⟩
      rw [connectedComponentIn_eq hzx]
      have hy : D.side i (!down i) z ∈
          connectedComponentIn (parabolic P ∩ (D.erase hM hi).cut) (D.slab i (z, t)) := by
        refine (((isPreconnected_singleton (x := z)).prod isPreconnected_Icc).image _
          (D.isOpenEmbedding_slab i).continuous.continuousOn).subset_connectedComponentIn
            ⟨(z, t), ⟨rfl, ht⟩, rfl⟩ ?_
            ⟨(z, height (!down i)), ⟨rfl, by cases down i <;> simp [height]⟩, rfl⟩
        rintro _ ⟨⟨v, u⟩, ⟨rfl, hu⟩, rfl⟩
        exact ⟨hall u, hcut ▸ Or.inr ⟨_, ⟨mem_univ _, hu⟩, rfl⟩⟩
      rw [connectedComponentIn_eq hy]
      exact hmono _ hwy
    rcases hcut.subset hx.2 with hxc | ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
    swap
    · exact hslab z t ht hx.1 (mem_connectedComponentIn hx)
    by_cases hlow : ∀ l, x ∉ connectedComponentIn D.cut (D.side l (down l) 0)
    · obtain ⟨w, hw, hwx⟩ := hjoin x ⟨hx.1, hxc⟩ hlow
      exact ⟨w, hw, hmono x hwx⟩
    obtain ⟨l, hl⟩ := not_forall_not.1 hlow
    rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
    swap
    · exact absurd ((hball l).symm.subset hl) (hxlow l)
    -- the ball of the bump
    obtain ⟨n, R, hR, hU, -⟩ := hD.exists_parabolic_rectangles hX (κ := PEmpty.{1})
      (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim)
      (fun k => k.elim) (fun k => k.elim) fun k => k.elim
    obtain ⟨r, p, rfl⟩ := mem_iUnion.1 (hU.symm.subset ⟨hx.1, hxc⟩)
    obtain ⟨-, hRsub, -, -, -, hends⟩ := hR r
    obtain ⟨L, hL, hRL⟩ := hends 0 (Or.inl rfl)
    obtain ⟨i', b', j', hj'⟩ := hL.resolve_left fun ⟨k, _⟩ => k.elim
    obtain ⟨u, hu⟩ : ∃ u, R r (0, 0) = D.side i' b' (rimPoint u) := by
      rcases hRL with h | h <;> exact ⟨_, (h 0).trans (hj' _)⟩
    have hin : R r (0, 0) ∈ connectedComponentIn (parabolic P ∩ D.cut) (R r p) :=
      (isPreconnected_range (R r).continuous).subset_connectedComponentIn ⟨p, rfl⟩ hRsub
        ⟨_, rfl⟩
    have hbump : R r (0, 0) ∈ D.sideBall l (down l) := by
      show R r (0, 0) ∈ connectedComponentIn D.cut (D.side l (down l) 0)
      rw [connectedComponentIn_eq hl]
      exact connectedComponentIn_mono _ inter_subset_right hin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hi i' b' _ (hu ▸ hbump))
    refine hslab (rimPoint u) (height (down i')) (by cases down i' <;> simp [height]) ?_ ?_
    · show D.side i' (down i') (rimPoint u) ∈ parabolic P
      rw [← hu]
      exact (connectedComponentIn_subset _ _ hin).1
    · show D.side i' (down i') (rimPoint u) ∈ _
      rw [← hu]
      exact hmono _ hin
  · -- the colours
    let Φ' : Set X → C := fun F =>
      if hF : ∃ z, z ∈ P ∩ D.cut ∧ z ∉ D.sideBall i (down i) ∧
          (D.erase hM hi).face z = F
      then Φ (D.face hF.choose) else Φ F
    have hkey : ∀ z, z ∈ P ∩ D.cut → z ∉ D.sideBall i (down i) →
        Φ' ((D.erase hM hi).face z) = Φ (D.face z) := by
      intro z hz hzB
      have hF : ∃ w, w ∈ P ∩ D.cut ∧ w ∉ D.sideBall i (down i) ∧
          (D.erase hM hi).face w = (D.erase hM hi).face z :=
        ⟨z, hz, hzB, rfl⟩
      simp only [Φ', dif_pos hF]
      obtain ⟨hw, hwB, he⟩ := hF.choose_spec
      rw [(hi.face_erase_eq_iff hM (hD.edge_eq i (down i)) hw hz hwB hzB).1 he]
    refine ⟨Φ', fun x => ?_, fun z hz => ?_⟩
    · obtain ⟨⟨l, k⟩, rfl⟩ := slot'.surjective x
      rw [IsLabelled.slotFace_slot, hslot, ← hΦcol]
      exact (hkey _ (side_mem _ (edgePoint_mem_edges D (i.succAbove l) k))
        fun h => Fin.succAbove_ne i l (congrArg Prod.fst (hi _ _ _ h))).trans
          (congrArg Φ (IsLabelled.slotFace_slot (fun a => !down a) (i.succAbove l) k).symm)
    · exact (hkey z ⟨hz.2, (hmem z hz.1).1⟩ ((hmem z hz.1).2 i)).trans (hΦhue z hz)

end SkeinStructure.Guts.DiscSystem

end
