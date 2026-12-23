import Canon.BlobComplex.Circle.Evaluation

/-!
# The arcs of the circle as subsets

The closed intervals in the circle `ℝ/ℤ` are the arcs, each given by its first point and its length.

## Main results

* `BlobComplex.Circle.Arc.existsUnique_toSet_eq_iff`
-/

open Set UnitAddCircle

namespace BlobComplex.Circle.Arc

/-- The circle without a point is connected. -/
theorem isPreconnected_compl_singleton (x : UnitAddCircle) : IsPreconnected ({x}ᶜ : Set _) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
  change IsPreconnected e.target
  rw [← e.image_source_eq_target]
  exact (isPreconnected_Ioo (a := a) (b := a + 1)).image _ e.continuousOn

/-- **Arcs are the closed intervals in the circle.**  A subset of `ℝ/ℤ` is homeomorphic to the unit
interval exactly when it is the set of points of an arc, and then it is so of only one. -/
theorem existsUnique_toSet_eq_iff (S : Set UnitAddCircle) :
    (∃! J : Arc, J.toSet = S) ↔ Nonempty (S ≃ₜ unitInterval) := by
  constructor
  · rintro ⟨J, rfl, -⟩
    have hf : InjOn (fun t : ℝ => J.start + (t : UnitAddCircle)) (Icc 0 J.length) :=
      fun s hs t ht h => by
        rw [← offset_add (x := J.start) hs.1 (hs.2.trans_lt J.length_lt_one),
          ← offset_add (x := J.start) ht.1 (ht.2.trans_lt J.length_lt_one)]
        exact congrArg (offset J.start) h
    have hc : Continuous (hf.bijOn_image.equiv _) :=
      ((continuous_const.add (AddCircle.continuous_mk' 1)).comp
        continuous_subtype_val).subtype_mk _
    exact ⟨hc.homeoOfEquivCompactToT2.symm.trans (iccHomeoI 0 J.length J.length_pos)⟩
  · rintro ⟨h⟩
    have : CompactSpace S := h.symm.compactSpace
    have : ConnectedSpace S := h.symm.surjective.connectedSpace h.symm.continuous
    obtain ⟨p, hp⟩ : ∃ p, p ∉ S := by
      by_contra! hS
      let g : UnitAddCircle ≃ₜ unitInterval :=
        (Homeomorph.Set.univ _).symm.trans
          ((Homeomorph.setCongr (eq_univ_of_forall hS).symm).trans h)
      let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hI : IsPreconnected ({m}ᶜ : Set unitInterval) := by
        have := (isPreconnected_compl_singleton (g.symm m)).image g g.continuous.continuousOn
        rwa [image_compl_eq g.bijective, image_singleton, g.apply_symm_apply] at this
      have := hI.ordConnected.out (x := 0) (y := 1) (by simp [m, Subtype.ext_iff])
        (by simp [m, Subtype.ext_iff])
      exact this ⟨m.2.1, m.2.2⟩ rfl
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a
    have hSe : S ⊆ e.target := fun x hx hxa => hp (hxa ▸ hx)
    have hT : IsCompact (e.symm '' S) :=
      (isCompact_iff_compactSpace.2 ‹_›).image_of_continuousOn (e.continuousOn_symm.mono hSe)
    have hT' : IsConnected (e.symm '' S) :=
      (isConnected_iff_connectedSpace.2 ‹_›).image _ (e.continuousOn_symm.mono hSe)
    have hI := eq_Icc_of_connected_compact hT' hT
    generalize sInf (e.symm '' S) = c, sSup (e.symm '' S) = d at hI
    have hS : S = (fun t : ℝ => (t : UnitAddCircle)) '' Icc c d :=
      hI ▸ (e.image_symm_image_of_subset_target hSe).symm
    have hcd : c ≤ d := nonempty_Icc.1 (hI ▸ hT'.nonempty)
    have hIoo : Icc c d ⊆ Ioo a (a + 1) :=
      hI ▸ (image_mono hSe).trans e.symm_image_target_eq_source.le
    have hlt : c < d := hcd.lt_of_ne fun hcd => by
      have : Subsingleton S := by
        rw [hS, hcd, Icc_self, image_singleton]
        infer_instance
      exact zero_ne_one (h.symm.injective (Subsingleton.elim (h.symm 0) (h.symm 1)))
    have h₀ := hIoo (left_mem_Icc.2 hcd)
    have h₁ := hIoo (right_mem_Icc.2 hcd)
    let J : Arc := ⟨c, d - c, sub_pos.2 hlt, by linarith [h₀.1, h₁.2]⟩
    have hJ : J.toSet = S := by
      rw [hS, toSet]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨c + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, AddCircle.coe_add 1 c t⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        change (c : UnitAddCircle) + ((t - c : ℝ) : UnitAddCircle) = t
        rw [← AddCircle.coe_add, add_sub_cancel]
    exact ⟨J, hJ, fun J' hJ' => eq_of_toSet_eq (hJ'.trans hJ.symm)⟩

end BlobComplex.Circle.Arc
