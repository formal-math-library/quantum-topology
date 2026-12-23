import Canon.Lemmas.InfinityCat.AltSliceLeftFibration

/-!
# The universal property of the alternative slice

For a diagram `p : K ⟶ C` and a simplicial set `Y`, the alternative join `K ◇ Y` is the cylinder on
`K ⊗ Y` with its start collapsed to `K` and its end to `Y`.  Maps from `Y` to the alternative slice
under `p` are the maps from the alternative join to `C` that are `p` on `K` (Lurie, *Higher topos
theory*, Section 4.2.1).

## Main results

* `Checks.AltSliceJoin.cylinderEquiv`, `Checks.AltSliceJoin.cylinderEquiv_comp`: maps to the slice
  as maps out of the cylinder and the end, naturally in `Y`.
* `Checks.AltSliceJoin.exists_equiv_of_isPushout`: maps to the slice as maps out of the join.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace Checks.AltSliceJoin

variable {K C : SSet.{u}} (p : K ⟶ C)

/-- Maps to the alternative slice are pairs of a map out of the cylinder on `K ⊗ Y` and a map out of
`Y` with the prescribed ends. -/
noncomputable def cylinderEquiv (Y : SSet.{u}) :
    { G : ((K ⊗ Y) ⊗ Δ[1] ⟶ C) × (Y ⟶ C) //
      ι₀ ≫ G.1 = fst K Y ≫ p ∧ ι₁ ≫ G.1 = snd K Y ≫ G.2 } ≃ (Y ⟶ altSlice p) :=
  Equiv.ofBijective (fun G ↦ altSlice.lift G.1.1 G.1.2 G.2.1 G.2.2)
    ⟨fun _ _ h ↦ Subtype.ext (Prod.ext (altSlice.eq_of_lift_eq h).1 (altSlice.eq_of_lift_eq h).2),
      fun s ↦ by
        obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq s
        exact ⟨⟨⟨G, v⟩, h₀, h₁⟩, rfl⟩⟩

/-- Restricting a map to the alternative slice restricts both maps of the pair. -/
theorem cylinderEquiv_comp {Y' Y : SSet.{u}} (g : Y' ⟶ Y) (s : Y ⟶ altSlice p) :
    ((cylinderEquiv p Y').symm (g ≫ s)).1 =
      (((K ◁ g) ▷ Δ[1]) ≫ ((cylinderEquiv p Y).symm s).1.1,
        g ≫ ((cylinderEquiv p Y).symm s).1.2) := by
  obtain ⟨G, rfl⟩ := (cylinderEquiv p Y).surjective s
  obtain ⟨G', hG'⟩ := (cylinderEquiv p Y').surjective (g ≫ cylinderEquiv p Y G)
  have h := altSlice.eq_of_lift_eq (h₀ := G'.2.1) (h₁ := G'.2.2)
    (hG'.trans (altSlice.comp_lift g _ _ G.2.1 G.2.2))
  rw [← hG', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Prod.ext h.1 h.2

/-- Maps from `Y` to the alternative slice under `p` are the maps from the alternative join of `K`
and `Y` that are `p` on `K`; the projection to `C` is the restriction to `Y`. -/
theorem exists_equiv_of_isPushout {Y J : SSet.{u}} {a : (K ⊗ Y) ⊗ Δ[1] ⟶ J} {b : K ⨿ Y ⟶ J}
    (hJ : IsPushout (coprod.desc (ι₀ : K ⊗ Y ⟶ (K ⊗ Y) ⊗ Δ[1]) ι₁)
      (coprod.map (fst K Y) (snd K Y)) a b) :
    ∃ e : (Y ⟶ altSlice p) ≃ { k : J ⟶ C // coprod.inl ≫ b ≫ k = p },
      ∀ s, coprod.inr ≫ b ≫ (e s).1 = s ≫ altSlice.forget p := by
  have h₀ : ι₀ ≫ a = fst K Y ≫ coprod.inl ≫ b := by
    simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc] using congrArg (coprod.inl ≫ ·) hJ.w
  have h₁ : ι₁ ≫ a = snd K Y ≫ coprod.inr ≫ b := by
    simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc] using congrArg (coprod.inr ≫ ·) hJ.w
  let E : { G : ((K ⊗ Y) ⊗ Δ[1] ⟶ C) × (Y ⟶ C) //
      ι₀ ≫ G.1 = fst K Y ≫ p ∧ ι₁ ≫ G.1 = snd K Y ≫ G.2 } ≃
      { k : J ⟶ C // coprod.inl ≫ b ≫ k = p } :=
    { toFun := fun G ↦ ⟨hJ.desc G.1.1 (coprod.desc p G.1.2) (by
          ext : 1
          · simpa only [coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc] using G.2.1
          · simpa only [coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc] using G.2.2),
          by rw [hJ.inr_desc, coprod.inl_desc]⟩
      invFun := fun k ↦ ⟨(a ≫ k.1, coprod.inr ≫ b ≫ k.1), by
        rw [← Category.assoc, h₀, Category.assoc, Category.assoc, k.2], by
        rw [← Category.assoc, h₁, Category.assoc, Category.assoc]⟩
      left_inv := fun G ↦ Subtype.ext (Prod.ext (hJ.inl_desc _ _ _) (by
        change coprod.inr ≫ b ≫ hJ.desc _ _ _ = _
        rw [hJ.inr_desc, coprod.inr_desc]))
      right_inv := fun k ↦ Subtype.ext (hJ.hom_ext (hJ.inl_desc _ _ _)
        ((hJ.inr_desc _ _ _).trans (by
        ext : 1
        · rw [coprod.inl_desc, k.2]
        · rw [coprod.inr_desc]))) }
  refine ⟨(cylinderEquiv p Y).symm.trans E, fun s ↦ ?_⟩
  obtain ⟨G, rfl⟩ := (cylinderEquiv p Y).surjective s
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  change coprod.inr ≫ b ≫ hJ.desc _ _ _ = _
  rw [hJ.inr_desc, coprod.inr_desc]
  exact (altSlice.lift_forget' _ _ G.2.1 G.2.2).symm

end Checks.AltSliceJoin
