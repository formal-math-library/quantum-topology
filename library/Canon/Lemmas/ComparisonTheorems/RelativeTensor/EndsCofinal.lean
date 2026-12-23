import Canon.Lemmas.InfinityCat.CofinalFinal
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.FurtherNotions.GluedExcision.Ends

/-!
# The disc-like subsets that contain both ends are cofinal in those below them

A disc-like open subset of `[-1, 1]` lies in one that contains both ends exactly when it does not
contain the open interval `(-1, 1)`.  The subsets that contain both ends are cofinal in the
partially ordered set of those that lie in them, but not in that of all disc-like open subsets.

* `ComparisonTheorems.RelativeTensor.exists_containsEnds_iff`
* `ComparisonTheorems.RelativeTensor.isCofinal_containsEnds`
* `ComparisonTheorems.RelativeTensor.not_isCofinal_containsEnds`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set FactorizationHomology IntervalOp
  FurtherNotions.GluedExcision

namespace ComparisonTheorems.RelativeTensor

/-- A disc-like subset that contains both ends does not contain `(-1, 1)`. -/
theorem not_Ioo_subset_of_mem {U : Set ℝ} (hU : IsDiscLike (Icc (-1) 1) U) (h : (-1 : ℝ) ∈ U)
    (h' : (1 : ℝ) ∈ U) : ¬ Ioo (-1 : ℝ) 1 ⊆ U := fun hs => by
  have e : U = Icc (-1) 1 := hU.subset.antisymm fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h₁
    · exact h
    rcases hx.2.eq_or_lt with rfl | h₂
    exacts [h', hs ⟨h₁, h₂⟩]
  subst e
  exact (hU.isBasic_of_isPreconnected ⟨-1, h⟩ isPreconnected_Icc).2.2.2.2 isCompact_Icc

/-- A disc-like subset lies in one that contains both ends exactly when it does not contain
`(-1, 1)`. -/
theorem exists_containsEnds_iff {U : Disc.{u} (Icc (-1 : ℝ) 1)} :
    (∃ E, Disc.containsEnds E ∧ Nonempty (U ⟶ E)) ↔ ¬ Ioo (-1 : ℝ) 1 ⊆ U.down.1 := by
  refine ⟨fun ⟨E, hE, ⟨a⟩⟩ hU => not_Ioo_subset_of_mem E.down.2 hE.1 hE.2 (hU.trans a.down.down),
    fun hU => ?_⟩
  obtain ⟨x, hx, hxU⟩ := not_subset.1 hU
  refine ⟨⟨⟨_, isDiscLike_Ico_union_Ioc hx.1 le_rfl hx.2⟩⟩, ⟨.inl ⟨le_rfl, hx.1⟩,
    .inr ⟨hx.2, le_rfl⟩⟩, ⟨⟨⟨fun y hy => ?_⟩⟩⟩⟩
  have h := U.down.2.subset hy
  rcases lt_trichotomy y x with h' | rfl | h'
  exacts [.inl ⟨h.1, h'⟩, absurd hy hxU, .inr ⟨h', h.2⟩]

/-- The disc-like subsets that lie in one that contains both ends. -/
abbrev BelowSet : Type (u + 1) :=
  {U : DiscLikeSet.{u} // ∃ E : EndsSet.{u}, U ≤ E.1}

/-- The inclusion of the disc-like subsets that contain both ends is monotone. -/
theorem monotone_toBelow : Monotone fun U : EndsSet.{u} => (⟨U.1, U, le_rfl⟩ : BelowSet.{u}) :=
  fun _ _ h => h

/-- The disc-like subsets that contain both ends are cofinal in those that lie in one of them. -/
theorem isLeftCofinal_toBelow :
    InfinityCat.IsLeftCofinal (nerveMap monotone_toBelow.{u}.functor) := by
  refine isLeftCofinal_nerveMap_of_zigzag _ fun b => ?_
  obtain ⟨E, hE⟩ := b.2
  exact ⟨fun a => ⟨⟨⟨⟨_, isDiscLike_inter a.1.1.down.2 E.1.down.2⟩⟩, ⟨a.1.2.1, E.2.1⟩,
      ⟨a.1.2.2, E.2.2⟩⟩, subset_inter a.2 hE⟩, ⟨E, hE⟩, fun _ _ h => inter_subset_inter_left _ h,
    Or.inr fun _ => ⟨inter_subset_left, inter_subset_right⟩⟩

/-- The property of a disc-like subset to lie in one that contains both ends. -/
abbrev Below : ObjectProperty (Disc.{u} (Icc (-1 : ℝ) 1)) :=
  fun U => ∃ E, Disc.containsEnds E ∧ Nonempty (U ⟶ E)

/-- The chains of disc-like subsets that lie in one that contains both ends, in either form. -/
def belowChains : nerve BelowSet.{u} ≅ nerve Below.{u}.FullSubcategory where
  hom :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (⟨V.1, V.2.choose.1, V.2.choose.2, ⟨⟨⟨V.2.choose_spec⟩⟩⟩⟩ :
            Below.{u}.FullSubcategory)
          map := fun {V V'} a => ObjectProperty.homMk ⟨⟨(leOfHom a : V ≤ V')⟩⟩ }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (⟨V.obj, ⟨V.property.choose, V.property.choose_spec.1⟩,
            V.property.choose_spec.2.some.down.down⟩ : BelowSet.{u})
          map := fun a => homOfLE a.hom.down.down }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The disc-like subsets that contain both ends are cofinal in those that lie in them.** -/
theorem isCofinal_containsEnds : ∃ h : Disc.containsEnds.{u} ≤ Below,
    InfinityCat.IsCofinal (nerveMap (ObjectProperty.ιOfLE h)) := by
  have h : Disc.containsEnds.{u} ≤ Below := fun U hU => ⟨U, hU, ⟨𝟙 U⟩⟩
  have e : endsChains.hom ≫ nerveMap monotone_toBelow.functor ≫ belowChains.hom =
      nerveMap (ObjectProperty.ιOfLE h) := rfl
  exact ⟨h, e ▸ (InfinityCat.isCofinal_iso_comp_iff endsChains _).2
    (InfinityCat.IsCofinal.comp_iso isLeftCofinal_toBelow belowChains)⟩

/-- The disc-like subsets that contain both ends are not cofinal in all disc-like subsets, as none
of them contains `(-1, 1)`. -/
theorem not_isCofinal_containsEnds :
    ¬ InfinityCat.IsCofinal (nerveMap Disc.containsEnds.{u}.ι) := fun h => by
  have := InfinityCat.final_of_isCofinal_nerveMap.{u, u + 1} Disc.containsEnds.{u}.ι h
  obtain ⟨a⟩ := (this.out ⟨⟨Ioo (-1) 1, (isBasic_Icc_iff.2
    (.inr (.inl ⟨-1, 1, by norm_num⟩))).isDiscLike⟩⟩).is_nonempty
  exact not_Ioo_subset_of_mem a.right.obj.down.2 a.right.2.1 a.right.2.2 a.hom.down.down

end ComparisonTheorems.RelativeTensor
