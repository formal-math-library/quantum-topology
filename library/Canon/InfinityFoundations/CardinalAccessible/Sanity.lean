import Canon.InfinityFoundations.CardinalAccessible
import Canon.InfinityFoundations.AccessibleCategory.Sanity
import Canon.Lemmas.FurtherNotions.AccessibleNerve.AccessibleCategory
import Canon.SatakeTheory.CardinalFilteredColimits.Sanity
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Tests for accessibility relative to a cardinal

Accessible is `κ`-accessible for some regular `κ`.  The nerve of a `κ`-accessible category is
`κ`-accessible, for example sets for `ℵ₀`.  The `κ`-filtered cocompletion of a small
infinity-category is `κ`-accessible, for example `Ind_ω` of the natural numbers; so is the empty
infinity-category for every `κ`.  A `κ`-accessible infinity-category has small `κ`-filtered
colimits, so the well-ordered set of order type `κ` is not one.  Some large discrete
infinity-category is `κ`-accessible for no `κ`.
-/

namespace InfinityCat.CardinalAccessibleSanity

universe w u

open CategoryTheory Simplicial Opposite SSet InfinityCat.AccessibleCategorySanity
open SatakeTheory.CardinalFilteredColimitsSanity (hasCardinalFilteredColimits_indCategory)

noncomputable section

/-- Accessible means `κ`-accessible for some regular cardinal `κ`. -/
theorem isAccessible_iff_exists (C : SSet.{u}) :
    IsAccessible.{w} C ↔ ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular), IsCardinalAccessible κ hκ C :=
  Iff.rfl

/-- The nerve of a `κ`-accessible category is `κ`-accessible. -/
theorem isCardinalAccessible_nerve (C : Type 1) [Category.{0} C] (κ : Cardinal.{0})
    [hκ : Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ] :
    IsCardinalAccessible κ hκ.out (nerve C) :=
  let ⟨D, hD, hs, F, hF⟩ :=
    FurtherNotions.AccessibleNerve.exists_isEquivalence_indCategory_nerve C κ
  ⟨D, hD, hs, isEquivalentTo_iff.2 ⟨F, hF⟩⟩

/-- Example: sets form an `ℵ₀`-accessible infinity-category. -/
theorem isCardinalAccessible_nerve_type :
    IsCardinalAccessible Cardinal.aleph0.{0} Cardinal.isRegular_aleph0 (nerve (Type 0)) :=
  have := Cardinal.fact_isRegular_aleph0.{0}
  isCardinalAccessible_nerve (Type 0) _

/-- The `κ`-filtered cocompletion of a small infinity-category is `κ`-accessible. -/
theorem isCardinalAccessible_indCategory (D : SSet.{w + 1}) [D.Quasicategory]
    (hD : ∀ n, Small.{w} (D.obj n)) (κ : Cardinal.{w}) (hκ : κ.IsRegular) :
    IsCardinalAccessible κ hκ (indCategory D κ hκ : SSet.{w + 1}) :=
  have := quasicategory_indCategory D κ hκ
  ⟨D, inferInstance, hD, isEquivalentTo_refl _⟩

/-- Example: `Ind_ω` of the natural numbers is `ℵ₀`-accessible, and has an object that is not
representable. -/
theorem isCardinalAccessible_aleph0_indCategory_nat :
    IsCardinalAccessible.{w} Cardinal.aleph0 Cardinal.isRegular_aleph0
        (indCategory PresheafChain.N.{w} Cardinal.aleph0
          Cardinal.isRegular_aleph0 : SSet.{w + 1}) ∧
      IndCompletionSanity.pointPresheaf PresheafChain.N.{w} ∈
        (indCategory PresheafChain.N.{w} Cardinal.aleph0 Cardinal.isRegular_aleph0).obj (op ⦋0⦌) ∧
      ¬ presheaves.IsRepresentable (IndCompletionSanity.pointPresheaf PresheafChain.N.{w}) :=
  ⟨isCardinalAccessible_indCategory _ IndCompletionSanity.small_chain _ _,
    IndCompletionSanity.pointPresheaf_chain_mem,
    IndCompletionSanity.not_isRepresentable_pointPresheaf_chain⟩

/-- The empty infinity-category is `κ`-accessible for every regular `κ`. -/
theorem isCardinalAccessible_empty (κ : Cardinal.{w}) (hκ : κ.IsRegular) :
    IsCardinalAccessible κ hκ (DiscreteDiagram.sset PEmpty.{u + 1}) := by
  have := kanComplex_const PEmpty.{u + 1}
  have := kanComplex_const PEmpty.{w + 2}
  have hD : IsEmpty ((DiscreteDiagram.sset PEmpty.{w + 2}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty PEmpty)
  refine ⟨DiscreteDiagram.sset PEmpty.{w + 2}, inferInstance,
    fun _ => inferInstanceAs (Small.{w} PEmpty.{w + 2}), ?_⟩
  have := quasicategory_indCategory (DiscreteDiagram.sset PEmpty.{w + 2}) κ hκ
  exact isEquivalentTo_of_isEmpty (inferInstanceAs (IsEmpty PEmpty))
    ⟨fun x => IndCompletionSanity.not_mem_of_isEmpty_vertices hκ x.1 x.2⟩

/-- For every `κ` some set is too large to index unconnected objects of a `κ`-accessible
infinity-category. -/
theorem exists_bound_of_isCardinalAccessible (κ : Cardinal.{w}) (hκ : κ.IsRegular) :
    ∃ X : Type (w + 1), ∀ (C : SSet.{w + 1}), IsCardinalAccessible κ hκ C →
      ∀ x : X → C _⦋0⦌, ∃ a b, a ≠ b ∧ Nonempty (Edge (x a) (x b)) := by
  obtain ⟨X, hX⟩ := exists_bound.{w}
  exact ⟨X, fun C hC => hX C ⟨κ, hκ, hC⟩⟩

/-- Non-example: for some set, the discrete infinity-category on it is `κ`-accessible for no
`κ`. -/
theorem exists_not_isCardinalAccessible :
    ∃ S : Type (w + 1), (DiscreteDiagram.sset S).Quasicategory ∧
      ∀ (κ : Cardinal.{w}) (hκ : κ.IsRegular),
        ¬ IsCardinalAccessible κ hκ (DiscreteDiagram.sset S) := by
  obtain ⟨S, hS, hS'⟩ := exists_quasicategory_not_isAccessible.{w}
  exact ⟨S, hS, fun κ hκ h => hS' ⟨κ, hκ, h⟩⟩

/-- A `κ`-accessible simplicial set is a quasicategory. -/
theorem quasicategory_of_isCardinalAccessible {C : SSet.{u}} {κ : Cardinal.{w}} {hκ : κ.IsRegular}
    (h : IsCardinalAccessible κ hκ C) : C.Quasicategory :=
  quasicategory_of_isAccessible ⟨κ, hκ, h⟩

/-- A `κ`-accessible infinity-category has small `κ`-filtered colimits for that very `κ`. -/
theorem hasCardinalFilteredColimits_of_isCardinalAccessible {κ : Cardinal.{w}} {hκ : κ.IsRegular}
    {C : SSet.{w + 1}} (h : IsCardinalAccessible κ hκ C) :
    SatakeTheory.HasCardinalFilteredColimits κ C := by
  intro K hK hKf p
  have := quasicategory_of_isCardinalAccessible h
  obtain ⟨D, hD, -, he⟩ := h
  obtain ⟨F, hF⟩ := isEquivalentTo_iff.1 he
  obtain ⟨Z, a, b, i, ha, hb, hia, rfl⟩ := hF.exists_trivialFibrations
  have := quasicategory_indCategory D κ hκ
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  obtain ⟨c', hc'⟩ := (hasCardinalFilteredColimits_indCategory D hκ).1 K hK hKf ((p ≫ i) ≫ b)
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hb
  obtain ⟨c, hc, hx⟩ := exists_cocone_lift hb rfl c' _
    (congrArg (fun φ => φ.app (op ⦋0⦌) (coconeApex c')) hs)
  have hc₁ : SSet.IsColimitCocone c :=
    (isColimitCocone_sset_iff_of_trivialFibration hb hc
      (hx ▸ congrArg (fun φ => φ.app (op ⦋0⦌) (coconeApex c')) hs)).1 hc'
  obtain ⟨d, hd, hy⟩ := exists_cocone_map a c
  have e : (p ≫ i) ≫ a = p := by rw [Category.assoc, hia, Category.comp_id]
  exact e ▸ ⟨d, (isColimitCocone_sset_iff_of_trivialFibration ha hd hy).2 hc₁⟩

/-- Non-example at `κ`: the well-ordered set of order type `κ`, which is `κ`-filtered and has no
upper bound.  So the cardinal matters. -/
theorem not_isCardinalAccessible_ord {κ : Cardinal.{w}} (hκ : κ.IsRegular) :
    ¬ IsCardinalAccessible κ hκ (nerve (ULift.{w + 1} κ.ord.ToType)) := by
  intro h
  have := Fact.mk hκ
  have hs : ∀ n, Small.{w} ((nerve (ULift.{w + 1} κ.ord.ToType)).obj n) := fun n =>
    small_of_injective (f := fun σ i => (σ.obj i).down) fun σ τ h =>
      nerve.ext_of_isThin (funext fun i => ULift.ext _ _ (congrFun h i))
  obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff _).1
    (hasCardinalFilteredColimits_of_isCardinalAccessible h _ hs
      ((isCardinalFiltered_nerve_iff_bddAbove κ).2 fun S hS =>
        ⟨⟨CategoryTheory.IsCardinalFiltered.max (fun s : S => s.1.down) hS⟩, fun s hs =>
          ULift.down_le.1 (leOfHom
            (CategoryTheory.IsCardinalFiltered.toMax (fun s : S => s.1.down) hS ⟨s, hs⟩))⟩)
      (𝟙 _))
  obtain ⟨c, hc⟩ := SatakeTheory.IndCompletion.exists_gt_ord hκ b.down
  exact hc.not_ge (hb.1 ⟨nerveEquiv.symm ⟨c⟩, Equiv.apply_symm_apply _ _⟩)

end

end InfinityCat.CardinalAccessibleSanity
