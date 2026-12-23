import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.InfinityCat.Limits.LimitInterchange

/-!
# Limits of abelian groups in spaces

Limits commute with limits, so a limit of functors that preserve finite products preserves finite
products too, if it is taken value by value.  Hence the abelian group objects in spaces, which are
the functors from the opposite of the category of lattices to spaces that preserve finite products,
have small limits, and so do the functors with values in them.

See more: Lurie, *Elliptic cohomology I*, Section 1.2.

## Main results

* `ComplementaryLemmas.exists_isFinalCone_abelianGroups`: small diagrams of abelian groups in spaces have
  limits.
* `ComplementaryLemmas.exists_isLimitCone_functors_abelianGroups`: so have small diagrams of functors to
  abelian groups in spaces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat FoundationalLemmas.SigmaInfinity

noncomputable section

namespace ComplementaryLemmas

section FiniteProducts

variable {C Y : SSet.{u}} [Quasicategory C] [Quasicategory Y] {F : C ⟶ Y}

/-- Functors that preserve finite products preserve limit cones on finite diagrams of
dimension zero. -/
theorem isFinalCone_comp_of_dimension_zero (hF : SSet.PreservesFiniteProducts F) {K : SSet.{u}}
    [K.op.Finite] [K.op.HasDimensionLT 1] {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (h₀ : ι₀ ≫ h = SSet.const x) (hh : IsFinalCone h x) : IsFinalCone (h ≫ F) (F.app _ x) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  rw [isFinalCone_iff_opCylinder h₀] at hh
  rw [isFinalCone_iff_opCylinder (by rw [reassoc_of% h₀, const_comp]), Functor.map_comp,
    ← Category.assoc]
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ _) _ _ rfl hh.1
  have e := (mapsToColimit_iff_isColimitCocone (opFunctor.map F) c).1
    (hF K.op _ c (IsColimitCocone.sset (by rw [hc, hx]; exact hh)))
  rwa [hc, hx] at e

/-- A functor preserves finite products if it preserves limit cones on finite diagrams of
dimension zero. -/
theorem preservesFiniteProducts_of_isFinalCone
    (hF : ∀ (K : SSet.{u}) [K.Finite] [K.op.HasDimensionLT 1] (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      ι₀ ≫ h = SSet.const x → IsFinalCone h x → IsFinalCone (h ≫ F) (F.app _ x)) :
    SSet.PreservesFiniteProducts F := by
  intro K' _ _ p' c' hc'
  obtain ⟨K, hK, p, h, hp⟩ := LeftExactCone.exists_opFunctor_map_eq K' p'
  subst h
  obtain rfl : opFunctor.map p = p' := by rw [hp, eqToHom_refl, Category.id_comp]
  refine LeftExactCone.mapsToColimit_opFunctor_map F K p (fun c hc => ?_) c' hc'
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isFinalCone,
    coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  exact hF K _ _ (ι₀_coneCylinder c) ((isLimitCone_iff_isFinalCone c).1 hc)

end FiniteProducts

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- The infinity-category of abelian groups in spaces. -/
abbrev abelianGroups : SSet.{u + 1} :=
  (abelianGroupObjects infinityCategoryOfSpaces.{u} : SSet.{u + 1})

/-- Diagrams of abelian groups in spaces have limits. -/
theorem exists_isFinalCone_abelianGroups {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (q : L ⟶ abelianGroups.{u}) :
    ∃ (c : L ⊗ Δ[1] ⟶ abelianGroups.{u}) (y : abelianGroups.{u} _⦋0⦌),
      ι₁ ≫ c = q ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y := by
  have hfull : IsFullInclusion (abelianGroupObjects infinityCategoryOfSpaces.{u}).ι :=
    isFullInclusion_fullSubcomplex _
  obtain ⟨h, x, h₁, h₀, hh, hv⟩ := exists_isFinalCone_evalAt
    (q ≫ (abelianGroupObjects infinityCategoryOfSpaces.{u}).ι)
    (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces hL)
  have hq : ∀ l, SSet.PreservesFiniteProducts (homOfVertex ((ι₁ ≫ h).app _ l)) := fun l => by
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff_pred _ _).1 (q.app _ l).2
  have hx : SSet.PreservesFiniteProducts (homOfVertex x) := by
    refine preservesFiniteProducts_of_isFinalCone fun K _ _ c d hc hd => ?_
    have := finite_op K
    have := isFinalCone_homOfVertex_of_evalAt h₀ hv (𝟙 _) hc (fun l => ?_)
      (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces fun n => ?_)
    · simpa only [Category.id_comp] using this
    · rw [Category.id_comp]
      exact isFinalCone_comp_of_dimension_zero (hq l) hc hd
    · infer_instance
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_lift_cone hfull
    (x := ⟨x, (vertex_mem_fullSubcomplex_iff_pred _ _).2 hx⟩) h₁ h₀
  exact ⟨g, _, hg₁, hg₀, IsFinalCone.of_isFullInclusion hfull (hg ▸ hh)⟩

/-- The infinity-category of abelian groups in spaces is one. -/
theorem quasicategory_abelianGroups : Quasicategory abelianGroups.{u} :=
  inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex
    ((ihom (nerve AbLattice.{u}ᵒᵖ)).obj infinityCategoryOfSpaces.{u})
    {v | SSet.PreservesFiniteProducts (homOfVertex v)} : SSet.{u + 1}))

/-- **Small diagrams of functors to abelian groups in spaces have limits.** -/
theorem exists_isLimitCone_functors_abelianGroups {K L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) (q : L ⟶ (ihom K).obj abelianGroups.{u}) :
    ∃ c : (coneSpace q) _⦋0⦌, SSet.IsLimitCone c := by
  have := quasicategory_abelianGroups.{u}
  obtain ⟨h, x, h₁, h₀, hh, -⟩ := exists_isFinalCone_evalAt q (exists_isFinalCone_abelianGroups hL)
  obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq h x h₀ h₁
  exact ⟨c, (isLimitCone_iff_isFinalCone c).2 (by rwa [hc, hx])⟩

end ComplementaryLemmas
