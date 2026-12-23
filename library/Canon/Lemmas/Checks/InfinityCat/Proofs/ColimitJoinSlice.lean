import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.FurtherNotions.ColimitSlice.Proofs

/-!
# Colimit cocones and the slice of maps out of a join

For a diagram `p : K ⟶ X` in a quasicategory the colimit cocones of `SSet.IsColimitCocone` are the
initial objects among the natural transformations from `p` to constant diagrams.  In the usual
definition a colimit of `p` is an initial object of the slice `X_{p/}`, whose `n`-simplices are the
maps `K ⋆ Δ[n] ⟶ X` that are `p` on `K` (Lurie, *Higher topos theory*, Definition 1.2.13.4).  A map
`K ⋆ Δ[0] ⟶ X` restricts to a natural transformation along the map `K × Δ[1] ⟶ K ⋆ Δ[0]` that
collapses the end `1` to the cone point, and the two definitions agree along this restriction.

## Main results

* `SSet.isColimitCocone_iff_isColimitVertex`: a vertex of the slice is initial exactly when its
  cocone is a colimit cocone.
* `SSet.isColimitCocone_iff_exists_isColimitVertex`: every colimit cocone is equivalent, over its
  apex, to the cocone of an initial vertex of the slice.
* `SSet.exists_isColimitCocone_iff_exists_isColimitVertex`: the colimits have the same apexes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial InfinityCat
open ComparisonTheorems.ColimitSlice

namespace SSet

variable {K X : SSet.{u}} {p : K ⟶ X}

/-- An isomorphism of simplicial sets reflects invertible edges. -/
theorem exists_edge_of_isIso {A B : SSet.{u}} (φ : A ⟶ B) [IsIso φ] {a b : A _⦋0⦌} {a' b' : B _⦋0⦌}
    (ha : φ.app _ a = a') (hb : φ.app _ b = b') (e : Edge a' b') (he : Nonempty e.InvStruct) :
    ∃ e' : Edge a b, Nonempty e'.InvStruct ∧ φ.app _ e'.edge = e.edge := by
  have hφ (n) (t : A.obj n) : (inv φ).app n (φ.app n t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) n) t
  have hφ' (n) (t : B.obj n) : φ.app n ((inv φ).app n t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) n) t
  subst ha hb
  exact ⟨(e.map (inv φ)).ofEq (hφ _ a) (hφ _ b), he.map fun I ↦ (I.map (inv φ)).ofEq rfl,
    hφ' _ e.edge⟩

/-- The simplices of a composite of maps of simplicial sets. -/
theorem app_app_of_comp_eq {A B : SSet.{u}} {φ : A ⟶ B} {q : B ⟶ X} {r : A ⟶ X} (h : φ ≫ q = r)
    {n : SimplexCategoryᵒᵖ} (t : A.obj n) : q.app n (φ.app n t) = r.app n t :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) t

/-- A cocone and a vertex of the slice have the same image in the alternative slice exactly when
they have the same legs and the same apex. -/
theorem coconeSpaceToAltSlice_eq_comparison_iff (c : (coconeSpace p) _⦋0⦌)
    (s : (sliceUnder p) _⦋0⦌) :
    (coconeSpaceToAltSlice p).app _ c = (comparison p).app _ s ↔
      fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder c = cylinder s ∧
        coconeApex c = (projection p).app _ s := by
  have h₁ : ((coconeSpaceToAltSlice p).app _ c).1.1 = fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder c :=
    coconeSpaceCylinder_yonedaEquiv_symm c
  have h₂ : ((coconeSpaceToAltSlice p).app _ c).1.2 = yonedaEquiv.symm (coconeApex c) :=
    (yonedaEquiv_symm_comp_snd c).trans (yonedaEquiv_symm_zero _).symm
  constructor
  · intro h
    exact ⟨h₁.symm.trans (congrArg (fun t ↦ t.1.1) h),
      yonedaEquiv.symm.injective (h₂.symm.trans (congrArg (fun t ↦ t.1.2) h))⟩
  · rintro ⟨h, h'⟩
    exact altSlice.obj_ext (h₁.trans h) (h₂.trans (congrArg yonedaEquiv.symm h'))

/-- Every vertex of the slice has exactly one cocone with the same legs and the same apex. -/
theorem existsUnique_cocone_of_sliceUnder (s : (sliceUnder p) _⦋0⦌) :
    ∃! c : (coconeSpace p) _⦋0⦌, fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder c = cylinder s ∧
      coconeApex c = (projection p).app _ s := by
  simp_rw [← coconeSpaceToAltSlice_eq_comparison_iff]
  exact ((isIso_iff_bijective _).1 inferInstance).existsUnique _

variable [Quasicategory X]

/-- A cocone is a colimit cocone exactly when its vertex of the alternative slice is strongly
initial. -/
theorem isColimitCocone_iff_coconeSpaceToAltSlice (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔ IsStronglyInitial ((coconeSpaceToAltSlice p).app _ c) := by
  rw [coconeSpaceToAltSlice_app_zero,
    ← InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
  exact ⟨isColimitCocone_of_sset, InfinityCat.IsColimitCocone.sset⟩

/-- **Colimit cocones are the initial objects of the slice.**  Let `p : K ⟶ X` be a diagram in a
quasicategory.  If a cocone `c` and a vertex `s` of the slice `X_{p/}`, which is a map
`K ⋆ Δ[0] ⟶ X`, have the same legs and the same apex, then `c` is a colimit cocone exactly when `s`
is initial. -/
theorem isColimitCocone_iff_isColimitVertex (c : (coconeSpace p) _⦋0⦌) (s : (sliceUnder p) _⦋0⦌)
    (h : fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder c = cylinder s)
    (hx : coconeApex c = (projection p).app _ s) : IsColimitCocone c ↔ IsColimitVertex s := by
  rw [isColimitCocone_iff_coconeSpaceToAltSlice, isColimitVertex_iff_comparison,
    (coconeSpaceToAltSlice_eq_comparison_iff c s).2 ⟨h, hx⟩]

/-- Every colimit cocone is equivalent, over its apex, to the cocone `d` of an initial vertex `s` of
the slice, and cocones that are equivalent to such a cocone are colimit cocones. -/
theorem isColimitCocone_iff_exists_isColimitVertex (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔ ∃ (s : (sliceUnder p) _⦋0⦌) (d : (coconeSpace p) _⦋0⦌) (e : Edge d c),
      IsColimitVertex s ∧ (fst K Δ[0] ▷ Δ[1] ≫ coconeCylinder d = cylinder s ∧
        coconeApex d = (projection p).app _ s) ∧ Nonempty e.InvStruct ∧
          (pullback.snd _ _ : coconeSpace p ⟶ X).app _ e.edge = X.σ 0 (coconeApex c) := by
  have hp {n} (t : (coconeSpace p).obj n) :=
    app_app_of_comp_eq (coconeSpaceToAltSlice_comp_proj p) t
  constructor
  · intro hc
    obtain ⟨s, hs, -, e, he, hex⟩ := (isStronglyInitial_iff_exists_isColimitVertex (hp c)).1
      ((isColimitCocone_iff_coconeSpaceToAltSlice c).1 hc)
    obtain ⟨d, hd, -⟩ := existsUnique_cocone_of_sliceUnder s
    obtain ⟨e', he', h⟩ := exists_edge_of_isIso (coconeSpaceToAltSlice p)
      ((coconeSpaceToAltSlice_eq_comparison_iff d s).2 hd) rfl e he
    refine ⟨s, d, e', hs, hd, he', ?_⟩
    rw [← hp, h]
    exact hex
  · rintro ⟨s, d, e, hs, hd, ⟨I⟩, -⟩
    have h := (isColimitCocone_iff_isColimitVertex d s hd.1 hd.2).2 hs
    rw [isColimitCocone_iff_coconeSpaceToAltSlice] at h ⊢
    exact h.of_invStruct (I.map (coconeSpaceToAltSlice p))

/-- The apexes of the colimit cocones are the apexes of the initial vertices of the slice. -/
theorem exists_isColimitCocone_iff_exists_isColimitVertex (p : K ⟶ X) (x : X _⦋0⦌) :
    (∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = x) ↔
      ∃ s : (sliceUnder p) _⦋0⦌, IsColimitVertex s ∧ (projection p).app _ s = x := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨s, d, e, hs, hd, -, he⟩ := (isColimitCocone_iff_exists_isColimitVertex c).1 hc
    refine ⟨s, hs, hd.2.symm.trans ?_⟩
    exact (e.map (pullback.snd _ _)).src_eq.symm.trans
      ((congrArg (X.δ 1) he).trans (Edge.id _).src_eq)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨c, hc, -⟩ := existsUnique_cocone_of_sliceUnder s
    exact ⟨c, (isColimitCocone_iff_isColimitVertex c s hc.1 hc.2).2 hs, hc.2⟩

end SSet
