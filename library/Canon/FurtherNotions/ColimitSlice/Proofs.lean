import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.Comparison
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.JoinSlice
import Canon.Lemmas.ComparisonTheorems.ColimitSlice.Proofs.SlimEquivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LeftClasses.FiniteLegs
import Canon.Lemmas.InfinityCat.Slice
import Canon.FurtherNotions.ColimitSlice.Statements

/-!
# Colimits in the slice and in the alternative slice: the proof

The slice `C_{p/}` is isomorphic over `C` to the slim slice, and its comparison with the alternative
slice `C^{p/}` to the collapse of the slim slice.  The collapse is an equivalence, it preserves and
reflects strongly initial vertices, and every vertex of `C^{p/}` is equivalent over its cone point
to one in its image.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory InfinityCat

namespace ComparisonTheorems.ColimitSlice

variable {K C : SSet.{u}} {p : K ⟶ C}

/-- The comparison of the two slices lies over `C`. -/
theorem comparison_comp_apex (p : K ⟶ C) :
    comparison p ≫ Published3.CoconeSlice.apex p = projection p := by
  rw [← toSlim_comp_collapseMap, Category.assoc]
  exact toSlim_comp_collapseMap_comp_forget p

variable [SSet.Quasicategory C]

/-- The comparison of the two slices is an equivalence of infinity-categories. -/
theorem isEquivalence_comparison (p : K ⟶ C) : InfinityCat.IsEquivalence (comparison p) := by
  have := isIso_toSlim p
  have := quasicategory_sliceUnder p
  rw [← toSlim_comp_collapseMap]
  exact (InfinityCat.isEquivalence_of_isIso (toSlim p)).comp (isEquivalence_collapseMap p)

/-- A vertex of the slice is a colimit exactly when its vertex of the slim slice is strongly
initial. -/
theorem isColimitVertex_iff_toSlim (c : (SSet.sliceUnder p) _⦋0⦌) :
    SSet.IsColimitVertex c ↔ InfinityCat.IsStronglyInitial ((toSlim p).app _ c) := by
  have := isIso_toSlim p
  rw [isColimitVertex_iff_isStronglyInitial, InfinityCat.isStronglyInitial_app_iff_of_isIso]

/-- A vertex of the slice is a colimit exactly when its image in the alternative slice is strongly
initial. -/
theorem isColimitVertex_iff_comparison (c : (SSet.sliceUnder p) _⦋0⦌) :
    SSet.IsColimitVertex c ↔ InfinityCat.IsStronglyInitial ((comparison p).app _ c) := by
  rw [isColimitVertex_iff_toSlim, ← isStronglyInitial_collapseMap_iff, ← toSlim_comp_collapseMap]
  rfl

/-- The strongly initial vertices of the alternative slice are, up to equivalences over their cone
points, the images of the colimits. -/
theorem isStronglyInitial_iff_exists_isColimitVertex {x : C _⦋0⦌}
    {h : (InfinityCat.altSlice p) _⦋0⦌} (hx : (Published3.CoconeSlice.apex p).app _ h = x) :
    InfinityCat.IsStronglyInitial h ↔
      ∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x ∧
        ∃ e : SSet.Edge ((comparison p).app _ c) h, Nonempty e.InvStruct ∧
          (Published3.CoconeSlice.apex p).app _ e.edge = C.σ 0 x := by
  subst hx
  have := (isEquivalence_comparison p).2.1
  refine ⟨fun hh ↦ ?_, fun ⟨c, hc, _, e, ⟨I⟩, _⟩ ↦
    ((isColimitVertex_iff_comparison c).1 hc).of_invStruct I⟩
  obtain ⟨c', e, hc, he, hex⟩ := (isStronglyInitial_iff_exists_slimSlice h).1 hh
  obtain ⟨c, rfl⟩ := toSlim_app_surjective p _ c'
  have hce : (comparison p).app _ c = (slimSlice.collapseMap p).app _ ((toSlim p).app _ c) := by
    rw [← toSlim_comp_collapseMap]
    rfl
  let e' : SSet.Edge ((comparison p).app _ c) h := e.ofEq hce.symm rfl
  refine ⟨c, (isColimitVertex_iff_toSlim c).2 hc, ?_, e', SSet.isEquivalenceEdge_of_edge_eq rfl he,
    hex⟩
  rw [← comparison_comp_apex]
  exact (e'.map (Published3.CoconeSlice.apex p)).src_eq.symm.trans
    ((congrArg (C.δ 1) hex).trans (SSet.Edge.id _).src_eq)

/-- The cone points of the colimits of a diagram are those of its colimit cocones. -/
theorem exists_isColimitVertex_iff (p : K ⟶ C) (x : C _⦋0⦌) :
    (∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x) ↔
      ∃ h : K ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨h, x, hp, hx, he⟩ := altSlice.exists_eq_coconeVertexOf ((comparison p).app _ c)
    have hcx : (projection p).app _ c = x := by
      rw [← comparison_comp_apex]
      exact (congrArg ((altSlice.forget p).app _) he).trans
        (LeftClass.forget_coconeVertexOf h x hp hx)
    rw [hcx]
    exact ⟨h, hp, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2
      (he ▸ (isColimitVertex_iff_comparison c).1 hc)⟩
  · rintro ⟨h, hp, hx, hh⟩
    obtain ⟨c, hc, hcx, -⟩ := (isStronglyInitial_iff_exists_isColimitVertex
      (LeftClass.forget_coconeVertexOf h x hp hx)).1
        ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).1 ⟨hx, hh⟩)
    exact ⟨c, hc, hcx⟩

/-- **The slices under a diagram in an infinity-category are equivalent and have the same
colimits.**

Route: That the projection is a left fibration (Proposition 2.1.2.1) is `leftFibrations_apexMap`,
and that initial vertices are the strongly initial ones (Corollary 1.2.12.5) is
`isColimitVertex_iff_isStronglyInitial`.  The published proof reads the equivalence of the slices
off the categorical equivalence of the two joins (Proposition 4.2.1.2).  Here the simplices of
`C^{p/}` are moved into `C_{p/}` instead, by invertible homotopies relative to their boundaries over
`C` (`exists_lift_collapseMap`); this gives the equivalence (`isEquivalence_collapseMap`) and the
equivalences over the identity of the cone point (`exists_edge_collapseMap`). -/
theorem isEquivalence_comparison_and_isColimitVertex_iff_proved {K C : SSet.{u}}
    [SSet.Quasicategory C] (p : K ⟶ C) :
    (SSet.Quasicategory (SSet.sliceUnder p) ∧ SSet.leftFibrations (projection p)) ∧
    (InfinityCat.IsEquivalence (comparison p) ∧
      comparison p ≫ Published3.CoconeSlice.apex p = projection p) ∧
    (∀ c : (SSet.sliceUnder p) _⦋0⦌,
      SSet.IsColimitVertex c ↔ InfinityCat.IsStronglyInitial ((comparison p).app _ c)) ∧
    (∀ (x : C _⦋0⦌) (h : (InfinityCat.altSlice p) _⦋0⦌),
      (Published3.CoconeSlice.apex p).app _ h = x →
        (InfinityCat.IsStronglyInitial h ↔
          ∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x ∧
            ∃ e : SSet.Edge ((comparison p).app _ c) h, Nonempty e.InvStruct ∧
              (Published3.CoconeSlice.apex p).app _ e.edge = C.σ 0 x)) ∧
    ∀ x : C _⦋0⦌,
      (∃ c : (SSet.sliceUnder p) _⦋0⦌, SSet.IsColimitVertex c ∧ (projection p).app _ c = x) ↔
        ∃ h : K ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x :=
  ⟨⟨quasicategory_sliceUnder p, leftFibrations_apexMap p⟩,
    ⟨isEquivalence_comparison p, comparison_comp_apex p⟩, isColimitVertex_iff_comparison,
    fun _ _ ↦ isStronglyInitial_iff_exists_isColimitVertex, exists_isColimitVertex_iff p⟩

end ComparisonTheorems.ColimitSlice
