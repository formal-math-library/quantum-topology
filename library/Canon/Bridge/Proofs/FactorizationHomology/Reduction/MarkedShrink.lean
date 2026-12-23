/-
Shrinks of disjoint unions of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveredSurface

/-!
# Shrinks of unions of marked planes

The shrink of a plane onto an open square fixes the origin, so it shrinks unions of planes some
of which are marked at their origins.

* `FactorizationHomology.Bridge.MarkedCover`: a cover by planes whose origins hold the marks.
* `FactorizationHomology.Bridge.markedShrinkSystem`: enough shrinks over every marked surface.
-/

universe v u w

open CategoryTheory Set TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

open Surface CoveredSurface

theorem squareIsotopy_origin {r : ℝ} (hr : 0 < r) (t : unitInterval) :
    Hom.toContinuousMap (DiskCover.squareIsotopy.{w} hr t) (ModelDisk.ofPlane 0) =
      ModelDisk.ofPlane 0 := by
  refine (ModelDisk.ofPlane_toPlane _).symm.trans (congrArg _ (PiLp.ext fun i => ?_))
  change PlaneMap.prod _ _ (ModelDisk.toPlane (ModelDisk.ofPlane.{w} 0)) i = _
  rw [ModelDisk.toPlane_ofPlane]
  fin_cases i <;> simp [PlaneMap.prod, IncreasingMap.mix, IncreasingMap.arctanBox]

/-- A cover of a marked surface by disjoint planes in which marked points are origins. -/
structure MarkedCover (X : MarkedPointSurface.{w}) where
  /-- The cover of the surface. -/
  cover : DiskCover X.surface
  eq_origin : ∀ a p, Hom.toContinuousMap (cover.emb a) p ∈ X.marks → p = ModelDisk.ofPlane 0

/-- A union of planes with and without mark is covered in this way. -/
theorem nonempty_markedCover {X : MarkedPointSurface.{w}} (h : X.IsDiskUnion) :
    Nonempty (MarkedCover X) := by
  obtain ⟨k, P, φ, hP, hdisj, hcover⟩ := h
  have key : ∀ (Q : MarkedPointSurface.{w}) (f : Q ⟶ X),
      (Q = MarkedPointSurface.plane ∨ Q = MarkedPointSurface.markedPlane) →
        ∃ g : Surface.plane.{w} false ⟶ X.surface,
          range (Hom.toContinuousMap g) = range (MarkedPointSurface.forget.map f) ∧
            ∀ p, Hom.toContinuousMap g p ∈ X.marks → p = ModelDisk.ofPlane 0 := by
    rintro Q f (rfl | rfl)
    · exact ⟨f.1, rfl, fun p hp => absurd ((f.2 p).1 hp) (Finset.notMem_empty _)⟩
    · exact ⟨f.1, rfl, fun p hp => Finset.mem_singleton.1 ((f.2 p).1 hp)⟩
  choose g hg hg' using fun a => key (P a) (φ a) (hP a)
  exact ⟨⟨⟨k, g, fun a b hab => by
    change Disjoint (range _) (range _)
    rw [hg, hg]
    exact hdisj hab, by simp_rw [hg]; exact hcover⟩, hg'⟩⟩

namespace MarkedCover

variable {X : CoveredSurface.{w}} (c : MarkedCover X.marked)

theorem isotopy_eq_self {r : ℝ} (hr : 0 < r) (t : unitInterval) {x : X.marked.surface}
    (hx : x ∈ X.marked.marks) : Hom.toContinuousMap (c.cover.isotopy hr t) x = x := by
  obtain ⟨a, p, rfl⟩ := c.cover.exists_eq x
  obtain rfl := c.eq_origin a p hx
  exact (c.cover.isotopy_apply hr a t _).trans (congrArg _ (squareIsotopy_origin hr t))

theorem isotopy_mem_iff {r : ℝ} (hr : 0 < r) (t : unitInterval) (x : X.marked.surface) :
    Hom.toContinuousMap (c.cover.isotopy hr t) x ∈ X.marked.marks ↔ x ∈ X.marked.marks :=
  ⟨fun h => by
    have e := Hom.injective (c.cover.isotopy hr t) (c.isotopy_eq_self hr t h)
    rwa [e] at h,
    fun h => (c.isotopy_eq_self hr t h).symm ▸ h⟩

/-- The shrinking isotopy, through embeddings that keep and hit the marks. -/
def isotopy {r : ℝ} (hr : 0 < r) : C(unitInterval, X ⟶ X) where
  toFun t := ⟨⟨c.cover.isotopy hr t, c.isotopy_mem_iff hr t⟩,
    fun q hq => ⟨q, c.isotopy_eq_self hr t hq⟩⟩
  continuous_toFun := (isInducing_toSurfaceHom X X).continuous_iff.2 (c.cover.isotopy hr).continuous

theorem isotopy_zero {r : ℝ} (hr : 0 < r) : c.isotopy hr 0 = 𝟙 X :=
  CoveredSurface.hom_ext (c.cover.isotopy_zero hr)

/-- The shrink onto open squares. -/
def shrinkHom {r : ℝ} (hr : 0 < r) : X ⟶ X :=
  c.isotopy hr 1

/-- The path from the identity to a shrink. -/
def shrinkPath {r : ℝ} (hr : 0 < r) : Path (𝟙 X) (c.shrinkHom hr) where
  toFun := c.isotopy hr
  source' := c.isotopy_zero hr
  target' := rfl

end MarkedCover

/-- The property of being a union of marked and unmarked planes. -/
abbrev IsMarkedDiscs (X : CoveredSurface.{w}) : Prop :=
  X.marked.IsDiskUnion

variable (F : DiskFunctor.{v, u} (C := CoveredSurface.{w}) CoveredSurface.continuous_comp
  IsMarkedDiscs) (M : CoveredSurface.{w})

/-- The shrink of a union of marked planes onto open squares. -/
def markedShrink (D : {D : CoveredSurface.{w} // IsMarkedDiscs D}) (r : {r : ℝ // 0 < r}) :
    F.Shrink M D where
  src := D
  incl := (nonempty_markedCover D.2).some.shrinkHom r.2
  isEquivalence :=
    let γ : (⟨𝟙 D.1⟩ : FundamentalGroupoid (D.1 ⟶ D.1)) ⟶
        ⟨(nonempty_markedCover D.2).some.shrinkHom r.2⟩ :=
      Path.Homotopic.Quotient.mk ((nonempty_markedCover D.2).some.shrinkPath r.2)
    Functor.isEquivalence_of_iso ((F.mapId D).symm ≪≫ (F.map D D).mapIso (asIso γ))
  near W w :=
    ⟨{e | MapsTo (Hom.toContinuousMap (toSurfaceHom e))
      ((nonempty_markedCover D.2).some.cover.squares (r.1 * (Real.pi / 2)))
      (range (Hom.toContinuousMap (toSurfaceHom w)))},
      (ContinuousMap.isOpen_setOfPred_mapsTo
        ((nonempty_markedCover D.2).some.cover.isCompact_squares _)
        (Hom.isOpenEmbedding (toSurfaceHom w)).isOpen_range).preimage
          (continuous_subtype_val.comp (isInducing_toSurfaceHom D.1 M).continuous)⟩
  lift W w :=
    { toFun := fun e => (exists_factor w ((nonempty_markedCover D.2).some.shrinkHom r.2 ≫ e.1)
        ((nonempty_markedCover D.2).some.cover.range_shrinkHom_comp_subset r.2 e.2)).choose
      continuous_toFun := by
        refine ((Topology.IsInducing.subtypeVal).comp
          (isInducing_toSurfaceHom D.1 W.1)).continuous_iff.2 ?_
        refine (ContinuousMap.isInducing_postcomp (Hom.toContinuousMap (toSurfaceHom w))
          (Hom.isOpenEmbedding (toSurfaceHom w)).isInducing).continuous_iff.2 ?_
        refine Continuous.congr ((continuous_subtype_val.comp
          (isInducing_toSurfaceHom D.1 M).continuous).comp
          ((CoveredSurface.continuous_comp D.1 D.1 M).comp
            ((continuous_const (y := (nonempty_markedCover D.2).some.shrinkHom r.2)).prodMk
              continuous_subtype_val))) fun e => ?_
        exact congrArg (fun φ => (toSurfaceHom φ).1) (exists_factor w
          ((nonempty_markedCover D.2).some.shrinkHom r.2 ≫ e.1)
          ((nonempty_markedCover D.2).some.cover.range_shrinkHom_comp_subset r.2 e.2)).choose_spec.symm }
  lift_comp W w e := (exists_factor w ((nonempty_markedCover D.2).some.shrinkHom r.2 ≫ e.1)
    ((nonempty_markedCover D.2).some.cover.range_shrinkHom_comp_subset r.2 e.2)).choose_spec
  mem_near {W w} a {e} h := by
    subst h
    intro x _
    exact ⟨_, rfl⟩
  directed {W W' w w' e} h h' := by
    let c := (nonempty_markedCover D.2).some
    obtain ⟨ρ, hρ, hsub⟩ := c.cover.exists_squares_subset
      (U := Hom.toContinuousMap (toSurfaceHom e) ⁻¹'
        (range (Hom.toContinuousMap (toSurfaceHom w)) ∩
          range (Hom.toContinuousMap (toSurfaceHom w'))))
      (((Hom.isOpenEmbedding (toSurfaceHom w)).isOpen_range.inter
        (Hom.isOpenEmbedding (toSurfaceHom w')).isOpen_range).preimage
          (Hom.toContinuousMap (toSurfaceHom e)).continuous) fun x hx => ⟨h hx, h' hx⟩
    have hπ := Real.pi_div_two_pos
    have hs : 0 < ρ / (Real.pi / 2) := div_pos ((mul_pos r.2 hπ).trans hρ) hπ
    have hrange : range (Hom.toContinuousMap (toSurfaceHom (c.shrinkHom hs ≫ e))) ⊆
        range (Hom.toContinuousMap (toSurfaceHom w)) ∩
          range (Hom.toContinuousMap (toSurfaceHom w')) := by
      rintro _ ⟨x, rfl⟩
      refine hsub ?_
      have := c.cover.range_shrinkHom_subset hs ⟨x, rfl⟩
      rwa [div_mul_cancel₀ _ hπ.ne'] at this
    obtain ⟨a, ha⟩ := exists_factor w _ (hrange.trans inter_subset_left)
    obtain ⟨a', ha'⟩ := exists_factor w' _ (hrange.trans inter_subset_right)
    refine ⟨D, c.shrinkHom hs ≫ e, a, a', ha, ha', fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := c.cover.squares_subset_range_shrinkHom hs
      (by rw [div_mul_cancel₀ _ hπ.ne']; exact hρ) hx
    exact ⟨y, congrArg (Hom.toContinuousMap (toSurfaceHom e)) hy⟩

/-- The marked surfaces with the unions of marked planes have enough shrinks. -/
def markedShrinkSystem : F.ShrinkSystem M where
  mono _ w := CoveredSurface.mono_hom w
  Idx _ := {r : ℝ // 0 < r}
  shrink := markedShrink F M
  base _ := ⟨1, one_pos⟩
  exists_le {D₁ D} a i j := by
    let c := (nonempty_markedCover D.2).some
    let c₁ := (nonempty_markedCover D₁.2).some
    obtain ⟨r, hr, -, hsub⟩ := c.cover.exists_subset_range_shrinkHom
      ((c.cover.isCompact_squares (j.1 * (Real.pi / 2))).union
        ((c₁.cover.isCompact_squares (i.1 * (Real.pi / 2))).image
          (Hom.toContinuousMap (toSurfaceHom a)).continuous)) 0
    have h₁ : range (Hom.toContinuousMap (toSurfaceHom (c.shrinkHom j.2))) ⊆
        range (Hom.toContinuousMap (toSurfaceHom (c.shrinkHom hr))) :=
      (c.cover.range_shrinkHom_subset j.2).trans (subset_union_left.trans hsub)
    have h₂ : range (Hom.toContinuousMap (toSurfaceHom (c₁.shrinkHom i.2 ≫ a))) ⊆
        range (Hom.toContinuousMap (toSurfaceHom (c.shrinkHom hr))) := by
      rintro _ ⟨x, rfl⟩
      exact hsub (Or.inr ⟨_, c₁.cover.range_shrinkHom_subset i.2 ⟨x, rfl⟩, rfl⟩)
    obtain ⟨f, hf⟩ := exists_factor _ _ h₁
    obtain ⟨g, hg⟩ := exists_factor _ _ h₂
    exact ⟨⟨r, hr⟩, f, g, hf, hg⟩

end FactorizationHomology.Bridge

end
