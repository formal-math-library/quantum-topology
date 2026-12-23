/-
Open unions of marked and unmarked discs around the marked points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SurfaceDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink

/-!
# Universal cocones at marked surfaces

The open subsets that contain the marked points and are unions of planes with at most their
origins marked are representatives of the marked discs over a marked surface.  In a small copy
they form a small partially ordered set, so universal cocones exist.

* `FactorizationHomology.Bridge.restrictMarked`: such an open subset as a marked surface.
* `FactorizationHomology.Bridge.markedDiscsRepresentatives`: the representatives.
* `FactorizationHomology.Bridge.exists_universal_marked`: universal cocones.
-/

universe u w

open CategoryTheory Set TopologicalSpace
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

open Surface CoveredSurface

section Restrict

/-- The open subset with the marked points that lie in it. -/
def restrictMarked (X : CoveredSurface.{u}) (U : Opens X.marked.surface) : CoveredSurface.{u} :=
  ⟨X.marked.surface.restrict U,
    X.marked.marks.preimage (fun p : U => p.1) Subtype.val_injective.injOn, fun p hp h =>
    X.marked.not_isBoundaryPoint _ (Finset.mem_preimage.1 hp)
      ((Surface.Hom.isBoundaryPoint_iff (X.marked.surface.ofRestrict U) p).2 h)⟩

theorem mem_marks_restrictMarked (X : CoveredSurface.{u}) (U : Opens X.marked.surface) (p : U) :
    p ∈ (restrictMarked X U).marked.marks ↔ p.1 ∈ X.marked.marks :=
  Finset.mem_preimage (hf := Subtype.val_injective.injOn)

/-- Its inclusion, when it holds all marked points. -/
def inclMarked (X : CoveredSurface.{u}) (U : Opens X.marked.surface)
    (hU : ∀ q ∈ X.marked.marks, q ∈ U) : restrictMarked X U ⟶ X :=
  ⟨⟨X.marked.surface.ofRestrict U, fun p => (mem_marks_restrictMarked X U p).symm⟩,
    fun q hq => ⟨⟨q, hU q hq⟩, rfl⟩⟩

theorem range_inclMarked (X : CoveredSurface.{u}) (U : Opens X.marked.surface)
    (hU : ∀ q ∈ X.marked.marks, q ∈ U) :
    range (Hom.toContinuousMap (toSurfaceHom (inclMarked X U hU))) = (U : Set X.marked.surface) :=
  range_ofRestrict U

variable {X : CoveredSurface.{u}} {D : CoveredSurface.{u}} (f : D ⟶ X)

theorem mem_imageOpens_of_mem_marks {q : X.marked.surface} (hq : q ∈ X.marked.marks) :
    q ∈ imageOpens (toSurfaceHom f) :=
  f.2 q hq

/-- An embedding is isomorphic over its target to the inclusion of its image. -/
theorem exists_iso_restrictMarked {U : Opens X.marked.surface}
    (hU : ∀ q ∈ X.marked.marks, q ∈ U) (h : U = imageOpens (toSurfaceHom f)) :
    ∃ i : D ≅ restrictMarked X U, i.hom ≫ inclMarked X U hU = f := by
  have hr := range_inclMarked X U hU
  subst h
  rw [coe_imageOpens] at hr
  obtain ⟨a, ha⟩ := exists_factor (inclMarked X _ hU) f hr.symm.subset
  obtain ⟨b, hb⟩ := exists_factor f (inclMarked X _ hU) hr.subset
  have := CoveredSurface.mono_hom f
  have := CoveredSurface.mono_hom (inclMarked X _ hU)
  exact ⟨⟨a, b, by rw [← cancel_mono f, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono (inclMarked X _ hU), Category.assoc, ha, hb, Category.id_comp]⟩, ha⟩

theorem isMarkedDiscs_of_iso {D' : CoveredSurface.{u}} (h : IsMarkedDiscs D) (i : D ≅ D') :
    IsMarkedDiscs D' := by
  obtain ⟨k, P, φ, hP, hdisj, hcover⟩ := h
  have hrange : ∀ a, range (MarkedPointSurface.forget.map (φ a ≫ i.hom.1)) =
      MarkedPointSurface.forget.map i.hom.1 '' range (MarkedPointSurface.forget.map (φ a)) :=
    fun a => by
      ext y
      simp only [mem_range, mem_image, exists_exists_eq_and]
      exact exists_congr fun p => by rw [MarkedPointSurface.forget.map_comp_apply]
  refine ⟨k, P, fun a => φ a ≫ i.hom.1, hP, fun a b hab => ?_, ?_⟩
  · change Disjoint (range _) (range _)
    rw [hrange, hrange]
    exact (disjoint_image_iff (Surface.Hom.injective (toSurfaceHom i.hom))).2 (hdisj hab)
  · simp_rw [hrange, ← image_iUnion, hcover]
    exact eq_univ_of_forall fun y => ⟨Hom.toContinuousMap (toSurfaceHom i.inv) y, trivial,
      congrArg (fun g => Hom.toContinuousMap (toSurfaceHom g) y) i.inv_hom_id⟩

end Restrict

section SmallCopy

variable {X : CoveredSurface.{u}} {M₀ : Type w} [TopologicalSpace M₀]
  (e : X.marked.surface ≃ₜ M₀)

/-- The open subsets of a copy that contain the marked points and are unions of marked and
unmarked planes. -/
abbrev MarkedDiscs : Type w :=
  {U : Opens M₀ // (∀ q ∈ X.marked.marks, q ∈ pullOpens e U) ∧
    IsMarkedDiscs (restrictMarked X (pullOpens e U))}

/-- The image in the copy of an embedding of marked discs. -/
def MarkedDiscs.ofHom {D : CoveredSurface.{u}} (hD : IsMarkedDiscs D) (f : D ⟶ X) :
    MarkedDiscs e :=
  ⟨⟨e '' range (Hom.toContinuousMap (toSurfaceHom f)),
      e.isOpenMap _ (Hom.isOpenEmbedding (toSurfaceHom f)).isOpen_range⟩, by
    have h : pullOpens e ⟨e '' range (Hom.toContinuousMap (toSurfaceHom f)),
        e.isOpenMap _ (Hom.isOpenEmbedding (toSurfaceHom f)).isOpen_range⟩ =
          imageOpens (toSurfaceHom f) := Opens.ext (e.injective.preimage_image _)
    rw [h]
    exact ⟨fun q hq => mem_imageOpens_of_mem_marks f hq, isMarkedDiscs_of_iso hD
      (exists_iso_restrictMarked f (fun q hq => mem_imageOpens_of_mem_marks f hq) rfl).choose⟩⟩

theorem MarkedDiscs.exists_iso_ofHom {D : CoveredSurface.{u}} (hD : IsMarkedDiscs D) (f : D ⟶ X) :
    ∃ i : D ≅ restrictMarked X (pullOpens e (MarkedDiscs.ofHom e hD f).1),
      i.hom ≫ inclMarked X _ (MarkedDiscs.ofHom e hD f).2.1 = f :=
  exists_iso_restrictMarked f _ (Opens.ext (e.injective.preimage_image _))

/-- These open subsets are representatives of the marked discs over the marked surface. -/
def markedDiscsRepresentatives :
    DiskFunctor.Representatives IsMarkedDiscs X (MarkedDiscs e) where
  obj U := ⟨restrictMarked X (pullOpens e U.1), U.2.2⟩
  incl U := inclMarked X _ U.2.1
  mono U := CoveredSurface.mono_hom _
  rep D f := MarkedDiscs.ofHom e D.2 f
  toRep D f := (MarkedDiscs.exists_iso_ofHom e D.2 f).choose.hom
  toRep_incl D f := (MarkedDiscs.exists_iso_ofHom e D.2 f).choose_spec
  exists_repHom {D D'} _ f' f w := DiskFunctor.Representatives.exists_hom_of_iso _
    (MarkedDiscs.exists_iso_ofHom e D.2 f).choose_spec
    (MarkedDiscs.exists_iso_ofHom e D'.2 f').choose_spec w

/-- The inclusions are the maps over the marked surface. -/
theorem markedDiscs_le_iff (U V : MarkedDiscs e) :
    U ≤ V ↔ ∃ a : ((markedDiscsRepresentatives e).obj U).1 ⟶
        ((markedDiscsRepresentatives e).obj V).1,
      a ≫ (markedDiscsRepresentatives e).incl V = (markedDiscsRepresentatives e).incl U := by
  refine ⟨fun h => exists_factor _ _ ?_, fun ⟨a, ha⟩ => ?_⟩
  · exact (range_inclMarked X _ U.2.1).subset.trans
      ((preimage_mono (f := e) h).trans (range_inclMarked X _ V.2.1).symm.subset)
  · refine (e.surjective.preimage_subset_preimage_iff).1 fun x hx => ?_
    obtain ⟨y, hy⟩ := (range_inclMarked X _ U.2.1).symm.subset hx
    exact (range_inclMarked X _ V.2.1).subset ⟨Hom.toContinuousMap (toSurfaceHom a) y,
      (congrArg (fun g => Hom.toContinuousMap (toSurfaceHom g) y) ha).trans hy⟩

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (C := CoveredSurface.{u}) CoveredSurface.continuous_comp
    IsMarkedDiscs} (L : F.LinearStructure k)

/-- A bicolimit over the marked discs gives a universal cocone at the marked surface. -/
theorem exists_universal_marked_of_isBicolimit
    {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : L.diagram (markedDiscsRepresentatives e) (markedDiscs_le_iff e) ⟶
      Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    ∃ G : F.PathCocone X D.carrier, L.IsUniversal G :=
  DiskFunctor.LinearStructure.exists_universal (markedDiscs_le_iff e) (markedShrinkSystem F X) hσ

omit e in
/-- At every small marked surface there is a universal cocone. -/
theorem exists_universal_marked (X : CoveredSurface.{u}) [Small.{w} X.marked.surface] :
    ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k) (G : F.PathCocone X D.carrier),
      L.IsUniversal G := by
  let e := Shrink.homeomorph.{w} X.marked.surface
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit
    (L.diagram (markedDiscsRepresentatives e) (markedDiscs_le_iff e))
  exact ⟨D, exists_universal_marked_of_isBicolimit e L hσ⟩

end SmallCopy

end FactorizationHomology.Bridge

end
