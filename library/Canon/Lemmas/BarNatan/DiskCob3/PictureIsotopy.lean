/-
Isotopic pictures have isomorphic operations.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CollaredIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.Picture
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap

/-!
# The operations of isotopic pictures are isomorphic

## Main results

* `BarNatan.ArcPicture.actIso`: a homeomorphism of the disc that carries one collared picture to
  another gives an isomorphism of their operations.
* `BarNatan.ArcPicture.IsCollared.nonempty_act_iso`: collared pictures with one record have
  isomorphic operations.
-/

open Set CategoryTheory

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k} {g : ℂ ≃ₜ ℂ}

/-- The homeomorphism `g` moves only points of a smaller disc, carries the arcs of the picture `P`
to those of `P'` and is a similarity on every hole. -/
structure Carries (P P' : ArcPicture ι ks k) (g : ℂ ≃ₜ ℂ) : Prop where
  isInner : DiskCob3.IsInner g
  coord : ∀ i w, ‖w‖ ≤ 1 → g (P.coord i w) = P'.coord i w
  arcs : g '' ⋃₀ P.arcs = ⋃₀ P'.arcs

theorem Carries.image_actCurve (h : Carries P P' g) {S : ι → Set ℂ}
    (hS : ∀ i, S i ⊆ Metric.closedBall 0 1) : g '' P.actCurve S = P'.actCurve S := by
  rw [actCurve, actCurve, image_union, h.arcs, image_iUnion]
  congr 1
  refine iUnion_congr fun i => ?_
  rw [image_image]
  exact image_congr fun w hw => h.coord i w (mem_closedBall_zero_iff.1 (hS i hw))

theorem Carries.image_actSurface (h : Carries P P' g) {C : ι → Set (ℂ × ℝ)}
    (hC : ∀ i, C i ⊆ CylinderCobordism.solidCylinder) :
    g.prodCongr (Homeomorph.refl ℝ) '' P.actSurface C = P'.actSurface C := by
  rw [actSurface, actSurface, image_union, image_iUnion]
  congr 1
  · rw [← h.arcs]
    exact (prodMap_image_prod g id _ _).trans (by rw [image_id])
  · refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun p hp =>
      Prod.ext (h.coord i p.1 (mem_closedBall_zero_iff.1 (hC i hp).1)) rfl

variable [Finite ι] (hP : P.IsCollared) (hP' : P'.IsCollared)

theorem Carries.carries_place (h : Carries P P' g) (S : ∀ i, DiskCob3 (circlePoints (ks i))) :
    DiskCob3.Carries g (place hP S) (place hP' S) :=
  ⟨h.isInner, h.image_actCurve fun i => (S i).subset_closedBall⟩

theorem Carries.move_placeMap (h : Carries P P' g) {S S' : ∀ i, DiskCob3 (circlePoints (ks i))}
    (f : ∀ i, S i ⟶ S' i) :
    DiskCob3.move (h.carries_place hP hP' S) (h.carries_place hP hP' S') (placeMap hP f) =
      placeMap hP' f := by
  choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
  obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
  rw [placeMap_homMk, placeMap_homMk, h.isInner.isTrack_prod.move_homMk]
  exact homMk_congr (h.image_actSurface fun i => (hC i).subset_solidCylinder) _ _

/-- The operations of two collared pictures that a homeomorphism of the disc matches are
isomorphic. -/
def actIso (h : Carries P P' g) : act hP ≅ act hP' :=
  NatIso.ofComponents (fun S => DiskCob3.traceIso (h.carries_place hP hP' S)) fun {S S'} f => by
    have := DiskCob3.traceIso_hom_comp_move (h.carries_place hP hP' S) (h.carries_place hP hP' S')
      (placeMap hP f)
    rw [h.move_placeMap] at this
    exact this.symm

end BarNatan.ArcPicture

namespace BarNatan.ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P P' : ArcPicture ι ks k}

theorem IsCollared.exists_carries (hP : P.IsCollared) (hP' : P'.IsCollared)
    {c : PlanarArcCode ι ks k} (h : P.IsRecord c) (h' : P'.IsRecord c) : ∃ g, Carries P P' g := by
  obtain ⟨g, δ, hδ, h1, h2, h3⟩ := hP.exists_homeomorph hP' h h'
  exact ⟨g, ⟨1 - δ, by linarith, fun z hz => h1 z hz.le⟩, fun i w hw => h2 i w (by linarith), h3⟩

/-- **Collared pictures with one record have isomorphic operations.** -/
theorem IsCollared.nonempty_act_iso (hP : P.IsCollared) (hP' : P'.IsCollared)
    {c : PlanarArcCode ι ks k} (h : P.IsRecord c) (h' : P'.IsRecord c) :
    Nonempty (act hP ≅ act hP') :=
  let ⟨_, hg⟩ := hP.exists_carries hP' h h'
  ⟨actIso hP hP' hg⟩

end BarNatan.ArcPicture
