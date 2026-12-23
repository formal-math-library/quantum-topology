/-
The place of a finger on a decorated surface coloured by a category.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.DGGPR.Proofs.Spanning.Finger.Squash
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification

/-!
# Sites of fingers

A site is a point of a decorated surface off its marked points with discs about it and about the
marked points.  In its disc lies a plane, and over `(0, -1)` and `(0, 1)` of this plane the
surface under a finger has two further marked points of one colour and of opposite signs, framed
by the first direction of the plane.

## Main definitions

* `DGGPR.DecoratedSurface.withMark`: a decorated surface with one more marked point.
* `DGGPR.Finger.Site`, `DGGPR.Finger.Site.plane`, `DGGPR.Finger.Site.surface`.

## Main results

* `DGGPR.Finger.exists_site`: every point off the marked points has a site.
* `DGGPR.Finger.Site.plane_mem_component`: the plane is in the component of its site.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Filter Function Manifold
open CGP (planeEuclid tube tubeCentre tubeWidth)

noncomputable section

universe u

namespace DGGPR

variable {C : Type u}

/-- A decorated surface with one more marked point. -/
def DecoratedSurface.withMark (S : DecoratedSurface C) (p : MarkedPoint C S.surface)
    (hp : p.pt ∉ MarkedPoint.pt '' S.marks) : DecoratedSurface C where
  toExtendedSurface := S.toExtendedSurface
  marks := insert p S.marks
  finite_marks := S.finite_marks.insert p
  injOn_pt := (injOn_insert fun h => hp ⟨p, h, rfl⟩).2 ⟨S.injOn_pt, hp⟩

namespace Finger

/-- A site of a finger on `S`: a marked point off those of `S`, and discs about all of them. -/
structure Site (S : DecoratedSurface C) where
  /-- The marked point at the site. -/
  spot : MarkedPoint C S.surface
  notMem : spot.pt ∉ MarkedPoint.pt '' S.marks
  /-- The number of discs. -/
  count : ℕ
  /-- The discs. -/
  tubes : MarkTubes (S.withMark spot notMem) count
  /-- The disc at the site. -/
  index : Fin count
  mark_index : tubes.mark index = spot

/-- Every point off the marked points is the point of a site, of any colour. -/
theorem exists_site (S : DecoratedSurface C) {x : S.surface.carrier}
    (hx : x ∉ MarkedPoint.pt '' S.marks) (G : C) :
    ∃ σ : Site S, σ.spot.pt = x ∧ σ.spot.colour = G := by
  set p : MarkedPoint C S.surface :=
    { pt := x
      positive := true
      vec := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
      vec_ne_zero := by
        intro h
        exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1 h)
      colour := G }
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes (S.withMark p hx)
  obtain ⟨i, hi⟩ := D.exists_mark p (mem_insert _ _)
  exact ⟨⟨p, hx, n, D, i, hi⟩, rfl, rfl⟩

namespace Site

variable {S : DecoratedSurface C} (σ : Site S)

/-- The radius of the disc in a square of the cube. -/
abbrev radius : ℝ := tubeWidth σ.count

theorem radius_pos : 0 < σ.radius :=
  CGP.tubeWidth_pos _

/-- The plane at a site. -/
def plane (a : E2) : S.surface.carrier :=
  σ.tubes.disc σ.index (squash σ.radius a)

theorem contMDiff_plane : ContMDiff (𝓡 2) (𝓡 2) ∞ σ.plane :=
  (σ.tubes.contMDiff_disc σ.index).comp (contDiff_squash _).contMDiff

theorem injective_plane : Injective σ.plane :=
  (σ.tubes.injective_disc σ.index).comp (injective_squash _)

theorem plane_zero : σ.plane 0 = σ.spot.pt := by
  show σ.tubes.disc σ.index (squash σ.radius 0) = σ.spot.pt
  rw [squash_zero]
  exact (σ.tubes.disc_zero σ.index).trans (congrArg MarkedPoint.pt σ.mark_index)

theorem preservesAt_plane (a : E2) :
    (Manifold.Orientation.euclidean 2).PreservesAt S.surface.orientation σ.plane a :=
  Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (σ.tubes.preserves_disc σ.index) _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (det_fderiv_squash_pos σ.radius_pos a))
    ((σ.tubes.contMDiff_disc σ.index).mdifferentiableAt (by simp))
    ((contDiff_squash _).contMDiff.mdifferentiableAt (by simp))

theorem bijective_mfderiv_plane (a : E2) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) σ.plane a) := by
  obtain ⟨A, hA, -⟩ := σ.preservesAt_plane a
  have e : (mfderiv (𝓡 2) (𝓡 2) σ.plane a : E2 → _) = A := funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

theorem isLocalDiffeomorph_plane : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ.plane :=
  Canon.isLocalDiffeomorph_of_bijective_mfderiv σ.contMDiff_plane σ.bijective_mfderiv_plane

/-- The plane lies in the component of its site. -/
theorem plane_mem_component (a : E2) : σ.plane a ∈ connectedComponent σ.spot.pt :=
  (isPreconnected_range σ.contMDiff_plane.continuous).subset_connectedComponent
    ⟨0, σ.plane_zero⟩ (mem_range_self a)

/-- The plane avoids the marked points. -/
theorem plane_ne {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) (a : E2) :
    σ.plane a ≠ p.pt := by
  obtain ⟨i, hi⟩ := σ.tubes.exists_mark p (mem_insert_of_mem _ hp)
  intro h
  have h' : σ.tubes.disc σ.index (squash σ.radius a) = σ.tubes.disc i 0 :=
    h.trans ((congrArg MarkedPoint.pt hi).symm.trans (σ.tubes.disc_zero i).symm)
  obtain rfl := σ.tubes.eq_of_disc_eq _ _ _ _ h'
  exact σ.notMem ⟨p, hp, congrArg MarkedPoint.pt (hi.symm.trans σ.mark_index)⟩

/-- The foot of a leg of the arch. -/
def legFoot (top : Bool) : E2 :=
  !₂[0, RibbonGraphB.outward top]

theorem planePart_leg (top : Bool) (u : ℝ) :
    planePart !₂[0, RibbonGraphB.outward top, u] = legFoot top := by
  ext i
  fin_cases i <;> simp [legFoot]

/-- The marked point under a leg of a finger coloured like the site. -/
def mark (top : Bool) : MarkedPoint C S.surface where
  pt := σ.plane (legFoot top)
  positive := !top
  vec := mfderiv (𝓡 2) (𝓡 2) σ.plane (legFoot top) (EuclideanSpace.single 0 1 : E2)
  vec_ne_zero h := by
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1
      ((σ.bijective_mfderiv_plane (legFoot top)).1 (h.trans (map_zero _).symm)))
  colour := σ.spot.colour

theorem mark_notMem (top : Bool) : (σ.mark top).pt ∉ MarkedPoint.pt '' S.marks := by
  rintro ⟨p, hp, e⟩
  exact σ.plane_ne hp _ e.symm

theorem pt_mark_ne : (σ.mark false).pt ≠ (σ.mark true).pt := fun h => by
  have := congrArg (fun v : E2 => v 1) (σ.injective_plane h)
  simp [legFoot, RibbonGraphB.outward] at this
  norm_num at this

/-- The surface under a finger: two more marked points, under the legs. -/
def surface : DecoratedSurface C :=
  (S.withMark (σ.mark true) (σ.mark_notMem true)).withMark (σ.mark false) (by
    rintro ⟨p, hp, e⟩
    rcases hp with rfl | hp
    · exact σ.pt_mark_ne e.symm
    · exact σ.mark_notMem false ⟨p, hp, e⟩)

theorem mem_marks_surface {p : MarkedPoint C S.surface} :
    p ∈ σ.surface.marks ↔ (∃ top, p = σ.mark top) ∨ p ∈ S.marks := by
  show p ∈ insert (σ.mark false) (insert (σ.mark true) S.marks) ↔ _
  simp only [mem_insert_iff, Bool.exists_bool, or_assoc]

end Site

end Finger

end DGGPR

end
