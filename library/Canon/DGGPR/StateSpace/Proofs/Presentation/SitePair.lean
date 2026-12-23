/-
Pairs of sites of fingers with the surfaces under one finger and under both.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Beside
import Canon.DGGPR.Proofs.Universal.Theory

/-!
# Pairs of sites

A pair of sites of a decorated surface has two planes in one component which do not meet, the
same for all colours of the fingers.  Over the surface under a finger at either site there is the
other site, with the same plane, so the surface under both fingers does not depend on the order.

## Main definitions

* `FieldTheoryResults.DGGPR.SitePair`, `FieldTheoryResults.DGGPR.SitePair.double`.
* `FieldTheoryResults.DGGPR.capHom`: the cap as a morphism.
* `FieldTheoryResults.DGGPR.SitePair.cap`, `capSecond`, `capFirst`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} {S : DecoratedSurface C}

/-- A site carried to the same surface with an equal set of marked points. -/
def siteWithMarks (σ : Site S) {m : Set (MarkedPoint C S.surface)} (hm : m.Finite)
    (hi : InjOn MarkedPoint.pt m) (h : m = S.marks) :
    Site (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C) where
  spot := σ.spot
  notMem := by subst h; exact σ.notMem
  count := σ.count
  tubes :=
    { mark := σ.tubes.mark
      mark_mem := fun i => by subst h; exact σ.tubes.mark_mem i
      exists_mark := fun p hp => by subst h; exact σ.tubes.exists_mark p hp
      disc := σ.tubes.disc
      injective_disc := σ.tubes.injective_disc
      contMDiff_disc := σ.tubes.contMDiff_disc
      preserves_disc := σ.tubes.preserves_disc
      disc_zero := σ.tubes.disc_zero
      eq_of_disc_eq := σ.tubes.eq_of_disc_eq
      frameVec := σ.tubes.frameVec
      mfderiv_frameVec := σ.tubes.mfderiv_frameVec }
  index := σ.index
  mark_index := σ.mark_index

/-- The isomorphism of two decorated surfaces with one surface, one Lagrangian subspace and
equal sets of marked points. -/
def marksIso {m m' : Set (MarkedPoint C S.surface)} {hm : m.Finite} {hm' : m'.Finite}
    {hi : InjOn MarkedPoint.pt m} {hi' : InjOn MarkedPoint.pt m'} (h : m = m') :
    SurfaceIso (⟨S.toExtendedSurface, m, hm, hi⟩ : DecoratedSurface C)
      ⟨S.toExtendedSurface, m', hm', hi'⟩ where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  preserves := fun x => S.surface.orientation.preservesAt_id x
  image_marks := ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id _)).trans h
  comap_lagrangian := (SurfaceIso.refl S).comap_lagrangian

/-- Two sites with disjoint planes in one component, for every colour, and over the surface under
a finger at either of them the other one. -/
structure SitePair (S : DecoratedSurface C) where
  /-- The sites. -/
  site : Bool → C → Site S
  colour_site : ∀ b A, (site b A).spot.colour = A
  plane_site : ∀ b A B, (site b A).plane = (site b B).plane
  disjoint_plane : ∀ A B a a', (site false A).plane a ≠ (site true B).plane a'
  mem_component : ∀ A B, (site true B).spot.pt ∈ connectedComponent (site false A).spot.pt
  /-- The second site over the surface under the first finger. -/
  upper : ∀ (b : Bool) (A _B : C), Site (site b A).surface
  colour_upper : ∀ b A B, (upper b A B).spot.colour = B
  plane_upper : ∀ b A B a, (upper b A B).plane a = (site (!b) B).plane a

namespace SitePair

variable (P : SitePair S)

/-- The surface under both fingers, the one at the first site first. -/
abbrev double (b : Bool) (A B : C) : DecoratedSurface C :=
  (P.upper b A B).surface

/-- The legs of the second finger are those of the finger at that site of the surface. -/
theorem mark_upper (b : Bool) (A B : C) (top : Bool) :
    (P.upper b A B).mark top = (P.site (!b) B).mark top := by
  refine MarkedPoint.ext_of (P.plane_upper b A B _) rfl ?_
    ((P.colour_upper b A B).trans (P.colour_site _ B).symm)
  show mfderiv (𝓡 2) (𝓡 2) (P.upper b A B).plane (Site.legFoot top) _ =
    mfderiv (𝓡 2) (𝓡 2) (P.site (!b) B).plane (Site.legFoot top) _
  rw [show ((P.upper b A B).plane : E2 → S.surface.carrier) = (P.site (!b) B).plane from
    funext (P.plane_upper b A B)]
  rfl

/-- The surface under both fingers has the legs of both. -/
theorem mem_marks_double (b : Bool) (A B : C) {p : MarkedPoint C S.surface} :
    p ∈ (P.double b A B).marks ↔ (∃ top, p = (P.site b A).mark top) ∨
      (∃ top, p = (P.site (!b) B).mark top) ∨ p ∈ S.marks := by
  refine (P.upper b A B).mem_marks_surface.trans ?_
  refine (or_congr ?_ (P.site b A).mem_marks_surface).trans or_left_comm
  exact exists_congr fun top => (P.mark_upper b A B top).symm ▸ Iff.rfl

/-- The surfaces under both fingers in the two orders are isomorphic by the identity. -/
def swapIso (A B : C) : SurfaceIso (P.double false A B) (P.double true B A) :=
  marksIso (S := S) (hm := (P.double false A B).finite_marks)
    (hm' := (P.double true B A).finite_marks) (hi := (P.double false A B).injOn_pt)
    (hi' := (P.double true B A).injOn_pt) (Set.ext fun _ => (P.mem_marks_double false A B).trans
      (or_left_comm.trans (P.mem_marks_double true B A).symm))

/-- Discs about the sites lie in the component of the first. -/
theorem plane_mem_component (A : C) (b : Bool) (B : C) (a : E2) :
    (P.site b B).plane a ∈ connectedComponent (P.site false A).spot.pt := by
  have h : (P.site b B).spot.pt ∈ connectedComponent (P.site false A).spot.pt := by
    cases b
    · rw [← (P.site false B).plane_zero, P.plane_site false B A, (P.site false A).plane_zero]
      exact mem_connectedComponent
    · exact P.mem_component A B
  rw [connectedComponent_eq h]
  exact (P.site b B).plane_mem_component a

end SitePair

section Sum

variable (P : SitePair S) {B : DecoratedSurface C} {m : ℕ} (D : MarkTubes B m)

/-- The surface under a finger in a disjoint union has the marks of the disjoint union. -/
theorem marks_site_sumLeft (σ : Site S) :
    (σ.sumLeft D).surface.marks = (σ.surface.sum B).marks :=
  σ.marks_surface_sumLeft D

/-- A pair of sites in a disjoint union with a second surface. -/
@[reducible] def SitePair.sumLeft : SitePair (S.sum B) where
  site b A := (P.site b A).sumLeft D
  colour_site b A := P.colour_site b A
  plane_site b A A' := funext fun a => by
    rw [Site.plane_sumLeft, Site.plane_sumLeft, P.plane_site b A A']
  disjoint_plane A A' a a' h := by
    rw [Site.plane_sumLeft, Site.plane_sumLeft] at h
    exact P.disjoint_plane A A' a a' (Sum.inl_injective h)
  mem_component A A' := by
    exact (continuous_inl.image_connectedComponent_subset _) ⟨_, P.mem_component A A', rfl⟩
  upper b A A' := siteWithMarks ((P.upper b A A').sumLeft D)
    ((P.site b A).sumLeft D).surface.finite_marks ((P.site b A).sumLeft D).surface.injOn_pt
    (marks_site_sumLeft D _)
  colour_upper b A A' := P.colour_upper b A A'
  plane_upper b A A' a := by
    refine ((P.upper b A A').plane_sumLeft D a).trans ?_
    rw [Site.plane_sumLeft, P.plane_upper]
    rfl

end Sum

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : CobordismLaws C}

/-- The cap of a site as a morphism of admissible cobordisms. -/
def capHom (σ : Site S) : (⟨σ.surface⟩ : Cob L) ⟶ ⟨S⟩ :=
  Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) (T := ⟨S⟩) σ.cap σ.isAdmissible_cap

/-- The members of a pair of sites: a site and a projective colour of its finger. -/
abbrev Member (C : Type u) [Category.{v} C] : Type u :=
  Bool × (isProjective C).FullSubcategory

/-- The pairs of colours of fingers at both sites. -/
abbrev ColourPair (C : Type u) [Category.{v} C] : Type u :=
  (isProjective C).FullSubcategory × (isProjective C).FullSubcategory

/-- The member at the first site of a pair of colours. -/
abbrev firstMember (p : ColourPair C) : Member C := (false, p.1)

/-- The member at the second site of a pair of colours. -/
abbrev secondMember (p : ColourPair C) : Member C := (true, p.2)

namespace SitePair

variable (P : SitePair S)

/-- The surface under one finger. -/
abbrev under (j : Member C) : Cob L :=
  ⟨(P.site j.1 j.2.obj).surface⟩

/-- The cap at a member. -/
def cap (j : Member C) : P.under (L := L) j ⟶ ⟨S⟩ :=
  capHom (P.site j.1 j.2.obj)

/-- The cap at the second site, from the surface under both fingers. -/
def capSecond (p : ColourPair C) :
    (⟨P.double false p.1.obj p.2.obj⟩ : Cob L) ⟶ P.under (firstMember p) :=
  capHom (P.upper false p.1.obj p.2.obj)

/-- The cap at the first site, from the surface under both fingers. -/
def capFirst (p : ColourPair C) :
    (⟨P.double false p.1.obj p.2.obj⟩ : Cob L) ⟶ P.under (secondMember p) :=
  Cob.ofIso (T := (⟨P.double true p.2.obj p.1.obj⟩ : Cob L)) (P.swapIso p.1.obj p.2.obj) ≫
    capHom (P.upper true p.2.obj p.1.obj)

end SitePair

end FieldTheoryResults.DGGPR

end
