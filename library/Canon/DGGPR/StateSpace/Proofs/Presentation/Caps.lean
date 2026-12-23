/-
Caps as morphisms: lifts from pointed surfaces and caps beside a second surface.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.Proofs.StateSpace.Minimal.Strands
import Canon.DGGPR.StateSpace.Proofs.Presentation.Join
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair

/-!
# Caps as morphisms

A morphism from a surface with projective points lifts through the cap of one of two sites of any
component, with some projective colour.  The caps of a pair of sites in a disjoint union are those
of the pair beside the identity, so a presentation by the first gives one by the second.

## Main results

* `FieldTheoryResults.DGGPR.exists_comp_capHom`, `FieldTheoryResults.DGGPR.SitePair.exists_lift`.
* `FieldTheoryResults.DGGPR.capHom_whiskerRight`.
* `FieldTheoryResults.DGGPR.IsPresented.of_iso`, `FieldTheoryResults.DGGPR.SitePair.isPresented_whiskerRight`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.Finger DGGPR.StateSpace
  DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

section Transport

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {P : 𝒞 → Prop} {X : 𝒞} {ι π : Type*}
  {R R' : ι → 𝒞} {D D' : π → 𝒞} {s t : π → ι} {g : ∀ i, R i ⟶ X} {g' : ∀ i, R' i ⟶ X}
  {c : ∀ p, D p ⟶ R (s p)} {c' : ∀ p, D p ⟶ R (t p)} {c₁ : ∀ p, D' p ⟶ R' (s p)}
  {c₁' : ∀ p, D' p ⟶ R' (t p)}

/-- Presentations go along isomorphisms of the members and of the pairs. -/
theorem IsPresented.of_iso (h : IsPresented P g c c') (φ : ∀ i, R i ≅ R' i)
    (ψ : ∀ p, D p ≅ D' p) (hg : ∀ i, (φ i).hom ≫ g' i = g i)
    (hc : ∀ p, (ψ p).hom ≫ c₁ p = c p ≫ (φ (s p)).hom)
    (hc' : ∀ p, (ψ p).hom ≫ c₁' p = c' p ≫ (φ (t p)).hom) :
    IsPresented P g' c₁ c₁' where
  exists_lift Q hQ f := by
    obtain ⟨i, F, hF⟩ := h.exists_lift Q hQ f
    exact ⟨i, F ≫ (φ i).hom, by rw [Category.assoc, hg, hF]⟩
  linked i j a b hab := by
    have key : ∀ x y : Σ i, 𝟙_ 𝒞 ⟶ R i, Linked c c' x y →
        Linked c₁ c₁' ⟨x.1, x.2 ≫ (φ x.1).hom⟩ ⟨y.1, y.2 ≫ (φ y.1).hom⟩ := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        obtain ⟨p, z, rfl, rfl⟩ := hxy
        refine Relation.EqvGen.rel _ _ ⟨p, z ≫ (ψ p).hom, ?_, ?_⟩
        · simp [hc]
        · simp [hc']
      | refl x => exact Relation.EqvGen.refl _
      | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
    have h' := key ⟨i, a ≫ (φ i).inv⟩ ⟨j, b ≫ (φ j).inv⟩ (h.linked i j _ _ (by
      simpa [← hg] using hab))
    simpa using h'
  comm p := by
    rw [← cancel_epi (ψ p).hom, ← Category.assoc, ← Category.assoc, hc, hc', Category.assoc,
      Category.assoc, hg, hg, h.comm]

end Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : CobordismLaws C} {S : DecoratedSurface C}

/-- An isomorphism before a cobordism reads its incoming end through the isomorphism. -/
theorem ofIso_comp_homMk {R S T : Cob L} (g : SurfaceIso R.surface S.surface)
    (M : DecoratedCobordism S.surface T.surface) (h : M.IsAdmissible) :
    Cob.ofIso g ≫ Cob.homMk M h = Cob.homMk (M.relabelIn g) (h.relabelIn g) := by
  set A := Cob.cylinder L (SurfaceIso.refl S.surface)
  have hA := Cob.isMappingCylinder_cylinder (L := L) (SurfaceIso.refl S.surface)
  have hg : (A.1.relabelIn g).IsMappingCylinder g.toDiffeomorph := by
    have e : g.toDiffeomorph.trans (SurfaceIso.refl S.surface).toDiffeomorph = g.toDiffeomorph :=
      Diffeomorph.ext fun _ => rfl
    exact e ▸ hA.relabelIn g
  rw [Cob.ofIso_eq_homMk g (A.2.relabelIn g) hg,
    Cob.homMk_comp (A.2.relabelIn g) h ((Cob.glue A ⟨M, h⟩).2.relabelIn g)
      ((Cob.isGluing_glue A ⟨M, h⟩).relabelIn g)]
  exact Cob.homMk_congr _ _
    ((L.refl_gluing _ _ _ hA (Cob.isGluing_glue A ⟨M, h⟩)).relabelIn g)

/-- A morphism with a strand of the colour of a site at its point lifts through the cap. -/
theorem exists_comp_capHom {R : DecoratedSurface C} (σ : Site S) (M : DecoratedCobordism R S)
    (hM : M.IsAdmissible) (hs : M.HasStrandAt σ.spot.colour σ.spot.pt) :
    ∃ z, z ≫ capHom σ = Cob.homMk (L := L) (S := ⟨R⟩) (T := ⟨S⟩) M hM := by
  obtain ⟨M₁, X, h₁, h₂, h₃⟩ := Finger.exists_factor M hM σ hs
  refine ⟨Cob.homMk (T := (⟨σ.surface⟩ : Cob L)) M₁ h₁, ?_⟩
  refine (Cob.homMk_comp (S := (⟨R⟩ : Cob L)) h₁ σ.isAdmissible_cap
    (h₂.isAdmissible h₁ σ.isAdmissible_cap) h₂).trans ?_
  exact Cob.homMk_congr _ _ h₃

/-- The cap beside the identity of `B` is the cap of the site in the disjoint union with `B`, read
through the isomorphism of the two surfaces under the finger. -/
theorem capHom_whiskerRight (σ : Site S) (B : Cob L) {m : ℕ} (D : MarkTubes B.surface m) :
    Cob.ofIso (S := (⟨σ.surface⟩ : Cob L) ⊗ B) (T := ⟨(σ.sumLeft D).surface⟩) (σ.sumLeftIso D) ≫
      capHom (σ.sumLeft D) = capHom σ ▷ B := by
  obtain ⟨I, hIa, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl B.surface
  have hid : 𝟙 B = Cob.homMk I hIa :=
    (Cob.ofIso_refl B).symm.trans (Cob.ofIso_eq_homMk (SurfaceIso.refl B.surface) hIa hI)
  refine (ofIso_comp_homMk _ _ _).trans ?_
  rw [← tensorHom_id, hid]
  exact (Cob.homMk_tensor (S' := B) (T' := B) σ.isAdmissible_cap hIa
    ((σ.sumLeft D).isAdmissible_cap.relabelIn (σ.sumLeftIso D)) (σ.isDisjointUnion_cap D hI)).symm

/-- The cap at a site read on a surface with an equal set of marked points. -/
theorem capHom_siteWithMarks (σ : Site S) {m : Set (MarkedPoint C S.surface)} (hm : m.Finite)
    (hi : InjOn MarkedPoint.pt m) (h : m = S.marks)
    (h' : σ.surface.marks = (siteWithMarks σ hm hi h).surface.marks) :
    Cob.ofIso (S := (⟨σ.surface⟩ : Cob L))
        (T := ⟨(siteWithMarks σ hm hi h).surface⟩)
        (marksIso (S := S) (hm := σ.surface.finite_marks) (hi := σ.surface.injOn_pt)
          (hm' := (siteWithMarks σ hm hi h).surface.finite_marks)
          (hi' := (siteWithMarks σ hm hi h).surface.injOn_pt) h') ≫
      capHom (siteWithMarks σ hm hi h) =
    capHom σ ≫ Cob.ofIso (S := (⟨S⟩ : Cob L)) (T := ⟨⟨S.toExtendedSurface, m, hm, hi⟩⟩)
      (marksIso (S := S) (hm := S.finite_marks) (hi := S.injOn_pt) h.symm) := by
  subst h
  have e : ∀ {T : DecoratedSurface C} (f : SurfaceIso T T), (∀ x, f.toDiffeomorph x = x) →
      Cob.ofIso (L := L) (S := ⟨T⟩) (T := ⟨T⟩) f = 𝟙 _ := fun {T} f hf =>
    (congrArg Cob.ofIso (SurfaceIso.ext_apply hf : f = SurfaceIso.refl T)).trans
      (Cob.ofIso_refl _)
  exact (congrArg (· ≫ capHom (siteWithMarks σ hm hi rfl))
      (e (T := σ.surface) _ fun _ => rfl)).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (capHom σ ≫ ·) (e (T := S) _ fun _ => rfl).symm)))

namespace SitePair

variable (P : SitePair S)

/-- A morphism from a surface with projective points lifts through a member at the first site. -/
theorem exists_lift {Q : Cob L} (hQ : HasProjectivePoints Q.surface) (f : Q ⟶ ⟨S⟩) :
    ∃ (i : Member C) (F : Q ⟶ P.under i), F ≫ P.cap i = f := by
  obtain ⟨M, hM, rfl⟩ := Cob.exists_homMk f
  obtain ⟨A, hA, hs⟩ := M.exists_hasStrandAt_of_pointed hQ hM (P.site false (𝟙_ C)).spot.pt
  have hpt : (P.site false A).spot.pt = (P.site false (𝟙_ C)).spot.pt := by
    rw [← (P.site false A).plane_zero, P.plane_site false A (𝟙_ C), Site.plane_zero]
  obtain ⟨z, hz⟩ := exists_comp_capHom (L := L) (P.site false A) M hM
    (by rw [P.colour_site, hpt]; exact hs)
  exact ⟨(false, ⟨A, hA⟩), z, hz⟩

variable {B : Cob L} {m : ℕ} (D : MarkTubes B.surface m)

/-- The surface under a finger of a pair beside `B`. -/
def underIso (j : Member C) : (P.sumLeft D).under (L := L) j ≅ P.under j ⊗ B :=
  (Cob.isoMk (S := P.under j ⊗ B) (T := (P.sumLeft D).under j)
    ((P.site j.1 j.2.obj).sumLeftIso D)).symm

/-- The surface under both fingers of a pair beside `B`. -/
def doubleIso (b : Bool) (A A' : C) :
    (⟨(P.sumLeft D).double b A A'⟩ : Cob L) ≅ (⟨P.double b A A'⟩ : Cob L) ⊗ B :=
  (Cob.isoMk (S := (⟨P.double b A A'⟩ : Cob L) ⊗ B) (T := ⟨(P.sumLeft D).double b A A'⟩)
    (marksIso (S := S.sum B.surface) (hm := ((P.double b A A').sum B.surface).finite_marks)
      (hi := ((P.double b A A').sum B.surface).injOn_pt)
      (hm' := ((P.sumLeft D).double b A A').finite_marks)
      (hi' := ((P.sumLeft D).double b A A').injOn_pt) (by
        refine ((P.upper b A A').marks_surface_sumLeft D).symm.trans (Set.ext fun p => ?_)
        refine ((P.upper b A A').sumLeft D).mem_marks_surface.trans ?_
        refine Iff.trans ?_ (Site.mem_marks_surface _).symm
        exact or_congr Iff.rfl (Set.ext_iff.1 (marks_site_sumLeft D (P.site b A)) p).symm))).symm

/-- The caps at the second site of a pair beside `B`. -/
theorem doubleIso_comp_capUpper (b : Bool) (A A' : C) :
    (P.doubleIso D b A A').hom ≫ capHom (P.upper b A A') ▷ B =
      capHom ((P.sumLeft D).upper b A A') ≫
        (Cob.isoMk (S := (⟨(P.site b A).surface⟩ : Cob L) ⊗ B)
          (T := ⟨((P.site b A).sumLeft D).surface⟩) ((P.site b A).sumLeftIso D)).inv := by
  refine (Iso.eq_comp_inv _).2 ?_
  rw [Category.assoc, ← capHom_whiskerRight (P.upper b A A') B D]
  refine (Iso.inv_comp_eq _).2 ?_
  rw [Category.assoc]
  have hmarks := marks_site_sumLeft D (P.site b A)
  have key := capHom_siteWithMarks (L := L) ((P.upper b A A').sumLeft D)
    ((P.site b A).sumLeft D).surface.finite_marks ((P.site b A).sumLeft D).surface.injOn_pt hmarks
    (by
      refine Set.ext fun p => ((P.upper b A A').sumLeft D).mem_marks_surface.trans ?_
      refine Iff.trans ?_ (Site.mem_marks_surface _).symm
      exact or_congr Iff.rfl (Set.ext_iff.1 hmarks p).symm)
  have hsl : (Cob.isoMk (S := (⟨(P.site b A).surface⟩ : Cob L) ⊗ B)
      (T := ⟨((P.site b A).sumLeft D).surface⟩) ((P.site b A).sumLeftIso D)).hom =
      Cob.ofIso (marksIso (S := (P.site b A).surface.sum B.surface)
        (hm := ((P.site b A).surface.sum B.surface).finite_marks)
        (hi := ((P.site b A).surface.sum B.surface).injOn_pt)
        (hm' := ((P.site b A).sumLeft D).surface.finite_marks)
        (hi' := ((P.site b A).sumLeft D).surface.injOn_pt) hmarks.symm) :=
    congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl)
  refine (congrArg (fun x => CategoryStruct.comp (Cob.ofIso ((P.upper b A A').sumLeftIso D))
    (CategoryStruct.comp (capHom ((P.upper b A A').sumLeft D)) x)) hsl).trans ?_
  refine (congrArg (CategoryStruct.comp (Cob.ofIso ((P.upper b A A').sumLeftIso D)))
    key.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (fun x => CategoryStruct.comp x (capHom ((P.sumLeft D).upper b A A')))
    ((Cob.ofIso_comp_ofIso _ _).trans (congrArg Cob.ofIso (SurfaceIso.ext_apply fun _ => rfl)))

/-- **A pair of sites beside a second surface.** A presentation by the pair in the disjoint union
is one by the caps beside the identity. -/
theorem isPresented_whiskerRight {Q : Cob L → Prop}
    (h : IsPresented Q (X := (⟨S⟩ : Cob L) ⊗ B) (P.sumLeft D).cap (P.sumLeft D).capSecond
      (P.sumLeft D).capFirst) :
    IsPresented Q (fun i => P.cap i ▷ B) (fun p => P.capSecond p ▷ B)
      (fun p => P.capFirst p ▷ B) := by
  refine h.of_iso (P.underIso D) (fun p => P.doubleIso D false p.1.obj p.2.obj)
    (fun i => ?_) (fun p => P.doubleIso_comp_capUpper D false p.1.obj p.2.obj) fun p => ?_
  · rw [underIso, Iso.symm_hom, Iso.inv_comp_eq]
    exact (capHom_whiskerRight (P.site i.1 i.2.obj) B D).symm
  · have hswap : (P.doubleIso D false p.1.obj p.2.obj).hom ≫
        Cob.ofIso (T := (⟨P.double true p.2.obj p.1.obj⟩ : Cob L))
          (P.swapIso p.1.obj p.2.obj) ▷ B =
        Cob.ofIso (S := (⟨(P.sumLeft D).double false p.1.obj p.2.obj⟩ : Cob L))
            (T := ⟨(P.sumLeft D).double true p.2.obj p.1.obj⟩)
            ((P.sumLeft D).swapIso p.1.obj p.2.obj) ≫
          (P.doubleIso D true p.2.obj p.1.obj).hom := by
      refine ((congrArg ((P.doubleIso D false p.1.obj p.2.obj).hom ≫ ·)
        (Cob.sumHom_ofIso_id _ B)).trans (Cob.ofIso_comp_ofIso _ _)).trans ?_
      refine Eq.trans ?_ (Cob.ofIso_comp_ofIso _ _).symm
      exact congrArg Cob.ofIso (SurfaceIso.ext_apply fun x => by cases x <;> rfl)
    rw [capFirst, capFirst, comp_whiskerRight]
    exact ((Category.assoc _ _ _).symm.trans
        (congrArg (fun x => CategoryStruct.comp x _) hswap)).trans
      ((Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp _)
        (P.doubleIso_comp_capUpper D true p.2.obj p.1.obj)).trans (Category.assoc _ _ _).symm))

end SitePair

end FieldTheoryResults.DGGPR

end
