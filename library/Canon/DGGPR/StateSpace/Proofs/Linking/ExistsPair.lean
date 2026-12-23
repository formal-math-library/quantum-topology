/-
Pairs of sites of fingers in the component of a point.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents

/-!
# Pairs of sites exist

Two points off the marked points in one component, with disjoint discs about them and about the
marked points, give a pair of sites there: the planes are the squashed discs, and over the surface
under a finger at one of the points the other site has the same plane and small discs about the
legs.

## Main definitions

* `FieldTheoryResults.DGGPR.DiscFamily`: discs about marked points, indexed by a finite type.
* `FieldTheoryResults.DGGPR.DiscFamily.site`: the site at a member of a family.

## Main results

* `FieldTheoryResults.DGGPR.exists_sitePair`: every point has a pair of sites in its component.
-/

open scoped Manifold ContDiff
open BordismB Set Function DGGPR DGGPR.Finger

noncomputable section

universe u

namespace FieldTheoryResults.DGGPR

variable {C : Type u}

/-- Disjoint oriented discs about marked points with the vectors of the plane over their framings,
indexed by a finite type. -/
structure DiscFamily (C : Type u) (F : ClosedOrientedManifold 2) (ι : Type) where
  /-- The marked points. -/
  mark : ι → MarkedPoint C F
  /-- The discs. -/
  disc : ι → E2 → F.carrier
  injective_disc : ∀ i, Injective (disc i)
  contMDiff_disc : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (disc i)
  preserves_disc : ∀ i, (Manifold.Orientation.euclidean 2).Preserves F.orientation (disc i)
  disc_zero : ∀ i, disc i 0 = (mark i).pt
  eq_of_disc_eq : ∀ i j x y, disc i x = disc j y → i = j
  /-- The framings in the plane. -/
  frameVec : ι → E2
  mfderiv_frameVec : ∀ i, mfderiv (𝓡 2) (𝓡 2) (disc i) 0 (frameVec i) = (mark i).vec

namespace DiscFamily

variable {F : ClosedOrientedManifold 2} {ι κ : Type} (D : DiscFamily C F ι)

/-- A family read through an injection of the indices. -/
def comap (e : κ → ι) (he : Injective e) : DiscFamily C F κ where
  mark i := D.mark (e i)
  disc i := D.disc (e i)
  injective_disc i := D.injective_disc (e i)
  contMDiff_disc i := D.contMDiff_disc (e i)
  preserves_disc i := D.preserves_disc (e i)
  disc_zero i := D.disc_zero (e i)
  eq_of_disc_eq _ _ x y h := he (D.eq_of_disc_eq _ _ x y h)
  frameVec i := D.frameVec (e i)
  mfderiv_frameVec i := D.mfderiv_frameVec (e i)

/-- The colour of one member changed. -/
def recolour [DecidableEq ι] (i₀ : ι) (A : C) : DiscFamily C F ι where
  mark i :=
    { pt := (D.mark i).pt
      positive := (D.mark i).positive
      vec := (D.mark i).vec
      vec_ne_zero := (D.mark i).vec_ne_zero
      colour := if i = i₀ then A else (D.mark i).colour }
  disc := D.disc
  injective_disc := D.injective_disc
  contMDiff_disc := D.contMDiff_disc
  preserves_disc := D.preserves_disc
  disc_zero := D.disc_zero
  eq_of_disc_eq := D.eq_of_disc_eq
  frameVec := D.frameVec
  mfderiv_frameVec := D.mfderiv_frameVec

/-- Other members keep their marked points. -/
theorem mark_recolour_of_ne [DecidableEq ι] {i i₀ : ι} (h : i ≠ i₀) (A : C) :
    (D.recolour i₀ A).mark i = D.mark i := by
  simp only [recolour, if_neg h]

/-- Discs shrunk by a positive factor. -/
def scale {c : ℝ} (hc : 0 < c) : DiscFamily C F ι where
  mark := D.mark
  disc i a := D.disc i (c • a)
  injective_disc i := (D.injective_disc i).comp (smul_right_injective E2 hc.ne')
  contMDiff_disc i := (D.contMDiff_disc i).comp (contDiff_id.const_smul c).contMDiff
  preserves_disc i := Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun a =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (D.preserves_disc i) _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_const_smul_pos hc a))
      ((D.contMDiff_disc i).mdifferentiableAt (by simp))
      ((contDiff_id.const_smul c).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  disc_zero i := by rw [smul_zero, D.disc_zero]
  eq_of_disc_eq i j x y h := D.eq_of_disc_eq _ _ _ _ h
  frameVec i := c⁻¹ • D.frameVec i
  mfderiv_frameVec i := by
    have hd : HasFDerivAt (fun x : E2 => c • x) (c • ContinuousLinearMap.id ℝ E2) 0 :=
      (hasFDerivAt_id (0 : E2)).const_smul c
    refine (congrArg (fun L : E2 →L[ℝ] E2 => L (c⁻¹ • D.frameVec i)) (mfderiv_comp (0 : E2)
      ((D.contMDiff_disc i).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt)).trans ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    show mfderiv (𝓡 2) (𝓡 2) (D.disc i) (c • 0) (c • c⁻¹ • D.frameVec i) = _
    rw [smul_zero, smul_inv_smul₀ hc.ne']
    exact D.mfderiv_frameVec i

variable {S : DecoratedSurface C} {ι : Type} [Fintype ι] (D : DiscFamily C S.surface ι)
  (i₀ : ι) (hmem : ∀ i, i ≠ i₀ → D.mark i ∈ S.marks)
  (hex : ∀ p ∈ S.marks, ∃ i, D.mark i = p)
  (hi₀ : (D.mark i₀).pt ∉ MarkedPoint.pt '' S.marks)

/-- The site at a member, the others covering the marked points. -/
def site : Site S where
  spot := D.mark i₀
  notMem := hi₀
  count := Fintype.card ι
  tubes :=
    let E := (D.scale (inv_pos.2 (CGP.tubeWidth_pos (Fintype.card ι)))).comap
      (Fintype.equivFin ι).symm (Equiv.injective _)
    { mark := E.mark
      mark_mem := fun i => by
        by_cases h : (Fintype.equivFin ι).symm i = i₀
        · exact Or.inl (congrArg D.mark h)
        · exact Or.inr (hmem _ h)
      exists_mark := fun p hp => by
        obtain ⟨j, hj⟩ : ∃ j, D.mark j = p := by
          rcases hp with rfl | hp
          exacts [⟨i₀, rfl⟩, hex p hp]
        exact ⟨Fintype.equivFin ι j, (congrArg D.mark (Equiv.symm_apply_apply _ j)).trans hj⟩
      disc := E.disc
      injective_disc := E.injective_disc
      contMDiff_disc := E.contMDiff_disc
      preserves_disc := E.preserves_disc
      disc_zero := E.disc_zero
      eq_of_disc_eq := E.eq_of_disc_eq
      frameVec := E.frameVec
      mfderiv_frameVec := E.mfderiv_frameVec }
  index := Fintype.equivFin ι i₀
  mark_index := congrArg D.mark (Equiv.symm_apply_apply _ i₀)

/-- The plane of the site is the squashed disc. -/
theorem plane_site (a : E2) : (D.site i₀ hmem hex hi₀).plane a = D.disc i₀ (squash 1 a) := by
  show D.disc ((Fintype.equivFin ι).symm (Fintype.equivFin ι i₀))
    ((CGP.tubeWidth (Fintype.card ι))⁻¹ • squash (CGP.tubeWidth (Fintype.card ι)) a) = _
  rw [Equiv.symm_apply_apply, ← one_div, div_smul_squash one_pos (CGP.tubeWidth_pos _)]

end DiscFamily

/-- The small disc about a foot of the arch. -/
def legWindowDisc (top : Bool) (a : E2) : E2 :=
  Site.legFoot top + squash (1 / 2) a

theorem legWindowDisc_zero (top : Bool) : legWindowDisc top 0 = Site.legFoot top := by
  simp [legWindowDisc]

theorem eq_of_legWindowDisc_eq {b b' : Bool} {x y : E2}
    (h : legWindowDisc b x = legWindowDisc b' y) :
    b = b' := by
  have hs : ∀ z : E2, |squash (1 / 2) z 1| < 1 / 2 := fun z =>
    (PiLp.norm_apply_le _ 1).trans_lt (mem_ball_zero_iff.1 (squash_mem_ball (by norm_num) z))
  have e := congrArg (fun v : E2 => v 1) h
  simp only [legWindowDisc, PiLp.add_apply] at e
  obtain ⟨h1, h2⟩ := abs_lt.1 (hs x)
  obtain ⟨h3, h4⟩ := abs_lt.1 (hs y)
  cases b <;> cases b' <;> simp [Site.legFoot, RibbonGraphB.outward] at e ⊢ <;> linarith

/-- The discs about the legs of a site. -/
def legDiscs {S : DecoratedSurface C} (σ : Site S) : DiscFamily C S.surface Bool :=
  have hsm : ∀ top, ContDiff ℝ ∞ (legWindowDisc top) := fun top =>
    contDiff_const.add (contDiff_squash _)
  have hd : ∀ top a, fderiv ℝ (legWindowDisc top) a = fderiv ℝ (squash (1 / 2)) a := fun top a =>
    fderiv_const_add (Site.legFoot top)
  have hbij : Bijective (fderiv ℝ (squash (1 / 2)) (0 : E2)) :=
    ⟨injective_fderiv_squash (by norm_num) 0,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (squash (1 / 2)) (0 : E2) : E2 →ₗ[ℝ] E2)) rfl).1
        (injective_fderiv_squash (by norm_num) 0)⟩
  { mark := σ.mark
    disc := fun top => σ.plane ∘ legWindowDisc top
    injective_disc := fun top => σ.injective_plane.comp fun x y h =>
      injective_squash _ (add_left_cancel h)
    contMDiff_disc := fun top => σ.contMDiff_plane.comp (hsm top).contMDiff
    preserves_disc := fun top => Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun a =>
      Manifold.Orientation.PreservesAt.comp (σ.preservesAt_plane _)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
          (by rw [hd]; exact det_fderiv_squash_pos (by norm_num) a))
        (σ.contMDiff_plane.mdifferentiableAt (by simp))
        ((hsm top).contMDiff.mdifferentiableAt (by simp))
    disc_zero := fun top => by
      show σ.plane (legWindowDisc top 0) = _
      rw [legWindowDisc_zero]
      rfl
    eq_of_disc_eq := fun i j x y h => eq_of_legWindowDisc_eq (σ.injective_plane h)
    frameVec := fun _ => (Equiv.ofBijective _ hbij).symm (EuclideanSpace.single 0 1)
    mfderiv_frameVec := fun top => by
      set v := (Equiv.ofBijective _ hbij).symm (EuclideanSpace.single 0 (1 : ℝ))
      have hv : fderiv ℝ (squash (1 / 2)) (0 : E2) v = EuclideanSpace.single 0 1 :=
        (Equiv.ofBijective _ hbij).apply_symm_apply _
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_comp (0 : E2)
        (σ.contMDiff_plane.mdifferentiableAt (by simp))
        ((hsm top).contMDiff.mdifferentiableAt (by simp)))).trans ?_
      show mfderiv (𝓡 2) (𝓡 2) σ.plane (legWindowDisc top 0)
        (mfderiv (𝓡 2) (𝓡 2) (legWindowDisc top) 0 v) = _
      rw [mfderiv_eq_fderiv, hd]
      refine (congrArg (mfderiv (𝓡 2) (𝓡 2) σ.plane (legWindowDisc top 0)) hv).trans ?_
      rw [legWindowDisc_zero]
      rfl }

/-- **Pairs of sites exist** in the component of every point. -/
theorem exists_sitePair (S : DecoratedSurface C) (x : S.surface.carrier) :
    ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x := by
  classical
  rcases isEmpty_or_nonempty C with hC | ⟨⟨A₀⟩⟩
  · exact ⟨⟨fun _ A => isEmptyElim A, fun _ A => isEmptyElim A, fun _ A => isEmptyElim A,
      fun A => isEmptyElim A, fun A => isEmptyElim A, fun _ A => isEmptyElim A,
      fun _ A => isEmptyElim A, fun _ A => isEmptyElim A⟩, fun A => isEmptyElim A⟩
  have := ChartedSpace.locallyConnectedSpace E2 S.surface.carrier
  -- infinitely many points in the component
  obtain ⟨O, hO, ⟨a, ha⟩, hOt, hOm⟩ := (𝓡 2).exists_isOpen_symm_mem_interior x
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  have : (nhdsWithin a {a}ᶜ).NeBot := Module.punctured_nhds_neBot ℝ E2 a
  have hinf : ((extChartAt (𝓡 2) x).symm '' O).Infinite :=
    (infinite_of_mem_nhds a (hO.mem_nhds ha)).image ((extChartAt (𝓡 2) x).symm.injOn.mono hOt)
  obtain ⟨x₁, ⟨b₁, hb₁, rfl⟩, hx₁⟩ := hinf.exists_notMem_finite
    (S.finite_marks.image MarkedPoint.pt)
  set x₁ := (extChartAt (𝓡 2) x).symm b₁
  obtain ⟨x₂, ⟨b₂, hb₂, rfl⟩, hx₂⟩ :=
    hinf.exists_notMem_finite ((S.finite_marks.image MarkedPoint.pt).insert x₁)
  set x₂ := (extChartAt (𝓡 2) x).symm b₂
  simp only [mem_insert_iff, not_or] at hx₂
  let mk : S.surface.carrier → MarkedPoint C S.surface := fun y =>
    { pt := y
      positive := true
      vec := (EuclideanSpace.single 0 1 : E2)
      vec_ne_zero := by
        intro h
        exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1 h)
      colour := A₀ }
  let pick : Bool → S.surface.carrier := fun b => if b then x₂ else x₁
  let T := (S.withMark (mk x₁) hx₁).withMark (mk x₂) (by
    rintro ⟨p, rfl | hp, h⟩
    · exact hx₂.1 h.symm
    · exact hx₂.2 ⟨p, hp, h⟩)
  obtain ⟨n, ⟨D₀⟩⟩ := exists_markTubes T
  let D : DiscFamily C S.surface (Fin n) :=
    ⟨D₀.mark, D₀.disc, D₀.injective_disc, D₀.contMDiff_disc, D₀.preserves_disc, D₀.disc_zero,
      D₀.eq_of_disc_eq, D₀.frameVec, D₀.mfderiv_frameVec⟩
  have hmk : ∀ b, mk (pick b) ∈ T.marks := fun b => by
    cases b
    exacts [mem_insert_of_mem _ (mem_insert _ _), mem_insert _ _]
  choose ix hix using fun b => D₀.exists_mark _ (hmk b)
  have hpick : Injective pick := fun b b' h => by
    cases b <;> cases b' <;> simp [pick] at h ⊢
    exacts [hx₂.1 h.symm, hx₂.1 h]
  have hix' : Injective ix := fun b b' h => hpick
    (congrArg MarkedPoint.pt ((hix b).symm.trans ((congrArg D₀.mark h).trans (hix b'))))
  have hoff : ∀ b, pick b ∉ MarkedPoint.pt '' S.marks := fun b => by
    cases b
    exacts [hx₁, hx₂.2]
  have hother : ∀ j, (∀ b, j ≠ ix b) → D.mark j ∈ S.marks := fun j hj => by
    rcases D₀.mark_mem j with h | h | h
    · exact absurd (show D₀.mark j = mk (pick true) from h) fun e => hj true
        (D₀.eq_of_disc_eq _ _ 0 0 (by rw [D₀.disc_zero, D₀.disc_zero, e, hix]))
    · exact absurd (show D₀.mark j = mk (pick false) from h) fun e => hj false
        (D₀.eq_of_disc_eq _ _ 0 0 (by rw [D₀.disc_zero, D₀.disc_zero, e, hix]))
    · exact h
  have hcover : ∀ p ∈ S.marks, ∃ j, D.mark j = p ∧ ∀ b, j ≠ ix b := fun p hp => by
    obtain ⟨j, hj⟩ := D₀.exists_mark p (mem_insert_of_mem _ (mem_insert_of_mem _ hp))
    refine ⟨j, hj, fun b e => hoff b ⟨p, hp, ?_⟩⟩
    rw [← hj, e, hix]
  -- the family at one of the points
  let ι (b : Bool) := {j : Fin n // j ≠ ix (!b)}
  let i₀ (b : Bool) : ι b := ⟨ix b, fun h => by cases b <;> exact absurd (hix' h) (by simp)⟩
  let F (b : Bool) (A : C) : DiscFamily C S.surface (ι b) :=
    (D.comap Subtype.val Subtype.val_injective).recolour (i₀ b) A
  have hFm : ∀ b A (j : ι b), j ≠ i₀ b → (F b A).mark j ∈ S.marks := fun b A j hj => by
    rw [DiscFamily.mark_recolour_of_ne _ hj]
    refine hother _ fun b' e => ?_
    cases b <;> cases b'
    exacts [hj (Subtype.ext e), j.2 e, j.2 e, hj (Subtype.ext e)]
  have hFe : ∀ b A, ∀ p ∈ S.marks, ∃ j, (F b A).mark j = p := fun b A p hp => by
    obtain ⟨j, hj, hjb⟩ := hcover p hp
    exact ⟨⟨j, hjb _⟩, (DiscFamily.mark_recolour_of_ne _
      (fun e => hjb b (congrArg Subtype.val e)) A).trans hj⟩
  have hpt : ∀ b A, ((F b A).mark (i₀ b)).pt = pick b := fun b A =>
    congrArg MarkedPoint.pt (hix b)
  let site : Bool → C → Site S := fun b A =>
    (F b A).site (i₀ b) (hFm b A) (hFe b A) (by rw [hpt]; exact hoff b)
  have hplane : ∀ b A a, (site b A).plane a = D.disc (ix b) (squash 1 a) := fun b A a =>
    DiscFamily.plane_site _ _ _ _ _ a
  -- the second site over the surface under a finger
  have hupper : ∀ b A B, ∃ τ : Site (site b A).surface, τ.spot.colour = B ∧
      ∀ a, τ.plane a = (site (!b) B).plane a := by
    intro b A B
    let L := legDiscs (site b A)
    let E := (D.comap (fun j : {j : Fin n // j ≠ ix b} => j.1) Subtype.val_injective).recolour
      ⟨ix (!b), fun h => by cases b <;> exact absurd (hix' h) (by simp)⟩ B
    have hLE : ∀ top x j y, L.disc top x ≠ E.disc j y := by
      intro top x j y h
      have h' : D.disc (ix b) (squash 1 (legWindowDisc top x)) = D.disc j.1 y :=
        (hplane b A _).symm.trans h
      exact j.2 (D.eq_of_disc_eq _ _ _ _ h').symm
    let G : DiscFamily C (site b A).surface.surface (Bool ⊕ {j : Fin n // j ≠ ix b}) :=
      { mark := Sum.elim L.mark E.mark
        disc := Sum.elim L.disc E.disc
        injective_disc := Sum.rec L.injective_disc E.injective_disc
        contMDiff_disc := Sum.rec L.contMDiff_disc E.contMDiff_disc
        preserves_disc := Sum.rec L.preserves_disc E.preserves_disc
        disc_zero := Sum.rec L.disc_zero E.disc_zero
        eq_of_disc_eq := by
          rintro (i | i) (j | j) x y h
          · exact congrArg Sum.inl (L.eq_of_disc_eq i j x y h)
          · exact absurd h (hLE i x j y)
          · exact absurd h.symm (hLE j y i x)
          · exact congrArg Sum.inr (E.eq_of_disc_eq i j x y h)
        frameVec := Sum.elim L.frameVec E.frameVec
        mfderiv_frameVec := Sum.rec L.mfderiv_frameVec E.mfderiv_frameVec }
    let k : Bool ⊕ {j : Fin n // j ≠ ix b} :=
      Sum.inr ⟨ix (!b), fun h => by cases b <;> exact absurd (hix' h) (by simp)⟩
    refine ⟨G.site (S := (site b A).surface) k ?_ ?_ ?_, ?_, fun a => ?_⟩
    · rintro (top | j) hj
      · exact (site b A).mem_marks_surface.2 (Or.inl ⟨top, rfl⟩)
      · refine (site b A).mem_marks_surface.2 (Or.inr ?_)
        show E.mark j ∈ S.marks
        rw [DiscFamily.mark_recolour_of_ne _ fun e => hj (congrArg Sum.inr e)]
        refine hother _ fun b' e => ?_
        cases b <;> cases b'
        exacts [j.2 e, hj (congrArg Sum.inr (Subtype.ext e)),
          hj (congrArg Sum.inr (Subtype.ext e)), j.2 e]
    · intro p hp
      rcases (site b A).mem_marks_surface.1 hp with ⟨top, rfl⟩ | hp
      · exact ⟨Sum.inl top, rfl⟩
      · obtain ⟨j, hj, hjb⟩ := hcover p hp
        exact ⟨Sum.inr ⟨j, hjb b⟩, (DiscFamily.mark_recolour_of_ne _
          (fun e => hjb (!b) (congrArg Subtype.val e)) B).trans hj⟩
    · rintro ⟨p, hp, h⟩
      have hk : (G.mark k).pt = pick (!b) := congrArg MarkedPoint.pt (hix (!b))
      rcases (site b A).mem_marks_surface.1 hp with ⟨top, rfl⟩ | hp
      · refine absurd ((DiscFamily.disc_zero L top).trans (h.trans (G.disc_zero k).symm)) ?_
        exact hLE top 0 _ 0
      · exact hoff (!b) ⟨p, hp, h.trans hk⟩
    · exact if_pos rfl
    · exact (DiscFamily.plane_site _ _ _ _ _ a).trans (hplane (!b) B a).symm
  choose upper hupc hupp using hupper
  have hspot : ∀ b A, (site b A).spot.pt = pick b := hpt
  have hcomp : ∀ b, pick b ∈ connectedComponent x := fun b => by
    cases b
    exacts [(hOm b₁ hb₁).1, (hOm b₂ hb₂).1]
  refine ⟨{
    site := site
    colour_site := fun b A => by simp [site, DiscFamily.site, F, DiscFamily.recolour]
    plane_site := fun b A B => funext fun a => (hplane b A a).trans (hplane b B a).symm
    disjoint_plane := fun A B a a' h => by
      rw [hplane, hplane] at h
      exact Bool.false_ne_true (hix' (D.eq_of_disc_eq _ _ _ _ h))
    mem_component := fun A B => by
      rw [hspot, hspot]
      exact connectedComponent_eq (hcomp false) ▸ hcomp true
    upper := upper
    colour_upper := hupc
    plane_upper := hupp }, fun A => (hspot false A).symm ▸ hcomp false⟩

end FieldTheoryResults.DGGPR

end
