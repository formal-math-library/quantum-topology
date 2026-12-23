/-
A cup and a cap glued to a sphere, with their balls.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.ExpBall
import Canon.Lemmas.Bordism.HalfBallPieces
import Canon.Lemmas.Bordism.HemisphereCut
import Canon.Lemmas.Bordism.PieceCollar
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CutSurgeryModel

/-!
# A cup and a cap

The two hemispheres, as 1-morphisms out of and into the object without points, each with a ball
as its bounding 3-manifold, glue over the circle and its bounding disc to the sphere with its
ball: the disc in the middle is the equatorial disc of the glued ball.

## Main results

* `BordismB.CSig.exists_cupCap`: the three 1-morphisms and the maps of a gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB.HalfBall BordismB.SphereMirror

noncomputable section

namespace BordismB

open ClosedOrientedManifold (empty)

namespace HalfBall

theorem notMem_foldDomain {y : ℝ × ℝ × ℝ} (hn : normSq y = 1) (hz : y.2.2 ≤ 0) :
    y ∉ foldDomain := by
  have hh : height y = 0 := by simp [height, hn]
  have hp : (proj y).2.2 = y.2.2 := by simp only [proj, hn]; ring
  show ¬0 < polarRad y + (proj y).2.2
  rw [polarRad, hp, hh]
  simp [Real.sqrt_sq_eq_abs, abs_of_nonpos hz]

theorem foldExt_of_normSq_eq_one {y : ℝ × ℝ × ℝ} (hn : normSq y = 1) (hz : 0 ≤ y.2.2) :
    foldExt y = y := by
  rcases hz.lt_or_eq with hz | hz
  · rw [foldExt_of_mem (fold_upper hn hz).1, (fold_upper hn hz).2]
  · rw [foldExt_of_notMem (notMem_foldDomain hn hz.ge)]
    exact Prod.ext rfl (Prod.ext rfl hz)

theorem foldDown_of_normSq_eq_one {y : ℝ × ℝ × ℝ} (hn : normSq y = 1) (hz : y.2.2 ≤ 0) :
    foldDown y = y := by
  rw [foldDown, foldExt_of_normSq_eq_one (by simpa [normSq, mirror] using hn) (neg_nonneg.2 hz),
    mirror_mirror]

theorem mirror_smul (c : ℝ) (y : ℝ × ℝ × ℝ) : mirror (c • y) = c • mirror y := by
  simp [mirror]

theorem seam_mem_ball (τ : ℝ) {s : ℝ × ℝ × ℝ} (hn : normSq s = 1) (hz : s.2.2 < 0) :
    seam τ s ∈ ball := by
  rcases le_total τ 0 with h | h
  · exact (seam_mem_half h hn hz).1
  · rw [← neg_neg τ, seam_neg]
    exact mirror_mem_ball.2 (seam_mem_half (neg_nonpos.2 h) hn hz).1

/-- The two halves of the seam, as the two folds of the radial collar. -/
theorem seam_eq_foldExt {τ : ℝ} (hτ : τ ≤ 0) {s : ℝ × ℝ × ℝ} (hn : normSq s = 1)
    (hz : s.2.2 < 0) : foldExt (Real.exp τ • s) = seam τ s := by
  rw [← unfold_seam τ hn hz, foldExt_unfold (seam_mem_half hτ hn hz)]

theorem seam_eq_foldDown {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ × ℝ × ℝ} (hn : normSq s = 1)
    (hz : s.2.2 < 0) : foldDown (Real.exp (-τ) • mirror s) = seam τ s := by
  rw [foldDown, mirror_smul, mirror_mirror, seam_eq_foldExt (neg_nonpos.2 hτ) hn hz, seam_neg,
    mirror_mirror]

/-- The seam collar is a local diffeomorphism into the ball at the open equatorial disc. -/
theorem isLocalDiffeomorphAt_seam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {ι : X → ℝ × ℝ × ℝ} (hι : Manifold.IsSmoothDomain I ι)
    {Φ : ℝ × (sphere 1).carrier → X}
    (hΦ : ∀ τ s, (crd s).2.2 < 0 → ι (Φ (τ, s)) = seam τ (crd s))
    {s : (sphere 1).carrier} (hs : (crd s).2.2 < 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) I ∞ Φ (0, s) := by
  have hcz : Continuous fun p : ℝ × (sphere 1).carrier => (crd p.2).2.2 :=
    (continuous_snd.comp (continuous_snd.comp isSmoothDomain_crd.contMDiff.continuous)).comp
      continuous_snd
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℝ × (ℝ × ℝ × ℝ)) ∞
      (fun p : ℝ × (sphere 1).carrier => (p.1, crd p.2)) :=
    contMDiff_fst.prodMk_space (isSmoothDomain_crd.contMDiff.comp contMDiff_snd)
  have hseam : ∀ p : ℝ × (sphere 1).carrier, (crd p.2).2.2 < 0 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        (fun q : ℝ × (sphere 1).carrier => seam q.1 (crd q.2)) p := fun p hp =>
    (contDiffAt_seam (p := (p.1, crd p.2)) hp.ne).contMDiffAt.comp p (hpair p)
  set O := {p : ℝ × (sphere 1).carrier | (crd p.2).2.2 < 0}
  have hO : IsOpen O := isOpen_lt hcz continuous_const
  set S := O ∩ (fun q : ℝ × (sphere 1).carrier => seam q.1 (crd q.2)) ⁻¹' seamTarget
  have hS : IsOpen S :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hseam p hp).continuousAt.continuousWithinAt)
      hO isOpen_seamTarget
  have hmemS : ((0 : ℝ), s) ∈ S := by
    refine ⟨hs, ?_⟩
    have hn := normSq_crd s
    simp only [normSq] at hn
    have h0 : seam 0 (crd s) = ((crd s).1, (crd s).2.1, 0) := by simp [seam]
    show seam 0 (crd s) ∈ seamTarget
    rw [h0]
    have hpos : 0 < 1 - (crd s).1 ^ 2 - (crd s).2.1 ^ 2 := by nlinarith
    have hr := rad_pos (q := ((crd s).1, (crd s).2.1, (0 : ℝ))) hpos
    exact ⟨hpos, by simp only; linarith, by simp only; linarith⟩
  choose lift hlift using fun x : X => fun (h : ι x ∈ seamTarget) =>
    exists_crd (seam_seamInv h).1
  classical
  let γ : X → ℝ × (sphere 1).carrier := fun x =>
    if h : ι x ∈ seamTarget then ((seamInv (ι x)).1, lift x h) else (0, s)
  have hγ : ∀ x, ι x ∈ seamTarget → (γ x).1 = (seamInv (ι x)).1 ∧
      crd (γ x).2 = (seamInv (ι x)).2 := fun x h => by
    simp only [γ, dif_pos h]
    exact ⟨trivial, hlift x h⟩
  have hU : IsOpen (ι ⁻¹' seamTarget) := isOpen_seamTarget.preimage hι.contMDiff.continuous
  refine hι.isLocalDiffeomorphAt (γ := γ) (S := S) (U := ι ⁻¹' seamTarget) hS hU ?_ ?_ ?_ ?_
    ?_ ?_ hmemS
  · intro p hp
    show ι (Φ (p.1, p.2)) ∈ seamTarget
    rw [hΦ _ _ hp.1]
    exact hp.2
  · intro x hx
    obtain ⟨h1, h2⟩ := hγ x hx
    refine ⟨by show (crd (γ x).2).2.2 < 0; rw [h2]; exact (seam_seamInv hx).2.1, ?_⟩
    show seam (γ x).1 (crd (γ x).2) ∈ seamTarget
    rw [h1, h2, (seam_seamInv hx).2.2]
    exact hx
  · intro p hp
    have he : ι (Φ p) = seam p.1 (crd p.2) := hΦ p.1 p.2 hp.1
    have hx : ι (Φ p) ∈ seamTarget := he ▸ hp.2
    obtain ⟨h1, h2⟩ := hγ _ hx
    rw [he, seamInv_seam _ (normSq_crd _) hp.1] at h1 h2
    exact Prod.ext h1 (injective_crd h2)
  · intro x hx
    obtain ⟨h1, h2⟩ := hγ x hx
    apply hι.injective
    show ι (Φ ((γ x).1, (γ x).2)) = ι x
    rw [hΦ _ _ (by rw [h2]; exact (seam_seamInv hx).2.1), h1, h2, (seam_seamInv hx).2.2]
  · intro p hp
    refine ((hseam p hp.1).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hO.mem_nhds hp.1] with q hq
    exact hΦ q.1 q.2 hq
  · intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hev : ∀ᶠ y in 𝓝 x, ι y ∈ seamTarget := hU.mem_nhds hx
    have hinv := (contDiffAt_seamInv (q := ι x) hx).contMDiffAt.comp x (hι.contMDiff x)
    have hfst : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => (γ y).1) x :=
      ((contDiff_fst.contMDiff.contMDiffAt).comp x hinv).congr_of_eventuallyEq
        (hev.mono fun y hy => (hγ y hy).1)
    have hsnd : ContMDiffAt I (𝓡∂ (1 + 1)) ∞ (fun y => (γ y).2) x :=
      isSmoothDomain_crd.lift _ _ x (((contDiff_snd.contMDiff.contMDiffAt).comp x
        hinv).congr_of_eventuallyEq (hev.mono fun y hy => (hγ y hy).2))
    exact hfst.prodMk hsnd

end HalfBall

namespace CSig

/-- A surface glued to a surface without points is the surface. -/
theorem isGluing_empty_left {N : ClosedOrientedManifold 1} (F : BordismB (empty 1) (empty 1))
    [IsEmpty F.carrier] (S : BordismB (empty 1) N) :
    BordismB.IsGluing F S S (fun w => isEmptyElim w) id :=
  BordismB.IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
    (fun w => isEmptyElim w) injective_id (by simp)
    (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => S.orientation.preservesAt_id w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩

/-- A closed surface followed by a surface without points is the surface. -/
theorem isGluing_empty_right (S F : BordismB (empty 1) (empty 1)) [IsEmpty F.carrier] :
    BordismB.IsGluing S F S id (fun w => isEmptyElim w) :=
  BordismB.IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w)
    injective_id (fun w => isEmptyElim w) (by simp)
    (fun _ w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => S.orientation.preservesAt_id w)
    (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

/-- **A cup and a cap.**  There are a non-empty object `A` and 1-morphisms `f` into it and `g`
out of it whose surfaces glue along the circle of `A`, and whose bounding balls glue along the
disc bounding that circle, to a sphere with a ball. -/
theorem exists_cupCap :
    ∃ (U A : Obj) (f : Hom U A) (g : Hom A U) (h : Hom U U)
      (a₁ : f.bordism.carrier → h.bordism.carrier) (a₂ : g.bordism.carrier → h.bordism.carrier)
      (k₁ : f.bounding.carrier → h.bounding.carrier)
      (k₂ : g.bounding.carrier → h.bounding.carrier),
      Nonempty A.manifold.carrier ∧ (ConnectedSpace f.bounding.carrier ∧
        ConnectedSpace g.bounding.carrier ∧ ConnectedSpace h.bounding.carrier) ∧
        f.IsGluing g h a₁ a₂ k₁ k₂ := by
  obtain ⟨N, L, j, hNc, hLc, hgl, hjrange, hjint⟩ := exists_hemisphere
  obtain ⟨V, ι, hι, hrange, hor, hVc, ε, hε, hcol⟩ := exists_expBall
  obtain ⟨k₁, k₂, hkc, hkinj, hkcov, hk₁, hk₂, hl₁, hl₂⟩ :=
    exists_halves (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1))) hι hrange hor
  have hCc : ConnectedSpace (sphere 1).carrier := by
    have : ConnectedSpace SphereMirror.S2 := Manifold.connectedSpace_sphere 2
    exact chg.toHomeomorph.surjective.connectedSpace chg.continuous
  have hcc : ∀ {P W : Type} [TopologicalSpace P] [TopologicalSpace W] [ConnectedSpace P]
      [ConnectedSpace W] (i : P → W), IsComponentwise i := fun i =>
    ⟨fun w => ⟨Classical.arbitrary _, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩, fun x y _ => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _⟩
  let U : Obj := Obj.empty
  have : IsEmpty U.bounding.carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty U.bounding.reverse.carrier := inferInstanceAs (IsEmpty Empty)
  have : ConnectedSpace L.reverse.carrier := hLc
  let A : Obj := ⟨N, L.reverse, hcc _⟩
  have hgl' : BordismB.IsGluing L.reverse A.bounding.reverse (sphere 1)
      (SphereMirror.flip ∘ j) j := by
    obtain ⟨hc, hi, hcov, hl, hr, hb, hin, hout⟩ := hgl
    refine ⟨hc, hi, hcov, hl, fun w hw => ⟨(hr w hw).1, ?_⟩, hb, hin, hout⟩
    show (-(-L.orientation)).PreservesAt _ j w
    rw [Manifold.Orientation.neg_neg]
    exact (hr w hw).2
  let f : Hom U A :=
    { bordism := L.reverse
      closed := sphere 1
      inclIn := (SphereMirror.flip ∘ j) ∘ fun w => isEmptyElim w
      inclBordism := SphereMirror.flip ∘ j
      inclOut := j
      isClosedUp := ⟨L.reverse, _, id, SphereMirror.flip ∘ j,
        isGluing_empty_left U.bounding L.reverse, hgl', rfl, rfl⟩
      bounding := V
      componentwise := hcc _ }
  let g : Hom A U :=
    { bordism := L
      closed := sphere 1
      inclIn := SphereMirror.flip ∘ j
      inclBordism := j
      inclOut := fun w => isEmptyElim w
      isClosedUp := ⟨sphere 1, SphereMirror.flip ∘ j, j, id, hgl,
        isGluing_empty_right (sphere 1) U.bounding.reverse, rfl, rfl⟩
      bounding := V
      componentwise := hcc _ }
  let h : Hom U U :=
    { bordism := sphere 1
      closed := sphere 1
      inclIn := id ∘ fun w => isEmptyElim w
      inclBordism := id
      inclOut := fun w => isEmptyElim w
      isClosedUp := ⟨sphere 1, _, id, id, isGluing_empty_left U.bounding (sphere 1),
        isGluing_empty_right (sphere 1) U.bounding.reverse, rfl, rfl⟩
      bounding := V
      componentwise := hcc _ }
  have hz₀ : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  set e : (sphere 1).carrier → V.carrier := fun s => V.targetCollar (Manifold.halfLineMk 0, s)
  have he : ∀ s, ι (e s) = crd s := fun s => by
    rw [hcol _ s (by rw [hz₀]; exact hε), hz₀, neg_zero, Real.exp_zero, one_smul]
  have hjz : ∀ w, (crd (j w)).2.2 ≤ 0 := fun w => hjrange.le (mem_range_self w)
  have hfix₁ : ∀ s, 0 ≤ (crd s).2.2 → k₁ (e s) = e s := fun s hs => hι.injective (by
    rw [hk₁, he, foldExt_of_normSq_eq_one (normSq_crd s) hs])
  have hfix₂ : ∀ s, (crd s).2.2 ≤ 0 → k₂ (e s) = e s := fun s hs => hι.injective (by
    rw [hk₂, he, foldDown_of_normSq_eq_one (normSq_crd s) hs])
  -- the points folded onto the equatorial disc
  have hface : ∀ y, y ∈ ball → y ∉ foldDomain → ∃ w, crd (j w) = y := fun y _ hd => by
    obtain ⟨-, -, hn, hz⟩ := unfold_equator hd
    obtain ⟨s, hs⟩ := exists_crd hn
    obtain ⟨w, rfl⟩ : s ∈ range j := by
      rw [hjrange]; show (crd s).2.2 ≤ 0; rw [hs]; exact hz
    exact ⟨w, hs⟩
  have hb : ∀ x, ι x ∈ ball := fun x => hrange ▸ mem_range_self x
  refine ⟨U, A, f, g, h, SphereMirror.flip ∘ j, j, k₁, k₂, ?_, ⟨hVc, hVc, hVc⟩, hgl,
    ⟨hkc, hkinj, ⟨hkcov, fun a b => ⟨fun hab => ?_, ?_⟩⟩, fun a ha => ?_, fun b hb' => ?_,
      fun y hy => ?_,
      isCollarOfPiece_comp_prodMap V.isLocalDiffeomorph_targetCollar V.injective_targetCollar
        hgl.continuous_right hgl.2.1.2 fun y hy => (hjint y hy).2,
      isCollarOfPiece_comp_prodMap V.isLocalDiffeomorph_targetCollar V.injective_targetCollar
        hgl.continuous_left hgl.2.1.1 fun y hy =>
          (hjint y hy).2.comp _ _ (SphereMirror.flip.isLocalDiffeomorph _)⟩,
    fun p => isEmptyElim p, fun p => ?_, fun p => ?_, fun p => isEmptyElim p⟩
  · exact ⟨Classical.arbitrary N.carrier⟩
  · have h' : foldExt (ι a) = foldDown (ι b) := by rw [← hk₁, ← hk₂, hab]
    have ha : ι a ∉ foldDomain := fun hd => by
      have h1 := fold_snd_pos hd
      rw [← foldExt_of_mem hd, h'] at h1
      exact absurd h1 (not_lt.2 (neg_nonpos.2 (foldExt_mem_half (mirror_mem_ball.2 (hb b))).2))
    have hz : (foldExt (ι a)).2.2 = 0 := by rw [foldExt_of_notMem ha]
    have hm : foldExt (mirror (ι b)) = foldExt (ι a) := by
      have h1 := congrArg mirror h'
      rw [foldDown, mirror_mirror] at h1
      rw [← h1]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show -(foldExt (ι a)).2.2 = _
      rw [hz, neg_zero]
    have hab' : mirror (ι b) = ι a := by
      rw [← unfold_foldExt (mirror (ι b)), hm, unfold_foldExt]
    obtain ⟨w, hw⟩ := hface _ (hb a) ha
    refine ⟨w, hι.injective ?_, hι.injective ?_⟩
    · show ι a = ι (e (j w))
      rw [he, hw]
    · show ι b = ι (e (SphereMirror.flip (j w)))
      rw [he, crd_flip, hw, ← hab', mirror_mirror]
  · rintro ⟨w, rfl, rfl⟩
    show k₁ (e (j w)) = k₂ (e (SphereMirror.flip (j w)))
    apply hι.injective
    have hn := normSq_crd (j w)
    rw [hk₁, hk₂, he, he, crd_flip, foldDown, mirror_mirror,
      foldExt_of_notMem (notMem_foldDomain hn (hjz w))]
    simp [mirror]
  · refine hl₁ a (by_contra fun hd => ha ?_)
    obtain ⟨w, hw⟩ := hface _ (hb a) hd
    exact ⟨(Manifold.halfLineMk 0, w), hz₀, hι.injective (by
      show ι (e (j w)) = ι a
      rw [he, hw])⟩
  · refine hl₂ b (by_contra fun hd => hb' ?_)
    obtain ⟨w, hw⟩ := hface _ (mirror_mem_ball.2 (hb b)) hd
    exact ⟨(Manifold.halfLineMk 0, w), hz₀, hι.injective (by
      show ι (e (SphereMirror.flip (j w))) = ι b
      rw [he, crd_flip, hw, mirror_mirror])⟩
  · obtain ⟨hzy, hjl⟩ := hjint y hy
    have hlift : ∀ τ s, (crd s).2.2 < 0 → ∃ x, ι x = seam τ (crd s) := fun τ s hs =>
      hrange.ge (seam_mem_ball τ (normSq_crd s) hs)
    classical
    let Φ : ℝ × (sphere 1).carrier → V.carrier := fun p =>
      if hs : (crd p.2).2.2 < 0 then (hlift p.1 p.2 hs).choose else e p.2
    have hΦ : ∀ τ s, (crd s).2.2 < 0 → ι (Φ (τ, s)) = seam τ (crd s) := fun τ s hs => by
      simp only [Φ, dif_pos hs]
      exact (hlift τ s hs).choose_spec
    have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1)))
        ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (Φ ∘ Prod.map id j) (0, y) :=
      IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0) hjl)
        (isLocalDiffeomorphAt_seam hι hΦ hzy)
    refine h2.congr_of_eventuallyEq ?_
    have hjcont : Continuous j := hgl.continuous_right
    have hnb : {p : ℝ × L.carrier | |p.1| < ε ∧ (crd (j p.2)).2.2 < 0} ∈ 𝓝 ((0 : ℝ), y) := by
      refine ((isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt (((continuous_snd.comp (continuous_snd.comp
          isSmoothDomain_crd.contMDiff.continuous)).comp hjcont).comp continuous_snd)
          continuous_const)).mem_nhds ⟨?_, hzy⟩
      show |(0 : ℝ)| < ε
      rwa [abs_zero]
    filter_upwards [hnb] with p hp
    obtain ⟨hτ, hz⟩ := hp
    apply hι.injective
    show _ = ι (Φ (p.1, j p.2))
    rw [hΦ _ _ hz]
    unfold BordismB.seamBicollar
    split_ifs with hneg
    · have hc : (Manifold.halfLineMk (-p.1)).1 0 = -p.1 :=
        Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 hneg)
      show ι (k₁ (V.targetCollar (Manifold.halfLineMk (-p.1), j p.2))) = _
      rw [hk₁, hcol _ _ (by rw [hc]; linarith [(abs_lt.1 hτ).1]), hc, neg_neg]
      exact seam_eq_foldExt hneg (normSq_crd _) hz
    · have hpos : 0 ≤ p.1 := (not_le.1 hneg).le
      have hc : (Manifold.halfLineMk p.1).1 0 = p.1 := Manifold.halfLineCoord_mk_of_nonneg hpos
      show ι (k₂ (V.targetCollar (Manifold.halfLineMk p.1, SphereMirror.flip (j p.2)))) = _
      rw [hk₂, hcol _ _ (by rw [hc]; exact (abs_lt.1 hτ).2), hc, crd_flip]
      exact seam_eq_foldDown hpos (normSq_crd _) hz
  · show e (SphereMirror.flip (j p)) = k₁ (e (SphereMirror.flip (j p)))
    rw [hfix₁]
    rw [crd_flip]
    exact neg_nonneg.2 (hjz p)
  · show e (j p) = k₂ (e (j p))
    rw [hfix₂ _ (hjz p)]

end CSig

end BordismB
