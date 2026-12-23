/-
Thin bands along families of framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.AxisFields
import Canon.Bridge.Proofs.Skein.Marked.Subband
import Canon.Bridge.Proofs.Skein.Marked.Thin
import Canon.Bridge.Proofs.Skein.RetractedFamily

/-!
# Thin bands along families of framed curves

Let a family of maps of strips and rectangles carry, along lines of levels, a family of systems
of framed curves, transversally to the framings.  Made thin
about these lines, the maps are, uniformly in the parameter, systems of bands with the curves as
axes: they are embedded and disjoint, good, and their ends are horizontal with one point each
over the marked points.

## Main definitions and results

* `Skein.MarkedBridge.levelMap`, `Skein.MarkedBridge.levelThin`: thinning about a line of levels.
* `Skein.MarkedBridge.IsGermFamily`: the hypotheses.
* `Skein.MarkedBridge.IsGermFamily.exists_pos_forall_thin`: the thin bands.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  {n m : ℕ}

/-! ### Thinning about a line of levels -/

/-- The shrinking of the levels by `r` towards the line of levels between `e false` and
`e true`. -/
def levelMap (e : Bool → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, levelLine (e false) (e true) p.1 + r * (p.2 - levelLine (e false) (e true) p.1))

/-- The rectangles made thin about lines of levels. -/
def levelThin (e : Fin m → Bool → ℝ) (r : ℝ) (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) :
    ℝ × ℝ → F × ℝ :=
  a j ∘ levelMap (e j) r

theorem levelLine_endTime (e : Bool → ℝ) (b : Bool) :
    levelLine (e false) (e true) (endTime b) = e b := by
  cases b <;> simp [levelLine, endTime]

theorem levelLine_mem {e : Bool → ℝ} (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : levelLine (e false) (e true) t ∈ Icc (-1 : ℝ) 1 :=
  (convex_Icc (-1 : ℝ) 1) (he false) (he true) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem levelMap_line (e : Bool → ℝ) (r t : ℝ) :
    levelMap e r (t, levelLine (e false) (e true) t) = (t, levelLine (e false) (e true) t) := by
  simp [levelMap]

theorem mapsTo_levelMap {e : Bool → ℝ} (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : MapsTo (levelMap e r) bandRect bandRect := fun p hp =>
  ⟨hp.1, by
    have h := (convex_Icc (-1 : ℝ) 1) (levelLine_mem he hp.1) hp.2 (sub_nonneg.2 hr.2) hr.1
      (sub_add_cancel 1 r)
    rw [smul_eq_mul, smul_eq_mul] at h
    show _ + r * (p.2 - _) ∈ Icc (-1 : ℝ) 1
    convert h using 1
    ring⟩

theorem abs_levelMap_sub_le {e : Bool → ℝ} (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    |(levelMap e r p).2 - levelLine (e false) (e true) (levelMap e r p).1| ≤ 2 * r := by
  obtain ⟨h1, h2⟩ := levelLine_mem he hp.1
  obtain ⟨h3, h4⟩ := hp.2
  show |levelLine _ _ p.1 + r * (p.2 - levelLine _ _ p.1) - levelLine _ _ p.1| ≤ _
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hr, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hr

theorem levelMap_injective {e : Bool → ℝ} {r : ℝ} (hr : r ≠ 0) : Injective (levelMap e r) :=
  fun p q h => by
    have h1 : p.1 = q.1 := (congrArg Prod.fst h :)
    have h2 : levelLine (e false) (e true) p.1 + r * (p.2 - levelLine (e false) (e true) p.1) =
        levelLine (e false) (e true) q.1 + r * (q.2 - levelLine (e false) (e true) q.1) :=
      congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (sub_left_inj.1 (mul_left_cancel₀ hr (add_left_cancel h2)))

theorem contDiff_levelMap (e : Bool → ℝ) (r : ℝ) : ContDiff ℝ ∞ (levelMap e r) := by
  unfold levelMap levelLine
  fun_prop

theorem hasFDerivAt_levelMap (e : Bool → ℝ) (r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (levelMap e r) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((1 - r) * (e true - e false)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        r • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hlin : levelMap e r = fun q : ℝ × ℝ =>
      (q.1, (1 - r) * (e true - e false) * q.1 + r * q.2 + (1 - r) * e false) := by
    funext q
    simp only [levelMap, levelLine, Prod.mk.injEq, true_and]
    ring
  rw [hlin]
  exact hasFDerivAt_fst.prodMk
    (((hasFDerivAt_fst.const_mul _).add (hasFDerivAt_snd.const_mul r)).add_const _)

/-- Frames of a band changed along it and scaled across it. -/
theorem linearIndependent_change {v w X : Vec3} (h : LinearIndependent ℝ ![v, w, X]) (a : ℝ)
    {r : ℝ} (hr : r ≠ 0) : LinearIndependent ℝ ![v + a • w, r • w, X] := by
  refine Fintype.linearIndependent_iff.2 fun x hx => ?_
  have := Fintype.linearIndependent_iff.1 h ![x 0, x 0 * a + x 1 * r, x 2] (by
    rw [← hx]
    simp [Fin.sum_univ_three, smul_smul, add_smul, add_assoc])
  intro i
  have h0 : x 0 = 0 := this 0
  have h1 : x 0 * a + x 1 * r = 0 := this 1
  rw [h0, zero_mul, zero_add] at h1
  fin_cases i
  exacts [h0, (mul_eq_zero.1 h1).resolve_right hr, this 2]

variable [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem mfderivWithin_levelMap {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {e : Bool → ℝ}
    (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (g ∘ levelMap e r) bandRect p v : Vec3) =
      v.1 • bandVel g (levelMap e r p) +
        ((1 - r) * (e true - e false) * v.1 + r * v.2) • bandAcross g (levelMap e r p) := by
  have h := ((hg _ (mapsTo_levelMap he hr hp)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp p
    (hasFDerivAt_levelMap e r p).hasFDerivWithinAt.hasMFDerivWithinAt (mapsTo_levelMap he hr)
  exact (DFunLike.congr_fun (h.mfderivWithin (uniqueDiffOn_rect p hp).uniqueMDiffWithinAt) v).trans
    ((band_apply g _ _).trans (by simp; rfl))

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem bandVel_levelMap {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {e : Bool → ℝ}
    (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : bandVel (g ∘ levelMap e r) p = bandVel g (levelMap e r p) +
      ((1 - r) * (e true - e false)) • bandAcross g (levelMap e r p) :=
  (mfderivWithin_levelMap hg he hr hp _).trans (by simp; rfl)

omit [IsManifold (𝓡∂ 2) ∞ F] in
theorem bandAcross_levelMap {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {e : Bool → ℝ}
    (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    bandAcross (g ∘ levelMap e r) p = r • bandAcross g (levelMap e r p) :=
  (mfderivWithin_levelMap hg he hr hp _).trans (by simp; rfl)

omit [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A closed set missed on a level set of a compact set is missed near it. -/
theorem exists_pos_forall_notMem_of_isCompact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {g : X → Y} (hg : ContinuousOn g K)
    {Z : Set Y} (hZ : IsClosed Z) {h : X → ℝ} (hh : Continuous h)
    (h0 : ∀ x ∈ K, h x ≤ 0 → g x ∉ Z) : ∃ δ > 0, ∀ x ∈ K, h x ≤ δ → g x ∉ Z := by
  have hS : IsCompact (K ∩ g ⁻¹' Z) :=
    hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hZ) inter_subset_left
  rcases (K ∩ g ⁻¹' Z).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx _ hgx => notMem_empty x (he ▸ ⟨hx, hgx⟩)⟩
  · obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne hh.continuousOn
    have hz0 : 0 < h z := lt_of_not_ge fun h' => h0 z hz.1 h' hz.2
    exact ⟨h z / 2, half_pos hz0, fun x hx hxδ hgx =>
      absurd (isMinOn_iff.1 hmin x ⟨hx, hgx⟩) (by linarith)⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a curve along a line of levels. -/
theorem arcVelocity_of_line {g : ℝ × ℝ → F × ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {e : Bool → ℝ}
    (he : ∀ b, e b ∈ Icc (-1 : ℝ) 1) {γ : ℝ → F × ℝ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = g (t, levelLine (e false) (e true) t)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity γ t = bandVel g (t, levelLine (e false) (e true) t) +
      (e true - e false) • bandAcross g (t, levelLine (e false) (e true) t) := by
  set L : ℝ → ℝ := levelLine (e false) (e true) with hL
  have ev : arcVelocity γ t = arcVelocity (fun x => g (x, L x)) t :=
    DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
      (f₁ := γ) (f := fun x => g (x, L x)) (x := t) hγ (hγ t ht)) (1 : ℝ)
  have e1 : L = fun x => x * (e true - e false) + e false := by
    funext x
    simp only [hL, levelLine]
    ring
  have hd : HasDerivAt (fun x => ((x, L x) : ℝ × ℝ)) ((1 : ℝ), e true - e false) t := by
    refine (hasDerivAt_id' t).prodMk ?_
    rw [e1]
    simpa using ((hasDerivAt_id' t).mul_const (e true - e false)).add_const (e false)
  rw [ev, arcVelocity_comp hg (γ := fun x => ((x, L x) : ℝ × ℝ))
      (by rw [e1]; fun_prop) (fun x hx => ⟨hx, levelLine_mem he hx⟩) ht,
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), one_smul]

/-! ### Families of germs -/

/-- A family of maps of strips and rectangles which carry a family of systems of framed curves
along lines of levels, transversally to the framings, with horizontal ends over the boundary. -/
structure IsGermFamily (B : Set F) (C : ℝ → Fin n → ℝ × ℝ → F × ℝ)
    (A : ℝ → Fin m → ℝ × ℝ → F × ℝ) (e : ℝ → Fin m → Bool → ℝ)
    (loop : ℝ → Fin n → ℝ → FramedPoint F) (arc : ℝ → Fin m → ℝ → FramedPoint F) : Prop where
  deformation : IsSmoothBandDeformation thickeningModel C A
  periodic : ∀ u i s x, C u i (s + 1, x) = C u i (s, x)
  level_smooth : ∀ j b, ContDiff ℝ ∞ fun u => e u j b
  level_mem : ∀ u j b, e u j b ∈ Icc (-1 : ℝ) 1
  boundary : ∀ u j, ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 →
    A u j p ∈ thickeningModel.boundary (F × ℝ)
  horizontal : ∀ u j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
    (A u j p).2 = (A u j q).2
  curves : ∀ u, IsMarkedCurves B (loop u) (arc u)
  loop_proj : ∀ u i t, (loop u i t).proj = C u i (t, 0)
  loop_frame : ∀ u i t, LinearIndependent ℝ
    ![loopVel (C u i) (t, 0), loopAcross (C u i) (t, 0), (loop u i t).vector]
  arc_proj : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc u j t).proj = A u j (t, levelLine (e u j false) (e u j true) t)
  arc_frame : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![bandVel (A u j) (t, levelLine (e u j false) (e u j true) t),
      bandAcross (A u j) (t, levelLine (e u j false) (e u j true) t), (arc u j t).vector]

section Thin

variable {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
  {e : ℝ → Fin m → Bool → ℝ} {loop : ℝ → Fin n → ℝ → FramedPoint F}
  {arc : ℝ → Fin m → ℝ → FramedPoint F}

namespace IsGermFamily

theorem smooth_rect (h : IsGermFamily B C A e loop arc) (u : ℝ) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (A u j) bandRect :=
  (h.deformation.2 j).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    fun _ hp => ⟨trivial, hp⟩

theorem smooth_loop (h : IsGermFamily B C A e loop arc) (u : ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (C u i) :=
  (h.deformation.1 i).comp (contDiff_const.prodMk contDiff_id).contMDiff

theorem continuous_gap (h : IsGermFamily B C A e loop arc) (j : Fin m) :
    Continuous fun z : ℝ × ℝ × ℝ =>
      |z.2.2 - levelLine (e z.1 j false) (e z.1 j true) z.2.1| := by
  have h0 := (h.level_smooth j false).continuous
  have h1 := (h.level_smooth j true).continuous
  unfold levelLine
  fun_prop

/-- The annuli of the family, made thin, are families of annuli. -/
theorem exists_pos_annuli [T2Space F] (h : IsGermFamily B C A e loop arc) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ w : ℝ, 0 < w → w ≤ δ →
      IsBandFamily thickeningModel (thinBand w (C u)) :=
  exists_pos_forall_isBandFamily_thinBand (I := thickeningModel)
    (Φ := C) h.deformation.1 fun u _ =>
      OtherBridge.isBandGerm_of_linearIndependent (h.smooth_loop u) (h.periodic u)
      (fun i s => by
        refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
        have := Fintype.linearIndependent_iff.1 (h.loop_frame u i s) ![x, y, 0]
          (by
            have hxy' : x • loopVel (C u i) (s, 0) + y • loopAcross (C u i) (s, 0) = 0 := hxy
            simpa [Fin.sum_univ_three] using hxy')
        exact ⟨this 0, this 1⟩)
      (fun i k s s' he => (h.curves u).loops.injective i k s s'
        (by rwa [h.loop_proj, h.loop_proj]))
      fun i s => by
        refine (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
        have := (h.curves u).loop_interior i s
        rw [h.loop_proj] at this
        exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
          (TangleStack.mem_boundary_prod_real_iff.1 hb) this

/-- Near the line each rectangle of the family is an embedded band, good at its ends. -/
theorem exists_pos_rect [T2Space F] (h : IsGermFamily B C A e loop arc) (j : Fin m) :
    ∃ δ > 0, (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect,
      |p.2 - levelLine (e u j false) (e u j true) p.1| ≤ δ →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (A u j) bandRect p) ∧
      (A u j p ∈ thickeningModel.boundary (F × ℝ) ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (p.1 = 0 ∨ p.1 = 1 → (bandVel (A u j) p).1 0 ≠ 0)) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, InjOn (A u j)
      {p ∈ bandRect | |p.2 - levelLine (e u j false) (e u j true) p.1| ≤ δ} := by
  set L : ℝ → ℝ → ℝ := fun u => levelLine (e u j false) (e u j true) with hLdef
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ bandRect) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKsub : Icc (0 : ℝ) 1 ×ˢ bandRect ⊆ univ ×ˢ bandRect := prod_mono_left (subset_univ _)
  have hmem : ∀ u t, t ∈ Icc (0 : ℝ) 1 → (t, L u t) ∈ bandRect :=
    fun u t ht => ⟨ht, levelLine_mem (h.level_mem u j) ht⟩
  obtain ⟨δ, hδ, hnear, hinj⟩ := exists_pos_forall_isBand_near (P := ℝ)
    (Φ := fun _ : Fin 1 => fun x => A x.1 j x.2) (fun _ => h.deformation.2 j)
    (fun _ x hx => h.boundary x.1 j x.2 hx.2) hK hKsub
    (h := fun x => |x.2.2 - L x.1 x.2.1|) (h.continuous_gap j)
    (fun _ x hx h0 => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = L u t := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' : v.1 • bandVel (A u j) (t, L u t) + v.2 • bandAcross (A u j) (t, L u t) = 0 :=
        (band_apply (A u j) (t, L u t) v).symm.trans hv
      have := Fintype.linearIndependent_iff.1 (h.arc_frame u j t hx.2.1) ![v.1, v.2, 0] (by
        simpa [Fin.sum_univ_three] using hv')
      exact Prod.ext (this 0) (this 1))
    (fun i k x hx y hy h0 h0' he heq => by
      obtain ⟨u, t, s⟩ := x
      obtain ⟨u', t', s'⟩ := y
      obtain rfl : u = u' := he
      obtain rfl : s = L u t := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      obtain rfl : s' = L u t' := sub_eq_zero.1 (abs_nonpos_iff.1 h0')
      obtain ⟨-, rfl⟩ := (h.curves u).injective j j t hx.2.1 t' hy.2.1
        (by rw [h.arc_proj u j t hx.2.1, h.arc_proj u j t' hy.2.1]; exact heq)
      exact ⟨Subsingleton.elim i k, rfl⟩)
    (fun _ x hx h0 hb => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = L u t := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      by_contra hne
      push Not at hne
      have := (h.curves u).arc_interior j t ⟨hx.2.1.1.lt_of_ne' hne.1, hx.2.1.2.lt_of_ne hne.2⟩
      rw [h.arc_proj u j t hx.2.1] at this
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (TangleStack.mem_boundary_prod_real_iff.1 hb) this)
    fun _ x hx h0 hte => by
      obtain ⟨u, t, s⟩ := x
      obtain rfl : s = L u t := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      show (bandVel (A u j) (t, L u t)).1 0 ≠ 0
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
        rcases hte with e' | e'
        exacts [⟨false, e'.symm⟩, ⟨true, e'.symm⟩]
      have htr := (h.curves u).transverse j b
      rw [arcVelocity_of_line (h.smooth_rect u j) (h.level_mem u j) (h.arc_proj u j) hx.2.1,
        Prod.fst_add, PiLp.add_apply, Prod.smul_fst, PiLp.smul_apply,
        bandAcross_fst_end (h.smooth_rect u j) (hmem u _ hx.2.1)
          (fun y hy => h.boundary u j _ ⟨hx.2.1, hy⟩ hte), smul_zero, add_zero] at htr
      exact htr
  refine ⟨δ, hδ, fun u hu p hp hd => hnear 0 (u, p) ⟨hu, hp⟩ hd, fun u hu p hp q hq heq => ?_⟩
  exact (congrArg Prod.snd (hinj 0 0 (u, p) ⟨hu, hp.1⟩ (u, q) ⟨hu, hq.1⟩ hp.2 hq.2 rfl heq).2 :)

/-- Near their lines different rectangles of the family are disjoint. -/
theorem exists_pos_cross [T2Space F] (h : IsGermFamily B C A e loop arc) (i j : Fin m) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ q ∈ bandRect, i ≠ j →
      |p.2 - levelLine (e u i false) (e u i true) p.1| +
        |q.2 - levelLine (e u j false) (e u j true) q.1| ≤ δ → A u i p ≠ A u j q := by
  set L : ℝ → Fin m → ℝ → ℝ := fun u j => levelLine (e u j false) (e u j true)
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_notMem_of_isCompact
    (K := (Icc (0 : ℝ) 1 ×ˢ bandRect ×ˢ bandRect) ∩ {_x | i ≠ j})
    (g := fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (A x.1 i x.2.1, A x.1 j x.2.2))
    ((isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc))).inter_right (isClosed_const (p := i ≠ j)))
    ((((h.deformation.2 i).continuousOn.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      fun x hx => ⟨trivial, hx.1.2.1⟩).prodMk
      ((h.deformation.2 j).continuousOn.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        fun x hx => ⟨trivial, hx.1.2.2⟩)))
    isClosed_diagonal
    (h := fun x => |x.2.1.2 - L x.1 i x.2.1.1| + |x.2.2.2 - L x.1 j x.2.2.1|)
    (((h.continuous_gap i).comp (continuous_fst.prodMk continuous_snd.fst)).add
      ((h.continuous_gap j).comp
      (continuous_fst.prodMk continuous_snd.snd)))
    fun x hx h0 he => by
      obtain ⟨u, ⟨t, s⟩, t', s'⟩ := x
      obtain ⟨⟨-, ⟨ht, -⟩, ht', -⟩, hne⟩ := hx
      have e1 : s = L u i t := sub_eq_zero.1 (abs_nonpos_iff.1
        (by linarith [abs_nonneg (s' - L u j t')]))
      have e2 : s' = L u j t' := sub_eq_zero.1 (abs_nonpos_iff.1
        (by linarith [abs_nonneg (s - L u i t)]))
      subst e1 e2
      exact hne ((h.curves u).injective i j t ht t' ht'
        (by rw [h.arc_proj u i t ht, h.arc_proj u j t' ht']; exact he)).1
  exact ⟨δ, hδ, fun u hu p hp q hq hne hd => H (u, p, q) ⟨⟨hu, hp, hq⟩, hne⟩ hd⟩

/-- Near the core and the line a loop and a rectangle of the family are disjoint. -/
theorem exists_pos_loop_rect [T2Space F] (h : IsGermFamily B C A e loop arc) (i : Fin n)
    (j : Fin m) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, ∀ q ∈ bandRect,
      |p.2| + |q.2 - levelLine (e u j false) (e u j true) q.1| ≤ δ → C u i p ≠ A u j q := by
  set L : ℝ → Fin m → ℝ → ℝ := fun u j => levelLine (e u j false) (e u j true)
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_notMem_of_isCompact
    (K := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ bandRect)
    (g := fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (C x.1 i x.2.1, A x.1 j x.2.2))
    (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)))
    (((h.deformation.1 i).continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).continuousOn.prodMk
      ((h.deformation.2 j).continuousOn.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
        fun x hx => ⟨trivial, hx.2.2⟩))
    isClosed_diagonal (h := fun x => |x.2.1.2| + |x.2.2.2 - L x.1 j x.2.2.1|)
    (continuous_snd.fst.snd.abs.add ((h.continuous_gap j).comp
      (continuous_fst.prodMk continuous_snd.snd)))
    fun x hx h0 he => by
      obtain ⟨u, ⟨t, s⟩, t', s'⟩ := x
      obtain ⟨-, -, ht', -⟩ := hx
      have e1 : s = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg (s' - L u j t')])
      have e2 : s' = L u j t' := sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith [abs_nonneg s]))
      subst e1 e2
      exact (h.curves u).disjoint i j t t' ht'
        (by rw [h.loop_proj, h.arc_proj u j t' ht']; exact he)
  exact ⟨δ, hδ, fun u hu p hp q hq hd => H (u, p, q) ⟨hu, hp, hq⟩ hd⟩

/-- The marked points at the ends do not move. -/
theorem end_point_eq [T2Space F] (hB : B.Finite) (h : IsGermFamily B C A e loop arc) (u : ℝ)
    (j : Fin m) (b : Bool) : (A u j (endTime b, e u j b)).1 = (arc 0 j (endTime b)).proj.1 := by
  have hp : ∀ u, (arc u j (endTime b)).proj = A u j (endTime b, e u j b) := fun u => by
    rw [h.arc_proj u j _ (endTime_mem b), levelLine_endTime]
  have hc : Continuous fun u => (A u j (endTime b, e u j b)).1 :=
    continuous_fst.comp ((h.deformation.2 j).continuousOn.comp_continuous
      (continuous_id.prodMk (continuous_const.prodMk (h.level_smooth j b).continuous))
      fun u => ⟨trivial, endTime_mem b, h.level_mem u j b⟩)
  have hin : ∀ v, (A v j (endTime b, e v j b)).1 ∈ B := fun v => hp v ▸ (h.curves v).end_mem j b
  rw [hp 0]
  have := hB.to_subtype
  exact isPreconnected_univ.constant_of_mapsTo (T := B)
    (isDiscrete_iff_discreteTopology.2 inferInstance) hc.continuousOn (fun v _ => hin v)
    (mem_univ u) (mem_univ 0)

/-- On the ends, near the lines, the only marked points are those of the arcs. -/
theorem exists_pos_ends [T2Space F] (hB : B.Finite) (h : IsGermFamily B C A e loop arc)
    (j : Fin m) (b : Bool) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, |s - e u j b| ≤ δ →
      (A u j (endTime b, s)).1 ∈ B → (A u j (endTime b, s)).1 = (arc 0 j (endTime b)).proj.1 := by
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_notMem_of_isCompact
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (g := fun x : ℝ × ℝ => (A x.1 j (endTime b, x.2)).1) (isCompact_Icc.prod isCompact_Icc)
    (continuous_fst.comp_continuousOn ((h.deformation.2 j).continuousOn.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun x hx => ⟨trivial, endTime_mem b, hx.2⟩))
    (hB.subset (sdiff_subset (t := {(arc 0 j (endTime b)).proj.1}))).isClosed
    (h := fun x => |x.2 - e x.1 j b|)
    (continuous_snd.sub ((h.level_smooth j b).continuous.comp continuous_fst)).abs
    fun x hx h0 he => by
      obtain ⟨u, s⟩ := x
      obtain rfl : s = e u j b := sub_eq_zero.1 (abs_nonpos_iff.1 h0)
      exact he.2 (h.end_point_eq hB u j b)
  exact ⟨δ, hδ, fun u hu s hs hd hm => by_contra fun hne => H (u, s) ⟨hu, hs⟩ hd ⟨hm, hne⟩⟩

/-- **Thin bands along families of framed curves**, uniformly in the parameter. -/
theorem exists_pos_forall_thin [T2Space F] (hB : B.Finite)
    (h : IsGermFamily B C A e loop arc) :
    ∃ r₀ > 0, ∀ r ∈ Ioc (0 : ℝ) r₀, r ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandSystem thickeningModel (thinBand r (C u)) (levelThin (e u) r (A u)) ∧
      (∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
        (levelThin (e u) r (A u) j p).2 = (levelThin (e u) r (A u) j q).2) ∧
      (∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
        ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (levelThin (e u) r (A u) j p).1 ∈ B) ∧
      (∀ j, IsGood (levelThin (e u) r (A u) j)) ∧
      IsAxis B (thinBand r (C u)) (levelThin (e u) r (A u)) (loop u) (arc u) := by
  set L : ℝ → Fin m → ℝ → ℝ := fun u j => levelLine (e u j false) (e u j true) with hLdef
  obtain ⟨r₁, hr₁, hann⟩ := h.exists_pos_annuli
  choose ε₂ hε₂ hnear hinj using h.exists_pos_rect
  choose ε₃ hε₃ hcross using fun q : Fin m × Fin m => h.exists_pos_cross q.1 q.2
  choose ε₄ hε₄ hloop using fun q : Fin n × Fin m => h.exists_pos_loop_rect q.1 q.2
  choose ε₅ hε₅ hends using fun q : Fin m × Bool => h.exists_pos_ends hB q.1 q.2
  obtain ⟨r₀, hr₀, hr0₁, hr0₂, hr0₃, hr0₄, hr0₅, hr0⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧
      (∀ j, 2 * r₀ ≤ ε₂ j) ∧ (∀ q, 4 * r₀ ≤ ε₃ q) ∧ (∀ q, 3 * r₀ ≤ ε₄ q) ∧
      (∀ q, 2 * r₀ ≤ ε₅ q) ∧ r₀ ≤ 1 := by
    have lim : ∀ (c : ℝ) {ε : ℝ}, 0 < ε → ∀ᶠ r in 𝓝 (0 : ℝ), c * r ≤ ε := fun c ε hε =>
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero c)).eventually
        (eventually_le_nhds hε)
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ r₁ ∧ (∀ j, 2 * r ≤ ε₂ j) ∧ (∀ q, 4 * r ≤ ε₃ q) ∧
        (∀ q, 3 * r ≤ ε₄ q) ∧ (∀ q, 2 * r ≤ ε₅ q) ∧ r ≤ 1 :=
      nhdsWithin_le_nhds ((eventually_le_nhds hr₁).and
        ((eventually_all.2 fun j => lim 2 (hε₂ j)).and
        ((eventually_all.2 fun q => lim 4 (hε₃ q)).and
        ((eventually_all.2 fun q => lim 3 (hε₄ q)).and
        ((eventually_all.2 fun q => lim 2 (hε₅ q)).and (eventually_le_nhds one_pos))))))
    obtain ⟨r, hr, hr'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  refine ⟨r₀, hr₀, fun r hr => ⟨hr.2.trans hr0, fun u hu => ?_⟩⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hr0⟩
  have hm : ∀ j, MapsTo (levelMap (e u j) r) bandRect bandRect := fun j =>
    mapsTo_levelMap (h.level_mem u j) hrI
  have habs : ∀ j, ∀ p ∈ bandRect,
      |(levelMap (e u j) r p).2 - L u j (levelMap (e u j) r p).1| ≤ 2 * r₀ := fun j p hp =>
    (abs_levelMap_sub_le (h.level_mem u j) hr.1.le hp).trans (by linarith [hr.2])
  have hN : ∀ j, ∀ p ∈ bandRect, _ := fun j p hp =>
    hnear j u hu _ (hm j hp) ((habs j p hp).trans (hr0₂ j))
  have hband : ∀ j, IsRectBand (𝓡∂ 2) (levelThin (e u) r (A u) j) := fun j => by
    refine ⟨(h.smooth_rect u j).comp (contDiff_levelMap _ r).contMDiff.contMDiffOn (hm j),
      fun p hp v w hvw => ?_, fun p hp q hq heq => ?_, fun p hp => (hN j p hp).2.1⟩
    · have ev := ((mfderivWithin_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hp v).trans
        (band_apply (A u j) _ (v.1, (1 - r) * (e u j true - e u j false) * v.1 + r * v.2)).symm)
      have ew := ((mfderivWithin_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hp w).trans
        (band_apply (A u j) _ (w.1, (1 - r) * (e u j true - e u j false) * w.1 + r * w.2)).symm)
      have h' := (hN j p hp).1 (ev.symm.trans (Eq.trans hvw ew))
      have h1 : v.1 = w.1 := (congrArg Prod.fst h' :)
      have h2 : (1 - r) * (e u j true - e u j false) * v.1 + r * v.2 =
          (1 - r) * (e u j true - e u j false) * w.1 + r * w.2 := congrArg Prod.snd h'
      rw [h1] at h2
      exact Prod.ext h1 (mul_left_cancel₀ hr.1.ne' (add_left_cancel h2))
    · exact levelMap_injective hr.1.ne' (hinj j u hu ⟨hm j hp, (habs j p hp).trans (hr0₂ j)⟩
        ⟨hm j hq, (habs j q hq).trans (hr0₂ j)⟩ heq)
  have hbs : IsBandSystem thickeningModel (thinBand r (C u)) (levelThin (e u) r (A u)) := by
    refine ⟨hann u hu r hr.1 (hr.2.trans hr0₁), fun j => (hband j).smooth,
      fun j => (hband j).immersion, fun i j p hp q hq heq => ?_, fun j => (hband j).boundary_iff,
      ?_⟩
    · obtain rfl : i = j := by
        by_contra hne
        refine hcross (i, j) u hu _ (hm i hp) _ (hm j hq) hne ?_ heq
        linarith [habs i p hp, habs j q hq, hr0₃ (i, j)]
      exact ⟨rfl, (hband i).injOn hp hq heq⟩
    · rw [Set.disjoint_left]
      rintro z ⟨i, t, s, hs, rfl⟩ hz
      obtain ⟨j, p, hp, heq⟩ := mem_iUnion.1 hz
      have hrs : |r * s| ≤ r₀ := by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_of_le_one_right hr.1.le hs).trans hr.2
      refine hloop (i, j) u hu (Int.fract t, r * s) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        abs_le.1 (hrs.trans hr0)⟩ _ (hm j hp) ?_ ?_
      · linarith [habs j p hp, hr0₄ (i, j)]
      · show C u i (Int.fract t, r * s) = _
        rw [← apply_add_int_of_periodic (h.periodic u i) ⌊t⌋, Int.fract_add_floor]
        exact (thinBand_apply r (C u) i t s).symm.trans heq.symm
  have hhor : ∀ j, ∀ p ∈ bandRect, ∀ q ∈ bandRect, p.1 = q.1 → p.1 = 0 ∨ p.1 = 1 →
      (levelThin (e u) r (A u) j p).2 = (levelThin (e u) r (A u) j q).2 :=
    fun j p hp q hq hpq hpe =>
    h.horizontal u j _ (hm j hp) _ (hm j hq) hpq hpe
  have hline : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      levelThin (e u) r (A u) j (t, L u j t) = (arc u j t).proj := fun j t ht => by
    rw [levelThin, comp_apply, levelMap_line, h.arc_proj u j t ht]
  have huniq : ∀ j (b : Bool) s, s ∈ Icc (-1 : ℝ) 1 →
      (levelThin (e u) r (A u) j (endTime b, s)).1 ∈ B → s = e u j b := by
    intro j b s hs hBs
    have hp : ((endTime b, s) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem b, hs⟩
    have hq : ((endTime b, e u j b) : ℝ × ℝ) ∈ bandRect := ⟨endTime_mem b, h.level_mem u j b⟩
    refine congrArg Prod.snd ((hband j).injOn hp hq (Prod.ext ?_ ?_))
    · refine (hends (j, b) u hu _ (hm j hp).2 ?_ hBs).trans ?_
      · have := habs j _ hp
        simp only [levelMap, hLdef, levelLine_endTime] at this ⊢
        exact this.trans (hr0₅ (j, b))
      · show _ = (A u j _).1
        rw [show levelMap (e u j) r (endTime b, e u j b) = (endTime b, e u j b) by
          simp [levelMap, levelLine_endTime], h.end_point_eq hB]
    · exact hhor j _ hp _ hq rfl (by cases b <;> simp [endTime])
  have hcore : ∀ j, coreLevel B (levelThin (e u) r (A u) j) = L u j := fun j => by
    have key : ∀ b : Bool, endLevel B (levelThin (e u) r (A u) j) (endTime b) = e u j b :=
        fun b => by
      have hex : ∃ s, s ∈ Icc (-1 : ℝ) 1 ∧
          (levelThin (e u) r (A u) j (endTime b, s)).1 ∈ B := by
        refine ⟨e u j b, h.level_mem u j b, ?_⟩
        rw [show e u j b = L u j (endTime b) from (levelLine_endTime (e u j) b).symm,
          hline j _ (endTime_mem b)]
        exact (h.curves u).end_mem j b
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
      exact huniq j b _ h1 h2
    have h0 := key false
    have h1 := key true
    simp only [endTime, cond_false, cond_true] at h0 h1
    rw [coreLevel, h0, h1]
  refine ⟨hbs, hhor, fun j t ht => ?_, fun j p hp hpe => ?_,
    ⟨h.curves u, fun i t => ?_, fun i t => ?_, fun j t ht => ?_, fun j => ⟨?_, fun t ht => ?_,
      (h.curves u).vertical j⟩⟩⟩
  · obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
      rcases ht with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    refine ⟨(endTime b, e u j b), ⟨⟨endTime_mem b, h.level_mem u j b⟩, rfl, ?_⟩, ?_⟩
    · rw [show e u j b = L u j (endTime b) from (levelLine_endTime (e u j) b).symm,
        hline j _ (endTime_mem b)]
      exact (h.curves u).end_mem j b
    · rintro ⟨t', s⟩ ⟨hp, he, hBs⟩
      obtain rfl : t' = endTime b := he
      exact Prod.ext rfl (huniq j b s hp.2 hBs)
  · have h0 := (bandAcross_end (hband j) (hhor j) hp hpe).1
    rw [levelThin, bandAcross_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hp, Prod.smul_fst,
      PiLp.smul_apply, smul_eq_mul] at h0
    rw [levelThin, bandVel_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hp, Prod.fst_add,
      PiLp.add_apply, Prod.smul_fst, PiLp.smul_apply, (mul_eq_zero.1 h0).resolve_left hr.1.ne',
      smul_zero, add_zero]
    exact (hN j p hp).2.2 hpe
  · rw [h.loop_proj, thinBand_apply, mul_zero]
  · rw [(loopVel_loopAcross_thinBand (h.smooth_loop u i) r t).1,
      (loopVel_loopAcross_thinBand (h.smooth_loop u i) r t).2]
    exact linearIndependent_smul_middle (h.loop_frame u i t) hr.1.ne'
  · rw [hcore, hline j t ht]
  · rw [hcore]
    exact ((h.curves u).smooth j).congr fun t ht => framedPoint_ext (hline j t ht) rfl
  · have hmem : (t, L u j t) ∈ bandRect := ⟨ht, levelLine_mem (h.level_mem u j) ht⟩
    rw [hcore, levelThin, bandVel_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hmem,
      bandAcross_levelMap (h.smooth_rect u j) (h.level_mem u j) hrI hmem, hLdef, levelMap_line]
    exact linearIndependent_change (h.arc_frame u j t ht) _ hr.1.ne'

end IsGermFamily

end Thin

end Skein.MarkedBridge
