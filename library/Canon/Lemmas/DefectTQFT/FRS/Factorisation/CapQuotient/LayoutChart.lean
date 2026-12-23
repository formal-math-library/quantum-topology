/-
The chart of the drawing of a gluing cobordism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Drawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Ends

/-!
# The chart of the drawing

The glued cylinder is read by the cylinder over the surface.  Space about the drawing maps into it
by vertical tubes over the marked points off the centres and by the way through the identified
discs about the arches.

## Main definitions

* `DefectTQFT.FRS.CapProjection`: a bordism with the projection of the cylinder.
* `DefectTQFT.FRS.CapProjection.drawingChart`: the chart.

## Main results

* `DefectTQFT.FRS.CapProjection.contMDiffAt_drawingChart`,
  `DefectTQFT.FRS.CapProjection.injOn_drawingChart`: it is an oriented embedding.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Manifold Function
open CGP (tube tubeCentre tubeWidth planeEuclid)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- A bordism from the surface to the folded one with the projection of the cylinder. -/
structure CapProjection (P : ArcPairs S) (glue : S.surface.carrier → T.surface.carrier) where
  /-- The bordism. -/
  space : BordismB S.surface T.surface
  /-- The projection. -/
  proj : Icc (0 : ℝ) 1 × S.surface.carrier → space.carrier
  continuous_proj : Continuous proj
  surjective_proj : Surjective proj
  proj_eq_iff : ∀ a b,
    proj a = proj b ↔ a = b ∨ ((a.1 : ℝ) = 1 ∧ (b.1 : ℝ) = 1 ∧ P.Identified a.2 b.2)
  inCollar_eq : ∀ p, space.inCollar p = proj (cylinderInCollar _ p)
  proj_top : ∀ s ∉ P.openCaps,
    proj (⟨1, right_mem_Icc.2 zero_le_one⟩, s) = space.outEnd (glue s)
  smooth : ∀ a ∉ P.seam, ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ proj a ∧
    ((Manifold.Orientation.icc 0 1).prod S.surface.orientation).PreservesAt space.orientation proj a
  smooth_through : ∀ i, ∀ p ∈ throughDomain,
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (P.through proj i) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        space.orientation (P.through proj i) p
  /-- Up to this height the outgoing collar is that of the cylinder over the safe points. -/
  height : ℝ
  height_pos : 0 < height
  /-- An open set about the marked points off the centres. -/
  safe : Set S.surface.carrier
  isOpen_safe : IsOpen safe
  mark_mem_safe : ∀ m ∈ S.marks, m.pt ∉ P.centres → m.pt ∈ safe
  notMem_closedCaps : ∀ s ∈ safe, s ∉ P.closedCaps
  outCollar_eq : ∀ s ∈ safe, ∀ u, halfLineCoord u < height →
    space.outCollar (u, glue s) = proj (cylinderOutCollar _ (u, s))

/-- A folded surface has such a bordism. -/
theorem IsFolded.nonempty_capProjection {P : ArcPairs S}
    {glue : S.surface.carrier → T.surface.carrier} (hf : IsFolded P glue) :
    Nonempty (CapProjection P glue) := by
  obtain ⟨W, q, hc, hs, hq, hin, htop, hsm, hth, ε, hε, U, hU, hUm, hUc⟩ := hf.exists_bordism
  exact ⟨⟨W, q, hc, hs, hq, hin, htop, hsm, hth, ε, hε, U ∩ P.closedCapsᶜ,
    hU.inter P.isCompact_closedCaps.isClosed.isOpen_compl,
    fun m hm hmc => ⟨hUm m hm hmc, (hf.marks m hm hmc).1⟩, fun s hs => hs.2,
    fun s hs u hu => hUc s hs.1 u hu⟩⟩

/-- The coordinates at a depth along an arch. -/
def depthShape (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (depthAt q.1, q.2.1, q.2.2)

/-- The domain of the coordinates about the arch over a column. -/
def archDomain (n : ℕ) (i : Fin n) : Set (ℝ × ℝ × ℝ) :=
  (exists_archCoord n i).choose

/-- The coordinates about the arch over a column. -/
def archCoord (n : ℕ) (i : Fin n) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  (exists_archCoord n i).choose_spec.choose

/-- The radius about the ends and the coupon in which the coordinates are defined. -/
def archRadius (n : ℕ) (i : Fin n) : ℝ :=
  (exists_archCoord n i).choose_spec.choose_spec.choose

theorem archCoord_spec (n : ℕ) (i : Fin n) :
    IsOpen (archPoint n i '' archDomain n i) ∧ 0 < archRadius n i ∧ archRadius n i < 1 / 3 ∧
      (∀ q ∈ archDomain n i, q.1 ∈ Ioo (0 : ℝ) 1 ∧ ‖throughPlane q‖ < 1 ∧
        ((archPoint n i q).1, (archPoint n i q).2.1) ∈ tube n i ∧
        (archPoint n i q).2.2 ∈ Ioo (0 : ℝ) 1 ∧ archCoord n i (archPoint n i q) = q) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, (s, 0, 0) ∈ archDomain n i) ∧
      (∀ s ∈ Icc (couponBase false) (couponBase true), ∀ a, |a| < archRadius n i →
        (s, a, 0) ∈ archDomain n i) ∧
      (∀ e w a y, 0 < w → w < archRadius n i → |a| < archRadius n i → |y| < archRadius n i →
        DGGPR.Spanning.arcEnd false e w a y ∈ archDomain n i) ∧
      ContDiffOn ℝ ∞ (archCoord n i) (archPoint n i '' archDomain n i) ∧
      (∀ y ∈ archPoint n i '' archDomain n i,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (archCoord n i) y) ∧
      IsOpen (archDomain n i) :=
  (exists_archCoord n i).choose_spec.choose_spec.choose_spec

theorem depthShape_mem {n : ℕ} {i : Fin n} {q : ℝ × ℝ × ℝ} (hq : q ∈ archDomain n i) :
    depthShape q ∈ throughDomain := by
  obtain ⟨h1, h2, -⟩ := (archCoord_spec n i).2.2.2.1 q hq
  exact ⟨abs_depthAt_lt h1, h2⟩

theorem ArcPairs.through_eq {P : ArcPairs S} {X : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → X) (i : Fin P.num) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ throughDomain) :
    P.through q i p = q (topHeight |p.1|, P.cap i (sideOf p.1)
      (discPoint (sideOf p.1) (throughPlane p))) := by
  have h := depth_throughCoord (p := p) (by linarith [(abs_lt.1 hp.1).1])
  show q (topHeight (side (sideOf p.1) * depth (throughCoord p)), _) = _
  rw [h, ← abs_side_mul (sideOf p.1) p.1, abs_of_nonneg (side_sideOf_mul _)]
  rfl

variable {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

namespace CapProjection

variable (G : CapProjection P glue)

theorem through_injective {j k : Fin P.num} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ throughDomain)
    (hp' : p' ∈ throughDomain) (h : P.through G.proj j p = P.through G.proj k p') :
    j = k ∧ p = p' := by
  rw [P.through_eq _ _ hp, P.through_eq _ _ hp'] at h
  have hmem : ∀ {b : Bool} {z : ℝ × ℝ × ℝ}, z ∈ throughDomain →
      discPoint b (throughPlane z) ∈ hemisphere b := fun {b z} hz =>
    ⟨(discPoint_mem b hz.2.le).1, (discPoint_mem b hz.2.le).2⟩
  have ht : ∀ {z : ℝ × ℝ × ℝ}, z ∈ throughDomain →
      ((topHeight |z.1| : Icc (0 : ℝ) 1) : ℝ) = 1 - |z.1| := fun {z} hz => by
    rw [topHeight, projIcc_of_mem _ ⟨by linarith [show |z.1| < 1 from hz.1], by simp⟩]
  rcases (G.proj_eq_iff _ _).1 h with e | ⟨h1, h2, e⟩
  · obtain ⟨rfl, hb, e2⟩ :=
      P.cap_injective j k _ _ _ _ (hmem hp) (hmem hp') (congrArg Prod.snd e)
    have e1 : |p.1| = |p'.1| := by
      have := congrArg (fun a => ((a.1 : Icc (0 : ℝ) 1) : ℝ)) e
      simp only [ht hp, ht hp'] at this
      linarith
    have hσ : p.1 = p'.1 := by
      rcases abs_eq_abs.1 e1 with h' | h'
      · exact h'
      · rcases eq_or_ne p.1 0 with h0 | h0
        · linarith
        · exfalso
          simp only [sideOf, decide_eq_decide, h'] at hb
          rcases lt_or_gt_of_ne h0 with hlt | hlt <;> rw [h'] at hlt
          · linarith [hb.2 (by linarith)]
          · linarith [hb.1 (by linarith)]
    have ha := congrArg Prod.fst e2
    have hb' := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) e2
    simp [discPoint, throughPlane] at ha hb'
    exact ⟨rfl, Prod.ext hσ (Prod.ext ha hb')⟩
  · rw [ht hp] at h1
    rw [ht hp'] at h2
    have h0 : p.1 = 0 := abs_eq_zero.1 (by linarith)
    have h0' : p'.1 = 0 := abs_eq_zero.1 (by linarith)
    obtain ⟨i, r, hr, hc⟩ := e
    simp only [h0, h0', sideOf, le_refl, decide_true] at hc
    have hr' : flipZ r ∈ hemisphere false := by simpa using flipZ_mem_hemisphere hr
    rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
    · exact absurd (P.cap_injective k i true false _ _ (hmem hp') hr' hc).2.1 (by simp)
    · exact absurd (P.cap_injective j i true false _ _ (hmem hp) hr' hc).2.1 (by simp)

theorem through_mem_closedCaps {j : Fin P.num} {p : ℝ × ℝ × ℝ} (hp : p ∈ throughDomain) :
    ∃ a, P.through G.proj j p = G.proj a ∧ a.2 ∈ P.closedCaps := by
  refine ⟨_, P.through_eq _ _ hp, ?_⟩
  exact P.cap_mem_closedCaps j ⟨(discPoint_mem _ hp.2.le).1, (discPoint_mem _ hp.2.le).2⟩

variable {n : ℕ} {D : MarkTubes S n} (L : CapLayout P D)

/-- The tubes about the drawing. -/
def drawingNhd : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ i, (D.mark i).pt ∉ P.centres ∧ (p.1, p.2.1) ∈ tube n i ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧
    D.coord i (p.1, p.2.1) ∈ G.safe} ∪
    ⋃ j, archPoint n (L.col j) '' archDomain n (L.col j)

theorem exists_tube_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ G.drawingNhd L) :
    ∃ i, (p.1, p.2.1) ∈ tube n i := by
  rcases hp with ⟨i, -, hi, -⟩ | hp
  · exact ⟨i, hi⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact ⟨L.col j, ((archCoord_spec n _).2.2.2.1 q hq).2.2.1⟩

open Classical in
/-- The map of the tubes into the glued cylinder. -/
def drawingChart (h : (G.drawingNhd L).Nonempty) (p : ℝ × ℝ × ℝ) : G.space.carrier :=
  if hj : ∃ j, (p.1, p.2.1) ∈ tube n (L.col j) then
    P.through G.proj hj.choose (depthShape (archCoord n (L.col hj.choose) p))
  else
    G.proj (projIcc (0 : ℝ) 1 zero_le_one p.2.2,
      D.coord (if hi : ∃ i, (p.1, p.2.1) ∈ tube n i then hi.choose
        else (G.exists_tube_of_mem L h.some_mem).choose) (p.1, p.2.1))

theorem chart_of_mem_col (h : (G.drawingNhd L).Nonempty) {j : Fin P.num} {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ tube n (L.col j)) :
    G.drawingChart L h p = P.through G.proj j (depthShape (archCoord n (L.col j) p)) := by
  have hj : ∃ j, (p.1, p.2.1) ∈ tube n (L.col j) := ⟨j, hp⟩
  rw [drawingChart, dif_pos hj, L.injective_col (CGP.eq_of_mem_tube hj.choose_spec hp)]

theorem chart_of_mem_free (h : (G.drawingNhd L).Nonempty) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hi : (D.mark i).pt ∉ P.centres) (hp : (p.1, p.2.1) ∈ tube n i) :
    G.drawingChart L h p =
      G.proj (projIcc (0 : ℝ) 1 zero_le_one p.2.2, D.coord i (p.1, p.2.1)) := by
  have hj : ¬ ∃ j, (p.1, p.2.1) ∈ tube n (L.col j) := fun ⟨j, hj⟩ =>
    hi (CGP.eq_of_mem_tube hj hp ▸ L.mark_col_mem_centres j)
  have hi' : ∃ i, (p.1, p.2.1) ∈ tube n i := ⟨i, hp⟩
  rw [drawingChart, dif_neg hj, dif_pos hi', CGP.eq_of_mem_tube hi'.choose_spec hp]

theorem eventuallyEq_chart_col (h : (G.drawingNhd L).Nonempty) {j : Fin P.num}
    {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ tube n (L.col j)) :
    G.drawingChart L h =ᶠ[𝓝 p]
      fun x => P.through G.proj j (depthShape (archCoord n (L.col j) x)) := by
  filter_upwards [((CGP.isOpen_tube n _).preimage
    (show Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop)).mem_nhds hp] with x hx
  exact G.chart_of_mem_col L h hx

theorem eventuallyEq_chart_free (h : (G.drawingNhd L).Nonempty) {i : Fin n} {p : ℝ × ℝ × ℝ}
    (hi : (D.mark i).pt ∉ P.centres) (hp : (p.1, p.2.1) ∈ tube n i) :
    G.drawingChart L h =ᶠ[𝓝 p]
      fun x => G.proj (projIcc (0 : ℝ) 1 zero_le_one x.2.2, D.coord i (x.1, x.2.1)) := by
  filter_upwards [((CGP.isOpen_tube n i).preimage
    (show Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop)).mem_nhds hp] with x hx
  exact G.chart_of_mem_free L h hi hx

theorem isOpen_drawingNhd : IsOpen (G.drawingNhd L) := by
  refine IsOpen.union ?_ (isOpen_iUnion fun j => (archCoord_spec n _).1)
  simp only [ofPred_exists]
  refine isOpen_iUnion fun i => ?_
  by_cases hi : (D.mark i).pt ∈ P.centres
  · simp [hi]
  · simp only [hi, not_false_eq_true, true_and]
    exact ((CGP.isOpen_tube n i).preimage (by fun_prop)).inter
      ((isOpen_Ioo.preimage (by fun_prop)).inter
        (G.isOpen_safe.preimage ((D.contMDiff_coord i).continuous.comp (by fun_prop))))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem contMDiffAt_coord (i : Fin n) {p : ℝ × ℝ × ℝ} (hz : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun x => (projIcc (0 : ℝ) 1 zero_le_one x.2.2, D.coord i (x.1, x.2.1))) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) p.2.2 :=
    (contMDiffOn_projIcc _ (Ioo_subset_Icc_self hz)).contMDiffAt (Icc_mem_nhds hz.1 hz.2)
  exact (h1.comp p contDiff_snd.snd.contMDiff.contMDiffAt).prodMk
    ((D.contMDiff_coord i).contMDiffAt.comp p
      (contDiff_fst.prodMk contDiff_snd.fst).contMDiff.contMDiffAt)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem preservesAt_coord (i : Fin n) {p : ℝ × ℝ × ℝ} (hz : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod S.surface.orientation)
      (fun x => (projIcc (0 : ℝ) 1 zero_le_one x.2.2, D.coord i (x.1, x.2.1))) p := by
  have h1 := CGP.preservesAt_spaceToLinePlane (l := 1) one_pos (tubeCentre n i) p
  set F := fun x : ℝ × ℝ × ℝ => (x.2.2, planeEuclid ((1 : ℝ) • ((x.1, x.2.1) - tubeCentre n i)))
  have hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) F p :=
    (CGP.hasMFDerivAt_spaceToLinePlane 1 _ p).mdifferentiableAt
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (F p).1 :=
    ((contMDiffOn_projIcc (n := ∞) _ (Ioo_subset_Icc_self hz)).contMDiffAt
      (Icc_mem_nhds hz.1 hz.2)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt (𝓡 2) (𝓡 2) (D.disc i) (F p).2 :=
    (D.contMDiff_disc i).mdifferentiableAt (by simp)
  have h2 := Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.preservesAt_projIcc hz.1 hz.2)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (D.preserves_disc i) (F p).2)
    hproj he
  exact (Manifold.Orientation.PreservesAt.comp (f := F) (x := p) h2 h1 (hproj.prodMap he)
    hF).congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [F, MarkTubes.coord])

theorem contMDiffAt_drawingChart (h : (G.drawingNhd L).Nonempty) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ G.drawingNhd L) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (G.drawingChart L h) p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        G.space.orientation (G.drawingChart L h) p := by
  rcases hp with ⟨i, hi, ht, hz, -⟩ | hp
  · have hs : ((projIcc (0 : ℝ) 1 zero_le_one p.2.2, D.coord i (p.1, p.2.1)) :
        Icc (0 : ℝ) 1 × S.surface.carrier) ∉ P.seam := by
      rintro ⟨h1, -⟩
      rw [mem_ofPred_eq, projIcc_of_mem _ (Ioo_subset_Icc_self hz)] at h1
      exact hz.2.ne h1
    obtain ⟨hq, hqo⟩ := G.smooth _ hs
    have hc := contMDiffAt_coord (D := D) i hz
    have hev := G.eventuallyEq_chart_free L h hi ht
    exact ⟨(hq.comp p hc).congr_of_eventuallyEq hev,
      (Manifold.Orientation.PreservesAt.comp
        (f := fun x : ℝ × ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one x.2.2, D.coord i (x.1, x.2.1)))
        (x := p) hqo (preservesAt_coord (D := D) i hz) (hq.mdifferentiableAt (by simp))
        (hc.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨ho, -, -, hU, -, -, -, hκ, hκo, -⟩ := archCoord_spec n (L.col j)
    obtain ⟨hs, -, ht, -, hinv⟩ := hU q hq
    obtain ⟨hth, htho⟩ := G.smooth_through j (depthShape (archCoord n (L.col j) (archPoint n _ q)))
      (by rw [hinv]; exact depthShape_mem hq)
    have hκ' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (archCoord n (L.col j))
        (archPoint n (L.col j) q) :=
      (hκ.contDiffAt (ho.mem_nhds (mem_image_of_mem _ hq))).contMDiffAt
    have hd : ContDiff ℝ ∞ depthShape :=
      (contDiff_depthAt.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
    have hdo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) depthShape
        (archCoord n (L.col j) (archPoint n (L.col j) q)) := by
      rw [hinv]
      have hf : HasFDerivAt depthShape
          (((ContinuousLinearMap.toSpanSingleton ℝ (8 * (1 - q.1) ^ 3)).comp
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
        ((hasDerivAt_depthAt q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
      refine preservesAt_space_of_det3_pos ?_
      rw [hf.fderiv]
      simp [det3]
      exact pow_pos (sub_pos.2 hs.2) 3
    have hev := G.eventuallyEq_chart_col L h ht
    refine ⟨(ContMDiffAt.comp (f := depthShape ∘ archCoord n (L.col j))
      (archPoint n (L.col j) q) hth
      (hd.contMDiff.contMDiffAt.comp _ hκ')).congr_of_eventuallyEq hev, ?_⟩
    refine (Manifold.Orientation.PreservesAt.comp
      (f := depthShape ∘ archCoord n (L.col j)) (x := archPoint n (L.col j) q) htho ?_
      (hth.mdifferentiableAt (by simp))
      ((hd.contMDiff.contMDiffAt.comp _ hκ').mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))).congr_of_eventuallyEq hev.symm
    exact hdo.comp (hκo _ (mem_image_of_mem _ hq))
      (hd.contMDiff.mdifferentiableAt (by simp)) (hκ'.mdifferentiableAt (by simp))

theorem injOn_drawingChart (h : (G.drawingNhd L).Nonempty) :
    InjOn (G.drawingChart L h) (G.drawingNhd L) := by
  have hfree : ∀ {p : ℝ × ℝ × ℝ} {j : Fin P.num} {q : ℝ × ℝ × ℝ},
      (∃ i, (D.mark i).pt ∉ P.centres ∧ (p.1, p.2.1) ∈ tube n i ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧
        D.coord i (p.1, p.2.1) ∈ G.safe) → q ∈ archDomain n (L.col j) →
      G.drawingChart L h p ≠ G.drawingChart L h (archPoint n (L.col j) q) := by
    rintro p j q ⟨i, hi, ht, hz, hsafe⟩ hq e
    obtain ⟨-, -, ht', -, hinv⟩ := (archCoord_spec n (L.col j)).2.2.2.1 q hq
    rw [G.chart_of_mem_free L h hi ht, G.chart_of_mem_col L h ht', hinv] at e
    obtain ⟨a, ha, hac⟩ := G.through_mem_closedCaps (j := j) (depthShape_mem hq)
    rw [ha] at e
    rcases (G.proj_eq_iff _ _).1 e with e' | ⟨e', -⟩
    · exact G.notMem_closedCaps _ hsafe (by rwa [← congrArg Prod.snd e'] at hac)
    · rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)] at e'
      exact hz.2.ne e'
  rintro p (hp | hp) p' (hp' | hp') e
  · obtain ⟨i, hi, ht, hz, -⟩ := hp
    obtain ⟨i', hi', ht', hz', -⟩ := hp'
    rw [G.chart_of_mem_free L h hi ht, G.chart_of_mem_free L h hi' ht'] at e
    rcases (G.proj_eq_iff _ _).1 e with e' | ⟨e', -⟩
    · have e1 := congrArg (fun a => ((a.1 : Icc (0 : ℝ) 1) : ℝ)) e'
      simp only [projIcc_of_mem _ (Ioo_subset_Icc_self hz),
        projIcc_of_mem _ (Ioo_subset_Icc_self hz')] at e1
      have e2 := congrArg Prod.snd e'
      simp only [MarkTubes.coord] at e2
      obtain rfl := D.eq_of_disc_eq _ _ _ _ e2
      have e3 := sub_left_injective (planeEuclid.injective (D.injective_disc i e2))
      exact Prod.ext (Prod.mk.inj e3).1 (Prod.ext (Prod.mk.inj e3).2 e1)
    · rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)] at e'
      exact absurd e' hz.2.ne
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp'
    exact absurd e (hfree hp hq)
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact absurd e.symm (hfree hp' hq)
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨k, q', hq', rfl⟩ := mem_iUnion.1 hp'
    obtain ⟨hs, -, ht, -, hinv⟩ := (archCoord_spec n (L.col j)).2.2.2.1 q hq
    obtain ⟨hs', -, ht', -, hinv'⟩ := (archCoord_spec n (L.col k)).2.2.2.1 q' hq'
    rw [G.chart_of_mem_col L h ht, G.chart_of_mem_col L h ht', hinv, hinv'] at e
    obtain ⟨rfl, e'⟩ := G.through_injective (depthShape_mem hq) (depthShape_mem hq') e
    have e1 : q.1 = q'.1 := by
      rw [← depthInv_depthAt hs.2.le, ← depthInv_depthAt hs'.2.le]
      exact congrArg depthInv (congrArg Prod.fst e')
    rw [show q = q' from Prod.ext e1 (congrArg Prod.snd e' :)]

end CapProjection

end DefectTQFT.FRS

end
