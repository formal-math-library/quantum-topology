/-
Bands made regular in a band of levels of a slab.
-/
import Canon.Bridge.Proofs.Guts.Straight.Regularise
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Straight.Crossing
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bands made regular in a band of levels

Let bands cross the rim of a disc along the height in finitely many points, the collar coordinates
being smooth there.  A motion of the interior of the slab near the middle disc makes the change to
the collar coordinates smooth at the points of the bands in a band of levels.  So there the bands
are the zeros of a smooth function, the multiple of the angle near the rim, and by Morse–Sard they
meet some level near the middle one transversally.

Route: the smoothing is `SkeinStructure.Guts.exists_regular_band`; the regular level comes from
`Canon.volume_image_critical_eq_zero`.

## Main results

* `SkeinStructure.Guts.exists_slab_regular`
-/

open Set Filter Topology Metric
open scoped ContDiff unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P T : Set X} {m : ℕ} {base : Set ℂ}

/-- The points of a parametrised piece with a second embedding in space read in space. -/
theorem exists_coords {A : Type*} [TopologicalSpace A] {f : A → X} (hf : IsOpenEmbedding f)
    {u : A → ℂ × ℝ} (hu : IsEmbedding u) {U : Set A} (hU : IsOpen U) (huU : IsOpen (u '' U))
    [Nonempty X] :
    ∃ C : OpenPartialHomeomorph X (ℂ × ℝ), C.source = f '' U ∧ C.target = u '' U ∧
      ∀ a ∈ U, C (f a) = u a := by
  classical
  set fwd : X → ℂ × ℝ := fun x => if h : ∃ a, f a = x then u h.choose else 0
  set bwd : ℂ × ℝ → X := fun q => if h : ∃ a, u a = q then f h.choose else Classical.arbitrary X
  have hto : ∀ a, fwd (f a) = u a := fun a => by
    have h : ∃ b, f b = f a := ⟨a, rfl⟩
    simp only [fwd, dif_pos h]
    rw [hf.injective h.choose_spec]
  have hinv : ∀ a, bwd (u a) = f a := fun a => by
    have h : ∃ b, u b = u a := ⟨a, rfl⟩
    simp only [bwd, dif_pos h]
    rw [hu.injective h.choose_spec]
  refine ⟨{
    toFun := fwd
    invFun := bwd
    source := f '' U
    target := u '' U
    map_source' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, (hto a).symm⟩
    map_target' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, (hinv a).symm⟩
    left_inv' := by rintro _ ⟨a, -, rfl⟩; rw [hto, hinv]
    right_inv' := by rintro _ ⟨a, -, rfl⟩; rw [hinv, hto]
    open_source := hf.isOpenMap U hU
    open_target := huU
    continuousOn_toFun := hf.isInducing.continuousOn_image_iff.2
      (hu.continuous.continuousOn.congr fun a _ => hto a)
    continuousOn_invFun := hu.isInducing.continuousOn_image_iff.2
      (hf.continuous.continuousOn.congr fun a _ => hinv a) }, rfl, rfl, fun a _ => hto a⟩

/-- Off the interior of the base collar coordinates give boundary points. -/
theorem mem_boundary_of_notMem_interior (hsub : P ⊆ TopManifold.boundary 3 X)
    {c : ↥base × ℝ → X} (hc : IsBandChart P T base c) {y : base}
    (hy : (y : ℂ) ∉ interior base) (v : ℝ) : c (y, v) ∈ TopManifold.boundary 3 X := by
  by_cases h : c (y, 0) ∈ P ∩ parabolic P
  · have h' := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hc.isOpenEmbedding _).1 (hsub h.1)
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding hc.isOpenEmbedding]
    simpa using (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3)
      (IsOpenEmbedding.id.prodMap (Homeomorph.addRight v).isOpenEmbedding) (y, (0 : ℝ))).2 h'
  · obtain ⟨ψ, h1, h2, -, -, h3⟩ := (hc.chart y h).resolve_left hy
    exact mem_boundary_of_chart hc.isOpenEmbedding h1 h2 h3 v

/-- The derivative of a multiple of the angle from a point, as a function on space. -/
private theorem hasFDerivAt_angle {x : ℂ × ℝ} {u : ℂ} (κ : ℝ) (hx : 0 < (x.1 / u).re) :
    ∃ L : ℂ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q : ℂ × ℝ => κ * (q.1 / u).arg) L x ∧
      ∀ v : ℂ × ℝ, L v = κ * (v.1 / x.1).im := by
  have hu : u ≠ 0 := fun h => by simp [h] at hx
  have hx0 : x.1 ≠ 0 := fun h => by simp [h] at hx
  have h1 := ((Complex.hasDerivAt_log (.inl hx)).comp x.1
    ((hasDerivAt_id x.1).div_const u)).complexToReal_fderiv
  have h2 := (Complex.imCLM.hasFDerivAt.comp x (h1.comp x hasFDerivAt_fst)).const_smul κ
  refine ⟨_, h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_), fun v => ?_⟩
  · simp [Complex.log_im]
  · show κ * ((((x.1 / u)⁻¹ * (1 / u) : ℂ)) • v.1).im = _
    rw [smul_eq_mul]
    congr 2
    field_simp

/-- A null set of levels misses a point near zero. -/
private theorem exists_level {N : Set ℝ} (hN : MeasureTheory.volume N = 0) {w : ℝ} (hw : 0 < w) :
    ∃ t ∈ Ioo (-w) w, t ∉ N := by
  by_contra h
  push Not at h
  have h1 := MeasureTheory.measure_mono_null (fun t ht => h t ht) hN
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- **Bands made regular in a band of levels of a slab.** -/
theorem exists_slab_regular [T2Space X] (hPc : IsClosed P)
    (hsub : P ⊆ TopManifold.boundary 3 X) (D : DiscSystem P m) (i : Fin m)
    {c : ↥base × ℝ → X} (hc : IsBandChart P T base c)
    (hfin : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ D.slab i (z, 0) ∈ T}.Finite)
    (hrim : ∃ ε > (0 : ℝ), ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ ε →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hcross : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → D.slab i (z, 0) ∈ T →
      IsCrossingChart D i z c) {d : ℝ} (hd : 0 < d) :
    ∃ (h : I → X ≃ₜ X) (O : Set (ℂ × ℝ)) (F : ℂ × ℝ → ℝ) (η t₁ w : ℝ), KeepsSet P h ∧
      (∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x) ∧
      (∀ t, ∀ x ∉ D.slab i '' {p | |p.2| < d}, h t x = x) ∧
      0 < η ∧ 0 < w ∧ w ≤ d ∧ 4 * |t₁| < w ∧ IsOpen O ∧ ContDiffOn ℝ ∞ F O ∧
      (∀ q : SlabModel, |q.2| ≤ w → D.slab i q ∈ h 1 '' T → ((q.1 : ℂ), q.2) ∈ O) ∧
      (∀ q : SlabModel, ((q.1 : ℂ), q.2) ∈ O →
        (D.slab i q ∈ h 1 '' T ↔ F ((q.1 : ℂ), q.2) = 0)) ∧
      (∀ x ∈ O, 1 - η < ‖x.1‖ → fderiv ℝ F x (0, 1) = 0 ∧ fderiv ℝ F x (x.1, 0) = 0) ∧
      (∀ (z : closedBall (0 : ℂ) 1) (t s : ℝ), 1 - η < ‖(z : ℂ)‖ → |t| ≤ w → |s| ≤ w →
        D.slab i (z, t) ∈ h 1 '' T → D.slab i (z, s) ∈ h 1 '' T) ∧
      ∀ z : closedBall (0 : ℂ) 1, D.slab i (z, t₁) ∈ h 1 '' T →
        ∃ v : ℂ, fderiv ℝ F ((z : ℂ), t₁) (v, 0) ≠ 0 := by
  classical
  set j := D.slab i with hj
  have hjo := D.isOpenEmbedding_slab i
  set z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have : Nonempty X := ⟨j (z₀, 0)⟩
  set toSpace : SlabModel → ℂ × ℝ := fun q => ((q.1 : ℂ), q.2) with htoSpace
  have hts : IsEmbedding toSpace := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hcT : ∀ p, c p ∈ T ↔ p.2 = 0 := fun p => by
    rw [← hc.range_zero]
    exact ⟨fun ⟨y', h⟩ => congrArg Prod.snd (hc.isOpenEmbedding.injective h).symm,
      fun h => ⟨p.1, by show c (p.1, 0) = c p; rw [← h]⟩⟩
  have hTc : IsClosed T := by
    rw [← hc.range_zero]
    have := isCompact_iff_compactSpace.1 hc.isCompact
    exact (isCompact_range
      (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).isClosed
  -- the crossings and their boxes
  set Q := hfin.toFinset
  have hQ : ∀ z, z ∈ Q ↔ ‖(z : ℂ)‖ = 1 ∧ j (z, 0) ∈ T := fun z => hfin.mem_toFinset
  have : Nonempty (OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ)) :=
    ⟨OpenPartialHomeomorph.refl _⟩
  choose! G κ hκ hGmem hGs hGs' hGarg hGj using
    fun z => show z ∈ Q → _ from fun hz => hcross z ((hQ z).1 hz).1 ((hQ z).1 hz).2
  obtain ⟨ε₀, hε₀, hrim⟩ := hrim
  obtain ⟨r, hr, hrε, hrd, hbox⟩ : ∃ r > (0 : ℝ), r ≤ ε₀ ∧ r ≤ d ∧ ∀ z ∈ Q,
      (∀ x ∈ closedBall ((z : ℂ), (0 : ℝ)) r, x ∈ (G z).source ∧ 0 < (x.1 / (z : ℂ)).re) ∧
      ∀ z' ∈ Q, z ≠ z' → 2 * r < dist (z : ℂ) z' := by
    have h1 : ∀ z ∈ Q, ∀ᶠ r : ℝ in 𝓝 0,
        (∀ x ∈ closedBall ((z : ℂ), (0 : ℝ)) r, x ∈ (G z).source ∧ 0 < (x.1 / (z : ℂ)).re) ∧
        ∀ z' ∈ Q, z ≠ z' → 2 * r < dist (z : ℂ) z' := fun z hz => by
      have hz0 : (z : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [((hQ z).1 hz).1]; exact one_ne_zero)
      have hopen : IsOpen ((G z).source ∩ {x | 0 < (x.1 / (z : ℂ)).re}) :=
        (G z).open_source.inter (isOpen_lt continuous_const
          (Complex.continuous_re.comp (continuous_fst.div_const _)))
      obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_closedBall.mem_iff.1
        (hopen.mem_nhds (x := ((z : ℂ), (0 : ℝ))) ⟨hGmem z hz, by simp [div_self hz0]⟩)
      refine ((eventually_le_nhds hδ).mono fun r hr x hx =>
        hδsub (closedBall_subset_closedBall hr hx)).and ((Finset.eventually_all Q).2 fun z' _ => ?_)
      by_cases hne : z = z'
      · exact Eventually.of_forall fun r h => absurd hne h
      · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero (2 : ℝ))).eventually
          (eventually_lt_nhds (dist_pos.2 fun h => hne (Subtype.ext h))) |>.mono fun r hr _ => hr
    obtain ⟨r, hr⟩ := ((((Finset.eventually_all Q).2 h1).and
      ((eventually_le_nhds hε₀).and (eventually_le_nhds hd))).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨r, hr.2, hr.1.2.1, hr.1.2.2, hr.1.1⟩
  have hdisc : ∀ z ∈ Q, ∀ q : SlabModel, toSpace q ∈ closedBall ((z : ℂ), (0 : ℝ)) r →
      ∃ hb : (G z (toSpace q)).1 ∈ base, c (⟨_, hb⟩, (G z (toSpace q)).2) = j q :=
    fun z hz q hq => hGj z hz q ((hbox z hz).1 _ hq).1
  have hbox0 : ∀ z ∈ Q, ∀ q : SlabModel, toSpace q ∈ closedBall ((z : ℂ), (0 : ℝ)) r →
      (j q ∈ T ↔ ((q.1 : ℂ) / (z : ℂ)).arg = 0) := fun z hz q hq => by
    obtain ⟨hb, he⟩ := hdisc z hz q hq
    rw [← he, hcT]
    dsimp only
    rw [hGarg z hz _ ((hbox z hz).1 _ hq).1, mul_eq_zero, or_iff_right (hκ z hz)]
  have huniq : ∀ z ∈ Q, ∀ z' ∈ Q, ∀ x : ℂ × ℝ, x ∈ ball ((z : ℂ), (0 : ℝ)) r →
      x ∈ ball ((z' : ℂ), (0 : ℝ)) r → z = z' := fun z hz z' hz' x hx hx' => by
    by_contra hne
    have := (hbox z hz).2 z' hz' hne
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx hx'
    linarith [dist_triangle_left (z : ℂ) z' x.1, hx.1, hx'.1]
  -- coordinates of the interior
  obtain ⟨Cb, hCbs, hCbt, hCb⟩ := exists_coords hc.isOpenEmbedding
    (u := fun p : ↥base × ℝ => ((p.1 : ℂ), p.2)) (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
    (U := {p : ↥base × ℝ | (p.1 : ℂ) ∈ interior base})
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_fst))
    (by
      convert (isOpen_interior (s := base)).prod (isOpen_univ (X := ℝ)) using 1
      ext ⟨w, v⟩
      exact ⟨fun ⟨p, hp, he⟩ => ⟨congrArg Prod.fst he ▸ hp, trivial⟩,
        fun h => ⟨(⟨w, interior_subset h.1⟩, v), h.1, rfl⟩⟩)
  obtain ⟨Cj, hCjs, hCjt, hCj⟩ := exists_coords hjo (u := toSpace) hts
    (U := {q : SlabModel | ‖(q.1 : ℂ)‖ < 1})
    (isOpen_lt (continuous_subtype_val.comp continuous_fst).norm continuous_const)
    (by
      convert (isOpen_ball (x := (0 : ℂ)) (ε := 1)).prod (isOpen_univ (X := ℝ)) using 1
      ext ⟨w, v⟩
      exact ⟨fun ⟨p, hp, he⟩ => ⟨mem_ball_zero_iff.2 (congrArg Prod.fst he ▸ hp), trivial⟩,
        fun h => ⟨(⟨w, mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 h.1).le⟩, v),
          mem_ball_zero_iff.1 h.1, rfl⟩⟩)
  set g := Cb.symm.trans Cj with hg
  have hgs : ∀ p ∈ g.source, p ∈ Cb.target ∧
      ∃ (hb : p.1 ∈ base) (q : SlabModel), c (⟨p.1, hb⟩, p.2) = j q ∧ ‖(q.1 : ℂ)‖ < 1 ∧
        g p = toSpace q ∧ Cb.symm p = j q := fun p hp => by
    obtain ⟨h1, h2⟩ := hp
    replace h1 : p ∈ Cb.target := h1
    refine ⟨h1, ?_⟩
    rw [hCbt] at h1
    obtain ⟨b, hb, rfl⟩ := h1
    rw [hCjs] at h2
    obtain ⟨q, hq, hqe⟩ := h2
    replace hqe : D.slab i q = Cb.symm ((b.1 : ℂ), b.2) := hqe
    have hsymm : Cb.symm ((b.1 : ℂ), b.2) = c b := by
      rw [← hCb b hb, Cb.left_inv (hCbs ▸ mem_image_of_mem c hb)]
    rw [hsymm] at hqe
    refine ⟨b.1.2, q, hqe.symm, hq, ?_, hsymm.trans hqe.symm⟩
    show Cj (Cb.symm ((b.1 : ℂ), b.2)) = _
    rw [hsymm, ← hqe, hCj q hq]
  have hgs' : ∀ (b : ↥base × ℝ) (q : SlabModel), ‖(q.1 : ℂ)‖ < 1 → c b = j q →
      ((b.1 : ℂ), b.2) ∈ g.source ∧ g ((b.1 : ℂ), b.2) = toSpace q ∧ Cb (j q) = ((b.1 : ℂ), b.2) ∧
        j q ∈ Cb.source := fun b q hq hbq => by
    have hb : (b.1 : ℂ) ∈ interior base := by
      by_contra hb
      have := mem_boundary_of_notMem_interior hsub hc hb b.2
      rw [hbq, D.slab_mem_boundary_iff] at this
      exact hq.ne this
    have hsymm : Cb.symm ((b.1 : ℂ), b.2) = c b := by
      rw [← hCb b hb, Cb.left_inv (hCbs ▸ mem_image_of_mem c hb)]
    refine ⟨⟨hCbt ▸ ⟨b, hb, rfl⟩, ?_⟩, ?_, by rw [← hbq, hCb b hb],
      hbq ▸ hCbs ▸ mem_image_of_mem c hb⟩
    · show Cb.symm ((b.1 : ℂ), b.2) ∈ Cj.source
      rw [hsymm, hbq, hCjs]
      exact ⟨q, hq, rfl⟩
    · show Cj (Cb.symm ((b.1 : ℂ), b.2)) = _
      rw [hsymm, hbq, hCj q hq]
  -- the closed set where the change of coordinates is smooth
  set Bx : closedBall (0 : ℂ) 1 → Set (ℂ × ℝ) := fun z => ball ((z : ℂ), (0 : ℝ)) r
  set K : Set (ℂ × ℝ) :=
    ⋃ z ∈ Q, G z '' (closedBall ((z : ℂ), (0 : ℝ)) r ∩ closedBall (0 : ℂ) 1 ×ˢ univ)
  set K₀ : Set (ℂ × ℝ) := ⋃ z ∈ Q, G z '' (Bx z ∩ ball (0 : ℂ) 1 ×ˢ univ)
  have hK : IsClosed K := (Q.isCompact_biUnion fun z hz =>
    (((isCompact_closedBall _ _).inter_right (isClosed_closedBall.prod isClosed_univ))
      |>.image_of_continuousOn ((G z).continuousOn.mono fun x hx =>
        ((hbox z hz).1 x hx.1).1))).isClosed
  have hK₀K : K₀ ⊆ K := iUnion₂_mono fun z _ => image_mono fun x hx =>
    ⟨ball_subset_closedBall hx.1, ball_subset_closedBall hx.2.1, trivial⟩
  have hinbox : ∀ z ∈ Q, ∀ q : SlabModel, toSpace q ∈ closedBall ((z : ℂ), (0 : ℝ)) r →
      ‖(q.1 : ℂ)‖ < 1 → G z (toSpace q) ∈ g.source ∧ g (G z (toSpace q)) = toSpace q ∧
        G z (toSpace q) ∈ K := fun z hz q hq hq1 => by
    obtain ⟨hb, he⟩ := hdisc z hz q hq
    obtain ⟨h1, h2, -⟩ := hgs' _ q hq1 he
    exact ⟨h1, h2, mem_iUnion₂.2 ⟨z, hz, mem_image_of_mem _
      ⟨hq, mem_closedBall_zero_iff.2 hq1.le, trivial⟩⟩⟩
  have hKreg : ∀ p ∈ g.source ∩ K, ∃ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), p ∈ R.source ∧
      ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧ EqOn g R R.source := by
    rintro p ⟨hp, hpK⟩
    obtain ⟨z, hz, x, ⟨hx, hx1, -⟩, rfl⟩ := mem_iUnion₂.1 hpK
    set q : SlabModel := (⟨x.1, hx1⟩, x.2)
    obtain ⟨hb, he⟩ := hdisc z hz q hx
    obtain ⟨-, hb', q', hq', hq'1, -, -⟩ := hgs _ hp
    have hqq : q' = q := hjo.injective (hq'.symm.trans he)
    rw [hqq] at hq'1
    have hxs := ((hbox z hz).1 x hx).1
    refine ⟨(G z).symm.restrOpen (g.source ∩ ((G z).target ∩
      (G z).symm ⁻¹' (ball (0 : ℂ) 1 ×ˢ univ)))
      (g.open_source.inter ((G z).isOpen_inter_preimage_symm (isOpen_ball.prod isOpen_univ))),
      ⟨(G z).map_source hxs, hp, (G z).map_source hxs, ?_⟩, (hGs' z hz).mono inter_subset_left,
      (hGs z hz).mono fun y hy => hy.1, ?_⟩
    · show (G z).symm (G z x) ∈ ball (0 : ℂ) 1 ×ˢ univ
      rw [(G z).left_inv hxs]
      exact ⟨mem_ball_zero_iff.2 hq'1, trivial⟩
    · rintro y ⟨hy, -, -, hy1, -⟩
      have hys := (G z).map_target hy
      have hy1' : ‖((G z).symm y).1‖ < 1 := mem_ball_zero_iff.1 hy1
      obtain ⟨hb₁, he₁⟩ :=
        hGj z hz (⟨((G z).symm y).1, mem_closedBall_zero_iff.2 hy1'.le⟩, ((G z).symm y).2) hys
      have := (hgs' _ _ hy1' he₁).2.1
      rwa [show ((G z ((((G z).symm y).1), ((G z).symm y).2)).1,
        (G z ((((G z).symm y).1), ((G z).symm y).2)).2) = y from (G z).right_inv hy] at this
  -- compactness off the boxes
  have hcompQ : ∀ (T' : Set X), IsClosed T' → ∀ b : ℝ,
      IsCompact {q : SlabModel | |q.2| ≤ b ∧ j q ∈ T' ∧ ∀ z ∈ Q, toSpace q ∉ Bx z} :=
          fun T' hT' b => by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (isCompact_univ.prod (isCompact_Icc (a := -b) (b := b))).of_isClosed_subset ?_
      fun q hq => ⟨trivial, abs_le.1 hq.1⟩
    have hnot : IsClosed {q : SlabModel | ∀ z ∈ Q, toSpace q ∉ Bx z} := by
      simp only [ofPred_forall]
      exact isClosed_biInter fun z _ => (isOpen_ball.preimage hts.continuous).isClosed_compl
    exact (isClosed_le continuous_snd.abs continuous_const).inter
      ((hT'.preimage hjo.continuous).inter hnot)
  have hrimQ : ∀ q : SlabModel, |q.2| < r → ‖(q.1 : ℂ)‖ = 1 → j q ∈ T →
      toSpace q ∈ Bx q.1 ∧ q.1 ∈ Q :=
    fun q hq hq1 hqT => by
      have h0 : j (q.1, 0) ∈ T := (hrim q.1 q.2 hq1 (hq.le.trans hrε)).1 hqT
      refine ⟨?_, (hQ _).2 ⟨hq1, h0⟩⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [htoSpace] using hr, by simpa [htoSpace, Real.dist_eq] using hq⟩
  obtain ⟨w, hw, hwr⟩ : ∃ w > (0 : ℝ), 16 * w ≤ r := ⟨r / 16, by positivity, by linarith⟩
  set Γ := {q : SlabModel | |q.2| ≤ 8 * w ∧ j q ∈ T ∧ ∀ z ∈ Q, toSpace q ∉ Bx z}
  have hΓ1 : ∀ q ∈ Γ, ‖(q.1 : ℂ)‖ < 1 := fun q hq =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.1.2) fun h1 => by
      obtain ⟨hb, hQ'⟩ := hrimQ q (lt_of_le_of_lt hq.1 (by linarith)) h1 hq.2.1
      exact hq.2.2 _ hQ' hb
  have hΓt : toSpace '' Γ ⊆ g.target := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨b, hb⟩ := hc.range_zero.ge hq.2.1
    change c (b, 0) = j q at hb
    obtain ⟨h1, h2, -⟩ := hgs' (b, 0) q (hΓ1 q hq) hb
    exact h2 ▸ g.map_source h1
  have hcpt : IsCompact {p ∈ g.source \ K₀ | p.2 = 0 ∧ |(g p).2| ≤ 8 * w} := by
    convert ((hcompQ T hTc (8 * w)).image hts.continuous).image_of_continuousOn
      (g.continuousOn_symm.mono hΓt) using 1
    ext p
    constructor
    · rintro ⟨⟨hp, hpK⟩, hp0, hpL⟩
      obtain ⟨-, hb, q, hbq, hq1, hgp, -⟩ := hgs p hp
      refine ⟨toSpace q, ⟨q, ⟨by rwa [hgp] at hpL, hbq ▸ (hcT _).2 hp0, fun z hz hzq => hpK ?_⟩,
        rfl⟩, by rw [← hgp, g.left_inv hp]⟩
      obtain ⟨hb', he'⟩ := hdisc z hz q (ball_subset_closedBall hzq)
      refine mem_iUnion₂.2 ⟨z, hz, toSpace q, ⟨hzq, mem_ball_zero_iff.2 hq1, trivial⟩, ?_⟩
      have := hc.isOpenEmbedding.injective (he'.trans hbq.symm)
      exact Prod.ext (congrArg (fun b : ↥base × ℝ => (b.1 : ℂ)) this)
        (congrArg (fun b : ↥base × ℝ => b.2) this)
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨b, hb⟩ := hc.range_zero.ge hq.2.1
      change c (b, 0) = j q at hb
      obtain ⟨h1, h2, -⟩ := hgs' (b, 0) q (hΓ1 q hq) hb
      have hsymm : g.symm (toSpace q) = ((b : ℂ), 0) := by rw [← h2, g.left_inv h1]
      rw [hsymm]
      refine ⟨⟨h1, fun hK0 => ?_⟩, rfl, by rw [h2]; exact hq.1⟩
      obtain ⟨z, hz, x, ⟨hx, hx1, -⟩, hxe⟩ := mem_iUnion₂.1 hK0
      obtain ⟨hb', he'⟩ := hdisc z hz (⟨x.1, ball_subset_closedBall hx1⟩, x.2)
        (ball_subset_closedBall hx)
      have hqx : ((⟨x.1, ball_subset_closedBall hx1⟩, x.2) : SlabModel) = q := by
        refine hjo.injective (he'.symm.trans (Eq.trans ?_ hb))
        exact congrArg c (Prod.ext
          (Subtype.ext (show (G z x).1 = (b : ℂ) by rw [hxe]))
          (show (G z x).2 = 0 by rw [hxe]))
      exact hq.2.2 z hz (hqx ▸ hx)
  obtain ⟨ψ, hψc, hψ0, ⟨S, hS, hSsub, hψS⟩, hψreg⟩ :=
    exists_regular_band g continuous_snd hw hK hK₀K hKreg hcpt
  obtain ⟨h, hhc, hh0, hhs, hhout⟩ := exists_chart_isotopy Cb hψc hψ0 hS
    (fun p hp => (hgs p (hSsub hp).1).1) fun t p hp => hψS t p fun h => hp h.1
  have hhb : ∀ t, ∀ x ∈ TopManifold.boundary 3 X, h t x = x := fun t x hx =>
    hhout t x fun ⟨p, hp, hpx⟩ => by
      obtain ⟨-, -, q, -, hq1, -, hpq⟩ := hgs p (hSsub hp).1
      rw [← hpx, hpq, D.slab_mem_boundary_iff] at hx
      exact hq1.ne hx
  have hhd : ∀ t, ∀ x ∉ j '' {p | |p.2| < d}, h t x = x := fun t x hx =>
    hhout t x fun ⟨p, hp, hpx⟩ => hx (by
      obtain ⟨-, -, q, -, -, hgp, hpq⟩ := hgs p (hSsub hp).1
      have hlev : |(g p).2| < 8 * w := abs_lt.2 (hSsub hp).2
      refine ⟨q, ?_, hpq.symm.trans hpx⟩
      rw [hgp] at hlev
      show |q.2| < d
      exact lt_of_lt_of_le hlev (by linarith))
  have hhK : KeepsSet P h := keepsSet_of_frontier hPc hsub hhc hh0 fun t x => by
    refine ⟨fun hm => ?_, fun hm => by rwa [hhb t x (hsub hm.1)]⟩
    have := hhb t _ (hsub hm.1)
    rwa [(h t).injective this] at hm
  set T₂ := h 1 '' T
  have hT₂c : IsClosed T₂ := (h 1).isClosed_image.2 hTc
  have hT₂ : ∀ x, h 1 x = x → (x ∈ T₂ ↔ x ∈ T) := fun x hx =>
    ⟨fun ⟨y, hy, hyx⟩ => (h 1).injective (hyx.trans hx.symm) ▸ hy, fun hx' => ⟨x, hx', hx⟩⟩
  have hfixbox : ∀ z ∈ Q, ∀ q : SlabModel, toSpace q ∈ closedBall ((z : ℂ), (0 : ℝ)) r →
      h 1 (j q) = j q := fun z hz q hq => by
    rcases (mem_closedBall_zero_iff.1 q.1.2).eq_or_lt with h1 | h1
    · exact hhb 1 _ ((D.slab_mem_boundary_iff i q).2 h1)
    · obtain ⟨hb, he⟩ := hdisc z hz q hq
      obtain ⟨-, -, hCq, hqs⟩ := hgs' _ q h1 he
      obtain ⟨hs', he'⟩ := hhs 1 _ hqs
      refine Cb.injOn hs' hqs ?_
      rw [he', hCq]
      exact hψS 1 _ fun hh => hh.2 (hinbox z hz q hq h1).2.2
  -- the change of coordinates after the motion
  set g' := (ψ 1).toOpenPartialHomeomorph.trans g
  have hg's : ∀ p, p ∈ g'.source ↔ ψ 1 p ∈ g.source := fun p => by simp [g']
  have hg'a : ∀ p, g' p = g (ψ 1 p) := fun p => rfl
  have hψsrc : ∀ p, ψ 1 p ∈ g.source → p ∈ g.source := fun p hp => by
    by_cases hpS : p ∈ S \ K
    · exact (hSsub hpS.1).1
    · rwa [hψS 1 p hpS] at hp
  set good : Set (ℂ × ℝ) := {x | ∃ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), x ∈ R.target ∧
    R.source ⊆ g'.source ∧ ContDiffOn ℝ ∞ R R.source ∧ ContDiffOn ℝ ∞ R.symm R.target ∧
    EqOn g' R R.source}
  have hgood : ∀ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), R.source ⊆ g'.source →
      EqOn g' R R.source → ∀ x ∈ R.target, g'.symm x = R.symm x ∧ x ∈ g'.target :=
    fun R hR he x hx => by
      have h1 : g' (R.symm x) = x := by rw [he (R.map_target hx), R.right_inv hx]
      exact ⟨g'.injOn (g'.map_target (h1 ▸ g'.map_source (hR (R.map_target hx))))
        (hR (R.map_target hx)) (by rw [h1, g'.right_inv
            (h1 ▸ g'.map_source (hR (R.map_target hx)))]),
        h1 ▸ g'.map_source (hR (R.map_target hx))⟩
  have hgoodo : IsOpen good := isOpen_iff_mem_nhds.2 fun x ⟨R, hx, hR⟩ =>
    mem_of_superset (R.open_target.mem_nhds hx) fun y hy => ⟨R, hy, hR⟩
  have hgoodq : ∀ x ∈ good, ∃ (q : SlabModel) (b : ↥base × ℝ), toSpace q = x ∧ ‖(q.1 : ℂ)‖ < 1 ∧
      h 1 (c b) = j q ∧ g'.symm x = ((b.1 : ℂ), b.2) := by
    rintro x ⟨R, hx, hR, -, -, he⟩
    obtain ⟨-, hxt⟩ := hgood R hR he x hx
    set p := g'.symm x
    have hψp : ψ 1 p ∈ g.source := (hg's p).1 (g'.map_target hxt)
    obtain ⟨-, -, q, -, hq1, hgq, hq⟩ := hgs _ hψp
    obtain ⟨hpt, hb, q', hbq', hq'1, -, hq'⟩ := hgs p (hψsrc p hψp)
    refine ⟨q, (⟨p.1, hb⟩, p.2), ?_, hq1, ?_, rfl⟩
    · rw [← hgq, ← hg'a, g'.right_inv hxt]
    · have hs : c (⟨p.1, hb⟩, p.2) ∈ Cb.source := by rw [hbq', ← hq']; exact Cb.map_target hpt
      obtain ⟨hs', he'⟩ := hhs 1 _ hs
      have hqs : j q ∈ Cb.source := by rw [← hq]; exact Cb.map_target (hgs _ hψp).1
      refine Cb.injOn hs' hqs ?_
      rw [he', hbq', ← hq', Cb.right_inv hpt, ← hq, Cb.right_inv (hgs _ hψp).1]
  -- the depth of the boxes
  obtain ⟨η, hη, hηbox⟩ : ∃ η > (0 : ℝ), ∀ q : SlabModel, |q.2| ≤ w → j q ∈ T₂ →
      1 - η ≤ ‖(q.1 : ℂ)‖ → ∃ z ∈ Q, toSpace q ∈ Bx z := by
    set Γ₂ := {q : SlabModel | |q.2| ≤ w ∧ j q ∈ T₂ ∧ ∀ z ∈ Q, toSpace q ∉ Bx z}
    have hlt : ∀ q ∈ Γ₂, ‖(q.1 : ℂ)‖ < 1 := fun q hq =>
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 q.1.2) fun h1 => by
        have hfix := hhb 1 _ ((D.slab_mem_boundary_iff i q).2 h1)
        obtain ⟨hb, hQ'⟩ := hrimQ q (lt_of_le_of_lt hq.1 (by linarith)) h1 ((hT₂ _ hfix).1 hq.2.1)
        exact hq.2.2 _ hQ' hb
    by_cases hne : Γ₂.Nonempty
    · obtain ⟨q₁, hq₁, hmax⟩ := (hcompQ T₂ hT₂c w).exists_isMaxOn hne
        (f := fun q : SlabModel => ‖(q.1 : ℂ)‖) (by fun_prop)
      refine ⟨(1 - ‖(q₁.1 : ℂ)‖) / 2, by linarith [hlt _ hq₁], fun q h1 h2 h3 => ?_⟩
      by_contra hcon
      push Not at hcon
      have : ‖(q.1 : ℂ)‖ ≤ ‖(q₁.1 : ℂ)‖ := hmax ⟨h1, h2, hcon⟩
      linarith [hlt _ hq₁]
    · refine ⟨1, one_pos, fun q h1 h2 _ => ?_⟩
      by_contra hcon
      push Not at hcon
      exact hne ⟨q, h1, h2, hcon⟩
  -- the function
  set F : ℂ × ℝ → ℝ := fun x =>
    if hx : ∃ z ∈ Q, x ∈ Bx z then κ hx.choose * (x.1 / (hx.choose : ℂ)).arg
    else (g'.symm x).2 with hF
  have hFbox : ∀ z ∈ Q, ∀ x ∈ Bx z, F x = κ z * (x.1 / (z : ℂ)).arg := fun z hz x hx => by
    have hx' : ∃ z' ∈ Q, x ∈ Bx z' := ⟨z, hz, hx⟩
    simp only [hF, dif_pos hx']
    rw [huniq _ hx'.choose_spec.1 z hz x hx'.choose_spec.2 hx]
  have hFgood : ∀ x ∈ good, F x = (g'.symm x).2 := fun x hx => by
    by_cases hb : ∃ z ∈ Q, x ∈ Bx z
    · obtain ⟨z, hz, hzx⟩ := hb
      obtain ⟨q, b, rfl, hq1, -, hsymm⟩ := hgoodq x hx
      obtain ⟨R, hxR, hR, -, -, he⟩ := hx
      obtain ⟨hps, hpg, hpK⟩ := hinbox z hz q (ball_subset_closedBall hzx) hq1
      have hψ : ψ 1 (G z (toSpace q)) = G z (toSpace q) := hψS 1 _ fun hh => hh.2 hpK
      have hsym : g'.symm (toSpace q) = G z (toSpace q) :=
        g'.injOn (g'.map_target (hgood R hR he _ hxR).2) ((hg's _).2 (hψ.symm ▸ hps))
          (by rw [g'.right_inv (hgood R hR he _ hxR).2, hg'a, hψ, hpg])
      rw [hsym, hFbox z hz _ hzx, hGarg z hz _ ((hbox z hz).1 _ (ball_subset_closedBall hzx)).1]
    · simp only [hF, dif_neg hb]
  have hFd : ∀ z ∈ Q, ∀ x ∈ Bx z, ∀ v, fderiv ℝ F x v = κ z * (v.1 / x.1).im :=
      fun z hz x hx v => by
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_angle (κ z) ((hbox z hz).1 x (ball_subset_closedBall hx)).2
    rw [(hL.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hx)
      fun y hy => hFbox z hz y hy)).fderiv, hLv]
  set O : Set (ℂ × ℝ) := good ∩ {x | ‖x.1‖ < 1 - η} ∪ ⋃ z ∈ Q, Bx z
  have hTO : ∀ q : SlabModel, |q.2| ≤ w → j q ∈ T₂ → toSpace q ∈ O := fun q hqw hqT => by
    by_cases hb : ∃ z ∈ Q, toSpace q ∈ Bx z
    · obtain ⟨z, hz, hzq⟩ := hb
      exact .inr (mem_iUnion₂.2 ⟨z, hz, hzq⟩)
    have hq1 : ‖(q.1 : ℂ)‖ < 1 - η := not_le.1 fun h' => hb (hηbox q hqw hqT h')
    refine .inl ⟨?_, hq1⟩
    obtain ⟨y, hy, hyq⟩ := id hqT
    obtain ⟨b, rfl⟩ := hc.range_zero.ge hy
    change h 1 (c (b, 0)) = j q at hyq
    have hnb : j q ∉ TopManifold.boundary 3 X := fun h' => by
      rw [D.slab_mem_boundary_iff] at h'; linarith
    have hbint : (b : ℂ) ∈ interior base := by
      by_contra hb'
      have h' := mem_boundary_of_notMem_interior hsub hc hb' 0
      rw [← hyq, hhb 1 _ h'] at hnb
      exact hnb h'
    set p : ℂ × ℝ := ((b : ℂ), 0)
    have hcs : c (b, 0) ∈ Cb.source := hCbs ▸ mem_image_of_mem c (x := (b, (0 : ℝ))) hbint
    obtain ⟨hs', he'⟩ := hhs 1 _ hcs
    rw [hyq, hCb (b, 0) hbint] at he'
    rw [hyq] at hs'
    have hψt : ψ 1 p ∈ Cb.target := he' ▸ Cb.map_source hs'
    rw [hCbt] at hψt
    obtain ⟨b', hb', hb'e⟩ := id hψt
    have hjb' : c b' = j q := by
      refine Cb.injOn (hCbs ▸ mem_image_of_mem c hb') hs' ?_
      rw [hCb b' hb', he']
      exact hb'e
    obtain ⟨hψs, hψg, -⟩ := hgs' b' q (by linarith) hjb'
    rw [show ((b'.1 : ℂ), b'.2) = ψ 1 p from hb'e] at hψs hψg
    obtain ⟨R, hpR, hRs, hRs', he⟩ := hψreg p (hψsrc p hψs) rfl (by rw [hψg]; exact hqw)
    have hp' : p ∈ g'.source := (hg's p).2 hψs
    refine ⟨R.restrOpen g'.source g'.open_source, ?_, inter_subset_right,
      hRs.mono inter_subset_left, hRs'.mono inter_subset_left,
      fun y hy => (hg'a y).trans (he hy.1)⟩
    have h1 : R p = toSpace q := by rw [← hψg]; exact (he hpR).symm
    exact h1 ▸ (R.restrOpen g'.source g'.open_source).map_source ⟨hpR, hp'⟩
  -- a regular level
  set U : Set ℂ := {a | ∃ R : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ), (a, (0 : ℝ)) ∈ R.source ∧
    R.source ⊆ g'.source ∧ ContDiffOn ℝ ∞ R R.source ∧ EqOn g' R R.source}
  have hι : Continuous fun a : ℂ => (a, (0 : ℝ)) := by fun_prop
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun a ⟨R, ha, hR⟩ =>
    mem_of_superset ((R.open_source.preimage hι).mem_nhds ha) fun b hb => ⟨R, hb, hR⟩
  have hfU : ContDiffOn ℝ ∞ (fun a => (g' (a, 0)).2) U := fun a ⟨R, ha, hR, hRs, he⟩ => by
    refine ((contDiff_snd.comp_contDiffOn (hRs.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun b (hb : (b, (0 : ℝ)) ∈ R.source) => hb))
      |>.contDiffAt ((R.open_source.preimage hι).mem_nhds ha)
      |>.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact eventually_of_mem ((R.open_source.preimage hι).mem_nhds ha) fun b hb =>
      congrArg Prod.snd (he hb)
  obtain ⟨t₁, ht₁, ht₁N⟩ := exists_level (Canon.volume_image_critical_eq_zero hU hfU)
    (show 0 < w / 4 by linarith)
  refine ⟨h, O, F, η, t₁, w, hhK, hhb, hhd, hη, hw, by linarith,
    by linarith [abs_lt.2 ⟨ht₁.1, ht₁.2⟩], ?_, ?_, hTO, fun q hq => ?_,
    fun x hx hxη => ?_, fun z t s hzη ht hs hzT => ?_, fun z hz => ?_⟩
  · exact (hgoodo.inter (isOpen_lt continuous_fst.norm continuous_const)).union
      (isOpen_biUnion fun z _ => isOpen_ball)
  · rintro x (⟨hx, -⟩ | hx)
    · obtain ⟨R, hxR, hR, -, hRs', he⟩ := id hx
      refine ((contDiff_snd.comp_contDiffOn hRs').contDiffAt (R.open_target.mem_nhds hxR)
        |>.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [R.open_target.mem_nhds hxR, hgoodo.mem_nhds hx] with y hy hy'
      rw [hFgood y hy', (hgood R hR he y hy).1]
      rfl
    · obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 hx
      refine ((contDiffAt_snd.comp x ((hGs z hz).contDiffAt ((G z).open_source.mem_nhds
        ((hbox z hz).1 x (ball_subset_closedBall hzx)).1))).congr_of_eventuallyEq
          ?_).contDiffWithinAt
      filter_upwards [isOpen_ball.mem_nhds hzx] with y hy
      rw [hFbox z hz y hy]
      exact (hGarg z hz y ((hbox z hz).1 y (ball_subset_closedBall hy)).1).symm
  · rcases hq with ⟨hgq, -⟩ | hq
    · obtain ⟨q', b, hq', -, hb, hsymm⟩ := hgoodq _ hgq
      obtain rfl : q' = q := hts.injective hq'
      rw [hFgood _ hgq, hsymm, ← hb]
      exact ⟨fun ⟨y, hy, hye⟩ => (hcT b).1 ((h 1).injective hye ▸ hy),
        fun h0 => ⟨_, (hcT b).2 h0, rfl⟩⟩
    · obtain ⟨z, hz, hzq⟩ := mem_iUnion₂.1 hq
      rw [hFbox z hz _ hzq, hT₂ _ (hfixbox z hz q (ball_subset_closedBall hzq)),
        hbox0 z hz q (ball_subset_closedBall hzq), mul_eq_zero, or_iff_right (hκ z hz)]
  · obtain ⟨-, hxlt⟩ | hx := hx
    · exact absurd hxη (not_lt.2 (le_of_lt hxlt))
    · obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.1 hx
      rw [hFd z hz x hzx, hFd z hz x hzx]
      rcases eq_or_ne x.1 0 with h0 | h0 <;> simp [h0]
  · obtain ⟨z', hz', hb⟩ := hηbox (z, t) ht hzT hzη.le
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hb
    have hs' : toSpace (z, s) ∈ closedBall ((z' : ℂ), (0 : ℝ)) r := by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨hb.1.le, by simp [htoSpace]; linarith⟩
    have ht' : toSpace (z, t) ∈ closedBall ((z' : ℂ), (0 : ℝ)) r := by
      rw [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨hb.1.le, hb.2.le⟩
    rw [hT₂ _ (hfixbox z' hz' _ ht'), hbox0 z' hz' _ ht'] at hzT
    rwa [hT₂ _ (hfixbox z' hz' _ hs'), hbox0 z' hz' _ hs']
  · by_cases hb : ∃ z' ∈ Q, toSpace (z, t₁) ∈ Bx z'
    · obtain ⟨z', hz', hzx⟩ := hb
      refine ⟨(z : ℂ) * Complex.I, ?_⟩
      rw [hFd z' hz' _ hzx]
      have h0 : (z : ℂ) ≠ 0 := fun h0 => by
        simpa [htoSpace, h0] using ((hbox z' hz').1 _ (ball_subset_closedBall hzx)).2
      show κ z' * ((z : ℂ) * Complex.I / (z : ℂ)).im ≠ 0
      rw [mul_div_cancel_left₀ _ h0]
      simpa using hκ z' hz'
    have hz1 : ‖(z : ℂ)‖ < 1 - η := not_le.1 fun h' => hb (hηbox (z, t₁)
      (by show |t₁| ≤ w; linarith [abs_lt.2 ⟨ht₁.1, ht₁.2⟩]) hz h')
    obtain ⟨y, hy, hyq⟩ := id hz
    have hgd : toSpace (z, t₁) ∈ good := by
      have hO : toSpace (z, t₁) ∈ O → toSpace (z, t₁) ∈ good := fun h' => by
        rcases h' with h' | h'
        · exact h'.1
        · obtain ⟨z', hz', hzx⟩ := mem_iUnion₂.1 h'
          exact absurd ⟨z', hz', hzx⟩ hb
      exact hO (hTO (z, t₁) (by show |t₁| ≤ w; linarith [abs_lt.2 ⟨ht₁.1, ht₁.2⟩]) hz)
    by_contra hcon
    push Not at hcon
    set x : ℂ × ℝ := toSpace (z, t₁)
    obtain ⟨R, hxR, hR, hRs, hRs', he⟩ := id hgd
    set L := fderiv ℝ F x
    have hFx : F =ᶠ[𝓝 x] fun y => (R.symm y).2 := by
      filter_upwards [R.open_target.mem_nhds hxR, hgoodo.mem_nhds hgd] with y hy hy'
      rw [hFgood y hy', (hgood R hR he y hy).1]
    set a := (R.symm x).1
    have hp0 : (R.symm x).2 = 0 := by
      obtain ⟨q', b, hq', -, hb', hsymm⟩ := hgoodq x hgd
      obtain rfl : q' = (z, t₁) := hts.injective hq'
      rw [← (hgood R hR he x hxR).1, hsymm]
      refine (hcT b).1 ?_
      rwa [(h 1).injective (hyq.trans hb'.symm)] at hy
    have hp : R.symm x = (a, 0) := Prod.ext rfl hp0
    have hps : ((a, (0 : ℝ)) : ℂ × ℝ) ∈ R.source := hp ▸ R.map_target hxR
    have hRp : R (a, 0) = x := by rw [← hp, R.right_inv hxR]
    -- the function is the last coordinate in the coordinates of `R`
    set A := fderiv ℝ R (a, 0)
    have hA : HasFDerivAt R A (a, 0) :=
      ((hRs.contDiffAt (R.open_source.mem_nhds hps)).differentiableAt (by simp)).hasFDerivAt
    have hL : HasFDerivAt F L x := by
      refine DifferentiableAt.hasFDerivAt (DifferentiableAt.congr_of_eventuallyEq ?_ hFx)
      exact ((contDiff_snd.comp_contDiffOn hRs').contDiffAt
        (R.open_target.mem_nhds hxR)).differentiableAt (by simp)
    have hcomp : L.comp A = ContinuousLinearMap.snd ℝ ℂ ℝ := by
      have h1 : HasFDerivAt (fun y => F (R y)) (L.comp A) (a, 0) :=
        (hRp.symm ▸ hL).comp (a, (0 : ℝ)) hA
      refine h1.unique (hasFDerivAt_snd.congr_of_eventuallyEq ?_)
      have hR' : Tendsto R (𝓝 (a, 0)) (𝓝 x) := hRp ▸ hA.continuousAt.tendsto
      filter_upwards [hR'.eventually hFx, R.open_source.mem_nhds hps] with y hy hy'
      rw [hy, R.left_inv hy']
    have hcrit : ¬ fderiv ℝ (fun b => (g' (b, 0)).2) a = 0 := fun hf => ht₁N
      ⟨a, ⟨⟨R, hps, hR, hRs, he⟩, hf⟩, by
        show (g' (a, 0)).2 = t₁
        rw [he hps, hRp]⟩
    have hlin : ∀ v : ℂ × ℝ, L v = L (0, 1) * v.2 := fun v => by
      conv_lhs => rw [show v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, hcon v.1, zero_add, smul_eq_mul, mul_comm]
    have hfa : HasFDerivAt (fun b => (g' (b, 0)).2)
        (((ContinuousLinearMap.snd ℝ ℂ ℝ).comp A).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) a := by
      refine (((hasFDerivAt_snd.comp (a, (0 : ℝ)) hA).comp a
        (hasFDerivAt_prodMk_left a 0))).congr_of_eventuallyEq ?_
      filter_upwards [(R.open_source.preimage hι).mem_nhds hps] with b hb'
      exact congrArg Prod.snd (he hb')
    obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, (A (δ, 0)).2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcrit (hfa.fderiv.trans (ContinuousLinearMap.ext fun δ => hall δ))
    have h1 := congrArg (fun M => M (δ, (0 : ℝ))) hcomp
    have h2 := congrArg (fun M => M ((0 : ℂ), (1 : ℝ))) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h1 h2
    rw [hlin] at h1 h2
    rcases mul_eq_zero.1 h1 with h' | h'
    · rw [h', zero_mul] at h2
      exact one_ne_zero h2.symm
    · exact hδ h'

end SkeinStructure.Guts

end
