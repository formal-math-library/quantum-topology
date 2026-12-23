/-
Copies of a model ball made regular by one isotopy.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Frames
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.Placement
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Regular
import Canon.DGGPR.Proofs.Local.RowExistence
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Copies of a model ball made regular

When the systems that contain the copies are oriented and the free faces of one are smooth in the
ends, one isotopy that keeps the boundary makes all of them regular and the copy of the column an
orientation-preserving local diffeomorphism: it makes one system regular together with the copy
of a compact part of the ball, and the other systems differ from that one only inside this part.

## Main results

* `DefectTQFT.ModelBall.Placement.exists_regular`: the isotopy.
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT

theorem isLocalDiffeomorphAt_of_det3_ne_zero {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hf : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q)
    (hdet : det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1)) ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f p := by
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hf
  refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
    BoundarylessManifold.isInteriorPoint (hUo.mem_nhds hpU)
    (fun q hq => (hU q hq).contMDiffAt.contMDiffWithinAt) ?_
  rw [mfderiv_eq_fderiv]
  have hinj : Injective (fderiv ℝ f p) := by
    rcases hdet.lt_or_gt with h | h
    · have := injective_of_det3_pos (-fderiv ℝ f p) (by simp [det3] at h ⊢; linarith)
      exact fun x y e => this (by simp [e])
    · exact injective_of_det3_pos _ h
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ f p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) hinj⟩

namespace TetraSystem

variable {K : Set (ℝ × ℝ × ℝ)} {T : TetraSystem K (Subtype.val ⁻¹' frontier K)}

theorem IsInnerRegular.isLocalDiffeomorphAt_spaceChart (hT : T.IsInnerRegular) (t : Fin T.card)
    {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T.spaceChart t) p :=
  isLocalDiffeomorphAt_of_det3_ne_zero (hT.smooth_chart t p hp)
    (right_ne_zero_of_mul (hT.det_chart t p hp).ne')

theorem IsInnerRegular.isLocalDiffeomorphAt_spaceSew (hT : T.IsInnerRegular)
    {a b : Fin T.card × Fin 4} (h : T.mate a = some b) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (T.spaceSew a b) 0 :=
  isLocalDiffeomorphAt_of_det3_ne_zero (hT.smooth_sew a b h) (hT.det_sew a b h)

/-- A tetrahedron in space keeps or reverses the orientation with its sign. -/
theorem IsInnerRegular.preservesAt_spaceChart (hT : T.IsInnerRegular) (t : Fin T.card)
    {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (T.spaceChart t) p := by
  have hdet := hT.det_chart t p hp
  cases h : T.positive t <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
  · refine Manifold.Orientation.PreservesAt.of_neg_right
      ((Manifold.Orientation.preservesAt_or_neg _ _
        ((hT.isLocalDiffeomorphAt_spaceChart t hp).mfderivToContinuousLinearEquiv
          (by simp)).bijective).resolve_left (not_preservesAt_space_of_det3_neg ?_))
    linarith
  · exact preservesAt_space_of_det3_pos (by linarith)

theorem continuousOn_spaceChart (t : Fin T.card) :
    ContinuousOn (T.spaceChart t) {p | DualModel.bary p ∈ stdSimplex ℝ (Fin 4)} :=
  continuous_subtype_val.comp_continuousOn (T.continuousOn_chart t)

theorem leg_one_eq (j : Fin 4) : DualModel.leg j 1 = faceDiffeo j 0 := by
  rw [leg_eq_inward (by norm_num : (4 : ℝ) / 5 ≤ 1), faceDiffeo_apply]
  simp

/-- The piece in the model, with the ends of the legs. -/
theorem leg_mem_openStar (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DualModel.leg j t ∈ DualModel.openStar ∧
      ∀ l, DualModel.bary (DualModel.leg j t) l = 0 → l = j ∧ t = 1 := by
  rcases ht.2.lt_or_eq with h | rfl
  · have hp := DualModel.leg_mem_openTetrahedron j ⟨ht.1, h⟩
    exact ⟨DualModel.openTetrahedron_subset_openStar hp, fun l hl => absurd hl (hp l).ne'⟩
  · rw [leg_one_eq]
    exact ⟨faceDiffeo_mem_openStar j (mem_ball_self (by norm_num)) le_rfl, fun l hl =>
      ⟨(eq_of_bary_faceDiffeo_eq_zero (mem_ball_self (by norm_num)) hl).1, rfl⟩⟩

end TetraSystem

namespace ModelBall.Placement

open TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n : ℕ} {M : ModelBall C ι n} {m : ℕ} {X Y : ClosedOrientedManifold 2} {V : BordismB X Y}
  (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)

/-- **Copies of a model ball made regular.** -/
theorem exists_regular [Finite ι] (hor : ∀ i, (P.system i).IsOriented V.orientation) (i₀ : ι)
    (hfree : ∀ a, (P.system i₀).mate a = none →
      (∃ g : ℝ × ℝ → X.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (P.system i₀).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → Y.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, (P.system i₀).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z)) :
    ∃ (h : V.carrier ≃ₜ V.carrier)
      (hB : h '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier),
      Canon.IsIsotopicToIdRel ((𝓡∂ (2 + 1)).boundary V.carrier) h ∧
      (∀ i, ((P.system i).map h hB).IsRegular) ∧
      ∀ p ∈ M.chart '' column, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (h ∘ P.carry) p ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          V.orientation (h ∘ P.carry) p := by
  classical
  have hpiece : ∀ {p}, p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 → p ∈ DualModel.openTetrahedron := by
    rintro p (⟨q, hq, rfl⟩ | hp)
    · exact DualModel.square_mem_openTetrahedron hq
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact DualModel.leg_mem_openTetrahedron j ht
  -- the germs at the placed faces
  have hgerm : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, ∀ i x, 0 ≤ w.2.2 →
      (P.system i).faceMap (P.place i x) w = (P.system i₀).faceMap (P.place i₀ x) w :=
    eventually_all.2 fun i => eventually_all.2 fun x => P.eventually_faceMap_place i i₀ x
  obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  set ε := min δ (1 / 12) / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by
    rw [hε]
    linarith [min_le_left δ (1 / 12)]
  have hε12 : ε ≤ 1 / 24 := by
    rw [hε]
    linarith [min_le_right δ (1 / 12)]
  -- a point of the column and a tetrahedron of the model at it
  have h0col : (0 : ℝ × ℝ × ℝ) ∈ column := by simp [column, unitSquare]
  set x₀ := M.chart 0
  have hx₀ : x₀ ∈ interior M.space := M.mapsTo_chart (M.column_subset h0col)
  obtain ⟨s₀, y₀, hy₀⟩ := (M.system i₀).cell_surjective ⟨x₀, interior_subset hx₀⟩
  set p₀ := ∑ l, y₀ l • DualModel.vertex l with hp₀
  have hb₀ : DualModel.bary p₀ = y₀ := DualModel.bary_combination _ y₀.2.2
  have hbar : ∀ (l : ℝ) k, DualModel.bary (l • p₀) k =
      l * DualModel.bary p₀ k + (1 - l) * (1 / 4) := fun l k => by
    fin_cases k <;> simp [DualModel.bary] <;> ring
  have hseg : ∀ l ∈ Icc (0 : ℝ) 1, DualModel.bary (l • p₀) ∈ stdSimplex ℝ (Fin 4) := fun l hl => by
    refine ⟨fun k => ?_, DualModel.sum_bary _⟩
    rw [hbar, hb₀]
    have hk : 0 ≤ y₀ k := y₀.2.1 k
    nlinarith [hl.1, hl.2]
  have hb₁ : DualModel.bary ((1 : ℝ) • p₀) = y₀ := (congrArg _ (one_smul ℝ p₀)).trans hb₀
  set Path := (fun l : ℝ => (M.system i₀).spaceChart s₀ (l • p₀)) '' Icc (0 : ℝ) 1 with hPath
  have hx₀P : x₀ ∈ Path := by
    refine ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
    show (((M.system i₀).chart s₀ ((1 : ℝ) • p₀) : M.space) : ℝ × ℝ × ℝ) = x₀
    rw [(M.system i₀).chart_of_mem (hseg 1 (right_mem_Icc.2 zero_le_one))]
    exact congrArg Subtype.val ((congrArg _ (Subtype.ext hb₁)).trans hy₀)
  have hcont : ContinuousOn (fun l : ℝ => (M.system i₀).spaceChart s₀ (l • p₀)) (Icc 0 1) :=
    (continuousOn_spaceChart s₀).comp (by fun_prop) hseg
  -- the compact part of the ball
  let legEnd (i : ι) (a : Fin (M.system i).card × Fin 4) : ℝ :=
    if (M.system i).mate a = none then 1 - ε else 1
  have hlegEnd : ∀ i a, legEnd i a ≤ 1 := fun i a => by
    simp only [legEnd]
    split <;> linarith
  let piece (i : ι) (s : Fin (M.system i).card) : Set (ℝ × ℝ × ℝ) :=
    DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Icc (0 : ℝ) (legEnd i (s, j))
  have hpiece' : ∀ i s, ∀ p ∈ piece i s, p ∈ DualModel.openStar ∧
      ∀ l, DualModel.bary p l = 0 → (M.system i).mate (s, l) ≠ none := by
    rintro i s p (⟨q, hq, rfl⟩ | hp)
    · have hq' := DualModel.square_mem_openTetrahedron hq
      exact ⟨DualModel.openTetrahedron_subset_openStar hq', fun l hl => absurd hl (hq' l).ne'⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hlegEnd i _)⟩
      refine ⟨(leg_mem_openStar j ht').1, fun l hl hn => ?_⟩
      obtain ⟨rfl, rfl⟩ := (leg_mem_openStar j ht').2 l hl
      simp only [legEnd, hn, if_true] at ht
      linarith [ht.2]
  set Cs : Set (ℝ × ℝ × ℝ) :=
    (⋃ i, ⋃ s, (M.system i).spaceChart s '' piece i s) ∪ (M.chart '' column ∪ Path) with hCs
  have hcolc : IsCompact (M.chart '' column) :=
    isCompact_column.image_of_continuousOn
      (M.isSpaceChart.contMDiffOn.continuousOn.mono M.column_subset)
  have hCc : IsCompact Cs := by
    refine (isCompact_iUnion fun i => isCompact_iUnion fun s => ?_).union
      (hcolc.union (isCompact_Icc.image_of_continuousOn hcont))
    refine IsCompact.image_of_continuousOn ?_ ((continuousOn_spaceChart s).mono
      fun p hp => (hpiece' i s p hp).1.1)
    exact (isCompact_Icc.prod isCompact_Icc |>.image DualModel.contDiff_square.continuous).union
      (isCompact_iUnion fun j => isCompact_Icc.image (DualModel.contDiff_leg j).continuous)
  have hCint : Cs ⊆ interior M.space := by
    refine union_subset (iUnion_subset fun i => iUnion_subset fun s => ?_) (union_subset ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ((M.system i).spaceChart_mem_interior_iff s (hpiece' i s p hp).1).2 (hpiece' i s p hp).2
    · rintro _ ⟨p, hp, rfl⟩
      exact M.mapsTo_chart (M.column_subset hp)
    · rintro _ ⟨l, hl, rfl⟩
      rcases hl.2.lt_or_eq with h | rfl
      · have ho : l • p₀ ∈ DualModel.openTetrahedron := fun k => by
          rw [hbar, hb₀]
          have hk : 0 ≤ y₀ k := y₀.2.1 k
          nlinarith [hl.1]
        exact ((M.system i₀).spaceChart_mem_interior_iff s₀
          (DualModel.openTetrahedron_subset_openStar ho)).2 fun k hk => absurd hk (ho k).ne'
      · obtain ⟨l', -, he⟩ := hx₀P
        show (((M.system i₀).chart s₀ ((1 : ℝ) • p₀) : M.space) : ℝ × ℝ × ℝ) ∈ interior M.space
        rw [(M.system i₀).chart_of_mem (hseg 1 hl),
          (congrArg _ (Subtype.ext hb₁)).trans hy₀]
        exact hx₀
  obtain ⟨L, hL, hCL, hLint⟩ := exists_compact_between hCc isOpen_interior hCint
  have hLint' : interior L ⊆ interior M.space := interior_subset.trans hLint
  have hcL : IsCompact (P.carry '' L) :=
    hL.image_of_continuousOn (P.continuousOn_carry.mono (hLint.trans interior_subset))
  -- the radius for the sewn charts
  have hsew : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, ∀ a b, (P.system i₀).mate a = some b →
      ((∃ x, a = P.place i₀ x) → (P.system i₀).sew a b w ∉ P.carry '' L) ∧
      ∀ a' b', a = (P.inner i₀ a'.1, a'.2) → (M.system i₀).mate a' = some b' →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
          ((M.system i₀).spaceSew a' b') w := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_imp_distrib_left.2
      fun hab => Eventually.and ?_ ?_
    · refine eventually_imp_distrib_left.2 fun ⟨x, hx⟩ => ?_
      have hc := (continuousOn_sew hab).continuousAt (ball_mem_nhds 0 (by norm_num))
      refine hc.preimage_mem_nhds (hcL.isClosed.isOpen_compl.mem_nhds ?_)
      rintro ⟨p, hp, he⟩
      refine P.faceMap_place_ne_carry (i := i₀) x (mem_ball_self (by norm_num)) rfl (hLint hp) ?_
      rw [he, (P.system i₀).sew_of_le a b le_rfl, hx]
      exact congrArg _ (Prod.ext rfl (Prod.ext rfl neg_zero.symm))
    · refine eventually_all.2 fun a' => eventually_all.2 fun b' => eventually_imp_distrib_left.2
        fun _ => eventually_imp_distrib_left.2 fun hab' => ?_
      obtain ⟨Φ, hΦ, he⟩ := (M.isInnerRegular i₀).isLocalDiffeomorphAt_spaceSew hab'
      exact mem_of_superset (Φ.open_source.mem_nhds hΦ) fun q hq => ⟨Φ, hq, he⟩
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff_ball.1
    (hsew.and (ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num)))
  let O : Fin (P.system i₀).card → Set (ℝ × ℝ × ℝ) := fun t =>
    ⋂ s ∈ {s | P.inner i₀ s = t},
      {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ((M.system i₀).spaceChart s) q}
  obtain ⟨h, hB, hh, hreg₀, hreg⟩ := exists_regular_charts (hor i₀) hfree
    (κ := Unit) (fun _ => P.carry) (fun _ => interior L) (fun _ => Cs) (fun _ => isOpen_interior)
    (fun _ => P.continuousOn_carry.mono (hLint'.trans interior_subset))
    (fun _ => P.injOn_carry.mono hLint') (fun _ p hp => P.carry_notMem (hLint' hp))
    (fun _ => hCc) (fun _ => hCL) O
    (fun t => (Set.toFinite _).isOpen_biInter fun s _ => isOpen_iff_mem_nhds.2
      fun _ ⟨Φ, hq, he⟩ => mem_of_superset (Φ.open_source.mem_nhds hq) fun _ hr => ⟨Φ, hr, he⟩)
    (fun t q hq => mem_iInter₂.2 fun s _ =>
      (M.isInnerRegular i₀).isLocalDiffeomorphAt_spaceChart s hq) hρ
    (fun _ t p hp q hq e => by
      obtain ⟨s, rfl, hs⟩ := P.exists_inner_of_chart_eq_carry (hLint' hp)
        (DualModel.openTetrahedron_subset_openStar hq.2) e.symm
      refine SmoothlyRelated.symm ⟨(M.system i₀).spaceChart s, mem_iInter₂.1 hq.1 s rfl, hs, ?_⟩
      rw [P.chart_inner])
    (fun _ a b hab p hp q hq e => by
      obtain ⟨h₁, hq12⟩ := hρs q hq
      rcases P.exists_place_or_inner i₀ a with hx | ⟨a', b', hab', rfl⟩
      · exact absurd ⟨p, interior_subset hp, e⟩ ((h₁ a b hab).1 hx)
      · obtain rfl : b = (P.inner i₀ b'.1, b'.2) :=
          Option.some.inj (hab.symm.trans (P.mate_inner i₀ a' b' hab'))
        rw [P.sew_inner] at e ⊢
        obtain rfl : p = (M.system i₀).spaceSew a' b' q :=
          P.injOn_carry (hLint' hp) (spaceSew_mem_interior hab' hq12) e
        exact SmoothlyRelated.symm ⟨_, (h₁ _ _ hab).2 a' b' rfl hab', rfl, .rfl⟩)
    (fun _ _ p hp q hq e => (P.injOn_carry (hLint' hp) (hLint' hq) e) ▸ SmoothlyRelated.refl _ p)
  replace hreg := hreg ()
  obtain ⟨H, -, hH⟩ := hh.exists_homotopy
  have hori : ∀ i, ((P.system i).map h hB).IsOriented V.orientation := fun i =>
    (hor i).map_of_homotopy h hB H fun t x hx => (hH t x hx).symm ▸ hx
  have hchart : ∀ i (t : Fin (P.system i).card),
      ((P.system i).map h hB).chart t = h ∘ (P.system i).chart t := fun i t =>
    funext ((P.system i).chart_map h hB t)
  have hsewmap : ∀ i (a b : Fin (P.system i).card × Fin 4),
      ((P.system i).map h hB).sew a b = h ∘ (P.system i).sew a b :=
    fun i a b => funext ((P.system i).sew_map h hB a b)
  -- the tetrahedra of the model where they are in the compact part
  have hinner : ∀ i s, ∀ q ∈ piece i s,
      q ∈ DualModel.square '' unitSquare ∪ ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
        (((P.system i).map h hB).chart (P.inner i s)) q := fun i s q hq hq' => by
    rw [hchart, P.chart_inner, ← comp_assoc]
    exact IsLocalDiffeomorphAt.comp _ _ ((M.isInnerRegular i).isLocalDiffeomorphAt_spaceChart s hq')
      (hreg _ (Or.inl (mem_iUnion₂.2 ⟨i, s, mem_image_of_mem _ hq⟩)))
  have hregular : ∀ i, ((P.system i).map h hB).IsRegular := by
    intro i
    refine ⟨fun t p hp => ?_, fun a b hab => ?_, fun a ha => ?_⟩
    · suffices hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞
          (((P.system i).map h hB).chart t) p from ⟨hd, (hori i).preservesAt t (hpiece hp) hd⟩
      rcases P.exists_inner_or_outside i t with ⟨s, rfl⟩ | ⟨x, rfl⟩
      · rcases hp with hp | hp
        · exact hinner i s p (Or.inl hp) (Or.inl hp)
        obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
        by_cases hle : t ≤ legEnd i (s, j)
        · exact hinner i s _ (Or.inr (mem_iUnion.2 ⟨j, t, ⟨ht.1, hle⟩, rfl⟩))
            (leg_mem_regularSet j ht)
        have hn : (M.system i).mate (s, j) = none := by
          by_contra hn
          simp only [legEnd, hn, if_false] at hle
          linarith [ht.2]
        simp only [legEnd, hn, if_true, not_le] at hle
        obtain ⟨k, hk⟩ := (M.mate_eq_none_iff i _).1 hn
        set σ := 17 / 20 * (1 - t) with hσ
        have hσ0 : 0 < σ := by rw [hσ]; linarith [ht.2]
        have hlt : ∀ l, DualModel.leg l t = faceDiffeo l (0, 0, σ) := fun l =>
          leg_eq_inward (by linarith)
        set w : ℝ × ℝ × ℝ := (0, 0, σ)
        have hw : w ∈ ball (0 : ℝ × ℝ × ℝ) δ := by
          simp [w, Prod.norm_def, abs_of_pos hσ0, hδ]
          linarith
        have hev : ((P.system i).map h hB).chart (P.inner i s) ∘ faceDiffeo j =ᶠ[𝓝 w]
            ((P.system i₀).map h hB).chart (P.inner i₀ (M.outer i₀ k).1) ∘
              faceDiffeo (M.outer i₀ k).2 := by
          filter_upwards [(isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop :
            Continuous fun q : ℝ × ℝ × ℝ => q.2.2))).mem_nhds ⟨hw, hσ0⟩] with q hq
          have e := hδg q hq.1 i (Sum.inl k) (le_of_lt hq.2)
          simp only [place, placeFace, Sum.elim_inl, hk] at e
          simp only [Function.comp_apply, hchart]
          exact congrArg h e
        have h₀ := (hreg₀.chart_regular (P.inner i₀ (M.outer i₀ k).1) _
          (leg_mem_regularSet (M.outer i₀ k).2 ht)).1
        rw [hlt] at h₀ ⊢
        have hrel := (SmoothlyRelated.of_diffeomorph
          (ψ := ((P.system i).map h hB).chart (P.inner i s)) (faceDiffeo j) hev.symm).symm.trans
          (SmoothlyRelated.of_diffeomorph (faceDiffeo (M.outer i₀ k).2) .rfl)
        exact hrel.isLocalDiffeomorphAt h₀
      · have := (hreg₀.chart_regular (P.outside i₀ x) p hp).1
        rwa [hchart, ← P.chart_outside i, ← hchart] at this
    · rcases P.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨a', b', hab', rfl⟩
      · obtain ⟨y, hy, rfl⟩ := P.exists_glue hab
        refine (hreg₀.sew_regular (P.place i₀ x) (P.place i₀ y)
          (show (P.system i₀).mate _ = _ by rw [P.mate_place, hy]; rfl)).congr_of_eventuallyEq ?_
        rw [hsewmap, hsewmap]
        exact (P.eventually_sew_place i i₀ x y).fun_comp h
      · obtain rfl : b = (P.inner i b'.1, b'.2) :=
          Option.some.inj (hab.symm.trans (P.mate_inner i a' b' hab'))
        rw [hsewmap, P.sew_inner, ← comp_assoc]
        refine IsLocalDiffeomorphAt.comp _ _
          ((M.isInnerRegular i).isLocalDiffeomorphAt_spaceSew hab') (hreg _ ?_)
        refine Or.inl (mem_iUnion₂.2 ⟨i, a'.1, DualModel.leg a'.2 1, Or.inr (mem_iUnion.2
          ⟨a'.2, 1, ⟨zero_le_one, by simp [legEnd, hab']⟩, rfl⟩), ?_⟩)
        show ((M.system i).chart a'.1 _ : ℝ × ℝ × ℝ) = (M.system i).sew a' b' 0
        rw [(M.system i).sew_of_le a' b' le_rfl, leg_one_eq]
        exact congrArg (fun q => ((M.system i).faceMap a' q : ℝ × ℝ × ℝ))
          (Prod.ext rfl (Prod.ext rfl neg_zero.symm))
    · rcases P.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨a', b', hab', rfl⟩
      · have hx : P.glue x = none := by
          change (P.system i).mate _ = none at ha
          simpa [P.mate_place] using ha
        obtain ⟨d, hd, hcl⟩ := hreg₀.collar_regular (P.place i₀ x)
          (show (P.system i₀).mate _ = none by rw [P.mate_place, hx]; rfl)
        have he : ∀ u v s : ℝ, |u| < min d δ → |v| < min d δ → 0 ≤ s → s < min d δ →
            ((P.system i).map h hB).chart (P.place i x).1 (inward (P.place i x).2 u v s) =
              ((P.system i₀).map h hB).chart (P.place i₀ x).1
                (inward (P.place i₀ x).2 u v s) := fun u v s hu hv h0 hs => by
          simp only [lt_min_iff] at hu hv hs
          rw [chart_map, chart_map]
          refine congrArg h (hδg (u, v, s) ?_ i x h0)
          simp [Prod.norm_def, hu.2, hv.2, abs_of_nonneg h0, hs.2]
        refine ⟨min d δ, lt_min hd hδ, ?_⟩
        refine hcl.imp ?_ ?_ <;> rintro ⟨g, hg, hgv⟩ <;>
          exact ⟨g, hg, fun u v s hu hv h0 hs => (he u v s hu hv h0 hs).trans
            (hgv u v s (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)) h0
              (hs.trans_le (min_le_left _ _)))⟩
      · exact absurd ha (by simp [TetraSystem.map, P.mate_inner i a' b' hab'])
  refine ⟨h, hB, hh, hregular, fun p hp => ⟨hreg p (Or.inr (Or.inl hp)), ?_⟩⟩
  -- the sign along the column
  have hc : DualModel.square ((1 / 2 : ℝ), (1 / 2 : ℝ)) = (0 : ℝ × ℝ × ℝ) := by
    simp [DualModel.square]
  have hq : (0 : ℝ × ℝ × ℝ) ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1 :=
    Or.inl ⟨_, by norm_num [unitSquare], hc⟩
  have h0P : (M.system i₀).spaceChart s₀ 0 ∈ Path :=
    ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
  have hd := hreg _ (Or.inr (Or.inr h0P))
  have hT := ((hregular i₀).chart_regular (P.inner i₀ s₀) 0 hq).2
  rw [show ((P.system i₀).map h hB).positive (P.inner i₀ s₀) = (M.system i₀).positive s₀ from
    P.positive_inner i₀ s₀, hchart, P.chart_inner, ← comp_assoc] at hT
  have hseed := ((M.isInnerRegular i₀).preservesAt_spaceChart s₀ hq).of_comp_right hT
    (hd.mdifferentiableAt (by simp))
    (((M.isInnerRegular i₀).isLocalDiffeomorphAt_spaceChart s₀ hq).mdifferentiableAt (by simp))
  refine hseed.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (U := M.chart '' column ∪ Path) ?_ (fun y hy => hreg y (Or.inr hy)) (Or.inr h0P) (Or.inl hp)
  refine IsPreconnected.union x₀ (mem_image_of_mem _ h0col) hx₀P
    (IsPreconnected.image ?_ _ (M.isSpaceChart.contMDiffOn.continuousOn.mono M.column_subset))
    (isPreconnected_Icc.image _ hcont)
  refine Convex.isPreconnected ?_
  rw [show column = (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) ⁻¹'
    (unitSquare ×ˢ Icc (-1 : ℝ) 2) from rfl]
  exact (((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)).linear_preimage
    (((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))

end ModelBall.Placement

end DefectTQFT

end
