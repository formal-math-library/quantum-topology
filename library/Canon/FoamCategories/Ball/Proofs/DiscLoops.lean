/-
Loops over a disc have the identity as their map.
-/
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Functor
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.DiscLoops
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# Loops over a disc

The track of a loop over a disc is a column whose slices rest outside and whose disc is an isotopy
window with one arc at both ends, so its stable value is the one local morphism of the column,
which is the identity.  So all movies presenting it have the identity as their map, and the maps
of link cobordisms forget these loops.

## Main results

* `FloerLinks.DiscLoops.movieMap_eq_id`: the maps of movies presenting the track.
* `FloerLinks.DiscLoops.hasDiscLoops`: the functor of link maps forgets loops over a disc.
-/

noncomputable section

open CategoryTheory FoamCat Knot Set
open FloerLinks.SphereLoops (IsDiscArc IsDiscLoop HasDiscLoops)
open scoped Manifold ContDiff RealInnerProductSpace

namespace FloerLinks.DiscLoops

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The square of the length of a projection. -/
theorem norm_vertProj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Diagram.vertProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [Diagram.vertProj, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- A point is over the round disc about the origin when its projection is at most as long as the
radius. -/
theorem mem_roundDisc_iff {x : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    ((x 0, x 1) : ℝ × ℝ) ∈ Canon.roundDisc (0, 0) r ↔ ‖Diagram.vertProj x‖ ≤ r := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero, norm_vertProj_sq]
  simp [Canon.roundDisc]

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {R : ℝ} {i : Fin n} {a b : ℝ}

/-- In every disc between a middle radius and that of a disc arc the link has one arc, with its
ends on the rim. -/
theorem exists_inner_arc (h : IsDiscArc L R i a b) {r : ℝ} (hr : r < R) :
    ∃ r₀, r ≤ r₀ ∧ 0 ≤ r₀ ∧ r₀ < R ∧ ∀ r' ∈ Ioo r₀ R, ∃ α β, a ≤ α ∧ α < β ∧ β ≤ b ∧
      ‖Diagram.vertProj (L i α)‖ = r' ∧ ‖Diagram.vertProj (L i β)‖ = r' ∧
      ∀ x, x ∈ L.carrier ∧ ‖Diagram.vertProj x‖ ≤ r' ↔ ∃ θ ∈ Icc α β, L i θ = x := by
  set g : ℝ → ℝ := fun θ => ‖Diagram.vertProj (L i θ)‖ ^ 2 with hg
  set g' : ℝ → ℝ := fun θ =>
    2 * ⟪Diagram.vertProj (deriv (L i) θ), Diagram.vertProj (L i θ)⟫ with hg'
  have hd : ∀ θ, HasDerivAt g (g' θ) θ := fun θ => by
    have h0 := (Diagram.vertProjL.hasFDerivAt.comp_hasDerivAt θ
      ((L.contDiff i).differentiable (by simp) θ).hasDerivAt).norm_sq
    rw [real_inner_comm] at h0
    exact h0
  have hd' : Continuous g' := continuous_const.mul
    ((Diagram.vertProjL.continuous.comp ((L.contDiff i).continuous_deriv (by simp))).inner
      (Diagram.vertProjL.continuous.comp (L.contDiff i).continuous))
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have hR := h.radius_pos
  have hin : ∀ θ ∈ Icc a b, g θ ≤ R ^ 2 := fun θ hθ => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rcases hθ.1.eq_or_lt with e | hl
    · exact (e ▸ h.rim_start).le
    rcases hθ.2.eq_or_lt with e | hu
    · exact (e ▸ h.rim_finish).le
    exact (h.inside θ ⟨hl, hu⟩).le
  have ha : g a = R ^ 2 := by simp [hg, h.rim_start]
  have hb : g b = R ^ 2 := by simp [hg, h.rim_finish]
  have hneg : g' a < 0 := by
    refine lt_of_le_of_ne ?_ (mul_ne_zero two_ne_zero h.transverse_start)
    by_contra hpos
    obtain ⟨θ, ⟨hθ, hθ'⟩, hgθ⟩ := ((Filter.eventually_of_mem (Ioc_mem_nhdsGT h.lt)
      fun θ hθ => hθ).and (((hasDerivAt_iff_tendsto_slope.1 (hd a)).mono_left
        (nhdsWithin_mono a fun θ (hθ : a < θ) => hθ.ne')).eventually
          (eventually_gt_nhds (not_le.1 hpos)))).exists
    rw [slope_def_field, div_pos_iff] at hgθ
    rcases hgθ with ⟨hlt, -⟩ | ⟨-, hlt⟩
    · linarith [hin θ ⟨hθ.le, hθ'⟩]
    · linarith
  have hpos : 0 < g' b := by
    refine lt_of_le_of_ne ?_ (mul_ne_zero two_ne_zero h.transverse_finish).symm
    by_contra hneg'
    obtain ⟨θ, ⟨hθ, hθ'⟩, hgθ⟩ := ((Filter.eventually_of_mem (Ico_mem_nhdsLT h.lt)
      fun θ hθ => hθ).and (((hasDerivAt_iff_tendsto_slope.1 (hd b)).mono_left
        (nhdsWithin_mono b fun θ (hθ : θ < b) => hθ.ne)).eventually
          (eventually_lt_nhds (not_le.1 hneg')))).exists
    rw [slope_def_field, div_neg_iff] at hgθ
    rcases hgθ with ⟨hlt, -⟩ | ⟨-, hlt⟩
    · linarith [hin θ ⟨hθ, hθ'.le⟩]
    · linarith
  obtain ⟨δ₁, hδ₁, hneg'⟩ := Metric.eventually_nhds_iff.1
    (hd'.continuousAt.eventually_lt continuousAt_const hneg)
  obtain ⟨δ₂, hδ₂, hpos'⟩ := Metric.eventually_nhds_iff.1
    (continuousAt_const.eventually_lt hd'.continuousAt hpos)
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) ((b - a) / 3) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by linarith [h.lt])
  have hδ₁' : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂' : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ (b - a) / 3 := min_le_right _ _
  have hanti : StrictAntiOn g (Icc a (a + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hgc.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hd θ).deriv]
      exact hneg' (by rw [Real.dist_eq, abs_of_pos (by linarith [hθ.1])]; linarith [hθ.2])
  have hmono : StrictMonoOn g (Icc (b - δ) b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc.continuousOn fun θ hθ => by
      rw [interior_Icc] at hθ
      rw [(hd θ).deriv]
      exact hpos' (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hθ.2])]
                      linarith [hθ.1])
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by linarith : a + δ ≤ b - δ)) hgc.continuousOn
  have hθ₀' : ‖Diagram.vertProj (L i θ₀)‖ < R :=
    h.inside θ₀ ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
  refine ⟨max r ‖Diagram.vertProj (L i θ₀)‖, le_max_left _ _,
    (norm_nonneg _).trans (le_max_right _ _), max_lt hr hθ₀', fun r' hr' => ?_⟩
  have hr'0 : 0 ≤ r' := ((norm_nonneg _).trans (le_max_right _ _)).trans hr'.1.le
  have hmid : g θ₀ < r' ^ 2 :=
    pow_lt_pow_left₀ ((le_max_right _ _).trans_lt hr'.1) (norm_nonneg _) two_ne_zero
  have hout : r' ^ 2 < R ^ 2 := pow_lt_pow_left₀ hr'.2 hr'0 two_ne_zero
  obtain ⟨α, hα, eα⟩ := intermediate_value_Icc' (by linarith : a ≤ a + δ) hgc.continuousOn
    (show r' ^ 2 ∈ Icc (g (a + δ)) (g a) from
      ⟨((hmax ⟨le_rfl, by linarith⟩).trans hmid.le), ha ▸ hout.le⟩)
  obtain ⟨β, hβ, eβ⟩ := intermediate_value_Icc (by linarith : b - δ ≤ b) hgc.continuousOn
    (show r' ^ 2 ∈ Icc (g (b - δ)) (g b) from
      ⟨((hmax ⟨by linarith, le_rfl⟩).trans hmid.le), hb ▸ hout.le⟩)
  have hle : ∀ θ, g θ ≤ r' ^ 2 ↔ ‖Diagram.vertProj (L i θ)‖ ≤ r' := fun θ =>
    pow_le_pow_iff_left₀ (norm_nonneg _) hr'0 two_ne_zero
  refine ⟨α, β, hα.1, by linarith [hα.2, hβ.1], hβ.2, (sq_eq_sq₀ (norm_nonneg _) hr'0).1 eα,
    (sq_eq_sq₀ (norm_nonneg _) hr'0).1 eβ, fun x => ⟨fun ⟨hx, hxr⟩ => ?_, ?_⟩⟩
  · obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
    set θ' := toIcoMod Real.two_pi_pos a θ with hθ'
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos a θ
    have hL : L j θ = L j θ' := by
      rw [hθ', toIcoMod, zsmul_eq_mul]
      exact ((L.periodic j).sub_int_mul_eq _).symm
    rw [hL] at hxr ⊢
    have hj : ¬(j ≠ i ∨ θ' ∈ Ioo b (a + 2 * Real.pi)) := fun hj =>
      absurd (h.outside j θ' hj) (by linarith [hr'.2])
    rw [not_or, not_not] at hj
    obtain ⟨rfl, hj⟩ := hj
    have hb' : θ' ≤ b := not_lt.1 fun hlt => hj ⟨hlt, hmem.2⟩
    refine ⟨θ', ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩, rfl⟩
    · exact absurd ((hle θ').2 hxr) (not_le.2 (eα ▸ hanti ⟨hmem.1, by linarith [hα.2]⟩ hα hlt))
    · exact absurd ((hle θ').2 hxr) (not_le.2 (eβ ▸ hmono hβ ⟨by linarith [hβ.1], hb'⟩ hlt))
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨mem_iUnion.2 ⟨i, θ, rfl⟩, (hle θ).1 ?_⟩
    rcases le_total θ (a + δ) with h₁ | h₁
    · exact eα ▸ hanti.antitoneOn hα ⟨by linarith [hα.1, hθ.1], h₁⟩ hθ.1
    rcases le_total (b - δ) θ with h₂ | h₂
    · exact eβ ▸ hmono.monotoneOn ⟨h₂, by linarith [hβ.2, hθ.2]⟩ hβ hθ.2
    · exact (hmax ⟨h₁, h₂⟩).trans hmid.le

open Canon Canon.LinkCobordism in
/-- A slice whose picture is in general position descends steadily over a disc that holds one arc
of it with injective projection. -/
theorem isSteadilyDescendingOver_of_arc {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}
    {t : ℝ} (hgen : T.IsGenericOver t univ) (hslice : T.IsSliceAt t L.toPeriodOne) {r α β : ℝ}
    (hr : 0 ≤ r) (hlt : α < β) (hper : β < α + 2 * Real.pi)
    (hinj : InjOn (fun θ => Diagram.vertProj (L i θ)) (Icc α β))
    (hα : ‖Diagram.vertProj (L i α)‖ = r) (hβ : ‖Diagram.vertProj (L i β)‖ = r)
    (hmem : ∀ x, x ∈ L.carrier ∧ ‖Diagram.vertProj x‖ ≤ r ↔ ∃ θ ∈ Icc α β, L i θ = x) :
    T.IsSteadilyDescendingOver t (0, 0) r 0 := by
  let γ : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ s => L i (α + s * (β - α))
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, α + s * (β - α) ∈ Icc α β := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hcarrier : ∀ x, (x, t) ∈ T.carrier ↔ x ∈ L.carrier := fun x => by
    rw [← Knot.Link.image_toPeriodOne, ← hslice.1]
    rfl
  have hrim : ∀ x : EuclideanSpace ℝ (Fin 3), ‖Diagram.vertProj x‖ = r →
      (x 0 - 0) ^ 2 + (x 1 - 0) ^ 2 = r ^ 2 := fun x hx => by
    rw [← hx, norm_vertProj_sq]
    ring
  refine ⟨1, ∅, γ, rfl, ⟨fun _ => ((L.contDiff i).continuous.comp (by fun_prop)).continuousOn,
    ?_, ?_, fun j hj => absurd hj (Finset.notMem_empty j), ?_, ?_⟩, fun _ s hs => .inl ?_⟩
  · ext x
    simp only [mem_ofPred_eq, hcarrier, mem_roundDisc_iff hr, hmem, mem_iUnion, mem_image]
    constructor
    · rintro ⟨θ, hθ', rfl⟩
      have hne : β - α ≠ 0 := sub_ne_zero.2 hlt.ne'
      refine ⟨0, (θ - α) / (β - α), ⟨div_nonneg (by linarith [hθ'.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hθ'.2])⟩, ?_⟩
      simp only [γ, div_mul_cancel₀ _ hne, add_sub_cancel]
    · rintro ⟨-, s, hs, rfl⟩
      exact ⟨_, hθ s hs, rfl⟩
  · intro j j' s hs u hu e
    obtain ⟨-, k, hk⟩ := L.injective e
    have hk0 : k = 0 := by
      have h₁ := hθ s hs
      have h₂ := hθ u hu
      have hlo : ((-1 : ℤ) : ℝ) < k := by
        push_cast
        nlinarith [Real.pi_pos, h₁.1, h₁.2, h₂.1, h₂.2]
      have hhi : (k : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        nlinarith [Real.pi_pos, h₁.1, h₁.2, h₂.1, h₂.2]
      rw [Int.cast_lt] at hlo hhi
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero, add_right_inj] at hk
    exact ⟨Subsingleton.elim j j', .inl (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne') hk)⟩
  · rintro j - s (rfl | rfl)
    · exact hrim _ (by simpa [γ] using hα)
    · exact hrim _ (by simpa [γ] using hβ)
  · intro j j' s hs u hu _ hproj hne
    refine absurd ?_ hne
    have e : Diagram.vertProj (γ j s) = Diagram.vertProj (γ j' u) := by
      ext m
      fin_cases m <;> simp [Diagram.vertProj, (Prod.mk.injEq .. ▸ hproj).1,
        (Prod.mk.injEq .. ▸ hproj).2]
    exact congrArg (L i) (hinj (hθ s hs) (hθ u hu) e)
  · exact (hgen.1 _ ⟨(hcarrier _).2 (mem_iUnion.2 ⟨i, _, rfl⟩), rfl, mem_univ _⟩).2

variable {N : ℕ} {k : Type} [CommRing k]

open Canon Canon.LinkCobordism LocalMaps in
/-- Where the slices rest outside the disc the identity is a local morphism. -/
theorem loc_id (hC : HasComparisons N) (hL : HasLocalComparisons N) {L₀ L₁ : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {X : Canon.DrawnDiagram}
    (hcol : T.IsColumn c r s t) (hX : T.IsSliceAt s X.link)
    (hrest : ∀ τ ∈ Icc s t, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ X.link.image))
    (K : T.ColumnCut c r s t X.drawing X.drawing) : loc N K 0 (𝟙 (obj N X)) := by
  obtain ⟨ε, hε, hfix⟩ := K.exists_rigid hcol hrest
  obtain ⟨-, hspace, hcircle⟩ := hfix _ (isSmallShift_zero hε.le) T (by simp)
    (fun _ _ _ => Iff.rfl) K.motion
  intro A B o ρ m hAB
  obtain ⟨f, hf, hp, hcomp⟩ := hL (K.start hcol hX) (A := A) (B := B) (o := o) (ρ := ρ) (m := m)
    (by simpa only [SectionsAdapted, ColumnCut.circleAt_start, ColumnCut.holeAt, Prod.map_fst,
      ColumnMotion.spaceAt_start, id_eq, hspace, hcircle] using hAB)
  obtain ⟨α, hα⟩ := hC.exists_comparison X.drawing.generic (drawn X) A
  exact ⟨f, α, α ≫ FoamKom.homMk f, hf, hp, hα, hα.trans hcomp, by rw [Category.id_comp]⟩

variable (hC : LocalMaps.HasComparisons N) (hL : LocalMaps.HasLocalComparisons N)
  (hW : LocalMaps.HasWindowRigidity N)
  (hd : ColumnRule.IsLawfulData (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.rel N))
  (he : ColumnRule.HasEventMaps (LocalMaps.obj N) (LocalMaps.loc N))
  (hc : ColumnRule.IsLocalClosed (LocalMaps.obj N) (LocalMaps.loc N) (LocalMaps.locS N)
    (LocalMaps.rel N))
  (hwindow : ∀ ⦃X Y : Canon.DrawnDiagram⦄ (G G' : Canon.LinkCobordism X.link Y.link), G.IsFine →
    G'.IsFine → Canon.LinkCobordism.WindowStep G G' → ∀ φ φ',
      (EventValues.mapTheory N).HasValue G 0 X 1 Y φ →
      (EventValues.mapTheory N).HasValue G' 0 X 1 Y φ' → φ = φ')
  (hev : MovieUnique.HasEventValues k (EventValues.mapTheory N) (LocalMaps.read hC))

include hC hL hW hd he hc hwindow hev in
open Canon Canon.LinkCobordism in
/-- **Every movie presenting the track of a loop over a disc has the identity as its map.** -/
theorem movieMap_eq_id (X : DrawnLink) {f : Knot.Link.Isotopy X.link X.link} {R : ℝ}
    (hf : IsDiscLoop f R) {S : Knot.LinkCobordism X.link X.link} (hS : S.IsTrackOf f)
    {φ : KhR N k X.diagram →ₗ[k] KhR N k X.diagram} (hφ : IsMovieMap N k X X S φ) :
    φ = LinearMap.id := by
  obtain ⟨i, a, b, harc⟩ := hf.exists_arc
  obtain ⟨r, hrR, hrest⟩ := hf.exists_rest
  obtain ⟨r₀, hrr₀, hr₀, hr₀R, hinner⟩ := exists_inner_arc harc hrR
  have htr : IsTracedBy X X S f.toFun := by
    refine ⟨fun j => ?_, fun t _ x => hS.2 t x⟩
    have := f.contMDiff' j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have hrest' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Canon.roundDisc (0, 0) r₀ →
      ((x, t) ∈ S.carrier ↔ x ∈ X.link.carrier) := by
    intro t _ x hx
    rw [hS.2 t x]
    have hout : ¬ ‖Diagram.vertProj x‖ ≤ r := fun hle =>
      hx ((mem_roundDisc_iff hr₀).2 (hle.trans hrr₀))
    simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨j, θ, rfl⟩
      exact ⟨j, θ, not_not.1 fun e => hout (hrest t j θ (Ne.symm e)).2⟩
    · rintro ⟨j, θ, rfl⟩
      exact ⟨j, θ, not_not.1 fun e => hout (hrest t j θ e).1⟩
  have hval : (EventValues.mapTheory N).IsStableValue S.toSlab 0 (MovieUnique.placed X) 1
      (MovieUnique.placed X) (𝟙 _) := by
    refine EventValues.isStableValue_of_restingTrace hd he hc htr hr₀ hr₀R hrest' zero_lt_one
      subset_rfl S.toSlab.isPart_self fun r' hr' hcol K => ?_
    obtain ⟨hX, hY⟩ := EventValues.isSliceAt_ends zero_lt_one S.toSlab.isPart_self
    obtain ⟨α, β, haα, hαβ, hβb, hα, hβ, hmem⟩ := hinner r' hr'
    have hr'0 : 0 ≤ r' := hr₀.trans hr'.1.le
    have hsteady : ∀ τ, S.toSlab.IsGenericOver τ univ →
        S.toSlab.IsSliceAt τ (MovieUnique.placed X).link →
        S.toSlab.IsSteadilyDescendingOver τ (0, 0) r' 0 := fun τ hgen hτ =>
      isSteadilyDescendingOver_of_arc hgen hτ hr'0 hαβ (by linarith [harc.lt_period])
        (harc.injOn.mono (Icc_subset_Icc haα hβb)) hα hβ hmem
    have hwin : S.toSlab.IsIsotopyWindow (0, 0) r' 0 1 :=
      { radius_pos := hcol.radius_pos
        lt := hcol.lt
        subset := hcol.subset
        regular_start := fun p hp hpt _ =>
          (hcol.generic_start.1 p ⟨hp, hpt, mem_univ _⟩).1
        regular_end := fun p hp hpt _ =>
          (hcol.generic_end.1 p ⟨hp, hpt, mem_univ _⟩).1
        rim_transverse := hcol.rim_transverse
        rim_injective := hcol.rim_injective
        regular := fun p hp => EventValues.not_isCriticalPoint_of_isPart htr zero_lt_one
          S.toSlab.isPart_self hp.1 hp.2.2
        descending_start := hsteady 0 hcol.generic_start hX
        descending_end := hsteady 1 hcol.generic_end hY }
    have hout : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ Canon.openRoundDisc (0, 0) r' →
        ((x, τ) ∈ S.toSlab.carrier ↔ x ∈ (MovieUnique.placed X).link.image) := by
      intro τ hτ x hx
      have hx' : planeProj x ∉ Canon.roundDisc (0, 0) r₀ := fun hin => hx <|
        lt_of_le_of_lt (show (x 0 - 0) ^ 2 + (x 1 - 0) ^ 2 ≤ r₀ ^ 2 from hin)
          (pow_lt_pow_left₀ hr'.1 hr₀ two_ne_zero)
      refine Iff.trans ⟨fun hz => (hrest' τ hτ x hx').1 hz.1,
        fun hz => ⟨(hrest' τ hτ x hx').2 hz, hτ.1, hτ.2⟩⟩ ?_
      exact (Set.ext_iff.1 (Knot.Link.image_toPeriodOne X.link) x).symm
    have hid : LocalMaps.loc N K 0 (𝟙 (LocalMaps.obj N (MovieUnique.placed X))) :=
      loc_id hC hL hcol hX hout K
    exact ⟨hid, fun ψ hψ => LocalMaps.eq_of_isRigidColumn hC hcol hX hY
      (hW hcol hwin (.inr ⟨rfl, rfl, hout⟩) hX hY K) hψ hid⟩
  obtain ⟨T, χ, hT, hχ, hv⟩ := MovieUnique.exists_stableValue hev hφ
  rw [FurtherNotions.CobordismSign.sign_of_traced S _ htr.1 htr.2, one_smul] at hχ
  subst hχ
  have e : 𝟙 _ = χ := MovieUnique.stableValue_eq (ColumnRule.isLawful_theory hd)
    (fun _ _ G hG => ColumnRule.hasSmallValues_theory hd he hG)
    (fun _ _ G hG => ColumnRule.columnsAbsorb_theory hd hc hG) hwindow
    (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hT) hval
    (hv T.toSlab 0 1 zero_lt_one subset_rfl T.toSlab.isPart_self)
  rw [← e, MovieUnique.readMap, Category.id_comp, Iso.inv_hom_id]
  exact FoamKom.homologyMap_id _

include hC hL hW hd he hc hwindow hev in
/-- **The maps of link cobordisms forget loops over a disc.** -/
theorem hasDiscLoops (h₁ : Ball.HasOneMovieMap N k) (hM : Ball.HasLinkMaps N k) (n : ℕ) :
    HasDiscLoops (Ball.linkFunctor hM n) := by
  intro L f R hf
  obtain ⟨D, hD⟩ := hf.regular
  obtain ⟨d, h, hd₁, hd₂, hd₃⟩ := Picture.exists_drawnLink_of_isProjectionOf hD
  let X : DrawnLink := ⟨d, hd₁, hd₂, n, L, h, hd₃⟩
  let P : LinkPicture L :=
    ⟨X, LinkCobordism.cylinder L, L, L, Link.Isotopy.refl L, Lasagna.GlTwo.isTrackOf_cylinder L⟩
  have hS : (f.track (Equiv.refl _) fun _ _ => rfl).IsTrackOf f := f.isTrackOf_track _ _
  obtain ⟨φ, hφ, -⟩ := h₁ X X (f.track (Equiv.refl _) fun _ _ => rfl)
  obtain rfl := movieMap_eq_id hC hL hW hd he hc hwindow hev X hf hS hφ
  refine ModuleCat.hom_ext (LinearMap.ext fun x => Ball.eval_injective h₁ P ?_)
  exact (Ball.isKhRMap_linkFunctor_map hM f hS x P P _ _ hφ (isotopicB_trans
    (LinkCobordism.isotopic_cylinder_stack _).symm
    (LinkCobordism.isotopic_stack_cylinder _))).symm

end FloerLinks.DiscLoops

end
