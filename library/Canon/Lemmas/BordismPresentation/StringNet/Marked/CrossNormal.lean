import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopClass
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopCross

/-!
# Loops round the marked points of marked dual graphs

The class of a marked dual graph with a small loop round a marked point is that of the normal form
to which the loop operator at this vertex is applied.

## Main results

* `BordismPresentation.StringNets.exists_cornerBound`: heights in a polygon over its first corner.
* `BordismPresentation.StringNets.markedMk_crossLoop`: the class with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe w s v u t

/-- The first corner of the square is the only point without height over it. -/
theorem height_pos {z : ℂ} (hz : z ∈ unitSquare) (h0 : z ≠ 0) : 0 < z.re + z.im := by
  obtain ⟨⟨a, -⟩, b, -⟩ := hz
  refine (add_nonneg a b).lt_of_ne fun h => h0 (Complex.ext ?_ ?_) <;> simp <;> linarith

section Bounds

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {S : Type s} [TopologicalSpace S]
  [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- A square at a vertex depends on the vertices and edges of the decomposition alone. -/
theorem IsVertexSquare.of_eq {Δ Δ' : CellDecomposition σ M base} {p : V} {h : ℂ → S}
    {time place : D → ℝ} (H : IsVertexSquare Δ p h time place) (hp : Δ'.point = Δ.point)
    (ha : Δ'.arc = Δ.arc) : IsVertexSquare Δ' p h time place where
  disc_comp := H.disc_comp
  disc := H.disc
  centre := hp ▸ H.centre
  inter_points := hp ▸ H.inter_points
  time_mem := H.time_mem
  place_mem := H.place_mem
  ray := ha ▸ H.ray
  mem_skeleton z hz hs := H.mem_skeleton z hz (by
    rwa [CellDecomposition.skeleton, hp, ha] at hs)

/-- **Heights in a polygon over its first corner**: the points on a closed set off this corner and
the other corners are above a positive height. -/
theorem exists_cornerBound (Δ : CellDecomposition σ M base) {Φ : Set F} (f : Φ) {Z : Set S}
    (hZ : IsClosed Z) (h0 : Δ.point (M.vert (base.1 f)) ∉ Z) :
    ∃ β > 0, (∀ z ∈ unitSquare, Δ.cell f z ∈ Z → β ≤ z.re + z.im) ∧
      ∀ x, M.face x = f → x ≠ base.1 f →
        β ≤ (rim (sideStart base x)).re + (rim (sideStart base x)).im := by
  have h1 : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ z ∈ unitSquare, Δ.cell f z ∈ Z → β ≤ z.re + z.im := by
    have hc : IsCompact (unitSquare ∩ Δ.cell f ⁻¹' Z) :=
      isCompact_unitSquare.of_isClosed_subset ((continuousOn_cell Δ f).preimage_isClosed_of_isClosed
        isCompact_unitSquare.isClosed hZ) inter_subset_left
    rcases (unitSquare ∩ Δ.cell f ⁻¹' Z).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun β z hz hzZ => absurd (he.subset ⟨hz, hzZ⟩) (notMem_empty z)
    · obtain ⟨z₀, hz₀, hmin⟩ := hc.exists_isMinOn hne
        (f := fun z : ℂ => z.re + z.im) (by fun_prop)
      have hpos : 0 < z₀.re + z₀.im := height_pos hz₀.1 fun h => h0 (by
        have h2 := slantArc_zero Δ f
        rw [slantArc, zero_smul] at h2
        exact h2 ▸ h ▸ hz₀.2)
      filter_upwards [Ioo_mem_nhdsGT hpos] with β hβ z hz hzZ
      exact hβ.2.le.trans (hmin ⟨hz, hzZ⟩)
  have h2 : ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ x, M.face x = f → x ≠ base.1 f →
      β ≤ (rim (sideStart base x)).re + (rim (sideStart base x)).im := eventually_all.2 fun x => by
    by_cases hx : M.face x = f ∧ x ≠ base.1 f
    · obtain ⟨a, b, c⟩ := sideStart_mem (base := base) x
      have hpos : 0 < (rim (sideStart base x)).re + (rim (sideStart base x)).im := by
        refine height_pos (rim_mem ⟨a, by linarith⟩).1 fun h => hx.2 ?_
        have hr0 : rim 0 = 0 := by norm_num [rim]; rfl
        have h3 := rim_injOn ⟨a, by linarith⟩ ⟨le_rfl, one_pos⟩ (h.trans hr0.symm)
        rw [sideStart, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.2 (length_walk_pos _).ne'),
          Nat.cast_eq_zero] at h3
        have h4 := get_sideIndex (base := base) x
        rw [List.get_eq_getElem] at h4
        simp only [h3, _root_.StringNet.walk, List.getElem_iterate, Function.iterate_zero,
          id, hx.1] at h4
        exact h4.symm
      filter_upwards [Ioo_mem_nhdsGT hpos] with β hβ _ _ using hβ.2.le
    · exact Eventually.of_forall fun β h h' => absurd ⟨h, h'⟩ hx
  obtain ⟨β, ⟨a, b⟩, hβ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨β, hβ, a, b⟩

end Bounds

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)} {Δ : CellDecomposition σ M base}
  (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))

/-- **A small loop round a marked point** of a marked dual graph. How small it has to be does not
depend on the colours. -/
theorem markedMk_crossLoop (hC : IsUnitCentral C) {f₀ : {f | (Y f).isSome}} {h : ℂ → S}
    {time place : D → ℝ} {τ q : ℝ} (hh : IsLegSquare Δ f₀ h time place τ q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (A : C) (X : E → C)
      (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
      (L : MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y)),
      IsCrossLoop h τ r ((Y f₀).get f₀.2) A
        (markedDualData Δ o X (discColour Y) (centreColour ψ)) L.1.toGraphData →
      markedMk k L = markedRealise k Δ hΦ
        (_root_.StringNet.extendedLoops k M o base.1 Y
          (_root_.StringNet.loopAt (M.vert (base.1 f₀)) A)
          (_root_.StringNet.extendedMk k M o base.1 Y X ψ)) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨Δ', hpt, hpa, hrec⟩ := exists_isRecentred Δ cornerPoint_mem
  set p := M.vert (base.1 f₀) with hpdef
  -- the points of the dual graphs
  let K := ((apexPlaces M cornerPoint_mem).dualGraph Δ' o (fun _ : E => 𝟙_ C) fun _ => 0).support
  have hpK : Δ'.point p ∉ K := fun h => support_subset_part _ h (mem_range_self p)
  have hK : IsClosed K := isClosed_support _
  obtain ⟨β, hβ, hβG₀, hβx⟩ := exists_cornerBound Δ' f₀ hK hpK
  obtain ⟨O₁, hO₁, hcorner⟩ := exists_nhds_isCornerLoop Δ' p (ε := β / 8) (by linarith)
  -- the edges from the marked points, without a start of that from `p`
  let Z : Set S := ⋃ f : {f | (Y f).isSome}, slantArc Δ' f '' Icc (if f = f₀ then β / 4 else 0) 1
  have h0 : ∀ f, (0 : ℝ) ≤ if f = f₀ then β / 4 else 0 := fun f => by split_ifs <;> linarith
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun f =>
    (isCompact_Icc.image_of_continuousOn ((continuousOn_iff_continuous_domRestrict.2
      (isPLPath_slantArc Δ' f).1).mono (Icc_subset_Icc_left (h0 f)))).isClosed
  have hpZ : Δ'.point p ∉ Z := fun h => by
    obtain ⟨f, t, ht, e⟩ := mem_iUnion.1 h
    rcases ((h0 f).trans ht.1).eq_or_lt with rfl | ht0
    · obtain rfl := hΦ (Δ'.point_injective ((slantArc_zero Δ' f).symm.trans e))
      rw [if_pos rfl] at ht
      linarith [ht.1]
    · exact Δ'.cell_notMem f _ (smul_mem_openUnitSquare cornerPoint_mem ⟨ht0, ht.2⟩) (.inl ⟨p, e.symm⟩)
  have hO : O₁ ∩ (K ∪ Z)ᶜ ∈ 𝓝 (h squareCentre) := by
    rw [hh.centre, ← hpt]
    exact inter_mem hO₁ ((hK.union hZ).isOpen_compl.mem_nhds fun h => h.elim hpK hpZ)
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨m, hm⟩ := hh.leg_time
    have hm4 : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
    have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  filter_upwards [eventually_shrunkDisc_subset hh.disc hO, Ioc_mem_nhdsGT one_pos]
    with r hrO hr A X ψ L H
  obtain ⟨ψ₀, hψ₀⟩ := exists_dualColour (centreColour ψ)
  set G₀ := (apexPlaces M cornerPoint_mem).dualGraph Δ' o X ψ₀ with hG₀
  have hdual : IsDualGraph Δ' o X ψ₀ G₀ :=
    (apexPlaces M cornerPoint_mem).isDualGraph_dualGraph Δ' o X ψ₀
  obtain ⟨vf, ve, pl, tm, ln, dr, HE, hcol, hhe⟩ := exists_isExitFamily hdual
  have hgerm := DualPlaces.germ_eq_crossPath _ HE fun f => (hhe f).1
  have hh' := hh.shrink hr
  obtain ⟨span, arc, Hc, hball⟩ := hcorner (hh'.toIsVertexSquare.of_eq hpt hpa)
    fun z hz => (hrO ⟨z, hz, rfl⟩).1
  have hdis : Disjoint G₀.support (shrunkDisc h r '' unitSquare) :=
    disjoint_right.2 fun x hx hx' => (hrO hx).2 (.inl hx')
  have hP₀ : IsPunctureDisc σ (range Δ'.point) (Δ'.point p) G₀.toGraphData (shrunkDisc h r) :=
    ⟨Hc.disc, Hc.centre, Hc.inter_points, hdis⟩
  obtain ⟨L₀, hL₀⟩ := exists_loopGraph (finite_range Δ'.point).isClosed.isOpen_compl G₀
    (hP₀.isFreeLoop_rim.shift (Ioo_subset_Ico_self hτ)) A
  obtain ⟨hq, hq2⟩ := hh'.leg_place
  have hqt : ∀ t ∈ Icc (0 : ℝ) 1, q * r * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hq.le ht.1, by nlinarith [ht.1, ht.2]⟩
  have hleg : ∀ t ∈ Icc (0 : ℝ) 1, Δ'.cell f₀ ((q * r * t) • cornerPoint) =
      shrunkDisc h r (AffineMap.lineMap squareCentre (rim τ) t) := fun t ht => by
    rw [← hrec.markedArc_eq f₀ (hqt t ht)]
    exact hh'.leg t ⟨ht.1, by linarith [ht.2]⟩
  have hag : L.1.AgreeOutside L₀.toGraphData (markedRays Δ' {f | (Y f).isSome}) := by
    refine H.agreeOutside_loopData (hrec.agreeOutside (centreColour ψ) ψ₀ hψ₀)
      (Ioo_subset_Ico_self hτ) hdis ?_ hL₀
    rw [segment_eq_image_lineMap]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [← hleg t ht]
    exact slantArc_mem_markedRays f₀ (hqt t ht)
  have hmark : IsMarkedGraph (range Δ'.point) (slantArc Δ') (discColour Y) L.1.toGraphData := by
    rw [hpt]
    exact L.2.congr fun f t ht => hrec.markedArc_eq f ht
  have hstart : ∀ f : F, f ≠ f₀ →
      shrunkDisc h r (rim τ) ∉ Δ'.cell f '' openUnitSquare := by
    rintro f hf ⟨z, hz, e⟩
    have h1 := hleg 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one, AffineMap.lineMap_apply_one] at h1
    exact Δ'.cell_disjoint _ _ hf _ hz _ (smul_mem_openUnitSquare cornerPoint_mem
      ⟨hq, by linarith⟩) (e.trans h1.symm)
  have hγ0 : shiftPath (shrunkDisc h r ∘ rim) τ 0 = shrunkDisc h r (rim τ) := by
    rw [shiftPath, zero_add, Int.fract_eq_self.2 (Ioo_subset_Ico_self hτ), Function.comp_apply]
  refine IsRecentred.markedMk_eq hΦ hC hrec hpt L (hasMarkedGerm_loop k hC hΦ Hc
    (Ioo_subset_Ico_self hτ) hmark hdual hψ₀ hdis hL₀ hag
      (fun f hf => hγ0 ▸ hstart f fun e => ?_) fun f y ψy hy hψy => ?_)
  · simpa [← e, hf] using f₀.2
  by_cases hf : f = f₀
  · subst hf
    have hyy : (Y f₀).get f₀.2 = y := by simp [hy]
    rw [hyy] at H
    have habs : ∀ {z w : ℂ}, z ∈ Metric.ball w (β / 8) →
        |(z.re + z.im) - (w.re + w.im)| ≤ β / 4 := fun {z w} hz => by
      rw [mem_ball_iff_norm] at hz
      have h1 := (Complex.abs_re_le_norm (z - w)).trans hz.le
      have h2 := (Complex.abs_im_le_norm (z - w)).trans hz.le
      rw [Complex.sub_re] at h1
      rw [Complex.sub_im] at h2
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine IsCrossLoop.eventually_isFaceValue hC hrec hy hψy Hc hτ hq hleg hmark H HE hcol
      (fun d t _ => hgerm d t) hdis hL₀ hag (c₁ := β / 4) (c₂ := β / 2) (by linarith)
      (fun u hu => ?_) (fun x hx hxf hne u hu => ?_)
      (fun z hz hzs => (by linarith : β / 2 ≤ β).trans (hβG₀ z hz hzs))
      fun t ht hm => (hrO hm).2 (.inr (mem_iUnion.2 ⟨f₀, t, ?_, rfl⟩))
    · have h1 := habs (hball _ hpdef.symm ⟨u, hu, rfl⟩)
      have hr0 : rim 0 = 0 := by norm_num [rim]; rfl
      rw [sideStart_base, hr0, Complex.zero_re, Complex.zero_im, add_zero, sub_zero] at h1
      exact (le_abs_self _).trans h1
    · have h1 := habs (hball _ hx ⟨u, hu, rfl⟩)
      have h2 := hβx x hxf hne
      linarith [(abs_le.1 h1).1]
    · rw [if_pos rfl]
      exact ⟨ht.1.le, ht.2⟩
  · have hf' : f ∈ {f | (Y f).isSome} := by simp [hy]
    have hne : (⟨f, hf'⟩ : {f | (Y f).isSome}) ≠ f₀ := fun e => hf (congrArg Subtype.val e)
    obtain ⟨p₁, q₁, e₁, l₁, e₂, hp₁, hq₁, honly, -, -, hedge, -⟩ := H.exists_loop
    refine eventually_isFaceValue_loop hC hrec (f := ⟨f, hf'⟩) hy hψy (fun e => hne (hΦ e)) Hc
      (Ioo_subset_Ico_self hτ) hmark H.agree (fun w hw => ?_) ⟨l₁, fun t ht => ?_⟩ HE hcol
      (fun d t _ => hgerm d t) hdis hL₀ hag (hγ0 ▸ hstart f hf)
      fun t ht hm => (hrO hm).2 (.inr (mem_iUnion.2 ⟨⟨f, hf'⟩, t, ?_, rfl⟩))
    · rcases honly w hw with rfl | rfl
      · rintro ⟨z, hz, e⟩
        refine Δ'.cell_notMem f z hz (.inl ⟨p, ?_⟩)
        rw [e, hp₁, hh.centre, hpt]
      · exact hq₁ ▸ hstart f hf
    · rw [(hedge t ht).2, shiftPath, Function.comp_apply, add_comm]
    · rwa [if_neg hne]

end BordismPresentation.StringNets
