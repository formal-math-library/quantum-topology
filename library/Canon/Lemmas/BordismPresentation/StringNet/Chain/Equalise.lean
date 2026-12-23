import Canon.Lemmas.BordismPresentation.StringNet.Chain.Cut

/-!
# Straight layouts with the same pieces

Two straight layouts with the same charts and polygons differ only in vertices inside their
sides. With these vertices put on both they have the same corners, so the same sides, and are
joined.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- Two polygons with the same corners have the same sides. -/
theorem IsPolygon.pos_next_eq {ι ι' : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ}
    {s' : Set ι'} {next' : ι' → ι'} {pos' : ι' → ℂ} (h : IsPolygon s next pos)
    (h' : IsPolygon s' next' pos') (hsub : ∀ i ∈ s, ∃ i' ∈ s', pos' i' = pos i)
    (hsub' : ∀ i' ∈ s', ∃ i ∈ s, pos i = pos' i') {i : ι} (hi : i ∈ s) {i' : ι'} (hi' : i' ∈ s')
    (e : pos i = pos' i') : pos (next i) = pos' (next' i') := by
  obtain ⟨j', hj', hj'e⟩ := hsub _ (h.mapsTo hi)
  obtain ⟨j, hj, hje⟩ := hsub' _ (h'.mapsTo hi')
  have h1 := h.weak i hi j hj
  have h2 := h'.weak i' hi' j' hj'
  simp only [sideHeight, hje, hj'e, ← e] at h1 h2
  rw [cross_swap] at h2
  obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hi)
    (v := pos' (next' i') - pos i) (by linarith)
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · obtain ⟨k, hk, hpos⟩ := h.strict i hi
    obtain ⟨k', hk', hke⟩ := hsub k hk
    have h3 := h'.weak i' hi' k' hk'
    simp only [sideHeight, hke, ← e, hc, cross_smul_left] at h3
    exact absurd h3 (not_le.2 (mul_neg_of_neg_of_pos hc0 hpos))
  · exact absurd (by rw [← e, hc, zero_smul]) (h'.next_sub_ne_zero hi')
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · refine absurd ?_ (h.pos_ne_sidePoint hi hj (t := c) ⟨hc0, hc1⟩)
    rw [hje, sidePoint_eq, ← hc, add_sub_cancel]
  · rw [one_smul, sub_left_inj] at hc; exact hc.symm
  · refine absurd ?_ (h'.pos_ne_sidePoint hi' hj' (t := c⁻¹)
      ⟨inv_pos.2 hc0, inv_lt_one_of_one_lt₀ hc1⟩)
    rw [hj'e, sidePoint_eq, ← e, hc, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul, add_sub_cancel]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}

namespace Layout

variable (L : Layout σ M 1) (L' : Layout σ M' 1)

/-- The inside of a side meets no vertex. -/
theorem path_zero_ne (a b : D) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : L.path a 0 ≠ L.path b u :=
  fun e => by
  rcases L.eq_of_side b _ u hu _ (L.sideCurve_mem a ⟨le_rfl, zero_le_one⟩) e.symm with
    ⟨hf, h2⟩ | ⟨hf, h2⟩
  · linarith [(L.sideCurve_inj hf ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self hu) h2).2, hu.1]
  · linarith [(L.sideCurve_inj hf ⟨le_rfl, one_pos⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ h2).2, hu.2]

/-- Every piece of the first layout is one of the second. -/
def CellsIn : Prop :=
  ∀ f, ∃ f', L.chart f = L'.chart f' ∧ facePolygon M L.pos f = facePolygon M' L'.pos f' ∧
    openFacePolygon M L.pos f = openFacePolygon M' L'.pos f'

variable {L L'}

theorem CellsIn.trans {D'' V'' E'' F'' : Type t} [Finite D'']
    {M'' : CombinatorialMapB D'' V'' E'' F''} {L'' : Layout σ M'' 1} (h : L.CellsIn L')
    (h' : L'.CellsIn L'') : L.CellsIn L'' := fun f => by
  obtain ⟨f', a, b, c⟩ := h f
  obtain ⟨f'', a', b', c'⟩ := h' f'
  exact ⟨f'', a.trans a', b.trans b', c.trans c'⟩

theorem cellsIn_refl (L : Layout σ M 1) : L.CellsIn L := fun f => ⟨f, rfl, rfl, rfl⟩

/-- A corner of a piece lies on a side of the same piece of another layout. -/
theorem CellsIn.exists_path_eq (h : L'.CellsIn L) (d' : D') :
    ∃ b, ∃ u ∈ Ico (0 : ℝ) 1, L.chart (M.face b) = L'.chart (M'.face d') ∧
      facePolygon M L.pos (M.face b) = facePolygon M' L'.pos (M'.face d') ∧
      openFacePolygon M L.pos (M.face b) = openFacePolygon M' L'.pos (M'.face d') ∧
      L'.pos (d', 0) = sideCurve M L.pos b u ∧ L.path b u = L'.path d' 0 := by
  obtain ⟨f, hc, hP, ho⟩ := h (M'.face d')
  obtain ⟨b, rfl, u, hu, hz⟩ := L.exists_sideCurve (f := f) (z := L'.pos (d', 0))
    (hP ▸ (L'.isPolygon _).pos_mem (i := (d', 0)) (mem_faceParts.2 rfl))
    (by rw [← ho, ← L'.sideCurve_zero_one]; exact L'.sideCurve_notMem d' ⟨le_rfl, zero_le_one⟩)
  exact ⟨b, u, hu, hc.symm, hP.symm, ho.symm, hz, by
    simp only [path, ← hz, ← hc, L'.sideCurve_zero_one]⟩

variable (L L') in
/-- The darts start at the same corner of the same piece. -/
def SameCorner (d : D) (d' : D') : Prop :=
  L.chart (M.face d) = L'.chart (M'.face d') ∧
    facePolygon M L.pos (M.face d) = facePolygon M' L'.pos (M'.face d') ∧
    openFacePolygon M L.pos (M.face d) = openFacePolygon M' L'.pos (M'.face d') ∧
    L.pos (d, 0) = L'.pos (d', 0)

theorem SameCorner.symm {d : D} {d' : D'} (h : L.SameCorner L' d d') : L'.SameCorner L d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- With the vertices among those of another layout, every corner is a corner there. -/
theorem CellsIn.exists_sameCorner (h : L'.CellsIn L)
    (hv : ∀ d', ∃ d, L.path d 0 = L'.path d' 0) (d' : D') : ∃ d, L.SameCorner L' d d' := by
  obtain ⟨b, u, hu, hc, hP, ho, hz, hbu⟩ := h.exists_path_eq d'
  obtain ⟨a, ha⟩ := hv d'
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · exact ⟨b, hc, hP, ho, by rw [hz, L.sideCurve_zero_one]⟩
  · exact absurd (ha.trans hbu.symm) (L.path_zero_ne a b ⟨hu0, hu.2⟩)

/-- Corners of one piece match corners of one piece. -/
theorem SameCorner.face_eq {d a : D} {d' a' : D'} (h : L.SameCorner L' d d')
    (ha : L.SameCorner L' a a') (hf : M.face a = M.face d) : M'.face a' = M'.face d' := by
  obtain ⟨hc, -, ho, -⟩ := h
  obtain ⟨hc', hP', -, -⟩ := ha
  obtain ⟨z, hz⟩ := (L'.isPolygon (M'.face d')).openPolygon_nonempty
  refine (L'.eq_of_open _ _ z hz z ?_ (by rw [← hc, ← hc', hf])).1
  rw [← hP', hf]
  exact openPolygon_subset (ho.symm.subset hz)

theorem SameCorner.unique {d : D} {d' a' : D'} (h : L.SameCorner L' d d')
    (ha : L.SameCorner L' d a') : a' = d' :=
  congrArg Prod.fst ((L'.isPolygon (M'.face d')).injOn
    (mem_faceParts.2 (h.face_eq ha rfl) : (a', (0 : Fin 1)) ∈ _) (mem_faceParts.2 rfl)
    (ha.2.2.2.symm.trans h.2.2.2))

variable (hs : ∀ d, ∃ d', L.SameCorner L' d d') (hs' : ∀ d', ∃ d, L.SameCorner L' d d')

include hs hs' in
/-- The next sides start at the same corner. -/
theorem SameCorner.next {d : D} {d' : D'} (h : L.SameCorner L' d d') :
    L.SameCorner L' (nextDart M d) (nextDart M' d') := by
  refine ⟨by rw [face_nextDart, face_nextDart]; exact h.1,
    by rw [face_nextDart, face_nextDart]; exact h.2.1,
    by rw [face_nextDart, face_nextDart]; exact h.2.2.1, ?_⟩
  have := (L.isPolygon (M.face d)).pos_next_eq (L'.isPolygon (M'.face d'))
    (fun ⟨a, r⟩ ha => ?_) (fun ⟨a', r⟩ ha' => ?_) (i := (d, 0)) (mem_faceParts.2 rfl)
    (i' := (d', 0)) (mem_faceParts.2 rfl) h.2.2.2
  · rwa [nextPart_one, nextPart_one] at this
  · obtain rfl := Subsingleton.elim r 0
    obtain ⟨a', ha'⟩ := hs a
    exact ⟨(a', 0), mem_faceParts.2 (h.face_eq ha' (mem_faceParts.1 ha)), ha'.2.2.2.symm⟩
  · obtain rfl := Subsingleton.elim r 0
    obtain ⟨a, ha⟩ := hs' a'
    exact ⟨(a, 0), mem_faceParts.2 (h.symm.face_eq ha.symm (mem_faceParts.1 ha')), ha.2.2.2⟩

include hs hs' in
/-- The sides from the same corner are the same. -/
theorem SameCorner.path_eq {d : D} {d' : D'} (h : L.SameCorner L' d d') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : L.path d t = L'.path d' t := by
  simp only [path]
  rw [L.sideCurve_eq_lineMap d ht, L'.sideCurve_eq_lineMap d' ht, h.1, h.2.2.2,
    (h.next hs hs').2.2.2]

include hs hs' in
/-- The other ends of the sides from the same corner are the same corner. -/
theorem SameCorner.flip {d : D} {d' : D'} (h : L.SameCorner L' d d') :
    L.SameCorner L' (M.flip d) (M'.flip d') := by
  obtain ⟨g', hg⟩ := hs (M.flip d)
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have e1 := hg.path_eq hs hs' h2
  rw [L.path_flip d h2, h.path_eq hs hs' (by norm_num : 1 - (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1),
    ← L'.path_flip d' h2] at e1
  rcases L'.eq_of_side g' _ (1 / 2) (by norm_num) _ (L'.sideCurve_mem (M'.flip d') h2) e1.symm
    with ⟨hf, e2⟩ | ⟨hf, e2⟩
  · obtain rfl := (L'.sideCurve_inj hf (by norm_num) (by norm_num) e2).1
    exact hg
  · have e3 := (L'.sideCurve_inj hf (by norm_num) (by norm_num) e2).1
    obtain rfl := M'.flip.injective e3
    exact absurd (h.symm.unique hg.symm) (M.flip_ne d)

include hs hs' in
/-- Layouts with the same corners differ in the names of the darts. -/
theorem exists_equiv_of_sameCorners :
    ∃ e : D' ≃ D, (∀ x, e (M'.rot x) = M.rot (e x)) ∧ (∀ x, e (M'.flip x) = M.flip (e x)) ∧
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, L.path (e x) t = L'.path x t := by
  choose e he using hs'
  have huniq : ∀ {x a}, L.SameCorner L' a x → a = e x := fun h => (he _).symm.unique h.symm
  have hbij : Function.Bijective e := ⟨fun x y hxy => (he y).unique (hxy ▸ he x), fun d => by
    obtain ⟨d', hd'⟩ := hs d
    exact ⟨d', (huniq hd').symm⟩⟩
  have hflip : ∀ x, e (M'.flip x) = M.flip (e x) := fun x =>
    (huniq ((he x).flip hs fun d' => ⟨e d', he d'⟩)).symm
  have hnext : ∀ x, e (nextDart M' x) = nextDart M (e x) := fun x =>
    (huniq ((he x).next hs fun d' => ⟨e d', he d'⟩)).symm
  refine ⟨Equiv.ofBijective e hbij, fun x => ?_, hflip,
    fun x t ht => (he x).path_eq hs (fun d' => ⟨e d', he d'⟩) ht⟩
  have := hnext (M'.flip (M'.rot x))
  simp only [nextDart, Equiv.Perm.mul_apply, M'.flip_flip, hflip, M.flip_flip,
    Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
  exact (Equiv.eq_symm_apply _).1 this |>.symm

/-- Vertices put on the sides of a layout make the vertices of another one with the same pieces
vertices. -/
theorem exists_refined [Nonempty D] (L : Layout σ M 1) (L' : Layout σ M' 1)
    (hinj : ∀ f, InjOn M.vert {d | M.face d = f}) (h : L'.CellsIn L) {X : Drawing.{s, t} σ}
    (hX : L.IsJoinedTo X) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (_ : Nonempty D₁)
      (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (L₁ : Layout σ M₁ 1),
      (∀ f, InjOn M₁.vert {d | M₁.face d = f}) ∧ L₁.IsJoinedTo X ∧ L₁.CellsIn L ∧
        L.CellsIn L₁ ∧ (∀ d', ∃ d, L₁.path d 0 = L'.path d' 0) ∧
        ∀ d, (∃ a, L₁.path d 0 = L.path a 0) ∨ ∃ d', L₁.path d 0 = L'.path d' 0 := by
  induction hn : {p ∈ range fun d' => L'.path d' 0 | ∀ d, L.path d 0 ≠ p}.ncard
    using Nat.strong_induction_on generalizing D V E F with
  | _ n ih =>
    by_cases hgood : ∀ d', ∃ d, L.path d 0 = L'.path d' 0
    · exact ⟨D, V, E, F, inferInstance, inferInstance, M, L, hinj, hX, L.cellsIn_refl,
        L.cellsIn_refl, hgood, fun d => .inl ⟨d, rfl⟩⟩
    push Not at hgood
    obtain ⟨x, hx⟩ := hgood
    obtain ⟨b, u, hu, -, -, -, -, hbu⟩ := h.exists_path_eq x
    have hu' : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hu.1 fun e => hx b (by rwa [← e] at hbu), hu.2⟩
    obtain ⟨V₂, E₂, F₂, M₂, he, L₂, hflip, hnew, hpath, -, -, -, hface⟩ :=
      L.exists_insertVertex b hu' one_pos (fit_straight hu')
    have hinl : ∀ a, L₂.path (Sum.inl a) 0 = L.path a 0 := fun a => by
      obtain ⟨c, -, hc⟩ := hpath a
      rw [← hc 0 ⟨le_rfl, zero_le_one⟩, mul_zero]
    have hnew' : ∀ z, L₂.path (Sum.inr z) 0 = L'.path x 0 := by
      have hf : L₂.path (Sum.inr false) 0 = L'.path x 0 := hnew.trans hbu
      rintro (_ | _)
      · exact hf
      · rw [← hf, ← (insertVertex_steps he hflip).2.1]
        exact L₂.path_zero_eq (M₂.vert_rot_eq _)
    have h₁ : L.CellsIn L₂ := fun f =>
      ⟨he.faceEquiv f, (hface f).1.symm, (hface f).2.1.symm, (hface f).2.2.symm⟩
    have h₂ : L₂.CellsIn L := fun f => by
      obtain ⟨f, rfl⟩ := he.faceEquiv.surjective f
      exact ⟨f, hface f⟩
    have hlt : {p ∈ range fun d' => L'.path d' 0 | ∀ d, L₂.path d 0 ≠ p}.ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun p hp => ⟨hp.1, fun a => hinl a ▸ hp.2 (Sum.inl a)⟩,
        fun hsub => (hsub ⟨⟨x, rfl⟩, hx⟩).2 _ (hnew' false)⟩
        ((finite_range _).subset fun p hp => hp.1)
    obtain ⟨D₁, V₁, E₁, F₁, hfin, hne, M₁, L₁, hinj₁, hX₁, ha, hb, hall, hcases⟩ :=
      ih _ hlt L₂ (injOn_vert_insertVertex he hflip
        (isRegular_of_injOn hinj L.nextDart_nextDart_ne_self b).2 hinj) (h.trans h₁)
        (hX.insertVertex he hpath) rfl
    refine ⟨D₁, V₁, E₁, F₁, hfin, hne, M₁, L₁, hinj₁, hX₁, ha.trans h₂, h₁.trans hb, hall,
      fun d => ?_⟩
    rcases hcases d with ⟨a | z, e⟩ | hd
    · exact .inl ⟨a, e.trans (hinl a)⟩
    · exact .inr ⟨x, e.trans (hnew' z)⟩
    · exact .inr hd

/-- Straight layouts with the same charts and polygons are joined. -/
theorem isJoined_of_sameCells [T2Space S] (L : Layout σ M 1) (L' : Layout σ M' 1)
    (hinj : ∀ f, InjOn M.vert {d | M.face d = f}) (hinj' : ∀ f, InjOn M'.vert {d | M'.face d = f})
    (h : ∀ f, ∃ f', L.chart f = L'.chart f' ∧
      facePolygon M L.pos f = facePolygon M' L'.pos f' ∧
      openFacePolygon M L.pos f = openFacePolygon M' L'.pos f')
    (h' : ∀ f', ∃ f, L'.chart f' = L.chart f ∧
      facePolygon M' L'.pos f' = facePolygon M L.pos f ∧
      openFacePolygon M' L'.pos f' = openFacePolygon M L.pos f)
    {X Y : Drawing.{s, t} σ} (hX : L.IsJoinedTo X) (hY : L'.IsJoinedTo Y) [Nonempty D] :
    IsJoined X Y := by
  have : Nonempty D' := by
    obtain ⟨d⟩ := (inferInstance : Nonempty D)
    obtain ⟨f', -⟩ := h (M.face d)
    exact (M'.face_surjective f').nonempty
  obtain ⟨D₁, V₁, E₁, F₁, _, _, M₁, L₁, -, hX₁, ha, hb, hall, hsub⟩ :=
    L.exists_refined L' hinj h' hX
  obtain ⟨D₂, V₂, E₂, F₂, _, _, M₂, L₂, hinj₂, hY₂, ha₂, hb₂, hall₂, hsub₂⟩ :=
    L'.exists_refined L₁ hinj' (ha.trans h) hY
  have h21 : L₂.CellsIn L₁ := ha₂.trans (CellsIn.trans h' hb)
  have h12 : L₁.CellsIn L₂ := ha.trans (CellsIn.trans h hb₂)
  have hv : ∀ d₂, ∃ d₁, L₁.path d₁ 0 = L₂.path d₂ 0 := fun d₂ => by
    rcases hsub₂ d₂ with ⟨d', e⟩ | ⟨d₁, e⟩
    · exact (hall d').imp fun d₁ hd => hd.trans e.symm
    · exact ⟨d₁, e.symm⟩
  obtain ⟨e, hrot, hflip, hp⟩ := exists_equiv_of_sameCorners
    (fun d₁ => (h12.exists_sameCorner hall₂ d₁).imp fun _ hd => hd.symm)
    (fun d₂ => h21.exists_sameCorner hv d₂)
  obtain ⟨o, base, hXo⟩ := hX₁
  obtain ⟨o', base', hYo⟩ := hY₂
  obtain ⟨o'', base'', -, hjoin⟩ := L₁.isJoined_of_equiv e hrot hflip o base
  refine (hXo.trans (hjoin (L₂.exists_decomposition base'').choose fun x t ht => ?_)).trans
    ((L₂.isFree hinj₂ L₂.nextDart_nextDart_ne_self o'' base'' o' base').trans hYo.symm)
  exact (L₂.drawing_arc o'' base'' x ht).trans (hp x t ht).symm

end Layout

end BordismPresentation.StringNets
