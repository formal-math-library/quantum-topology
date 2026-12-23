/-
Colourings of broken surface diagrams as colours of the sheets.
-/
import Canon.Lemmas.SurfaceKnot.OfKnotColouring

/-!
# Colours of the sheets of a broken surface diagram

The sheets of a broken surface diagram are the connected components of the complement of the under
points.  A colouring in the form of the source gives every sheet a colour, and at a double curve
the colours of the two under sheets and of the over sheet obey one rule.  For a generic projection
such a function on the set of sheets is the same as a colouring of the points of the surface.

## Main definitions

* `Checks.SheetColours.IsSheetColouring K c`: the rule for the colours `c` of the sheets.

## Main results

* `Checks.SheetColours.bijective_sheetColour`: the two kinds of colourings correspond.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Quandles SurfaceKnot

noncomputable section

namespace Checks.SheetColours

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {X : Type*} [Quandle X]

/-- The set of sheets of the broken surface diagram of `K`. -/
abbrev Sheets (K : SurfaceKnot M) : Type _ := ConnectedComponents (K.underPointsᶜ : Set M)

/-- The sheet of a point that is no under point. -/
abbrev sheet (K : SurfaceKnot M) (p : M) (hp : p ∈ K.underPointsᶜ) : Sheets K :=
  ConnectedComponents.mk ⟨p, hp⟩

/-- The colours `c` of the sheets obey the rule of the double curves: if the under sheet at `a` is
broken by the over sheet at `b`, and `v` points from the one piece to the other along the normal
of the over sheet, then the colour of the second piece is that of the first one acted on by that
of the over sheet. -/
def IsSheetColouring (K : SurfaceKnot M) (c : Sheets K → X) : Prop :=
  ∀ a b (hb : b ∈ K.underPointsᶜ), K.overPoints a = {b} → ∀ v,
    0 < ⟪K.normal b, K.shadowDeriv a v⟫ → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ (h₁ : nearby a (-v) s ∈ K.underPointsᶜ) (h₂ : nearby a v s ∈ K.underPointsᶜ),
        c (sheet K _ h₂) = c (sheet K b hb) ◃ c (sheet K _ h₁)

/-- The colours of the sheets in a colouring of the points. -/
def sheetColour {K : SurfaceKnot M} (C : K.Colouring X) : Sheets K → X :=
  Quotient.lift (fun p : (K.underPointsᶜ : Set M) => C.colour p) fun p q h => by
    refine (C.colour_sheet p p.2 q ?_).symm
    rw [connectedComponentIn_eq_image p.2]
    refine ⟨q, ?_, rfl⟩
    have h' : connectedComponent p = connectedComponent q := h
    rw [show (⟨(p : M), p.2⟩ : (K.underPointsᶜ : Set M)) = p from rfl, h']
    exact mem_connectedComponent

/-- Points joined by a connected set without under points lie on one sheet. -/
theorem sheet_eq_sheet {K : SurfaceKnot M} {S : Set M} (hS : IsPreconnected S)
    (hSK : S ⊆ K.underPointsᶜ) {p q : M} (hp : p ∈ S) (hq : q ∈ S) :
    sheet K p (hSK hp) = sheet K q (hSK hq) := by
  have h := hS.subset_connectedComponentIn hp hSK hq
  rw [connectedComponentIn_eq_image (hSK hp)] at h
  obtain ⟨z, hz, rfl⟩ := h
  exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hz)

omit [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] in
/-- A short straight segment from `a`, without its end `a`, is connected. -/
theorem eventually_isPreconnected_image (a : M) (v : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsPreconnected (nearby a v '' Ioo 0 r) := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), extChartAt (𝓡 2) a a + r • v ∈ (extChartAt (𝓡 2) a).target := by
    refine ContinuousAt.eventually_mem (by fun_prop) ?_
    simpa using extChartAt_target_mem_nhds (I := 𝓡 2) a
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine isPreconnected_Ioo.image _ ((continuousOn_extChartAt_symm a).comp (by fun_prop) ?_)
  intro x hx
  refine hball x ?_
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [hx.1], by linarith [hx.2, hr.2]⟩

section Moved

variable (K : SurfaceKnot M) {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
  (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2) {s : ℝ}

include hψ

/-- An under point is immersed. -/
theorem isImmersedAt_of_mem_underPoints (h : (K.movingFamily hψ).IsRegularAt s) {a : M}
    (ha : a ∈ (K.moved (ψ s)).underPoints) : (K.movingFamily hψ).IsImmersedAt s a := by
  by_contra hb
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ((mem_underPoints_iff K hψ h).1 ha)
  obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
  exact h2.ne' (congrArg ((K.movingFamily hψ).level s) (h.branch_alone a d hb h1))

/-- One can leave an under point towards the negative sides of all the sheets above it. -/
theorem exists_forall_inner_shadowDeriv_eq (h : (K.movingFamily hψ).IsRegularAt s) {a : M}
    (ha : a ∈ (K.moved (ψ s)).underPoints) :
    ∃ v, ∀ d ∈ (K.movingFamily hψ).sheetsAbove s ((K.movingFamily hψ).toFun s a),
      ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ = -1 := by
  set e := K.movingFamily hψ with he
  have hmem : ∀ d ∈ e.sheetsAbove s (e.toFun s a),
      e.shadow s d = e.shadow s a ∧ e.level s a < e.level s d :=
    fun d hd => h.mem_sheetsAbove.1 hd
  have hi := isImmersedAt_of_mem_underPoints K hψ h ha
  simp only [← normal_movingFamily K hψ]
  rcases hl : e.sheetsAbove s (e.toFun s a) with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, l⟩⟩⟩
  · exact absurd hl ((mem_underPoints_iff K hψ h).1 ha)
  · obtain ⟨hb, hlt⟩ := hmem b₁ (by simp [hl])
    obtain ⟨v, h1, -⟩ := exists_inner_shadowDeriv_eq K hψ hi (h.det₃_double_ne_zero
      (fun hab => hlt.ne (congrArg (e.level s) hab)) hb) (-1) 0
    exact ⟨v, fun d hd => by rwa [List.mem_singleton.1 hd]⟩
  · obtain ⟨v, h1, h2⟩ := exists_inner_shadowDeriv_eq K hψ hi (h.det₃_pair_ne_zero hl) (-1) (-1)
    refine ⟨v, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    exacts [h1, h2]
  · have hp := h.pairwise_sheetsAbove (e.toFun s a)
    rw [hl] at hp hmem
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨⟨h12, -⟩, ⟨h23, -⟩, -⟩ := hp
    obtain ⟨s1, l1⟩ := hmem b₁ (by simp)
    obtain ⟨s2, -⟩ := hmem b₂ (by simp)
    obtain ⟨s3, -⟩ := hmem b₃ (by simp)
    refine absurd ⟨Function.Injective.of_comp (f := e.level s) (StrictMono.injective
      (Fin.strictMono_iff_lt_succ.2 fun i => ?_)), fun i j => ?_⟩
      (h.no_quadruple ![a, b₁, b₂, b₃])
    · fin_cases i
      exacts [l1, h12, h23]
    · fin_cases i <;> fin_cases j <;> simp [s1, s2, s3]

/-- Leaving an under point across the sheets above it one gets to points that are no under
points. -/
theorem eventually_nearby_mem (h : (K.movingFamily hψ).IsRegularAt s) {a : M}
    (ha : a ∈ (K.moved (ψ s)).underPoints) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ d ∈ (K.moved (ψ s)).overPoints a,
      ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), nearby a v r ∈ (K.moved (ψ s)).underPointsᶜ := by
  set e := K.movingFamily hψ with he
  have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d ∈ {d | d ∈ e.sheetsAbove s (e.toFun s a)},
      e.sideAt s d (e.shadow s (nearby a v r)) ≠ 0 := by
    refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
    refine (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem hd)
      (h.mem_sheetsAbove.1 hd).1 (hv d ((mem_overPoints_iff K hψ h).2 hd))).mono fun r hr => ?_
    exact right_ne_zero_of_mul hr.ne'
  filter_upwards [(tendsto_nearby a v).eventually (Family.eventually_sheetsAbove_shadow h
    (isImmersedAt_of_mem_underPoints K hψ h ha)), hside] with r hr hs hu
  refine (mem_underPoints_iff K hψ h).1 hu ?_
  rw [hr, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun d hd => by simpa using hs d hd

/-- Next to an under point there is one sheet on the negative sides of all the sheets above. -/
theorem exists_negative_sheet (h : (K.movingFamily hψ).IsRegularAt s) {a : M}
    (ha : a ∈ (K.moved (ψ s)).underPoints) : ∃ v, ∃ σ : Sheets (K.moved (ψ s)),
      (∀ d ∈ (K.moved (ψ s)).overPoints a,
        ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ = -1) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr, sheet (K.moved (ψ s)) (nearby a v r) hr = σ := by
  obtain ⟨v, hv⟩ := exists_forall_inner_shadowDeriv_eq K hψ h ha
  have hv' : ∀ d ∈ (K.moved (ψ s)).overPoints a,
      ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ = -1 :=
    fun d hd => hv d ((mem_overPoints_iff K hψ h).1 hd)
  obtain ⟨ε, hε, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_nearby_mem K hψ h ha
    (v := v) fun d hd => by rw [hv' d hd]; norm_num)
  obtain ⟨r, hS, hr⟩ := ((eventually_isPreconnected_image a v).and (Ioo_mem_nhdsGT hε)).exists
  have hsub : nearby a v '' Ioo 0 r ⊆ (K.moved (ψ s)).underPointsᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmem ⟨hx.1, hx.2.trans hr.2⟩
  have hhalf : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  refine ⟨v, sheet _ _ (hsub (mem_image_of_mem _ hhalf)), hv', ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr.1] with x hx
  exact ⟨_, sheet_eq_sheet hS hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hhalf)⟩

/-- The colours of the sheets in a colouring of the points obey the rule. -/
theorem isSheetColouring_moved (h : (K.movingFamily hψ).IsRegularAt s)
    (C : (K.moved (ψ s)).Colouring X) : IsSheetColouring (K.moved (ψ s)) (sheetColour C) := by
  intro a b hb hab v hv
  have ha : a ∈ (K.moved (ψ s)).underPoints := ⟨b, hab.symm ▸ mem_singleton b⟩
  have hneg : ∀ d ∈ (K.moved (ψ s)).overPoints a,
      ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a (-v)⟫ < 0 := by
    intro d hd
    rw [hab, mem_singleton_iff] at hd
    rw [hd, map_neg, inner_neg_right]
    exact neg_lt_zero.2 hv
  filter_upwards [eventually_nearby_mem K hψ h ha fun d hd => (hneg d hd).ne,
    eventually_nearby_mem K hψ h ha (v := v) fun d hd => by
      rw [hab, mem_singleton_iff] at hd
      exact hd ▸ hv.ne', C.colour_negative a ha _ hneg, C.colour_positive a b hab v hv]
    with r h1 h2 h3 h4
  exact ⟨h1, h2, by
    show C.colour _ = C.colour _ ◃ C.colour _
    rw [h3, h4]⟩

/-- Every colouring of the sheets comes from a colouring of the points. -/
theorem exists_sheetColour_eq_moved (hgen : (K.moved (ψ s)).HasGenericProjection)
    {c : Sheets (K.moved (ψ s)) → X} (hc : IsSheetColouring (K.moved (ψ s)) c) :
    ∃ C : (K.moved (ψ s)).Colouring X, sheetColour C = c := by
  classical
  have h := K.isRegularAt_movingFamily hψ hgen
  set e := K.movingFamily hψ with he
  choose v σ hv hσ using fun a (ha : a ∈ (K.moved (ψ s)).underPoints) =>
    exists_negative_sheet K hψ h ha
  let col : M → X := fun a => if ha : a ∈ (K.moved (ψ s)).underPoints then c (σ a ha) else
    c (sheet _ a ha)
  have hcol : ∀ a (ha : a ∈ (K.moved (ψ s)).underPointsᶜ), col a = c (sheet _ a ha) :=
    fun a ha => dif_neg ha
  have hcol' : ∀ a (ha : a ∈ (K.moved (ψ s)).underPoints), col a = c (σ a ha) :=
    fun a ha => dif_pos ha
  have hrules : e.ObeysRules s col := by
    refine ⟨fun S hS hnil p hp q hq => ?_, fun a hne N hN => ?_, fun a b hab N hN => ?_⟩
    · have hsub : S ⊆ (K.moved (ψ s)).underPointsᶜ := fun d hd hu =>
        (mem_underPoints_iff K hψ h).1 hu (hnil d hd)
      rw [hcol p (hsub hp), hcol q (hsub hq), sheet_eq_sheet hS hsub hp hq]
    · have ha := (mem_underPoints_iff K hψ h).2 hne
      have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ d ∈ {d | d ∈ e.sheetsAbove s (e.toFun s a)},
          e.sideAt s d (e.shadow s (nearby a (v a ha) r)) < 0 := by
        refine (List.finite_toSet _).eventually_all.2 fun d hd => ?_
        have hd' := hv a ha d ((mem_overPoints_iff K hψ h).2 hd)
        refine (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem hd)
          (h.mem_sheetsAbove.1 hd).1 (v := v a ha) (by rw [hd']; norm_num)).mono fun r hr => ?_
        rw [hd', neg_one_mul, neg_pos] at hr
        exact hr
      obtain ⟨r, ⟨hrN, hrs⟩, hr, hrσ⟩ :=
        (((tendsto_nearby a _).eventually hN).and hside |>.and (hσ a ha)).exists
      exact ⟨_, hrN, hrs, by rw [hcol _ hr, hcol' a ha, hrσ]⟩
    · have hab' := (overPoints_eq_singleton_iff K hψ h).2 hab
      have ha : a ∈ (K.moved (ψ s)).underPoints := ⟨b, hab'.symm ▸ mem_singleton b⟩
      have hb : b ∈ (K.moved (ψ s)).underPointsᶜ := by
        rintro ⟨d, hdb, hlt⟩
        have hba : b ∈ (K.moved (ψ s)).overPoints a := hab'.symm ▸ mem_singleton b
        have hd : d ∈ (K.moved (ψ s)).overPoints a := ⟨hdb.trans hba.1, hba.2.trans hlt⟩
        rw [hab', mem_singleton_iff] at hd
        exact hlt.ne' (congrArg _ hd)
      have hn : ⟪(K.moved (ψ s)).normal b, (K.moved (ψ s)).shadowDeriv a (-v a ha)⟫ = 1 := by
        rw [map_neg, inner_neg_right, hv a ha b (hab'.symm ▸ mem_singleton b), neg_neg]
      have hrule := hc a b hb hab' (-v a ha) (by rw [hn]; exact one_pos)
      rw [neg_neg] at hrule
      have hba := h.mem_sheetsAbove.1
        (show b ∈ e.sheetsAbove s (e.toFun s a) by simp [hab])
      obtain ⟨r, ⟨hrN, hrs⟩, ⟨h₁, h₂, hr⟩, _, hrσ⟩ := (((tendsto_nearby a _).eventually hN).and
        (eventually_sideAt_nearby K hψ (h.isImmersedAt_of_mem (a := a)
          (show b ∈ e.sheetsAbove s (e.toFun s a) by simp [hab])) hba.1
          (by rw [hn]; exact one_ne_zero)) |>.and (hrule.and (hσ a ha))).exists
      rw [hn, one_mul] at hrs
      exact ⟨_, hrN, hrs, by rw [hcol _ h₂, hcol _ hb, hcol' a ha, hr, hrσ]⟩
  refine ⟨Colouring.ofGerm K hψ h col (hrules.isGermColouring h (K.finite_branch hψ hgen)), ?_⟩
  funext x
  obtain ⟨⟨p, hp⟩, rfl⟩ := ConnectedComponents.surjective_coe x
  exact hcol p hp

/-- A colouring of the points is determined by the colours of the sheets. -/
theorem injective_sheetColour_moved (h : (K.movingFamily hψ).IsRegularAt s) :
    Function.Injective fun C : (K.moved (ψ s)).Colouring X => sheetColour C := by
  intro C D hCD
  have hoff : ∀ a ∈ (K.moved (ψ s)).underPointsᶜ, C.colour a = D.colour a :=
    fun a ha => congrFun hCD (sheet _ a ha)
  refine Colouring.ext (funext fun a => ?_)
  by_cases ha : a ∈ (K.moved (ψ s)).underPoints
  · obtain ⟨v, _, hv, hσ⟩ := exists_negative_sheet K hψ h ha
    have hneg : ∀ d ∈ (K.moved (ψ s)).overPoints a,
        ⟪(K.moved (ψ s)).normal d, (K.moved (ψ s)).shadowDeriv a v⟫ < 0 :=
      fun d hd => by rw [hv d hd]; norm_num
    obtain ⟨r, ⟨hr, -⟩, h1, h2⟩ :=
      (hσ.and ((C.colour_negative a ha v hneg).and (D.colour_negative a ha v hneg))).exists
    rw [← h1, ← h2, hoff _ hr]
  · exact hoff a ha

end Moved

variable {K : SurfaceKnot M} (hK : K.HasGenericProjection)
include hK

/-- In a colouring of the points the colours of the sheets obey the rule of the source. -/
theorem isSheetColouring_sheetColour (C : K.Colouring X) :
    IsSheetColouring K (sheetColour C) :=
  isSheetColouring_moved K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0) contDiff_snd
    (K.isRegularAt_movingFamily contDiff_snd hK) C

/-- **Colourings of the points and colourings of the sheets** of a generic projection are the
same. -/
theorem bijective_sheetColour : Function.Bijective fun C : K.Colouring X =>
    (⟨sheetColour C, isSheetColouring_sheetColour hK C⟩ :
      {c : Sheets K → X // IsSheetColouring K c}) := by
  refine ⟨fun C D h => ?_, fun c => ?_⟩
  · exact injective_sheetColour_moved K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞) (s := 0)
      contDiff_snd (K.isRegularAt_movingFamily contDiff_snd hK) (congrArg Subtype.val h)
  · obtain ⟨C, hC⟩ := exists_sheetColour_eq_moved K (ψ := fun _ => Diffeomorph.refl (𝓡 4) E4 ∞)
      (s := 0) contDiff_snd hK c.2
    exact ⟨C, Subtype.ext hC⟩

end Checks.SheetColours
