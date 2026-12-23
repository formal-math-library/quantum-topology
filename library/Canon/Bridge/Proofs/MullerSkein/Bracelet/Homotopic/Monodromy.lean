/-
The monodromy of a loop in the covering that reads the word of crossed edges.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.ArcCusps
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.LoopCrossings

/-!
# The monodromy of a loop

A lift of a loop of period one comes back after each period multiplied on the right by one and
the same element of the free group on the edges.  These elements do not change under homotopy
through loops, a reparametrisation of winding number `d` takes their `d`-th powers, and for a
normal loop their powers have linearly growing numbers of letters, with the numbers of crossings
as slopes.

## Main definitions

* `Canon.IdealTriangulation.sheetRatio`: the right factor between two points of one fibre.
* `Canon.IdealTriangulation.HasMonodromy`: the right factor of one period of a lifted loop.
* `Canon.IdealTriangulation.HasLoopGrowth`: the growth of all these factors.

## Main results

* `Canon.IdealTriangulation.IsNormalLoop.hasLoopGrowth`
* `Canon.IdealTriangulation.hasLoopGrowth_iff_of_family`
* `Canon.IdealTriangulation.HasLoopGrowth.eq_natAbs_mul`
-/

noncomputable section

open Set Filter Function Topology

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- In the covering of the free group every passage between charts is a left translation. -/
lemma exists_crossingCoord_freeSheets (c : Fin T.numFaces ⊕ Fin T.numEdges) (x : S.carrier) :
    ∃ g, T.crossingCoord T.freeSheets c x = Equiv.mulLeft g := by
  rcases c with f | i
  · exact ⟨1, by rw [crossingCoord_inl]; ext a; simp⟩
  · rw [crossingCoord]
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact ⟨1, by ext a; simp⟩

variable [TopologicalSpace (FreeGroup (Fin T.numEdges))]
  [DiscreteTopology (FreeGroup (Fin T.numEdges))]

/-- The coordinate of a point of the covering in the chart chosen at its projection. -/
def fibreCoord (e : T.CrossingSpace T.freeSheets) : FreeGroup (Fin T.numEdges) := e.2

/-- The element that multiplies one point of a fibre on the right to give the other. -/
def sheetRatio (e e' : T.CrossingSpace T.freeSheets) : FreeGroup (Fin T.numEdges) :=
  (T.fibreCoord e)⁻¹ * T.fibreCoord e'

/-- The right factor is read in every chart. -/
lemma sheet_inv_mul_sheet {c : Fin T.numFaces ⊕ Fin T.numEdges}
    {e e' : T.CrossingSpace T.freeSheets}
    (h : T.crossingProj T.freeSheets e = T.crossingProj T.freeSheets e') :
    (T.sheet T.freeSheets c e)⁻¹ * T.sheet T.freeSheets c e' = T.sheetRatio e e' := by
  obtain ⟨x, a⟩ := e
  obtain ⟨x', a'⟩ := e'
  obtain rfl : x = x' := h
  obtain ⟨g, hg⟩ := T.exists_crossingCoord_freeSheets c x.1
  obtain ⟨g', hg'⟩ :=
    T.exists_crossingCoord_freeSheets ((T.crossingCore T.freeSheets).indexAt x) x.1
  change FreeGroup (Fin T.numEdges) at a a'
  show ((T.crossingCoord T.freeSheets c x.1 * (T.crossingCoord T.freeSheets _ x.1)⁻¹) a)⁻¹ *
    (T.crossingCoord T.freeSheets c x.1 * (T.crossingCoord T.freeSheets _ x.1)⁻¹) a' =
      a⁻¹ * a'
  rw [hg, hg']
  simp [mul_assoc]

/-- Right factors are multiplied along a fibre. -/
lemma sheetRatio_mul (e e' e'' : T.CrossingSpace T.freeSheets) :
    T.sheetRatio e e' * T.sheetRatio e' e'' = T.sheetRatio e e'' := by
  simp only [sheetRatio]
  group

/-- The right factor of two lifts is constant on connected sets. -/
lemma sheetRatio_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g g' : X → T.CrossingSpace T.freeSheets} (hg : ContinuousOn g s)
    (hg' : ContinuousOn g' s)
    (h : ∀ x ∈ s, T.crossingProj T.freeSheets (g x) = T.crossingProj T.freeSheets (g' x))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : T.sheetRatio (g x) (g' x) = T.sheetRatio (g y)
        (g' y) := by
  refine hs.constant (f := fun z => T.sheetRatio (g z) (g' z)) (fun z hz => ?_) hx hy
  obtain ⟨c, hc⟩ := T.exists_mem_chartSet (T.crossingProj T.freeSheets (g z))
  refine (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [(hg z hz).eventually (T.eventually_sheet_eq T.freeSheets (c := c) hc),
    (hg' z hz).eventually (T.eventually_sheet_eq T.freeSheets (c := c) (h z hz ▸ hc)),
    self_mem_nhdsWithin] with w hw hw' hws
  rw [← T.sheet_inv_mul_sheet (c := c) (h w hws), ← T.sheet_inv_mul_sheet (c := c) (h z hz), hw,
    hw']

/-- After each period the lift `G` of the loop `γ` is multiplied on the right by `x`. -/
def HasMonodromy (γ : ℝ → S.carrier) (x : FreeGroup (Fin T.numEdges)) : Prop :=
  ∃ G : ℝ → T.CrossingSpace T.freeSheets, Continuous G ∧
    (∀ u, (T.crossingProj T.freeSheets (G u)).1 = γ u) ∧ ∀ u, T.sheetRatio (G u) (G (u + 1)) = x

/-- All monodromies of the loop have numbers of letters growing with the slopes `k`. -/
def HasLoopGrowth (γ : ℝ → S.carrier) (k : Fin T.numEdges → ℕ) : Prop :=
  ∀ x, T.HasMonodromy γ x → FreeGroup.HasCountGrowth x k

variable {T} {γ γ' : ℝ → S.carrier} {x : FreeGroup (Fin T.numEdges)} {k k' : Fin T.numEdges → ℕ}

/-- A loop in the surface less the marked points has a monodromy. -/
lemma exists_hasMonodromy (hc : Continuous γ) (hper : Periodic γ 1)
    (hm : ∀ u, γ u ∉ S.marked) : ∃ x, T.HasMonodromy γ x := by
  obtain ⟨c, hchart⟩ := T.exists_mem_chartSet ⟨γ 0, hm 0⟩
  obtain ⟨G, hG, hp, -⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets) convex_univ
    hc.continuousOn (fun u _ => hm u) (mem_univ (0 : ℝ))
    (congrArg Subtype.val (T.crossingProj_sheetPoint T.freeSheets hchart 1))
  have hG' := continuousOn_univ.1 hG
  refine ⟨T.sheetRatio (G 0) (G (0 + 1)), G, hG', fun u => hp u trivial, fun u => ?_⟩
  exact T.sheetRatio_eq_of_isPreconnected isPreconnected_univ hG
    (hG'.comp (continuous_add_const 1)).continuousOn
    (fun v _ => Subtype.ext ((hp v trivial).trans ((hper v).symm.trans (hp (v + 1) trivial).symm)))
    (mem_univ u) (mem_univ 0)

/-- After `d` periods the right factor is the power. -/
lemma sheetRatio_add_intCast {G : ℝ → T.CrossingSpace T.freeSheets}
    (h : ∀ u, T.sheetRatio (G u) (G (u + 1)) = x) (d : ℤ) (u : ℝ) :
    T.sheetRatio (G u) (G (u + d)) = x ^ d := by
  induction d using Int.induction_on with
  | zero => simp [sheetRatio]
  | succ i ih =>
    rw [← T.sheetRatio_mul _ (G (u + (i : ℤ))), ih, zpow_add_one]
    push_cast
    rw [← add_assoc, h]
  | pred i ih =>
    have e := h (u + ((-(i : ℤ) - 1 : ℤ) : ℝ))
    rw [show u + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = u + ((-(i : ℤ) : ℤ) : ℝ) by push_cast; ring] at e
    rw [zpow_sub_one, eq_mul_inv_iff_mul_eq, ← ih, ← T.sheetRatio_mul (G u)
      (G (u + ((-(i : ℤ) - 1 : ℤ) : ℝ))) (G (u + ((-(i : ℤ) : ℤ) : ℝ))), e]

/-- A reparametrisation that winds `d` times takes the power. -/
lemma HasMonodromy.comp (h : T.HasMonodromy γ' x) {φ : ℝ → ℝ} (hφ : Continuous φ) {d : ℤ}
    (hd : ∀ t, φ (t + 1) = φ t + d) (he : ∀ t, γ' (φ t) = γ t) :
    T.HasMonodromy γ (x ^ d) := by
  obtain ⟨G, hG, hp, hx⟩ := h
  exact ⟨G ∘ φ, hG.comp hφ, fun u => (hp _).trans (he u), fun u => by
    rw [comp_apply, comp_apply, hd, sheetRatio_add_intCast hx]⟩

/-- A loop that runs `d` times along another has `|d|` times its growth. -/
lemma HasLoopGrowth.eq_natAbs_mul (h : T.HasLoopGrowth γ k) (h' : T.HasLoopGrowth γ' k')
    (hc : Continuous γ') (hper : Periodic γ' 1) (hm : ∀ u, γ' u ∉ S.marked) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {d : ℤ} (hd : ∀ t, φ (t + 1) = φ t + d) (he : ∀ t, γ' (φ t) = γ t)
    (i : Fin T.numEdges) : k i = d.natAbs * k' i := by
  obtain ⟨x, hx⟩ := exists_hasMonodromy (T := T) hc hper hm
  exact congrFun ((h _ (hx.comp hφ hd he)).unique ((h' x hx).zpow d)) i

/-- A loop and the reversed loop have the same growth. -/
lemma hasLoopGrowth_comp_neg : T.HasLoopGrowth (fun t => γ (-t)) k ↔ T.HasLoopGrowth γ k := by
  suffices key : ∀ γ : ℝ → S.carrier, T.HasLoopGrowth γ k → T.HasLoopGrowth (fun t => γ (-t)) k by
    exact ⟨fun h => by simpa using key _ h, key γ⟩
  intro γ h x hx
  have h' : T.HasMonodromy γ (x ^ (-1 : ℤ)) :=
    hx.comp continuous_neg (fun t => by push_cast; ring) fun t => by rw [neg_neg]
  simpa using (h _ h').inv

/-- A homotopy through loops keeps the monodromies, hence the growth. -/
lemma hasLoopGrowth_iff_of_family {H : ℝ × ℝ → S.carrier}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), H q ∉ S.marked)
    (hper : ∀ l ∈ Icc (0 : ℝ) 1, ∀ u, H (l, u + 1) = H (l, u)) :
    T.HasLoopGrowth (fun u => H (0, u)) k ↔ T.HasLoopGrowth (fun u => H (1, u)) k := by
  suffices key : ∀ {H : ℝ × ℝ → S.carrier}, ContinuousOn H (Icc 0 1 ×ˢ univ) →
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), H q ∉ S.marked) →
      (∀ l ∈ Icc (0 : ℝ) 1, ∀ u, H (l, u + 1) = H (l, u)) → ∀ x,
      T.HasMonodromy (fun u => H (0, u)) x → T.HasMonodromy (fun u => H (1, u)) x by
    have hm' : MapsTo (fun q : ℝ × ℝ => (1 - q.1, q.2)) (Icc 0 1 ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
      fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, trivial⟩
    have key' := key (H := fun q => H (1 - q.1, q.2)) (hH.comp (by fun_prop) hm')
      (fun q hq => hm _ (hm' hq)) fun l hl u =>
        hper (1 - l) ⟨by linarith [hl.2], by linarith [hl.1]⟩ u
    simp only [sub_zero, sub_self] at key'
    exact ⟨fun h x hx => h x (key' x hx), fun h x hx => h x (key hH hm hper x hx)⟩
  rintro H hH hm hper x ⟨G, hG, hp, hx⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by simp
  obtain ⟨L, hLc, hL, hL₀⟩ := exists_lift_on_convex (T := T) (w := T.freeSheets)
    ((convex_Icc 0 1).prod convex_univ) hH hm h00 (hp 0)
  have hline : ∀ l ∈ Icc (0 : ℝ) 1, Continuous fun u => L (l, u) := fun l hl =>
    hLc.comp_continuous (Continuous.prodMk_right l) fun u => ⟨hl, trivial⟩
  have hGL : ∀ u, G u = L (0, u) := fun u => by
    refine (T.isCoveringMap_crossingProj T.freeSheets).eqOn_of_comp_eqOn isPreconnected_univ
      hG.continuousOn (hline 0 (by simp)).continuousOn (fun u _ => Subtype.ext ?_)
      (mem_univ (0 : ℝ)) hL₀.symm (mem_univ u)
    exact (hp u).trans (hL (0, u) ⟨by simp, trivial⟩).symm
  refine ⟨fun u => L (1, u), hline 1 (by simp), fun u => hL (1, u) ⟨by simp, trivial⟩, fun u => ?_⟩
  rw [← hx u, hGL u, hGL (u + 1)]
  exact T.sheetRatio_eq_of_isPreconnected (isPreconnected_Icc.prod isPreconnected_univ) hLc
    (g' := fun q : ℝ × ℝ => L (q.1, q.2 + 1))
    (hLc.comp (f := fun q : ℝ × ℝ => (q.1, q.2 + 1)) (by fun_prop) fun q hq => ⟨hq.1, trivial⟩)
    (fun q hq => Subtype.ext ((hL q hq).trans ((hper q.1 hq.1 q.2).symm.trans
      (hL (q.1, q.2 + 1) ⟨hq.1, trivial⟩).symm)))
    (x := ((1 : ℝ), u)) (y := ((0 : ℝ), u)) (by simp) (by simp)

/-- **The monodromy of a normal loop grows with its numbers of crossings.** -/
theorem IsNormalLoop.hasLoopGrowth (h : T.IsNormalLoop γ) :
    T.HasLoopGrowth γ fun i => (range γ ∩ (T.edge i).inner).ncard := by
  rintro x ⟨G, hG, hp, hx⟩
  obtain ⟨a, ha⟩ := h.exists_crossing
  obtain ⟨e₀, he₀⟩ := h.mem_inner_of_mem_skeleton ha
  refine FreeGroup.HasCountGrowth.of_le fun i => ?_
  set g := T.sheet T.freeSheets (.inr e₀) (G a)
  set C := ∑ p : Fin T.numFaces × Fin 3, FreeGroup.letterCount i (T.sideWeight p)
  refine ⟨2 * C + 2 * FreeGroup.letterCount i g + 2, fun n hn => ?_⟩
  have hper : γ (a + n) = γ a := by simpa using h.periodic.nat_mul n a
  have hpos : a < a + n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨s, H, t, hc⟩ := h.exists_crossesAlong hpos ha (hper ▸ ha)
  obtain ⟨hs, ht⟩ := hc.ends_mem
  have hside : ∀ {p : Fin T.numFaces × Fin 3}, γ a ∈ (T.edge (T.side p.1 p.2)).inner →
      T.side p.1 p.2 = e₀ := fun hp' => by_contra fun hne =>
    (T.edge_disjoint hne).notMem_of_mem_left hp' he₀
  have hs' := hside hs
  have ht' := hside (hper ▸ ht)
  -- the power of the monodromy is the word between bounded factors
  have hword := hc.sheet_eq T hG.continuousOn fun u _ => hp u
  rw [ht', hs'] at hword
  have hratio : x ^ n = g⁻¹ * T.sheet T.freeSheets (.inr e₀) (G (a + n)) := by
    rw [T.sheet_inv_mul_sheet (Subtype.ext (((hp a).trans hper.symm).trans (hp _).symm)),
      ← zpow_natCast, ← sheetRatio_add_intCast hx n a]
    norm_cast
  rw [hword] at hratio
  have hratio' : x ^ n = g⁻¹ * T.sideWeight t * T.sidesWord H * ((T.sideWeight s)⁻¹ * g) := by
    rw [hratio]
    simp only [g, mul_assoc]
  -- the crossings in `n` periods
  have hcount := hc.ncard_times i
  have hfin := h.finite_crossings a (a + n)
  rw [show {x | x ∈ Icc a (a + n) ∧ γ x ∈ (T.edge i).inner} =
      {x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner} ∪
        {x | x = a + n ∧ γ x ∈ (T.edge i).inner} by
    ext y
    simp only [mem_ofPred_eq, mem_union, ← or_and_right, ← Ico_union_right hpos.le,
      mem_singleton_iff]] at hcount
  have hU := ncard_union_le {x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner}
    {x | x = a + n ∧ γ x ∈ (T.edge i).inner}
  have hL : {x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner}.ncard ≤
      ({x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner} ∪
        {x | x = a + n ∧ γ x ∈ (T.edge i).inner}).ncard :=
    ncard_le_ncard subset_union_left (((hfin.subset fun y hy =>
      ⟨Ico_subset_Icc_self hy.1, .inr (mem_iUnion.2 ⟨i, hy.2⟩)⟩).union
        ((finite_singleton (a + n : ℝ)).subset fun y hy => hy.1)))
  have hone : {x | x = a + n ∧ γ x ∈ (T.edge i).inner}.ncard ≤ 1 := by
    rw [← ncard_singleton (a + n : ℝ)]
    exact ncard_le_ncard fun y hy => hy.1
  rw [h.ncard_periods] at hU hL
  rw [hcount] at hU hL
  simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hU hL
  rw [← hc.crossesTo.letterCount_sidesWord i] at hU hL
  have hCs : ∀ p, FreeGroup.letterCount i (T.sideWeight p) ≤ C := fun p =>
    Finset.single_le_sum (f := fun p => FreeGroup.letterCount i (T.sideWeight p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have h₁ := FreeGroup.letterCount_le_mul i (g⁻¹ * T.sideWeight t) (T.sidesWord H)
    ((T.sideWeight s)⁻¹ * g)
  have h₂ := FreeGroup.letterCount_mul_le i (g⁻¹ * T.sideWeight t * T.sidesWord H)
    ((T.sideWeight s)⁻¹ * g)
  have h₃ := FreeGroup.letterCount_mul_le i (g⁻¹ * T.sideWeight t) (T.sidesWord H)
  have h₄ := FreeGroup.letterCount_mul_le i g⁻¹ (T.sideWeight t)
  have h₅ := FreeGroup.letterCount_mul_le i (T.sideWeight s)⁻¹ g
  have h₆ := hCs s
  have h₇ := hCs t
  rw [← hratio'] at h₁ h₂
  rw [FreeGroup.letterCount_inv] at h₄ h₅
  constructor <;> split_ifs at hU hL <;> omega

end Canon.IdealTriangulation

end
