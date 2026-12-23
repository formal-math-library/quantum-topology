/-
The good part of a sheet relative to its germ along `R₋`: cocycles extend freely along arcs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Start
import Canon.KnotFloer.Proofs.Fibred.SheetDips
import Canon.KnotFloer.Proofs.Fibred.SheetHandles
import Canon.Lemmas.FloerApplications.FibredDetection.CocycleBasisDrop
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.FloerApplications.FibredDetection.CoverTransfer

/-!
# The sheet relative to its germ

A component of a sheet is good if its rim has points in both parts of the edge.  The open good
part has finitely many arcs with ends in its germ along `R₋` along which the cocycles of the germ
extend freely to it: a sheet flow has only saddles, so the sheet is the germ of its entry with a
handle of index one at each saddle.  Lowering the suture function and then the height shows that
the germ of the entry may be replaced by that of the part of the edge.  A sheet flow asks for
zeros of its sign on every component; on those without sutures the sign is dipped, which adds a
half disc to the entry, and each half disc is dropped from the basis with one arc.

## Main definitions

* `FarFloer.FibredDetection.goodSheet`

## Main results

* `FarFloer.FibredDetection.isGroupoidEquiv_openSheet_sideGerm`
* `FarFloer.FibredDetection.eventually_exists_isCocycleBasis_goodSheet`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- The small germs of the open sheet along `R₋` are equivalent. -/
theorem isGroupoidEquiv_openSheet_sideGerm (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η η', 0 < η' → η' ≤ η → η ≤ e →
      IsGroupoidEquiv (openSheet P φ ∩ sideGerm P.height P.sign η')
        (openSheet P φ ∩ sideGerm P.height P.sign η) := by
  obtain ⟨Φs, hΦs, hΦs0, e₁, he₁, hs⟩ := exists_sutureFlow hφ
  obtain ⟨Φh, hΦh, hΦh0, e₂, he₂, hh⟩ := exists_heightFlow hφ
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun η η' hη' hle hηe => ?_⟩
  set e := min e₁ e₂
  have he : 0 < e := lt_min he₁ he₂
  have hee₁ : e ≤ e₁ := min_le_left _ _
  have hee₂ : e ≤ e₂ := min_le_right _ _
  let fstTime : I × N → ℝ := fun p => min 1 (2 * (p.1 : ℝ)) * max 0 (P.sign p.2 + e / 2)
  let sndTime : I × N → ℝ := fun p => max 0 (2 * (p.1 : ℝ) - 1) * max 0 (P.height p.2 - η' / 2)
  let mid : I × N → N := fun p => Φs (fstTime p) p.2
  let F : I × N → N := fun p => Φh (sndTime p) (mid p)
  -- the first stage
  have hmid : ∀ u, ∀ x ∈ openSheet P φ ∩ sideGerm P.height P.sign η,
      P.height (mid (u, x)) = P.height x ∧ φ (mid (u, x)) = 1 ∧
        P.sign (mid (u, x)) = P.sign x - fstTime (u, x) := by
    rintro u x ⟨hx, -, hxh, hxs⟩
    rcases le_or_gt (P.sign x + e / 2) 0 with h | h
    · have h0 : fstTime (u, x) = 0 := by simp [fstTime, max_eq_left h]
      simp only [mid, h0, hΦs0, sub_zero]
      exact ⟨trivial, hx.2, trivial⟩
    · have ha : min 1 (2 * (u : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [u.2.1]), min_le_left _ _⟩
      have hr : fstTime (u, x) ∈ Icc 0 (P.sign x + e₁) := by
        simp only [fstTime, max_eq_right h.le]
        exact ⟨mul_nonneg ha.1 h.le, by nlinarith [ha.2, hee₁, he]⟩
      obtain ⟨h1, h2, h3⟩ := hs x hx.1.le (by linarith)
        (abs_le.2 ⟨by linarith, by linarith⟩) _ hr
      refine ⟨h1, ?_, h2⟩
      show φ (Φs (fstTime (u, x)) x) = 1
      rw [h3 (Or.inl ⟨by simp [hx.2, he₁], by simp [hx.2]⟩), hx.2]
  -- both stages
  have hF : ∀ u, ∀ x ∈ openSheet P φ ∩ sideGerm P.height P.sign η,
      F (u, x) ∈ openSheet P φ ∧ P.height (F (u, x)) = P.height x - sndTime (u, x) ∧
        (P.sign (F (u, x)) = P.sign (mid (u, x)) ∨ P.sign (F (u, x)) ≤ -e₂) := by
    intro u x hx
    obtain ⟨h1, h2, h3⟩ := hmid u x hx
    obtain ⟨⟨hxp, -⟩, -, hxh, -⟩ := hx
    have hb : max 0 (2 * (u : ℝ) - 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [u.2.2])⟩
    have hlt : sndTime (u, x) < P.height x := by
      rcases le_total (P.height x - η' / 2) 0 with h | h
      · simpa [sndTime, max_eq_left h] using hxp
      · simp only [sndTime, max_eq_right h]
        nlinarith [hb.2]
    rcases (show (0 : ℝ) ≤ sndTime (u, x) from
      mul_nonneg hb.1 (le_max_left _ _)).eq_or_lt with h0 | hpos
    · simp only [F, ← h0, hΦh0, sub_zero]
      exact ⟨⟨h1.symm ▸ hxp, h2⟩, h1, Or.inl trivial⟩
    · have hu : 1 ≤ 2 * (u : ℝ) := by
        by_contra! h
        have : sndTime (u, x) = 0 := by
          simp [sndTime, max_eq_left (by linarith : 2 * (u : ℝ) - 1 ≤ 0)]
        linarith
      have hneg : P.sign (mid (u, x)) ≤ 0 := by
        rw [h3]
        simp only [fstTime, min_eq_left hu, one_mul]
        linarith [le_max_right 0 (P.sign x + e / 2)]
      obtain ⟨k1, k2, k3⟩ := hh (mid (u, x)) (by linarith) hneg _ ⟨hpos.le, by linarith⟩
      refine ⟨⟨?_, ?_⟩, ?_, k2.imp id And.right⟩
      · show 0 < P.height (Φh (sndTime (u, x)) (mid (u, x)))
        rw [k1, h1]
        linarith
      · show φ (Φh (sndTime (u, x)) (mid (u, x))) = 1
        rw [k3 (Or.inl ⟨by simp [h2, he₂], by simp [h2]⟩), h2]
      · show P.height (Φh (sndTime (u, x)) (mid (u, x))) = _
        rw [k1, h1]
  have hmem : ∀ u, ∀ x ∈ openSheet P φ ∩ sideGerm P.height P.sign η, ∀ c,
      P.height x < c → P.sign x < c → 0 < c →
        F (u, x) ∈ openSheet P φ ∩ sideGerm P.height P.sign c := by
    intro u x hx c hc hc' hc0
    obtain ⟨h1, h2, h3⟩ := hF u x hx
    refine ⟨h1, h1.1, ?_, ?_⟩
    · rw [h2]
      linarith [show (0 : ℝ) ≤ sndTime (u, x) from mul_nonneg (le_max_left _ _) (le_max_left _ _)]
    · rcases h3 with h | h
      · rw [h, (hmid u x hx).2.2]
        linarith [show (0 : ℝ) ≤ fstTime (u, x) from
          mul_nonneg (le_min zero_le_one (by linarith [u.2.1])) (le_max_left _ _)]
      · linarith
  refine IsGroupoidEquiv.of_push (fun x hx => ⟨hx.1, sideGerm_mono hle hx.2⟩) F ?_
    (fun x hx => ?_) (fun u x hx => hmem u x hx η hx.2.2.1 hx.2.2.2 (hη'.trans_le hle))
    (fun u x hx => hmem u x ⟨hx.1, sideGerm_mono hle hx.2⟩ η' hx.2.2.1 hx.2.2.2 hη') fun x hx => ?_
  · have hu : Continuous fun p : I × N => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h1 : Continuous fstTime := (continuous_const.min (continuous_const.mul hu)).mul
      (continuous_const.max ((P.continuous_sign.comp continuous_snd).add continuous_const))
    have h2 : Continuous sndTime :=
      (continuous_const.max ((continuous_const.mul hu).sub continuous_const)).mul
        (continuous_const.max ((P.continuous_height.comp continuous_snd).sub continuous_const))
    exact (hΦh.comp (h2.prodMk (hΦs.comp (h1.prodMk continuous_snd)))).continuousOn
  · simp [F, mid, fstTime, sndTime, hΦs0, hΦh0]
  · obtain ⟨h1, h2, h3⟩ := hF 1 x hx
    refine ⟨h1, h1.1, ?_, ?_⟩
    · rw [h2]
      simp only [sndTime, Icc.coe_one]
      norm_num
      linarith [le_max_right 0 (P.height x - η' / 2)]
    · rcases h3 with h | h
      · rw [h, (hmid 1 x hx).2.2]
        simp only [fstTime, Icc.coe_one]
        norm_num
        linarith [le_max_right 0 (P.sign x + e / 2)]
      · linarith

variable {o : Manifold.Orientation (𝓡 3) N} {s : N → ℝ} {θ : ℝ → N → N}
  {G : SheetFlow o P.height s φ}

/-- A point of a germ of the entry is joined in it to every smaller one. -/
theorem exists_joinedIn_entryGerm (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hθ : IsFlowOf θ G.field) {ε ε' : ℝ} (hε' : 0 < ε') {x : N} (hx : x ∈ entryGerm P φ θ ε) :
    ∃ y ∈ entryGerm P φ θ ε', JoinedIn (entryGerm P φ θ ε) x y := by
  have hxB := entryGerm_subset_entryBasin P φ θ ε hx
  obtain ⟨hT, -⟩ := entryTime_spec hφ hs hθ hxB
  obtain ⟨-, t, ht, hneg⟩ := hx
  have hEt : t ≤ entryTime P θ x := le_csSup ⟨0, fun u hu => hu.1⟩ ⟨ht.2.le, hneg.le⟩
  set r := min 0 (entryTime P θ x + ε' / 2)
  have hr : r ∈ Ioc (entryTime P θ x) 0 :=
    ⟨lt_min hT (by linarith), min_le_left _ _⟩
  refine ⟨θ r x, (flow_mem_entryBasin hφ hs hθ hxB hr).2 ε' ⟨?_, by linarith [hr.1]⟩, ?_⟩
  · linarith [min_le_right 0 (entryTime P θ x + ε' / 2)]
  refine ⟨⟨⟨fun u => θ ((u : ℝ) * r) x, ?_⟩, by simp [hθ.map_zero], by simp⟩, fun u => ?_⟩
  · exact hθ.continuous.comp
      ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
  · have hur : (u : ℝ) * r ∈ Ioc (entryTime P θ x) 0 :=
      ⟨by nlinarith [hr.1, mul_nonneg (sub_nonneg.2 u.2.2) (neg_nonneg.2 hr.2)],
        mul_nonpos_of_nonneg_of_nonpos u.2.1 hr.2⟩
    exact (flow_mem_entryBasin hφ hs hθ hxB hur).2 ε
      ⟨by linarith [ht.1, hur.2], by linarith [hur.1]⟩

/-- The components of the sheet whose rims have points in both parts of the edge. -/
def goodSheet (P : Piece N) (φ : N → ℂ) : Set N :=
  {x ∈ P.sheet φ | (∃ y ∈ connectedComponentIn (P.sheet φ) x, P.height y = 0 ∧ 0 ≤ P.sign y) ∧
    ∃ y ∈ connectedComponentIn (P.sheet φ) x, P.height y = 0 ∧ P.sign y ≤ 0}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A connected part of the sheet with a good point is good. -/
theorem subset_goodSheet {C : Set N} (hC : IsPreconnected C) (hCS : C ⊆ P.sheet φ) {x : N}
    (hx : x ∈ C) (hxg : x ∈ goodSheet P φ) : C ⊆ goodSheet P φ := fun y hy => by
  refine ⟨hCS hy, ?_⟩
  rw [← connectedComponentIn_eq (hC.subset_connectedComponentIn hx hCS hy)]
  exact hxg.2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A path of the open sheet from the good part stays in it. -/
theorem forall_mem_goodSheet {x y : N} (p : Path x y) (hp : ∀ t, p t ∈ openSheet P φ)
    (hx : x ∈ goodSheet P φ) : ∀ t, p t ∈ goodSheet P φ := fun t =>
  subset_goodSheet (isPreconnected_range p.continuous)
    (range_subset_iff.2 fun u => ⟨(hp u).1.le, (hp u).2⟩) ⟨0, p.source⟩ hx ⟨t, rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- A path in a set that meets an open set only inside a closed part of it stays in one. -/
private theorem forall_mem_or_notMem {O K : Set N} {x y : N} (p : Path x y) (hO : IsOpen O)
    (hK : IsClosed K) (hKO : K ⊆ O) (h : ∀ t, p t ∈ O → p t ∈ K) :
    (∀ t, p t ∈ O) ∨ ∀ t, p t ∉ O := by
  have hcl : IsClopen {t : I | p t ∈ O} := by
    refine ⟨?_, hO.preimage p.continuous⟩
    have : {t : I | p t ∈ O} = p ⁻¹' K := Set.ext fun t => ⟨h t, fun ht => hKO ht⟩
    rw [this]
    exact hK.preimage p.continuous
  rcases isClopen_iff.1 hcl with h' | h'
  · exact Or.inr fun t ht => eq_empty_iff_forall_notMem.1 h' t ht
  · exact Or.inl fun t => h'.ge (mem_univ t)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- An inclusion that is onto restricts to a part that the paths do not leave. -/
private theorem isGroupoidOnto_inter {A B W : Set N} (h : IsGroupoidOnto A B)
    (hW : ∀ {x y : N} (p : Path x y), (∀ t, p t ∈ B) → x ∈ W → ∀ t, p t ∈ W) :
    IsGroupoidOnto (A ∩ W) (B ∩ W) where
  subset x hx := ⟨h.subset hx.1, hx.2⟩
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := h.joined b hb.1
    exact ⟨a, ⟨ha, by simpa using hW η hη hb.2 1⟩, η, fun t => ⟨hη t, hW η hη hb.2 t⟩⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto ha.1 ha'.1 p fun t => (hp t).1
    refine ⟨q, fun t => ⟨hq t, hW q (fun u => h.subset (hq u)) ha.2 t⟩, ?_⟩
    obtain ⟨F, hF⟩ := hpq.exists_homotopy
    exact Path.HomotopicIn.of_homotopy F fun z =>
      ⟨hF z, hW (F.evalAt z.2) (fun v => hF (v, z.2)) (hp z.2).2 z.1⟩

/-- **Dips** at one rim point of each component of the sheet without sutures, which is in `R₊` if
some is, give a function for which every component has a crossing. -/
private theorem exists_dips (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) :
    ∃ (κ : Type) (_ : Fintype κ) (q : κ → N) (a : κ → ℝ) (O : κ → Set N) (d : κ → N → ℝ),
      (∀ i, q i ∈ P.rim φ ∧ IsDip P φ P.sign (q i) (a i) (O i) (d i) ∧
        (q i ∈ goodSheet P φ → a i = 1 ∧
          ∃ y ∈ connectedComponentIn (P.sheet φ) (q i), P.height y = 0 ∧ P.sign y < 0)) ∧
      Pairwise (Disjoint on O) ∧
      ∀ x ∈ P.sheet φ, (∃ y ∈ connectedComponentIn (P.sheet φ) x, P.height y = 0 ∧ P.sign y = 0) ∨
        ∃ i, q i ∈ connectedComponentIn (P.sheet φ) x := by
  classical
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : P.sheet φ => connectedComponent x)
    (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  -- the components without sutures
  set 𝒞 : Set (Set N) := {C | ∃ x ∈ P.sheet φ, C = connectedComponentIn (P.sheet φ) x ∧
    ∀ y ∈ C, P.height y = 0 → P.sign y ≠ 0}
  have hfin : 𝒞.Finite := by
    refine ((t.finite_toSet).image fun z : P.sheet φ =>
      connectedComponentIn (P.sheet φ) z).subset ?_
    rintro C ⟨x, hx, rfl, -⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨x, hx⟩ : P.sheet φ)))
    exact ⟨z, hz, show connectedComponentIn (P.sheet φ) (z : N) = _ by
      rw [connectedComponentIn_eq_image z.2, connectedComponentIn_eq_image hx,
      connectedComponent_eq hxz]⟩
  have hpick : ∀ C : 𝒞, ∃ q a, q ∈ (C : Set N) ∧ P.height q = 0 ∧ |a| = 1 ∧ 0 < a * P.sign q ∧
      (a = 1 ∨ ∀ y ∈ (C : Set N), P.height y = 0 → P.sign y < 0) := by
    rintro ⟨C, x, hx, rfl, hne⟩
    by_cases h : ∃ y ∈ connectedComponentIn (P.sheet φ) x, P.height y = 0 ∧ 0 < P.sign y
    · obtain ⟨y, hy, hy0, hys⟩ := h
      exact ⟨y, 1, hy, hy0, abs_one, by rwa [one_mul], Or.inl rfl⟩
    · push Not at h
      obtain ⟨y, hy, hy0⟩ := hm x hx
      have hlt : ∀ z ∈ connectedComponentIn (P.sheet φ) x, P.height z = 0 → P.sign z < 0 :=
        fun z hz hz0 => (h z hz hz0).lt_of_ne (hne z hz hz0)
      exact ⟨y, -1, hy, hy0, by simp, by linarith [hlt y hy hy0], Or.inr hlt⟩
  choose q a hqC hq0 ha hqs hqa using hpick
  have hcomp : ∀ C : 𝒞, (C : Set N) = connectedComponentIn (P.sheet φ) (q C) := by
    rintro ⟨C, x, hx, rfl, hne⟩
    exact connectedComponentIn_eq (hqC ⟨_, x, hx, rfl, hne⟩)
  have hqrim : ∀ C, q C ∈ P.rim φ := fun C =>
    ⟨hq0 C, (connectedComponentIn_subset _ _ ((hcomp C).le (hqC C))).2⟩
  have hinj : Function.Injective q := fun C C' h => Subtype.ext (by rw [hcomp C, h, ← hcomp C'])
  have := hfin.fintype
  obtain ⟨U, hU, hUd⟩ := (finite_range q).t2_separation
  choose O d hOU hdip using fun C => exists_isDip hφ P.contMDiff_sign (ha C) (hqrim C) (hqs C)
    ((hU (q C)).2.mem_nhds (hU (q C)).1)
  refine ⟨𝒞, inferInstance, q, a, O, d, fun C => ⟨hqrim C, hdip C, fun hg => ?_⟩,
    fun C C' h => (hUd (mem_range_self C) (mem_range_self C') (hinj.ne h)).mono (hOU C) (hOU C'),
    fun x hx => ?_⟩
  · obtain ⟨-, ⟨y, hy, hy0, hys⟩, z, hz, hz0, hzs⟩ := hg
    obtain ⟨w, -, -, hne⟩ := C.2
    rw [← hcomp C] at hy hz
    refine ⟨(hqa C).resolve_right fun h => (h y hy hy0).not_ge hys, z, (hcomp C).le hz, hz0,
      hzs.lt_of_ne (hne z hz hz0)⟩
  · by_cases h : ∃ y ∈ connectedComponentIn (P.sheet φ) x, P.height y = 0 ∧ P.sign y = 0
    · exact Or.inl h
    · push Not at h
      exact Or.inr ⟨⟨_, x, hx, rfl, h⟩,
        hqC ⟨connectedComponentIn (P.sheet φ) x, x, hx, rfl, h⟩⟩

/-- **The good part of the sheet relative to its germ along `R₋`.** For a sheet in a compact
oriented three-manifold each of whose components meets the edge and for every small `η`, finitely
many arcs in the good part of the open sheet with ends in its germ of width `η` are a cocycle
basis. -/
theorem eventually_exists_isCocycleBasis_goodSheet (o : Manifold.Orientation (𝓡 3) N)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (n : ℕ) (a b : Fin n → N) (e : ∀ i, Path (a i) (b i)),
      IsCocycleBasis (openSheet P φ ∩ goodSheet P φ)
        (openSheet P φ ∩ sideGerm P.height P.sign η ∩ goodSheet P φ) e := by
  classical
  obtain ⟨κ, _, q, a₀, O, d, hdip, hdisj, hcross⟩ := exists_dips hφ hm
  set W := goodSheet P φ
  set s' : N → ℝ := fun x => P.sign x + ∑ i, d i x
  have hsrc : ∀ i, ∀ x ∉ O i, d i x = 0 := fun i x hx =>
    (hdip i).2.1.eventually_eq_zero.self_of_nhdsSet x hx
  have hs'O : ∀ i, ∀ x ∈ O i, s' x = P.sign x + d i x := fun i x hx => by
    simp only [s']
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj =>
      hsrc j x fun h => Set.disjoint_left.1 (hdisj hj) h hx]
  have hs'out : ∀ x, (∀ i, x ∉ O i) → s' x = P.sign x := fun x hx => by
    simp only [s']
    rw [Finset.sum_eq_zero fun j _ => hsrc j x (hx j), add_zero]
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s' :=
    P.contMDiff_sign.add (ContMDiff.sum fun i _ => (hdip i).2.1.contMDiff)
  have hst : ∀ x ∈ P.rim φ, s' x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s' y, (φ y).im)) x) := fun x hx hx0 => by
    by_cases h : ∃ i, x ∈ O i
    · obtain ⟨i, hi⟩ := h
      have hev : (fun y => (P.height y, s' y, (φ y).im)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y + d i y, (φ y).im) :=
        eventually_of_mem ((hdip i).2.1.isOpen.mem_nhds hi) fun y hy => by simp [hs'O i y hy]
      rw [hev.mfderiv_eq]
      exact (hdip i).2.1.crossing x ⟨hx, hi⟩ (hs'O i x hi ▸ hx0)
    · push Not at h
      have hev : (fun y => (P.height y, s' y, (φ y).im)) =ᶠ[𝓝 x]
          fun y => (P.height y, P.sign y, (φ y).im) := by
        filter_upwards [eventually_all.2 fun i => eventually_nhdsSet_iff_forall.1
          (hdip i).2.1.eventually_eq_zero x (h i)] with y hy
        simp [s', hy]
      rw [hev.mfderiv_eq]
      exact hφ.transverse_sutures x hx.1 (hs'out x h ▸ hx0) hx.2
  have hcc : ∀ i, ∀ x ∈ P.sheet φ ∩ O i, connectedComponentIn (P.sheet φ) x =
      connectedComponentIn (P.sheet φ) (q i) := fun i x hx =>
    (connectedComponentIn_eq ((hdip i).2.1.isPreconnected.subset_connectedComponentIn
      ⟨⟨(hdip i).1.1.ge, (hdip i).1.2⟩, (hdip i).2.1.mem⟩ inter_subset_left hx)).symm
  have hmeet : ∀ x ∈ P.sheet φ,
      ∃ z ∈ connectedComponentIn (P.sheet φ) x, P.height z = 0 ∧ s' z = 0 := fun x hx => by
    rcases hcross x hx with ⟨y, hy, hy0, hys⟩ | ⟨i, hi⟩
    · refine ⟨y, hy, hy0, (hs'out y fun i hyi => ?_).trans hys⟩
      obtain ⟨c, hc, hroom⟩ := (hdip i).2.1.exists_room
      have := hroom y hyi
      rw [hys, mul_zero] at this
      linarith
    · obtain ⟨z, hz, hz0⟩ := (hdip i).2.1.exists_zero
      refine ⟨z, ?_, hz.1.1, (hs'O i z hz.2).trans hz0⟩
      rw [connectedComponentIn_eq hi, ← hcc i z ⟨⟨hz.1.1.ge, hz.1.2⟩, hz.2⟩]
      exact mem_connectedComponentIn ⟨hz.1.1.ge, hz.1.2⟩
  obtain ⟨G⟩ := hφ.exists_sheetFlow o hs hst hmeet
  obtain ⟨θ, hθ⟩ := exists_isFlowOf G.contMDiff_field
  obtain ⟨e₀, he₀, hequiv⟩ := isGroupoidEquiv_openSheet_sideGerm hφ
  -- the good dips
  set T : Finset κ := Finset.univ.filter fun i => q i ∈ W
  have hTgood : ∀ i ∈ T, q i ∈ W := fun i hi => (Finset.mem_filter.1 hi).2
  have hgood : ∀ i, ∀ x ∈ P.sheet φ ∩ O i, (x ∈ W ↔ i ∈ T) := fun i x hx => by
    have hqS : q i ∈ P.sheet φ := ⟨(hdip i).1.1.ge, (hdip i).1.2⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, W, goodSheet, mem_ofPred_eq,
      hcc i x hx, hx.1, hqS]
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, i ∈ T →
      (∀ x ∈ O i, η < P.sign x) ∧ ∃ K ⊆ O i, IsClosed K ∧ ∀ η' ∈ Ioc 0 η,
        openSheet P φ ∩ sideGerm P.height (fun x => P.sign x + d i x) η' ∩ O i ⊆ K ∧
          IsPathConnected
            (openSheet P φ ∩ sideGerm P.height (fun x => P.sign x + d i x) η' ∩ O i) := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i ∈ T
    · have ha1 := ((hdip i).2.2 (hTgood i hi)).1
      obtain ⟨c, hc, hroom⟩ := (hdip i).2.1.exists_room
      obtain ⟨e, he, K, hKO, hK, hKe⟩ := (hdip i).2.1.germ ha1
      filter_upwards [Ioo_mem_nhdsGT (lt_min hc he)] with η hη _
      refine ⟨fun x hx => ?_, K, hKO, hK, fun η' hη' => hKe η' ⟨hη'.1,
        hη'.2.trans (hη.2.le.trans (min_le_right _ _))⟩⟩
      have := hroom x hx
      rw [ha1, one_mul] at this
      linarith [hη.2, min_le_left c e]
    · exact Eventually.of_forall fun η h => absurd h hi
  filter_upwards [Ioc_mem_nhdsGT he₀, hsmall] with η hη hsm
  -- germs one inside the other
  obtain ⟨ε, hε, hεsub⟩ := exists_entryGerm_subset hφ hs hθ hη.1
  obtain ⟨η₁, hη₁, hη₁sub⟩ := exists_sideGerm_subset_entryGerm hφ hs hθ hε
  have hη' : 0 < min η₁ η := lt_min hη₁ hη.1
  set η' := min η₁ η
  obtain ⟨ε', hε', hε'sub⟩ := exists_entryGerm_subset hφ hs hθ hη'
  have hEmono : ∀ x ∈ openSheet P φ ∩ sideGerm P.height s' η', x ∈ entryGerm P φ θ ε :=
    hη₁sub _ (min_le_left _ _)
  set E := entryGerm P φ θ ε
  have hES : E ⊆ openSheet P φ := fun x hx => hx.1
  obtain ⟨O', side, hC⟩ := exists_isHandleCover_entryBasin hφ hs hθ
  obtain ⟨a, b, e, he⟩ := hC.exists_isCocycleBasis (isGroupoidEquiv_entryGerm hφ hs hθ hε)
  have hbasis := (he.of_subtype hES).inter_saturated hES (W := W) forall_mem_goodSheet
  -- the entry off the dips and in them
  set A := (E ∩ W) \ ⋃ i ∈ T, O i
  set D : κ → Set N := fun i => E ∩ W ∩ O i
  have hAD : E ∩ W = A ∪ ⋃ i ∈ T, D i := by
    simp only [A, D, ← inter_iUnion₂, sdiff_union_inter]
  have hsheet : ∀ x ∈ openSheet P φ, x ∈ P.sheet φ := fun x hx => ⟨hx.1.le, hx.2⟩
  have hout : ∀ x ∈ A, ∀ i, x ∉ O i := fun x hx i hxi =>
    hx.2 (mem_biUnion ((hgood i x ⟨hsheet x (hES hx.1.1), hxi⟩).1 hx.1.2) hxi)
  have hDK : ∀ i ∈ T, ∀ x ∈ E, x ∈ O i →
      x ∈ openSheet P φ ∩ sideGerm P.height (fun x => P.sign x + d i x) η ∩ O i := by
    intro i _ x hx hxi
    obtain ⟨hxS, h1, h2, h3⟩ := hεsub ε le_rfl hx
    exact ⟨⟨hxS, h1, h2, (hs'O i x hxi).symm.trans_lt h3⟩, hxi⟩
  have hstay : ∀ i ∈ T, ∀ {x y : N} (p : Path x y), (∀ t, p t ∈ E) →
      (∀ t, p t ∈ O i) ∨ ∀ t, p t ∉ O i := fun i hi {x y} p hp => by
    obtain ⟨-, K, hKO, hK, hKe⟩ := hsm i hi
    exact forall_mem_or_notMem p (hdip i).2.1.isOpen hK hKO fun t ht =>
      (hKe η ⟨hη.1, le_rfl⟩).1 (hDK i hi _ (hp t) ht)
  have hlow : ∀ x ∈ openSheet P φ ∩ sideGerm P.height P.sign η' ∩ W, x ∈ A := by
    rintro x ⟨⟨hx, h1, h2, h3⟩, hxW⟩
    have hno : ∀ i, x ∉ O i := fun i hxi => by
      have hi := (hgood i x ⟨hsheet x hx, hxi⟩).1 hxW
      linarith [(hsm i hi).1 x hxi, min_le_right η₁ η]
    exact ⟨⟨hEmono x ⟨hx, h1, h2, (hs'out x hno).symm ▸ h3⟩, hxW⟩,
      fun h => by obtain ⟨i, -, hxi⟩ := mem_iUnion₂.1 h; exact hno i hxi⟩
  have hDpc : ∀ i ∈ T, IsPathConnected (D i) := fun i hi => by
    obtain ⟨-, K, -, -, hKe⟩ := hsm i hi
    obtain ⟨-, hpc⟩ := hKe η' ⟨hη', min_le_right _ _⟩
    set Q := openSheet P φ ∩ sideGerm P.height (fun x => P.sign x + d i x) η' ∩ O i
    have hQD : Q ⊆ D i := fun z hz =>
      ⟨⟨hEmono z ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, (hs'O i z hz.2).symm ▸ hz.1.2.2.2⟩,
        (hgood i z ⟨hsheet z hz.1.1, hz.2⟩).2 hi⟩, hz.2⟩
    obtain ⟨z₀, hz₀⟩ := hpc.nonempty
    refine ⟨z₀, hQD hz₀, fun {x} hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := exists_joinedIn_entryGerm hφ hs hθ hε' hx.1.1
    have hp := fun t => hxy.somePath_mem t
    have hO : ∀ t, hxy.somePath t ∈ O i := (hstay i hi _ hp).resolve_right fun h =>
      h 0 (by simpa using hx.2)
    have hxy' : JoinedIn (D i) x y := ⟨hxy.somePath, fun t => ⟨⟨hp t,
      (hgood i _ ⟨hsheet _ (hES (hp t)), hO t⟩).2 hi⟩, hO t⟩⟩
    obtain ⟨hyS, h1, h2, h3⟩ := hε'sub ε' le_rfl hy
    have hyO : y ∈ O i := by simpa using hO 1
    have hyQ : y ∈ Q := ⟨⟨hyS, h1, h2, (hs'O i y hyO).symm.trans_lt h3⟩, hyO⟩
    exact (hxy'.trans ((hpc.joinedIn y hyQ z₀ hz₀).mono hQD)).symm
  have hlink : ∀ i ∈ T, ∃ x ∈ D i, ∃ y ∈ A, JoinedIn (openSheet P φ ∩ W) x y := fun i hi => by
    obtain ⟨x, hx⟩ := (hDpc i hi).nonempty
    obtain ⟨y, hy, hy0, hys⟩ := ((hdip i).2.2 (hTgood i hi)).2
    have hxS : x ∈ P.sheet φ := hsheet x (hES hx.1.1)
    rw [← hcc i x ⟨hxS, hx.2⟩] at hy
    have hyrim : y ∈ P.rim φ := ⟨hy0, (connectedComponentIn_subset _ _ hy).2⟩
    have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
    obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1
      (isOpen_connectedComponent (x := (⟨x, hxS⟩ : P.sheet φ)))
    rw [connectedComponentIn_eq_image hxS] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    obtain ⟨z, ⟨⟨hzh, hzs⟩, hzU⟩, hz⟩ := mem_closure_iff.1
      (SheetFlow.mem_closure_openSheet hφ hyrim) ({z | P.height z < η'} ∩ {z | P.sign z < η'} ∩ U)
      (((isOpen_lt P.continuous_height continuous_const).inter
        (isOpen_lt P.continuous_sign continuous_const)).inter hU)
      ⟨⟨show P.height y'.1 < η' by rw [hy0]; exact hη', show P.sign y'.1 < η' by linarith⟩,
        hUe.ge hy'⟩
    have hzc : z ∈ connectedComponentIn (P.sheet φ) x := by
      rw [connectedComponentIn_eq_image hxS]
      exact ⟨⟨z, hsheet z hz⟩, hUe.le hzU, rfl⟩
    have hj := joinedIn_openSheet hφ (hES hx.1.1) hz hzc
    have hjW := forall_mem_goodSheet hj.somePath hj.somePath_mem hx.1.2
    have hzA : z ∈ A := hlow z ⟨⟨hz, hz.1, hzh, hzs⟩, by simpa using hjW 1⟩
    exact ⟨x, hx, z, hzA, hj.somePath, fun t => ⟨hj.somePath_mem t, hjW t⟩⟩
  have hdrop := IsCocycleBasis.exists_drop_biUnion (S := openSheet P φ ∩ W) (A := A) (D := D)
    (T := fun i => openSheet P φ ∩ O i) T
    ⟨_, _, _, _, (hAD ▸ hbasis).comp_equiv (Fintype.equivFin _).symm⟩
    (fun x hx => ⟨hES hx.1.1, hx.1.2⟩) (fun i _ x hx => ⟨hES hx.1.1, hx.2⟩)
    (fun i hi x hx => ⟨hx.1, (hgood i x ⟨hsheet x hx.1, hx.2⟩).2 hi⟩)
    (fun i _ => (hdip i).2.1.simplyConnected) hDpc
    (fun i hi {x y} p hp => by
      have hpE : ∀ t, p t ∈ E ∩ W := fun t => hAD.ge (hp t)
      exact (hstay i hi p fun t => (hpE t).1).imp (fun h t => ⟨hpE t, h t⟩)
        fun h t ht => h t ht.2)
    hlink fun i hi => ⟨Set.disjoint_left.2 fun x hx hxD => hout x hx i hxD.2,
      fun k _ hik => (hdisj hik.symm).mono (fun x hx => hx.2) fun x hx => hx.2⟩
  obtain ⟨n, a, b, e, he⟩ := hdrop
  refine ⟨n, a, b, e, he.of_onto ?_ fun x hx => ⟨hx.1.1, hx.2⟩⟩
  refine (isGroupoidOnto_inter (hequiv η η' hη' (min_le_right _ _) hη.2).toIsGroupoidOnto
    fun p hp => forall_mem_goodSheet p fun t => (hp t).1).of_between hlow (fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨hxS, h1, h2, h3⟩ := hεsub ε le_rfl hx.1.1
    exact ⟨⟨hxS, h1, h2, hs'out x (hout x hx) ▸ h3⟩, hx.1.2⟩
  · obtain ⟨y, hy, hxy⟩ := exists_joinedIn_entryGerm hφ hs hθ hε' hx.1.1
    have hp := fun t => hxy.somePath_mem t
    have hW := forall_mem_goodSheet hxy.somePath (fun t => hES (hp t)) hx.1.2
    have hoff : ∀ t, hxy.somePath t ∈ A := fun t => ⟨⟨hp t, hW t⟩, fun h => by
      obtain ⟨i, hi, hti⟩ := mem_iUnion₂.1 h
      exact ((hstay i hi _ hp).resolve_left fun hall => hout x hx i (by simpa using hall 0)) t hti⟩
    obtain ⟨hyS, h1, h2, h3⟩ := hε'sub ε' le_rfl hy
    have hyA : y ∈ A := by simpa using hoff 1
    exact ⟨y, ⟨⟨hyS, h1, h2, hs'out y (hout y hyA) ▸ h3⟩, hyA.1.2⟩, hxy.somePath, hoff⟩

end FarFloer.FibredDetection

end
