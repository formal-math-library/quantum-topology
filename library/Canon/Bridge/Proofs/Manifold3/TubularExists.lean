import Canon.Bridge.Proofs.Manifold3.CornerCollar
import Canon.Manifold3.TubularBoundary
import Canon.Manifold3.TwoSided

/-!
# Surfaces with side charts have tubular boundaries

A closed surface with side charts in a compact 3-manifold, two-sided or one-sided, is the middle of
an interval bundle: the collar of the surface in the manifold cut open along it gives the segments.
The boundary of the bundle is a two-sided proper surface, and the segments over its boundary stay
in the boundary of the manifold.

## Main results

* `Manifold3.exists_tubularBoundary`
-/

noncomputable section

open Set Filter Topology unitInterval

namespace Manifold3

namespace SideSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M] {S : Set M}

/-- Every point of a manifold with side charts is the point of a side. -/
theorem surjective_proj (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source) :
    Function.Surjective (proj : SideSpace S → M) := fun y => by
  obtain ⟨e, he, hy⟩ := hch y
  rcases mem_chartUpper_or_flip hy with h | h
  · exact ⟨side he y h, proj_side he h⟩
  · exact ⟨side he.flip y h, proj_side he.flip h⟩

/-- Over each point of the surface there is exactly one side besides a given one. -/
theorem existsUnique_other (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)
    (F : overSurface S) : ∃! G : overSurface S, proj G.1 = proj F.1 ∧ G ≠ F := by
  obtain ⟨e, he, hF⟩ := exists_mem_ofChart hch F.1
  have h0 := (he _ hF.2).1 F.2
  have hy : proj F.1 ∈ chartUpper (chartFlip e) := ⟨hF.2, by simp [h0]⟩
  refine ⟨⟨side he.flip _ hy, by
    show proj _ ∈ S
    rw [proj_side]
    exact F.2⟩, ⟨proj_side he.flip hy, fun h => ?_⟩, ?_⟩
  · have := disjoint_left.1 disjoint_ofChart_flip hF
    exact this ((congrArg Subtype.val h) ▸ side_mem_ofChart he.flip hy)
  · rintro G ⟨hG, hne⟩
    have hGe : proj G.1 ∈ e.source := hG ▸ hF.2
    rcases mem_ofChart_or_flip he hGe with h | h
    · exact absurd (Subtype.ext (eq_of_mem_ofChart he h hF hG)) hne
    · exact Subtype.ext (eq_of_mem_ofChart he.flip h (side_mem_ofChart he.flip hy)
        (hG.trans (proj_side he.flip hy).symm))

variable [CompactSpace M]

/-- The exchange of the two sides over each point of the surface is continuous. -/
theorem continuous_other (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)
    {sw : overSurface S → overSurface S} (hsw : ∀ F, proj (sw F).1 = proj F.1 ∧ sw F ≠ F) :
    Continuous sw := by
  refine continuous_iff_continuousAt.2 fun F => ?_
  obtain ⟨e, he, hF⟩ := exists_mem_ofChart hch F.1
  have hopen : IsOpen (Subtype.val ⁻¹' ofChart S e : Set (overSurface S)) :=
    isOpen_ofChart.preimage continuous_subtype_val
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hF)
  rw [continuousOn_iff_continuous_domRestrict]
  have hy : ∀ G : (Subtype.val ⁻¹' ofChart S e : Set (overSurface S)),
      proj G.1.1 ∈ chartUpper (chartFlip e) := fun G =>
    ⟨G.2.2, by simp [(he _ G.2.2).1 G.1.2]⟩
  have hc : Continuous fun G : (Subtype.val ⁻¹' ofChart S e : Set (overSurface S)) =>
      side he.flip _ (hy G) :=
    (continuous_side he.flip).comp (((continuous_proj.comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk hy)
  refine IsEmbedding.subtypeVal.continuous_iff.2 (hc.congr fun G => ?_)
  have hG := hsw G.1
  have hsrc : proj (sw G.1).1 ∈ e.source := hG.1 ▸ G.2.2
  rcases mem_ofChart_or_flip he hsrc with h | h
  · exact absurd (Subtype.ext (eq_of_mem_ofChart he h G.2 hG.1)) hG.2
  · exact (eq_of_mem_ofChart he.flip h (side_mem_ofChart he.flip (hy G))
      (hG.1.trans (proj_side he.flip (hy G)).symm)).symm

/-- An open set of sides that misses the part over the surface has open image. -/
theorem isOpen_image_proj (hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source)
    {A : Set (SideSpace S)} (hA : IsOpen A) (hAS : Disjoint A (overSurface S)) :
    IsOpen (proj '' A) := by
  have := compactSpace hch
  have heq : proj '' A = (proj '' Aᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨F, hF, rfl⟩ ⟨G, hG, hGF⟩
      exact hG (eq_of_proj_eq_of_notMem hGF.symm (disjoint_left.1 hAS hF) ▸ hF)
    · intro hy
      obtain ⟨F, rfl⟩ := surjective_proj hch y
      exact ⟨F, by_contra fun h => hy ⟨F, h, rfl⟩, rfl⟩
  rw [heq]
  exact ((hA.isClosed_compl.isCompact).image continuous_proj).isClosed.isOpen_compl

end SideSpace

open SideSpace

/-- **Surfaces with side charts have tubular boundaries.**  A closed set `S` of a compact
3-manifold with a side chart at each of its points has an interval bundle neighbourhood whose
boundary `D` is a two-sided proper surface, and the segment of a point of `D` lies on the boundary
of the manifold as soon as one of its points does. -/
theorem exists_tubularBoundary {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (hS : IsClosed S)
    (hflat : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) :
    ∃ (D : Set M) (τ : D → D) (h : D × unitInterval → M),
      Continuous τ ∧ (∀ x, τ x ≠ x) ∧ Continuous h ∧ IsClosedMap h ∧ (∀ x, h (x, 1) = x) ∧
      (∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x))) ∧
      Set.range (fun x => h (x, 0)) = S ∧ S ⊆ interior (Set.range h) ∧
      IsTubularBoundary S D ∧ TopManifold.IsProperSubmanifold 3 2 D ∧ IsTwoSided D ∧
      ∀ (x : D) t, h (x, t) ∈ TopManifold.boundary 3 M ↔ (x : M) ∈ TopManifold.boundary 3 M := by
  classical
  have hch : ∀ y : M, ∃ e, IsSideChart S e ∧ y ∈ e.source := fun y => by
    by_cases hy : y ∈ S
    · exact hflat y hy
    · obtain ⟨e, he, hye⟩ := exists_sideChart_of_notMem hM hS hy
      exact ⟨e, he, hye.1⟩
  have := compactSpace hch
  have := t2Space (S := S)
  have := isCompact_iff_compactSpace.1 (isClosed_overSurface hS (S := S)).isCompact
  obtain ⟨H, hH, hH₀, hHS, hHT⟩ := SideSpace.exists_collar hM hS hch
  -- the collar below in the manifold is injective off height zero
  let g : overSurface S × Ico (0 : ℝ) (1 / 4) → M := fun q => proj (H q)
  have hgc : Continuous g := continuous_proj.comp hH.continuous
  have hg0 : ∀ q : overSurface S × Ico (0 : ℝ) (1 / 4), (q.2 : ℝ) = 0 → g q = proj q.1.1 :=
    fun q hq => by
      show proj (H q) = _
      rw [show q = (q.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext hq), hH₀]
  have hgS : ∀ q, g q ∈ S ↔ (q.2 : ℝ) = 0 := fun q =>
    ⟨fun h => hHS q h, fun h => (hg0 q h).symm ▸ q.1.2⟩
  have hginj : ∀ p q, g p = g q → (p.2 : ℝ) ≠ 0 → p = q := fun p q h hp =>
    hH.injective (eq_of_proj_eq_of_notMem h fun hS' => hp ((hgS p).1 hS'))
  have hgopen : ∀ A : Set (overSurface S × Ico (0 : ℝ) (1 / 4)), IsOpen A →
      (∀ q ∈ A, (q.2 : ℝ) ≠ 0) → IsOpen (g '' A) := fun A hA hA0 => by
    rw [show g = proj ∘ H from rfl, image_comp]
    refine isOpen_image_proj hch (hH.isOpenMap A hA) (disjoint_left.2 ?_)
    rintro _ ⟨q, hq, rfl⟩ hqS
    exact hA0 q hq (hHS q hqS)
  -- the level that is the tubular boundary
  let at' : ℝ → Ico (0 : ℝ) (1 / 4) := fun u =>
    ⟨max 0 (min u (7 / 32)), le_max_left _ _,
      max_lt (by norm_num) ((min_le_right _ _).trans_lt (by norm_num))⟩
  have hatc : Continuous at' := by fun_prop
  have hat : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) (7 / 32) → (at' u : ℝ) = u := fun {u} hu => by
    show max 0 (min u (7 / 32)) = u
    rw [min_eq_left hu.2, max_eq_right hu.1]
  let lvl : overSurface S → M := fun s => g (s, at' (1 / 8))
  have hlvl0 : (at' (1 / 8) : ℝ) ≠ 0 := by rw [hat ⟨by norm_num, by norm_num⟩]; norm_num
  have hlvlc : Continuous lvl := hgc.comp (continuous_id.prodMk continuous_const)
  have hlvli : Function.Injective lvl := fun s s' h =>
    (Prod.ext_iff.1 (hginj _ _ h hlvl0)).1
  let ψ : overSurface S ≃ₜ range lvl :=
    ((hlvlc.isClosedEmbedding hlvli).isEmbedding).toHomeomorph
  have hψ : ∀ x : range lvl, lvl (ψ.symm x) = x := fun x =>
    congrArg Subtype.val (ψ.apply_symm_apply x)
  choose sw hsw hswu using existsUnique_other hch
  have hswc : Continuous sw := continuous_other hch hsw
  have hfoot : ∀ s s' : overSurface S, proj s.1 = proj s'.1 → s' = s ∨ s' = sw s := fun s s' h => by
    by_cases he : s' = s
    · exact Or.inl he
    · exact Or.inr (hswu s s' ⟨h.symm, he⟩)
  let τ : range lvl → range lvl := fun x => ψ (sw (ψ.symm x))
  let h : range lvl × unitInterval → M := fun p => g (ψ.symm p.1, at' ((p.2 : ℝ) / 8))
  have hhc : Continuous h := hgc.comp
    ((ψ.symm.continuous.comp continuous_fst).prodMk
      (hatc.comp ((continuous_subtype_val.comp continuous_snd).div_const _)))
  have hI : ∀ t : unitInterval, (at' ((t : ℝ) / 8) : ℝ) = (t : ℝ) / 8 := fun t =>
    hat ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hcomp : CompactSpace (range lvl) := ψ.compactSpace
  have hzero : ∀ x, h (x, 0) = proj (ψ.symm x).1 := fun x => hg0 _ (by
    show (at' (((0 : unitInterval) : ℝ) / 8) : ℝ) = 0
    rw [hI]
    simp)
  have hone : ∀ x, h (x, 1) = x := fun x => by
    show g (ψ.symm x, at' (((1 : unitInterval) : ℝ) / 8)) = x
    rw [Icc.coe_one]
    exact hψ x
  have hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)) := by
    intro x y s t
    by_cases hs : (s : ℝ) = 0
    · obtain rfl : s = 0 := Subtype.ext hs
      constructor
      · intro he
        have ht : (t : ℝ) / 8 = 0 := by
          rw [← hI]
          refine (hgS _).1 (show h (y, t) ∈ S from ?_)
          rw [← he, hzero]
          exact (ψ.symm x).2
        obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith)
        rw [hzero, hzero] at he
        refine ⟨rfl, (hfoot _ _ he).imp (fun h' => (ψ.symm.injective h').symm)
          fun h' => ⟨rfl, ?_⟩⟩
        show y = ψ (sw (ψ.symm x))
        rw [← h', ψ.apply_symm_apply]
      · rintro ⟨rfl, rfl | ⟨-, rfl⟩⟩
        · rfl
        · rw [hzero, hzero]
          show _ = proj (ψ.symm (ψ (sw (ψ.symm x)))).1
          rw [ψ.symm_apply_apply, (hsw _).1]
    · constructor
      · intro he
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hginj _ _ he (by
          show (at' ((s : ℝ) / 8) : ℝ) ≠ 0
          rw [hI]
          exact div_ne_zero hs (by norm_num)))
        have h3 : (s : ℝ) / 8 = (t : ℝ) / 8 :=
          (hI s).symm.trans ((congrArg Subtype.val h2).trans (hI t))
        exact ⟨Subtype.ext (by linarith), Or.inl (ψ.symm.injective h1)⟩
      · rintro ⟨rfl, rfl | ⟨h', -⟩⟩
        · rfl
        · exact absurd (congrArg Subtype.val h') hs
  have hrange : range (fun x => h (x, 0)) = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      show h (x, 0) ∈ S
      rw [hzero]
      exact (ψ.symm x).2
    · intro hy
      obtain ⟨F, rfl⟩ := surjective_proj hch y
      exact ⟨ψ ⟨F, hy⟩, by show h (ψ ⟨F, hy⟩, 0) = _; rw [hzero, ψ.symm_apply_apply]⟩
  -- the open collar covers a neighbourhood of the surface
  have hnhd : S ⊆ interior (range h) := by
    let A : Set (SideSpace S) := H '' {q | (q.2 : ℝ) < 1 / 8}
    have hA : IsOpen A := hH.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    let V : Set M := (proj '' Aᶜ)ᶜ
    have hV : IsOpen V := ((hA.isClosed_compl.isCompact).image continuous_proj).isClosed.isOpen_compl
    have hVr : V ⊆ range h := fun y hy => by
      obtain ⟨F, rfl⟩ := surjective_proj hch y
      obtain ⟨q, hq, rfl⟩ : F ∈ A := by_contra fun hn => hy ⟨F, hn, rfl⟩
      refine ⟨(ψ q.1, ⟨8 * q.2, by linarith [q.2.2.1], by linarith [show (q.2 : ℝ) < 1 / 8 from hq]⟩),
        congrArg proj (congrArg H (Prod.ext (ψ.symm_apply_apply _) (Subtype.ext ?_)))⟩
      rw [hI]
      show 8 * (q.2 : ℝ) / 8 = q.2
      ring
    refine fun y hy => interior_maximal hVr hV ?_
    rintro ⟨F, hF, rfl⟩
    refine hF ⟨(⟨F, hy⟩, ⟨0, by norm_num⟩), (by norm_num : (0 : ℝ) < 1 / 8), hH₀ _⟩
  have hτne : ∀ x, τ x ≠ x := fun x he => (hsw (ψ.symm x)).2
    (ψ.injective (he.trans (ψ.apply_symm_apply x).symm))
  have hτc : Continuous τ := ψ.continuous.comp (hswc.comp ψ.symm.continuous)
  have hcl : IsClosedMap h := hhc.isClosedMap
  have hbdry : ∀ (x : range lvl) (t : unitInterval),
      h (x, t) ∈ TopManifold.boundary 3 M ↔ (x : M) ∈ TopManifold.boundary 3 M := fun x t => by
    rw [← hone x]
    exact (hHT (ψ.symm x, at' ((t : ℝ) / 8))).trans
      (hHT (ψ.symm x, at' (((1 : unitInterval) : ℝ) / 8))).symm
  -- the level is the frontier of the part of the collar below it
  have hfr : frontier (range h) = range lvl := by
    rw [(isCompact_range hhc).isClosed.frontier_eq]
    ext y
    constructor
    · rintro ⟨⟨⟨x, t⟩, rfl⟩, hy⟩
      rcases eq_or_ne t 1 with rfl | ht1
      · rw [hone x]
        exact x.2
      refine absurd ?_ hy
      rcases eq_or_ne t 0 with rfl | ht0
      · exact hnhd (Set.ext_iff.1 hrange _ |>.1 ⟨x, rfl⟩)
      have hopen : IsOpen {q : overSurface S × Ico (0 : ℝ) (1 / 4) |
          0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 / 8} :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      refine interior_maximal (t := g '' {q | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1 / 8}) ?_
        (hgopen _ hopen fun q hq => hq.1.ne') ⟨(ψ.symm x, at' ((t : ℝ) / 8)), ?_, rfl⟩
      · rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
        refine ⟨(ψ q.1, ⟨8 * q.2, by linarith, by linarith⟩), ?_⟩
        refine congrArg g (Prod.ext (ψ.symm_apply_apply _) (Subtype.ext ?_))
        rw [hI]
        show 8 * (q.2 : ℝ) / 8 = q.2
        ring
      · show 0 < (at' ((t : ℝ) / 8) : ℝ) ∧ (at' ((t : ℝ) / 8) : ℝ) < 1 / 8
        rw [hI]
        have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm)
        have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
        constructor <;> linarith
    · intro hy
      have h1 : h (⟨y, hy⟩, 1) = y := hone _
      refine ⟨⟨_, h1⟩, fun hi => ?_⟩
      let c : ℝ → M := fun u => g (ψ.symm ⟨y, hy⟩, at' u)
      have hc : Continuous c := hgc.comp (continuous_const.prodMk hatc)
      have hc8 : c (1 / 8) ∈ interior (range h) := by
        have e : c (1 / 8) = y := hψ ⟨y, hy⟩
        rwa [e]
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.1 (isOpen_interior.preimage hc) _ hc8
      have hu : min (1 / 8 + ε / 2) (7 / 32) ∈ Metric.ball (1 / 8 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : (1 : ℝ) / 8 ≤ min (1 / 8 + ε / 2) (7 / 32) :=
          le_min (by linarith) (by norm_num)
        have h2 := min_le_left (1 / 8 + ε / 2) (7 / 32 : ℝ)
        exact ⟨by linarith, by linarith⟩
      obtain ⟨⟨x, t⟩, hxt⟩ := interior_subset (hball hu)
      have hgt : 1 / 8 < min (1 / 8 + ε / 2) (7 / 32 : ℝ) :=
        lt_min (by linarith) (by norm_num)
      have hv : (at' (min (1 / 8 + ε / 2) (7 / 32)) : ℝ) = min (1 / 8 + ε / 2) (7 / 32) :=
        hat ⟨by linarith, min_le_right _ _⟩
      have := congrArg (fun q : overSurface S × Ico (0 : ℝ) (1 / 4) => (q.2 : ℝ))
        (hginj _ _ hxt.symm (by rw [hv]; linarith))
      simp only [hv, hI] at this
      linarith [t.2.2]
  -- the collar just above the level
  let o : range lvl × unitInterval → M := fun p => g (ψ.symm p.1, at' (1 / 8 + (p.2 : ℝ) / 16))
  have ho : ∀ t : unitInterval, (at' (1 / 8 + (t : ℝ) / 16) : ℝ) = 1 / 8 + (t : ℝ) / 16 := fun t =>
    hat ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have ho0 : ∀ x, o (x, 0) = x := fun x => by
    show g (ψ.symm x, at' (1 / 8 + ((0 : unitInterval) : ℝ) / 16)) = x
    rw [Icc.coe_zero, zero_div, add_zero]
    exact hψ x
  have hoc : Continuous o := hgc.comp ((ψ.symm.continuous.comp continuous_fst).prodMk
    (hatc.comp (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const _))))
  have hoh : ∀ p q, o p = g q → q.1 = ψ.symm p.1 ∧ (q.2 : ℝ) = 1 / 8 + (p.2 : ℝ) / 16 :=
    fun p q he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hginj _ _ he (by
        show (at' (1 / 8 + (p.2 : ℝ) / 16) : ℝ) ≠ 0
        rw [ho]
        linarith [p.2.2.1]))
      exact ⟨h1.symm, (congrArg Subtype.val h2).symm.trans (ho _)⟩
  have hoi : Function.Injective o := fun p q he => by
    obtain ⟨h1, h2⟩ := hoh p _ he
    rw [ho] at h2
    exact Prod.ext (ψ.symm.injective h1).symm (Subtype.ext (by linarith))
  have htub : IsTubularBoundary S (range lvl) := by
    refine ⟨τ, h, hτc, hτne, hhc, hcl, hone, hinj, hrange, hfr, o, hoc, hoc.isClosedMap, hoi, ho0,
      Subset.antisymm ?_ ?_, ?_⟩
    · rintro y ⟨⟨p, rfl⟩, ⟨x, t⟩, hxt⟩
      obtain ⟨-, h2⟩ := hoh p _ hxt.symm
      rw [hI] at h2
      obtain ⟨x', s⟩ := p
      have hs : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
      rw [hs, ho0]
      exact x'.2
    · exact fun y hy => ⟨⟨(⟨y, hy⟩, 0), ho0 _⟩, ⟨(⟨y, hy⟩, 1), hone _⟩⟩
    · intro y hy
      refine interior_maximal (t := g '' {q | 1 / 16 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 3 / 16}) ?_
        (hgopen _ ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
          fun q hq => by linarith [hq.1]) ?_
      · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        by_cases h8 : (q.2 : ℝ) ≤ 1 / 8
        · refine Or.inr ⟨(ψ q.1, ⟨8 * q.2, by linarith, by linarith⟩),
            congrArg g (Prod.ext (ψ.symm_apply_apply _) (Subtype.ext ?_))⟩
          rw [hI]
          show 8 * (q.2 : ℝ) / 8 = q.2
          ring
        · refine Or.inl ⟨(ψ q.1, ⟨16 * q.2 - 2, by linarith, by linarith⟩),
            congrArg g (Prod.ext (ψ.symm_apply_apply _) (Subtype.ext ?_))⟩
          rw [ho]
          show 1 / 8 + (16 * (q.2 : ℝ) - 2) / 16 = q.2
          ring
      · obtain ⟨s, rfl⟩ := hy
        exact ⟨(s, at' (1 / 8)), by
          rw [mem_ofPred_eq, hat ⟨by norm_num, by norm_num⟩]; norm_num, rfl⟩
  refine ⟨range lvl, τ, h, hτc, hτne, hhc, hcl, hone, hinj, hrange, hnhd, htub, ?_, ?_, hbdry⟩
  · refine isProperSubmanifold_of_sideCharts (isCompact_range hlvlc).isClosed ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨Φ, hΦ, -⟩ := exists_chart_overSurface hch s
    let inc : overSurface S × Ioo (0 : ℝ) (1 / 4) → overSurface S × Ico (0 : ℝ) (1 / 4) :=
      fun q => (q.1, ⟨q.2, q.2.2.1.le, q.2.2.2⟩)
    have hincr : range inc = {q | 0 < (q.2 : ℝ)} := by
      ext q
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2.2.1, fun hq => ⟨(q.1, ⟨q.2, hq, q.2.2.2⟩), rfl⟩⟩
    have hince : IsEmbedding inc :=
      IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Ico_self)
    have hinco : IsOpenEmbedding inc := ⟨hince, hincr.symm ▸
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)⟩
    have hG : IsOpenEmbedding (g ∘ inc) := .of_continuous_injective_isOpenMap
      (hgc.comp hince.continuous)
      (fun p q he => hince.injective (hginj _ _ he p.2.2.1.ne'))
      (fun U hU => by
        rw [image_comp]
        exact hgopen _ (hinco.isOpenMap U hU) fun q hq => by
          obtain ⟨u, -, rfl⟩ := hq
          exact u.2.2.1.ne')
    let shift : EuclideanHalfSpace 2 × ℝ ≃ₜ EuclideanHalfSpace 3 :=
      { toFun := fun p => ⟨!₂[p.1.1 0, p.1.1 1, p.2 - 1 / 8], by simpa using p.1.2⟩
        invFun := fun z => (⟨!₂[z.1 0, z.1 1], by simpa using z.2⟩, z.1 2 + 1 / 8)
        left_inv := fun p => Prod.ext (Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp))
          (by simp)
        right_inv := fun z => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : Nonempty (overSurface S × Ioo (0 : ℝ) (1 / 4)) := ⟨(s, ⟨1 / 8, by norm_num⟩)⟩
    have : Nonempty (Ioo (0 : ℝ) (1 / 4)) := ⟨⟨1 / 8, by norm_num⟩⟩
    let G := hG.toOpenPartialHomeomorph (g ∘ inc)
    let e := (G.symm.trans (Φ.prod
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1 / 4)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        _))).transHomeomorph shift
    have hGsymm : ∀ u, G.symm ((g ∘ inc) u) = u := fun u =>
      hG.toOpenPartialHomeomorph_left_inv _
    have hat8 : (at' (1 / 8) : ℝ) = 1 / 8 := hat ⟨by norm_num, by norm_num⟩
    have hlvl : lvl s = (g ∘ inc) (s, ⟨1 / 8, by norm_num⟩) :=
      congrArg g (Prod.ext rfl (Subtype.ext hat8))
    refine ⟨e, fun y hy => ?_, ⟨?_, ?_⟩⟩
    · obtain ⟨u, rfl⟩ : y ∈ range (g ∘ inc) := by
        have h' : y ∈ G.target := hy.1
        simpa [G] using h'
      have he2 : (e ((g ∘ inc) u)).1 2 = (u.2 : ℝ) - 1 / 8 := by
        show (!₂[_, _, ((G.symm ((g ∘ inc) u)).2 : ℝ) - 1 / 8] : EuclideanSpace ℝ (Fin 3)) 2 = _
        rw [hGsymm]
        rfl
      rw [he2]
      constructor
      · rintro ⟨s', hs'⟩
        have := congrArg (fun q : overSurface S × Ico (0 : ℝ) (1 / 4) => (q.2 : ℝ))
          (hginj _ _ hs' hlvl0)
        simp only [inc, hat8] at this
        linarith
      · intro h0
        exact ⟨u.1, congrArg g (Prod.ext rfl (Subtype.ext (by
          show (at' (1 / 8) : ℝ) = (u.2 : ℝ)
          rw [hat8]; linarith)))⟩
    · show lvl s ∈ G.target
      rw [hlvl]
      exact G.map_source (by simp [G])
    · have hu := hGsymm (s, ⟨1 / 8, by norm_num⟩)
      rw [← hlvl] at hu
      simp only [mem_preimage, OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.prod_source]
      rw [hu]
      exact ⟨hΦ, by simp⟩
  · let B : range lvl × Icc (-1 : ℝ) 1 → M := fun p =>
      g (ψ.symm p.1, at' (1 / 8 + (p.2 : ℝ) / 16))
    have hBv : ∀ p : range lvl × Icc (-1 : ℝ) 1,
        (at' (1 / 8 + (p.2 : ℝ) / 16) : ℝ) = 1 / 8 + (p.2 : ℝ) / 16 := fun p =>
      hat ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
    have hBc : Continuous B := hgc.comp ((ψ.symm.continuous.comp continuous_fst).prodMk
      (hatc.comp (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const _))))
    have hBi : Function.Injective B := fun p q he => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hginj _ _ he (by
        show (at' (1 / 8 + (p.2 : ℝ) / 16) : ℝ) ≠ 0
        rw [hBv]
        linarith [p.2.2.1]))
      have h3 := congrArg Subtype.val h2
      simp only at h3
      rw [hBv, hBv] at h3
      exact Prod.ext (ψ.symm.injective h1) (Subtype.ext (by linarith))
    refine ⟨B, (hBc.isClosedEmbedding hBi).isEmbedding, fun x t ht => ?_, ?_, ?_⟩
    · show g (ψ.symm x, at' (1 / 8 + (t : ℝ) / 16)) = x
      rw [ht, zero_div, add_zero]
      exact hψ x
    · refine mem_nhdsSet_iff_forall.2 fun y hy => ?_
      refine mem_of_superset ((hgopen {q | 1 / 16 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 3 / 16}
        ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))
        fun q hq => by linarith [hq.1]).mem_nhds ?_) ?_
      · obtain ⟨s, rfl⟩ := hy
        exact ⟨(s, at' (1 / 8)), by
          rw [mem_ofPred_eq, hat ⟨by norm_num, by norm_num⟩]; norm_num, rfl⟩
      · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨(ψ q.1, ⟨16 * q.2 - 2, by linarith, by linarith⟩),
          congrArg g (Prod.ext (ψ.symm_apply_apply _) (Subtype.ext ?_))⟩
        rw [hBv]
        show 1 / 8 + (16 * (q.2 : ℝ) - 2) / 16 = q.2
        ring
    · have key : ∀ p, B p ∈ TopManifold.boundary 3 M ↔ (p.1 : M) ∈ TopManifold.boundary 3 M :=
        fun p => by
          rw [← hψ p.1]
          exact (hHT (ψ.symm p.1, at' (1 / 8 + (p.2 : ℝ) / 16))).trans
            (hHT (ψ.symm p.1, at' (1 / 8))).symm
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨mem_range_self p, (key p).2 hp⟩
      · rintro ⟨⟨p, rfl⟩, hp⟩
        exact ⟨p, (key p).1 hp, rfl⟩

end Manifold3
