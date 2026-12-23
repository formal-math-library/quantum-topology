/-
A loop in normal position runs through the faces from one side to another side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerWalk
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CrossingWord
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition
import Mathlib.Topology.Order.IntermediateValue

/-!
# The crossings of a loop in normal position

A loop that lies in each face along disjoint face arcs meets the skeleton at finitely many times
in each period.  Between two successive ones it runs along one face arc, from its side to another
side, and at each of them it passes to the other side of the edge.  So from one crossing to any
later one it runs through the faces side by side.

## Main definitions

* `Canon.IdealTriangulation.IsNormalLoop`: a simple loop lying in each face along face arcs.

## Main results

* `Canon.IdealTriangulation.IsNormalLoop.exists_crossesAlong`
* `Canon.IdealTriangulation.IsNormalLoop.ncard_periods`
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

open Skein

/-- A function with values in the open unit interval that, along a filter, leaves every compact
part of it and stays below a bound below one tends to zero. -/
lemma tendsto_zero_of_eventually_notMem_Icc {ι : Type*} {l : Filter ι} {θ : ι → ℝ} {c : ℝ}
    (hc : c < 1) (hle : ∀ᶠ x in l, θ x ≤ c) (hI : ∀ᶠ x in l, θ x ∈ Ioo (0 : ℝ) 1)
    (hout : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, θ x ∉ Icc ε (1 - ε)) :
    Tendsto θ l (𝓝[Ioo 0 1] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun r hr => ?_, hI⟩
  filter_upwards [hle, hI, hout (min r (1 - c)) (lt_min hr (by linarith))] with x hx hxI hxout
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hxI.1]
  by_contra h
  exact hxout ⟨(min_le_left _ _).trans (not_lt.1 h), by linarith [min_le_right r (1 - c)]⟩

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A simple loop of period one in the surface less the marked points, which lies in each face
along disjoint face arcs. -/
structure IsNormalLoop (γ : ℝ → S.carrier) : Prop where
  continuous : Continuous γ
  periodic : Periodic γ 1
  injective : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k
  notMem_marked : ∀ t, γ t ∉ S.marked
  exists_faceArcs : ∀ f, ∃ (N : ℕ) (u : Fin N → ℝ → EuclideanPlane), (∀ i, IsFaceArc (u i)) ∧
    Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
    stdTriangle ∩ T.face f ⁻¹' range γ = ⋃ i, u i '' Icc 0 1

namespace IsNormalLoop

variable {T} {γ : ℝ → S.carrier}

/-- The loop is injective on intervals of length at most one without their last point. -/
lemma injOn_Ico (h : T.IsNormalLoop γ) {a b : ℝ} (hab : b ≤ a + 1) : InjOn γ (Ico a b) := by
  intro s hs t ht e
  obtain ⟨k, rfl⟩ := h.injective s t e
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : -1 < (k : ℝ) := by linarith [hs.2, ht.1]
  have : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : -1 < k := by exact_mod_cast h2
    omega
  simp [this]

/-- A point of the loop is off the skeleton or on an edge. -/
lemma mem_inner_of_mem_skeleton (h : T.IsNormalLoop γ) {t : ℝ} (ht : γ t ∈ T.skeleton) :
    ∃ e, γ t ∈ (T.edge e).inner :=
  mem_iUnion.1 (ht.resolve_left (h.notMem_marked t))

/-- Where the loop meets an edge it is at an end of a face arc. -/
lemma exists_end {N : Fin T.numFaces → ℕ} {u : ∀ f, Fin (N f) → ℝ → EuclideanPlane}
    (hu : ∀ f k, IsFaceArc (u f k))
    (hcov : ∀ f, stdTriangle ∩ T.face f ⁻¹' range γ = ⋃ k, u f k '' Icc 0 1) {t : ℝ}
    {e : Fin T.numEdges} (he : γ t ∈ (T.edge e).inner) :
    ∃ (f : Fin T.numFaces) (k : Fin (N f)) (b : Bool), T.face f (u f k (endTime b)) = γ t := by
  obtain ⟨⟨f, m⟩, rfl⟩ := T.exists_side_eq e
  obtain ⟨z, hz, hzt⟩ := (T.face_side f m).surjOn he
  obtain ⟨l, s, hs, rfl⟩ := mem_iUnion.1 ((hcov f).subset
    ⟨stdTriangleSide_subset m hz, show T.face f z ∈ range γ from hzt ▸ mem_range_self t⟩)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
  · exact ⟨f, l, false, hzt⟩
  · exact ⟨f, l, true, hzt⟩
  · exact absurd ((hu f l).mapsTo hs') (stdTriangleSide_subset_boundary m hz).2

/-- In bounded time the loop meets the skeleton finitely often. -/
lemma finite_crossings (h : T.IsNormalLoop γ) (a b : ℝ) :
    {t | t ∈ Icc a b ∧ γ t ∈ T.skeleton}.Finite := by
  choose N u hu _ hcov using h.exists_faceArcs
  have key : ∀ x : ℝ, {t | t ∈ Ico x (x + 1) ∧ γ t ∈ T.skeleton}.Finite := fun x => by
    refine Set.Finite.of_finite_image ?_ ((h.injOn_Ico le_rfl).mono fun t ht => ht.1)
    refine (finite_range fun p : (Σ f, Fin (N f)) × Bool =>
      T.face p.1.1 (u p.1.1 p.1.2 (endTime p.2))).subset ?_
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    obtain ⟨e, he⟩ := h.mem_inner_of_mem_skeleton ht
    obtain ⟨f, k, b, hk⟩ := exists_end hu hcov he
    exact ⟨(⟨f, k⟩, b), hk⟩
  refine ((finite_Icc ⌊a⌋ ⌊b⌋).biUnion fun n _ => key (n : ℝ)).subset fun t ⟨ht, hts⟩ => ?_
  exact mem_biUnion (mem_Icc.2 ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩)
    ⟨⟨Int.floor_le t, Int.lt_floor_add_one t⟩, hts⟩

/-- The loop meets an edge. -/
lemma exists_crossing (h : T.IsNormalLoop γ) : ∃ t, γ t ∈ T.skeleton := by
  rcases T.cover (γ 0) with hm | ⟨e, he⟩ | ⟨f, z, hz, hz0⟩
  · exact ⟨0, .inl hm⟩
  · exact ⟨0, .inr (mem_iUnion.2 ⟨e, he⟩)⟩
  obtain ⟨N, u, hu, -, hcov⟩ := h.exists_faceArcs f
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov.subset
    ⟨stdTriangleInterior_subset hz, show T.face f z ∈ range γ from hz0 ▸ mem_range_self 0⟩)
  obtain ⟨t, ht⟩ := (hcov.symm.subset (mem_iUnion.2 ⟨k, mem_image_of_mem _
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)⟩)).2
  obtain ⟨l, l', -, h0, -⟩ := (hu k).exists_sides
  exact ⟨t, .inr (mem_iUnion.2 ⟨_, ht ▸ (T.face_side f l).mapsTo h0⟩)⟩

/-- The crossings repeat in each period. -/
lemma add_one_mem (h : T.IsNormalLoop γ) {t : ℝ} (ht : γ t ∈ T.skeleton) :
    γ (t + 1) ∈ T.skeleton := (h.periodic t).symm ▸ ht

variable {N : Fin T.numFaces → ℕ} {u : ∀ f, Fin (N f) → ℝ → EuclideanPlane}

/-- Between two successive crossings the loop runs along one face arc from a side to another. -/
lemma exists_piece (h : T.IsNormalLoop γ) (hu : ∀ f k, IsFaceArc (u f k))
    (hd : ∀ f, Pairwise (Disjoint on fun k => u f k '' Icc 0 1))
    (hcov : ∀ f, stdTriangle ∩ T.face f ⁻¹' range γ = ⋃ k, u f k '' Icc 0 1) {a b : ℝ}
    (hab : a < b) (ha : γ a ∈ T.skeleton) (hb : γ b ∈ T.skeleton)
    (hfree : ∀ x ∈ Ioo a b, γ x ∉ T.skeleton) :
    ∃ (f : Fin T.numFaces) (k : Fin (N f)) (m m' : Fin 3) (e : Bool),
      T.TurnsAcross γ a b (f, m) (f, m') ∧
      γ '' Ioo a b = (fun s => T.face f (u f k s)) '' Ioo 0 1 ∧
      u f k (endTime e) ∈ stdTriangleSide m ∧ T.face f (u f k (endTime e)) = γ a ∧
      u f k (endTime !e) ∈ stdTriangleSide m' ∧ T.face f (u f k (endTime !e)) = γ b := by
  have hb1 : b ≤ a + 1 := not_lt.1 fun hlt =>
    hfree (a + 1) ⟨by linarith, hlt⟩ (h.add_one_mem ha)
  have hpre : IsPreconnected (γ '' Ioo a b) := isPreconnected_Ioo.image _ h.continuous.continuousOn
  obtain ⟨f, hin⟩ := T.exists_subset_openFace hpre ((nonempty_Ioo.2 hab).image _)
    (disjoint_left.2 fun y ⟨x, hx, e⟩ hy => hfree x hx (e ▸ hy))
  -- the arcs of the face
  set q : Fin (N f) → ℝ → S.carrier := fun k s => T.face f (u f k s)
  have hq : ∀ k, ContinuousOn (q k) (Icc 0 1) := fun k =>
    (T.face_continuousOn f).comp (hu f k).continuousOn (hu f k).mapsTo_stdTriangle
  have hqI : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, q k s ∈ T.openFace f := fun k s hs =>
    mem_image_of_mem _ ((hu f k).mapsTo hs)
  have hQ : ∀ y ∈ γ '' Ioo a b, ∃ k, y ∈ q k '' Icc 0 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hin hy
    obtain ⟨k, s, hs, e⟩ := mem_iUnion.1 ((hcov f).subset
      ⟨stdTriangleInterior_subset hz, show T.face f z ∈ range γ from image_subset_range _ _ hy⟩)
    exact ⟨k, s, hs, congrArg (T.face f) e⟩
  have hQc : ∀ k, IsClosed (q k '' Icc 0 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (hq k)).isClosed
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.2 hab
  obtain ⟨k, hk⟩ := hQ _ (mem_image_of_mem γ hx₀)
  have hall : γ '' Ioo a b ⊆ q k '' Icc 0 1 := by
    intro y hy
    by_contra hne
    obtain ⟨k', hk'⟩ := hQ y hy
    obtain ⟨v, hv, hvk, hvo⟩ := isPreconnected_closed_iff.1 hpre (q k '' Icc 0 1)
      (⋃ l : {l // l ≠ k}, q l '' Icc 0 1) (hQc k) (isClosed_iUnion_of_finite fun l => hQc l)
      (fun v hv => by
        obtain ⟨l, hl⟩ := hQ v hv
        by_cases h : l = k
        exacts [.inl (h ▸ hl), .inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)])
      ⟨_, mem_image_of_mem γ hx₀, hk⟩
      ⟨y, hy, mem_iUnion.2 ⟨⟨k', fun e => hne (e ▸ hk')⟩, hk'⟩⟩
    obtain ⟨⟨l, hl⟩, s₂, hs₂, e₂⟩ := mem_iUnion.1 hvo
    obtain ⟨z, hz, rfl⟩ := hin hv
    obtain ⟨s₁, hs₁, e₁⟩ := hvk
    obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hs₁) hz e₁
    obtain ⟨-, e₂'⟩ := T.eq_of_face_eq_interior ((hu f l).mapsTo_stdTriangle hs₂) hz e₂
    exact (hd f hl).notMem_of_mem_left ⟨s₂, hs₂, e₂'⟩ (mem_image_of_mem _ hs₁)
  have hoff : ∀ s, s = 0 ∨ s = 1 → q k s ∈ T.skeleton := fun s hs => by
    obtain ⟨l, l', -, h0, h1⟩ := (hu f k).exists_sides
    rcases hs with rfl | rfl
    exacts [.inr (mem_iUnion.2 ⟨_, (T.face_side f l).mapsTo h0⟩),
      .inr (mem_iUnion.2 ⟨_, (T.face_side f l').mapsTo h1⟩)]
  have hmem : ∀ x ∈ Ioo a b, γ x ∈ q k '' Ioo 0 1 := fun x hx => by
    obtain ⟨s, hs, e⟩ := hall (mem_image_of_mem γ hx)
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with h' | h' | h'
    exacts [absurd (e ▸ hoff s (.inl h')) (hfree x hx), absurd (e ▸ hoff s (.inr h')) (hfree x hx),
      ⟨s, h', e⟩]
  have hqi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, q k s = q k r → s = r := fun s hs r hr e =>
    (hu f k).injOn hs (Ioo_subset_Icc_self hr) (T.eq_of_face_eq_interior
      ((hu f k).mapsTo_stdTriangle hs) ((hu f k).mapsTo hr) e).2
  -- the time along the arc
  set θ : ℝ → ℝ := fun x => invFunOn (q k) (Ioo 0 1) (γ x)
  have hθI : MapsTo θ (Ioo a b) (Ioo 0 1) := fun x hx => invFunOn_mem (hmem x hx)
  have hθe : ∀ x ∈ Ioo a b, q k (θ x) = γ x := fun x hx => invFunOn_eq (hmem x hx)
  have hqinv : LeftInvOn (invFunOn (q k) (Ioo 0 1)) (q k) (Ioo 0 1) :=
    InjOn.leftInvOn_invFunOn fun s hs r hr e => hqi s (Ioo_subset_Icc_self hs) r hr e
  have hθc : ContinuousOn θ (Ioo a b) := by
    refine ContinuousOn.comp (g := invFunOn (q k) (Ioo 0 1)) (t := q k '' Ioo 0 1) ?_
      h.continuous.continuousOn hmem
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨q k '' (Icc 0 1 ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        ((hq k).mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, s, hs, rfl⟩
      rw [mem_preimage, hqinv hs] at hy
      exact ⟨⟨s, ⟨Ioo_subset_Icc_self hs, hy⟩, rfl⟩, s, hs, rfl⟩
    · rintro ⟨⟨s, ⟨hs, hC'⟩, e⟩, r, hr, rfl⟩
      obtain rfl := hqi s hs r hr e
      exact ⟨by rwa [mem_preimage, hqinv hr], s, hr, rfl⟩
  have hθi : InjOn θ (Ioo a b) := fun x hx y hy e =>
    h.injOn_Ico hb1 (Ioo_subset_Ico_self hx) (Ioo_subset_Ico_self hy)
      (by rw [← hθe x hx, e, hθe y hy])
  -- its limits are the two ends
  have hfil : ∀ (p : ℝ) (F : Filter ℝ), γ p ∈ T.skeleton → F ≤ 𝓝 p → Ioo a b ∈ F →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in F, θ x ∉ Icc ε (1 - ε) := by
    intro p F hp hF hI ε hε
    have hK : IsClosed (q k '' Icc ε (1 - ε)) := (isCompact_Icc.image_of_continuousOn
      ((hq k).mono (Icc_subset_Icc hε.le (by linarith)))).isClosed
    have hpK : γ p ∉ q k '' Icc ε (1 - ε) := by
      rintro ⟨s, hs, e⟩
      exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left
        (hqI k s ⟨by linarith [hs.1], by linarith [hs.2]⟩) (e ▸ hp)
    filter_upwards [(h.continuous.tendsto p).mono_left hF |>.eventually
      (hK.isOpen_compl.mem_nhds hpK), hI] with x hx hxI hθ
    exact hx ⟨θ x, hθ, hθe x hxI⟩
  have hFa : Ioo a b ∈ 𝓝[>] a := Ioo_mem_nhdsGT hab
  have hFb : Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT hab
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set c := θ ((a + b) / 2)
  have hc := hθI hm
  have to_zero : ∀ (p : ℝ) (F : Filter ℝ), γ p ∈ T.skeleton → F ≤ 𝓝 p → Ioo a b ∈ F →
      (∀ᶠ x in F, θ x ≤ c) → Tendsto θ F (𝓝[Ioo 0 1] 0) := fun p F hp hF hI hle =>
    tendsto_zero_of_eventually_notMem_Icc hc.2 hle (mem_of_superset hI hθI) (hfil p F hp hF hI)
  have to_one : ∀ (p : ℝ) (F : Filter ℝ), γ p ∈ T.skeleton → F ≤ 𝓝 p → Ioo a b ∈ F →
      (∀ᶠ x in F, c ≤ θ x) → Tendsto θ F (𝓝[Ioo 0 1] 1) := by
    intro p F hp hF hI hle
    have h0 : Tendsto (fun x => 1 - θ x) F (𝓝[Ioo 0 1] 0) :=
      tendsto_zero_of_eventually_notMem_Icc (c := 1 - c) (by linarith [hc.1])
        (hle.mono fun x hx => by linarith)
        (mem_of_superset hI fun x hx => ⟨by linarith [(hθI hx).2], by linarith [(hθI hx).1]⟩)
        fun ε hε => (hfil p F hp hF hI ε hε).mono fun x hx hx' =>
          hx ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hI hθI⟩
    have h1 := (tendsto_nhds_of_tendsto_nhdsWithin h0).const_sub 1
    simpa using h1
  obtain ⟨e, hea, heb⟩ : ∃ e : Bool, Tendsto θ (𝓝[>] a) (𝓝[Ioo 0 1] endTime e) ∧
      Tendsto θ (𝓝[<] b) (𝓝[Ioo 0 1] endTime !e) := by
    have hla : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a ((a + b) / 2) := Ioo_mem_nhdsGT hm.1
    have hlb : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo ((a + b) / 2) b := Ioo_mem_nhdsLT hm.2
    rcases hθc.strictMonoOn_of_injOn_Ioo hab hθi with hmono | hanti
    · refine ⟨false, to_zero a _ ha nhdsWithin_le_nhds hFa (hla.mono fun x hx => ?_),
        to_one b _ hb nhdsWithin_le_nhds hFb (hlb.mono fun x hx => ?_)⟩
      · exact (hmono ⟨hx.1, hx.2.trans hm.2⟩ hm hx.2).le
      · exact (hmono hm ⟨hm.1.trans hx.1, hx.2⟩ hx.1).le
    · refine ⟨true, to_one a _ ha nhdsWithin_le_nhds hFa (hla.mono fun x hx => ?_),
        to_zero b _ hb nhdsWithin_le_nhds hFb (hlb.mono fun x hx => ?_)⟩
      · exact (hanti ⟨hx.1, hx.2.trans hm.2⟩ hm hx.2).le
      · exact (hanti hm ⟨hm.1.trans hx.1, hx.2⟩ hx.1).le
  have hend : ∀ (p : ℝ) (F : Filter ℝ), F.NeBot → F ≤ 𝓝 p → Ioo a b ∈ F → ∀ d : Bool,
      Tendsto θ F (𝓝[Ioo 0 1] endTime d) → q k (endTime d) = γ p := by
    intro p F hF hFp hI d hd
    refine tendsto_nhds_unique ?_ ((h.continuous.tendsto p).mono_left hFp)
    exact ((((hq k) _ (endTime_mem d)).mono Ioo_subset_Icc_self).tendsto.comp hd).congr'
      (mem_of_superset hI fun x hx => hθe x hx)
  have hea' := hend a _ inferInstance nhdsWithin_le_nhds hFa e hea
  have heb' := hend b _ inferInstance nhdsWithin_le_nhds hFb (!e) heb
  obtain ⟨l, l', hne, h0, h1⟩ := (hu f k).exists_sides
  set m : Bool → Fin 3 := fun d => bif d then l' else l
  have hmd : ∀ d, u f k (endTime d) ∈ stdTriangleSide (m d) := fun d => by cases d <;> assumption
  have hsec : ∀ (F : Filter ℝ) (d : Bool), Ioo a b ∈ F →
      Tendsto θ F (𝓝[Ioo 0 1] endTime d) →
      ∀ᶠ x in F, γ x ∈ T.face f '' stdTriangleSector (m d) := fun F d hI hd => by
    filter_upwards [hd.eventually ((hu f k).eventually_mem_sector (endTime_mem d) (hmd d)), hI]
      with x hx hxI
    exact ⟨_, hx, hθe x hxI⟩
  refine ⟨f, k, m e, m (!e), e, ⟨hab, rfl, fun e' => ?_, ?_, ?_, fun x hx => ?_,
    hsec _ e hFa hea, hsec _ (!e) hFb heb⟩, Subset.antisymm ?_ ?_, hmd e, hea', hmd (!e), heb'⟩
  · have := congrArg Prod.snd e'
    cases e <;> simp [m] at this
    exacts [hne this, hne this.symm]
  · exact hea' ▸ (T.face_side f _).mapsTo (hmd e)
  · exact heb' ▸ (T.face_side f _).mapsTo (hmd !e)
  · exact hin (mem_image_of_mem _ hx)
  · exact image_subset_iff.2 hmem
  · rintro _ ⟨y, hy, rfl⟩
    have hlt : ∀ (F : Filter ℝ) (d : Bool), F.NeBot → Ioo a b ∈ F →
        Tendsto θ F (𝓝[Ioo 0 1] endTime d) →
        ∃ x ∈ Ioo a b, if d then y < θ x else θ x < y := fun F d hF hI hd => by
      have hev := (tendsto_nhds_of_tendsto_nhdsWithin hd)
      cases d
      · obtain ⟨x, hx, hxI⟩ := ((hev.eventually_lt_const hy.1).and hI).exists
        exact ⟨x, hxI, by simpa using hx⟩
      · obtain ⟨x, hx, hxI⟩ := ((hev.eventually_const_lt hy.2).and hI).exists
        exact ⟨x, hxI, by simpa using hx⟩
    have h1 := hlt _ e inferInstance hFa hea
    have h2 := hlt _ (!e) inferInstance hFb heb
    obtain ⟨x₁, hx₁, hy₁, x₂, hx₂, hy₂⟩ : ∃ x₁ ∈ Ioo a b, θ x₁ < y ∧ ∃ x₂ ∈ Ioo a b, y < θ x₂ := by
      obtain ⟨x, hx, hxy⟩ := h1
      obtain ⟨x', hx', hxy'⟩ := h2
      cases e <;> simp at hxy hxy'
      exacts [⟨x, hx, hxy, x', hx', hxy'⟩, ⟨x', hx', hxy', x, hx, hxy⟩]
    obtain ⟨x, hx, e'⟩ := isPreconnected_Ioo.intermediate_value hx₁ hx₂ hθc ⟨hy₁.le, hy₂.le⟩
    exact ⟨x, hx, by rw [← hθe x hx, e']⟩

/-- At a crossing the loop passes to another side. -/
lemma ne_of_sectors (h : T.IsNormalLoop γ) {b : ℝ} (hb : γ b ∈ T.skeleton)
    {p p' : Fin T.numFaces × Fin 3}
    (hp : ∀ᶠ x in 𝓝[<] b, γ x ∈ T.face p.1 '' stdTriangleSector p.2)
    (hp' : ∀ᶠ x in 𝓝[>] b, γ x ∈ T.face p'.1 '' stdTriangleSector p'.2) : p' ≠ p := by
  rintro rfl
  choose N u hu hd hcov using h.exists_faceArcs
  have hprev : γ (b - 1) ∈ T.skeleton := by rwa [← h.periodic (b - 1), sub_add_cancel]
  -- the crossings before and after
  obtain ⟨a, ⟨⟨haI, has⟩, hab⟩, hamax⟩ :=
    Set.exists_max_image {t | (t ∈ Icc (b - 1) b ∧ γ t ∈ T.skeleton) ∧ t < b} id
      ((h.finite_crossings (b - 1) b).subset fun t ht => ht.1)
      ⟨b - 1, ⟨⟨le_rfl, by linarith⟩, hprev⟩, by linarith⟩
  obtain ⟨c, ⟨⟨hcI, hcs⟩, hbc⟩, hcmin⟩ :=
    Set.exists_min_image {t | (t ∈ Icc b (b + 1) ∧ γ t ∈ T.skeleton) ∧ b < t} id
      ((h.finite_crossings b (b + 1)).subset fun t ht => ht.1)
      ⟨b + 1, ⟨⟨by linarith, le_rfl⟩, h.add_one_mem hb⟩, by linarith⟩
  obtain ⟨f₁, k₁, m₁, m₁', e₁, ht₁, himg₁, -, -, hs₁, hz₁⟩ := h.exists_piece hu hd hcov hab has hb
    fun x hx hxs => not_le.2 hx.1
      (hamax x ⟨⟨⟨haI.1.trans hx.1.le, hx.2.le⟩, hxs⟩, hx.2⟩)
  obtain ⟨f₂, k₂, m₂, m₂', e₂, ht₂, himg₂, hs₂, hz₂, -, -⟩ := h.exists_piece hu hd hcov hbc hb hcs
    fun x hx hxs => not_le.2 hx.2
      (hcmin x ⟨⟨⟨hx.1.le, hx.2.le.trans hcI.2⟩, hxs⟩, hx.1⟩)
  obtain ⟨x, hx, hx'⟩ := (hp.and ht₁.right_sector).exists
  obtain ⟨y, hy, hy'⟩ := (hp'.and ht₂.left_sector).exists
  have hsame := And.intro hx hx'
  have e := (eq_of_mem_sector hx' hx).trans (eq_of_mem_sector hy hy')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  -- one arc, so one set of points
  have hz := (T.face_side f₁ m₁').injOn hs₁ hs₂ (hz₁.trans hz₂.symm)
  obtain rfl : k₁ = k₂ := by
    by_contra hne
    exact (hd f₁ hne).notMem_of_mem_left (mem_image_of_mem _ (endTime_mem _))
      (by rw [hz]; exact mem_image_of_mem _ (endTime_mem _))
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
  obtain ⟨y, hy, hyx⟩ := (himg₁.trans himg₂.symm).subset (mem_image_of_mem γ hx)
  obtain ⟨n, rfl⟩ := h.injective x y hyx.symm
  have hn0 : 0 < (n : ℝ) := by linarith [hx.2, hy.1]
  have hn : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast hn0
    exact_mod_cast this
  by_cases hbc' : a + 1 ≤ b
  · -- a single crossing in each period: the next piece is a translate of this one
    have hba : b = a + 1 := le_antisymm (by linarith [haI.1]) hbc'
    have hto : Tendsto (fun t : ℝ => t + 1) (𝓝[>] a) (𝓝[>] b) := tendsto_nhdsWithin_iff.2
      ⟨((continuous_add_const 1).tendsto' a b hba.symm).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun t (ht : a < t) => show b < t + 1 by linarith⟩
    obtain ⟨t, ht, ht'⟩ := ((hto.eventually hp').and ht₁.left_sector).exists
    rw [h.periodic t] at ht
    exact ht₁.ne ((eq_of_mem_sector ht' ht).trans (eq_of_mem_sector hsame.1 hsame.2))
  · have := hcmin (a + 1) ⟨⟨⟨(not_le.1 hbc').le, by linarith⟩, h.add_one_mem has⟩, not_le.1 hbc'⟩
    simp only [id_eq] at this
    linarith [hx.1, hy.2]

/-- A path through the faces starts in the sector of its first side. -/
lemma _root_.Canon.IdealTriangulation.CrossesAlong.eventually_left_sector
    {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ} {s t : Fin T.numFaces × Fin 3}
    {H : List (Fin T.numFaces × Fin 3)} (hc : T.CrossesAlong γ c a s H e t) :
    ∀ᶠ x in 𝓝[>] a, γ x ∈ T.face s.1 '' stdTriangleSector s.2 := by
  cases hc with
  | last hr => exact hr.left_sector
  | cross hr => exact hr.left_sector

/-- **From one crossing to a later one a normal loop runs through the faces side by side.** -/
theorem exists_crossesAlong (h : T.IsNormalLoop γ) {a e : ℝ} (hae : a < e)
    (ha : γ a ∈ T.skeleton) (he : γ e ∈ T.skeleton) :
    ∃ s H t, T.CrossesAlong γ (fun _ => 1) a s H e t := by
  choose N u hu hd hcov using h.exists_faceArcs
  induction hn : {x | (x ∈ Icc a e ∧ γ x ∈ T.skeleton) ∧ a < x ∧ x < e}.ncard
      using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  set P := {x | (x ∈ Icc a e ∧ γ x ∈ T.skeleton) ∧ a < x ∧ x < e}
  have hPf : P.Finite := (h.finite_crossings a e).subset fun x hx => hx.1
  rcases P.eq_empty_or_nonempty with hP | hP
  · obtain ⟨f, k, m, m', d, hr, -⟩ := h.exists_piece hu hd hcov hae ha he fun x hx hxs =>
      (hP.subset ⟨⟨Ioo_subset_Icc_self hx, hxs⟩, hx⟩ : x ∈ (∅ : Set ℝ))
    exact ⟨_, [], _, .last hr Nat.one_pos⟩
  obtain ⟨b, ⟨⟨-, hbs⟩, hab, hbe⟩, hbmin⟩ := Set.exists_min_image P id hPf hP
  obtain ⟨f, k, m, m', d, hr, -⟩ := h.exists_piece hu hd hcov hab ha hbs fun x hx hxs =>
    not_le.2 hx.2 (hbmin x ⟨⟨⟨hx.1.le, (hx.2.trans hbe).le⟩, hxs⟩, hx.1, hx.2.trans hbe⟩)
  have hsub : {x | (x ∈ Icc b e ∧ γ x ∈ T.skeleton) ∧ b < x ∧ x < e} ⊂ P :=
    ⟨fun x hx => ⟨⟨⟨hab.le.trans hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, hab.trans hx.2.1, hx.2.2⟩,
      fun hrev => lt_irrefl b (hrev ⟨⟨⟨hab.le, hbe.le⟩, hbs⟩, hab, hbe⟩).2.1⟩
  obtain ⟨s', H, t, hc⟩ := ih _ (hn ▸ ncard_lt_ncard hsub hPf) hbe hbs rfl
  refine ⟨_, _, t, .cross hr Nat.one_pos (by_contra fun hne => ?_) ?_ hc⟩
  · exact (T.edge_disjoint hne).notMem_of_mem_left hc.ends_mem.1 hr.right_mem
  · exact h.ne_of_sectors hbs hr.right_sector hc.eventually_left_sector

/-- In one period a normal loop meets an edge once at each of their common points. -/
lemma ncard_period (h : T.IsNormalLoop γ) (a : ℝ) (i : Fin T.numEdges) :
    {x | x ∈ Ico a (a + 1) ∧ γ x ∈ (T.edge i).inner}.ncard =
      (range γ ∩ (T.edge i).inner).ncard := by
  rw [← ((h.injOn_Ico le_rfl).mono fun x hx => hx.1 :
    InjOn γ {x | x ∈ Ico a (a + 1) ∧ γ x ∈ (T.edge i).inner}).ncard_image]
  congr 1
  refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨mem_range_self x, hx.2⟩) ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  refine ⟨a + Int.fract (x - a), ⟨⟨by linarith [Int.fract_nonneg (x - a)],
    by linarith [Int.fract_lt_one (x - a)]⟩, ?_⟩, ?_⟩ <;>
    rw [show a + Int.fract (x - a) = x - (⌊x - a⌋ : ℤ) * (1 : ℝ) by
      rw [Int.fract]; ring, h.periodic.sub_int_mul_eq]
  exact hx

/-- In `n` periods it meets an edge `n` times as often. -/
lemma ncard_periods (h : T.IsNormalLoop γ) (a : ℝ) (i : Fin T.numEdges) (n : ℕ) :
    {x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner}.ncard =
      n * (range γ ∩ (T.edge i).inner).ncard := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfin : ∀ b c : ℝ, {x | x ∈ Ico b c ∧ γ x ∈ (T.edge i).inner}.Finite := fun b c =>
      (h.finite_crossings b c).subset fun x hx =>
        ⟨Ico_subset_Icc_self hx.1, .inr (mem_iUnion.2 ⟨i, hx.2⟩)⟩
    rw [show {x | x ∈ Ico a (a + ((n + 1 : ℕ) : ℝ)) ∧ γ x ∈ (T.edge i).inner} =
        {x | x ∈ Ico a (a + n) ∧ γ x ∈ (T.edge i).inner} ∪
          {x | x ∈ Ico (a + n) (a + n + 1) ∧ γ x ∈ (T.edge i).inner} by
      ext x
      simp only [Nat.cast_succ, mem_ofPred_eq, mem_union, ← or_and_right, mem_Ico]
      refine and_congr_left fun _ => ?_
      constructor
      · rintro ⟨h₁, h₂⟩
        rcases lt_or_ge x (a + n) with h₃ | h₃
        exacts [.inl ⟨h₁, h₃⟩, .inr ⟨h₃, by linarith⟩]
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        exacts [⟨h₁, by linarith⟩, ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩],
      ncard_union_eq (disjoint_left.2 fun x hx hx' => by linarith [hx.1.2, hx'.1.1])
        (hfin _ _) (hfin _ _), ih, h.ncard_period]
    ring

end IsNormalLoop

end IdealTriangulation

end Canon

end
