/-
A surface that can be pushed off itself is two-sided.
-/
import Canon.Bridge.Proofs.Manifold3.Sides.TwoSided
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Manifold3.TubularBoundary
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UrysohnsLemma

/-!
# Surfaces pushed off themselves

If the inclusion of a compact properly embedded surface is the end of a homotopy whose earlier
levels miss the surface, the homotopy points to one side at every point, so the surface is
two-sided.  In particular the boundary of a tubular neighbourhood of a surface is two-sided, with
a bicollar that respects the boundary of the manifold.

## Main results

* `Canon.SurfaceSide.exists_height_of_coherent`
* `Canon.SurfaceSide.isTwoSided_of_pushOff`
* `Manifold3.IsTubularBoundary.isTwoSided_other`
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace Canon.SurfaceSide

variable {M : Type*} [TopologicalSpace M]

/-- Coherently directed charts of a compact surface glue to a height. -/
theorem exists_height_of_coherent (hM : IsTopologicalManifoldWithBoundary 3 M) {S : Set M}
    (hS : IsCompact S) (c : S → OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ))
    (hc : ∀ s : S, (s : M) ∈ (c s).source)
    (hcS : ∀ (s : S), ∀ x ∈ (c s).source, x ∈ S ↔ (c s x).2 = 0)
    (hco : ∀ p q s : S, (s : M) ∈ (c p).source → (s : M) ∈ (c q).source →
      ∀ᶠ x in 𝓝 (s : M), (0 < (c p x).2 ↔ 0 < (c q x).2)) :
    ∃ (N : Set M) (f : M → ℝ), IsOpen N ∧ S ⊆ N ∧ Continuous f ∧ (∀ x ∈ N, f x = 0 ↔ x ∈ S) ∧
      ∀ s ∈ S, ∃ d : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
        s ∈ d.source ∧ d.source ⊆ N ∧ ∀ x ∈ d.source,
          (0 ≤ f x ↔ 0 ≤ (d x).2) ∧ (f x ≤ 0 ↔ (d x).2 ≤ 0) := by
  classical
  have := hM.t2Space
  have := hM.locallyCompactSpace
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun s => (c s).source) (fun s => (c s).open_source)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hc _⟩
  obtain ⟨g, hgs, hgsum, hg01, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i : Fin t.card ↦ (c (t.equivFin.symm i : S)).source)
    (fun i ↦ (c _).open_source) hS (ht.trans fun x hx ↦ by
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩)
  set cc : Fin t.card → S := fun i => (t.equivFin.symm i : S)
  let f : M → ℝ := fun x => ∑ i, g i x * (c (cc i) x).2
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (g i)
    · exact (g i).continuous.continuousAt.mul ((continuous_snd.comp_continuousOn
        (c (cc i)).continuousOn).continuousAt ((c (cc i)).open_source.mem_nhds (hgs i hx)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  let Good : S → M → Prop := fun s x => x ∈ (c s).source ∧ (0 < ∑ i, g i x) ∧
    ∀ i, g i x ≠ 0 → x ∈ (c (cc i)).source ∧ (0 < (c (cc i) x).2 ↔ 0 < (c s x).2)
  have hgood : ∀ s : S, ∀ᶠ x in 𝓝 (s : M), Good s x := fun s => by
    refine ((c s).open_source.eventually_mem (hc s)).and (Eventually.and ?_ (eventually_all.2
      fun i => ?_))
    · refine (continuous_finsetSum _ fun i _ =>
        (g i).continuous).continuousAt.eventually_const_lt ?_
      have := hgsum s.2
      simp only [Finset.sum_apply, Pi.one_apply] at this
      show 0 < ∑ i, g i (s : M)
      rw [this]
      exact one_pos
    · by_cases hs : (s : M) ∈ tsupport (g i)
      · filter_upwards [(c (cc i)).open_source.eventually_mem (hgs i hs),
          hco (cc i) s s (hgs i hs) (hc s)] with x hx hx' _ using ⟨hx, hx'⟩
      · filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem hs] with x hx hx'
        exact absurd (image_eq_zero_of_notMem_tsupport hx) hx'
  choose O hO hOo hsO using fun s => eventually_nhds_iff.1 (hgood s)
  have hsign : ∀ (s : S), ∀ x ∈ O s, (0 < f x ↔ 0 < (c s x).2) ∧
      (f x < 0 ↔ (c s x).2 < 0) := by
    intro s x hx
    obtain ⟨hxs, hsum, hact⟩ := hO s x hx
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
    have hzero : ∀ i, g i x ≠ 0 → ((c (cc i) x).2 = 0 ↔ (c s x).2 = 0) := fun i hi =>
      ((hcS _ x (hact i hi).1).symm.trans (hcS s x hxs))
    rcases lt_trichotomy (c s x).2 0 with h | h | h
    · have hneg : ∀ i, g i x * (c (cc i) x).2 ≤ 0 ∧ (g i x ≠ 0 → g i x * (c (cc i) x).2 < 0) :=
        fun i => by
          by_cases hi : g i x = 0
          · simp [hi]
          · have hpos : 0 < g i x := lt_of_le_of_ne (hg01 i x).1 (Ne.symm hi)
            have : (c (cc i) x).2 < 0 := lt_of_le_of_ne
              (not_lt.1 fun hh => absurd ((hact i hi).2.1 hh) h.not_gt)
              fun hh => h.ne ((hzero i hi).1 hh)
            exact ⟨(mul_neg_of_pos_of_neg hpos this).le, fun _ => mul_neg_of_pos_of_neg hpos this⟩
      have hf' : f x < 0 := Finset.sum_neg' (fun i _ => (hneg i).1)
        ⟨j, Finset.mem_univ _, (hneg j).2 hj⟩
      exact ⟨iff_of_false hf'.not_gt h.not_gt, iff_of_true hf' h⟩
    · have hf' : f x = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hi : g i x = 0
        · simp [hi]
        · rw [(hzero i hi).2 h, mul_zero]
      exact ⟨by rw [hf', h], by rw [hf', h]⟩
    · have hpos' : ∀ i, 0 ≤ g i x * (c (cc i) x).2 ∧ (g i x ≠ 0 → 0 < g i x * (c (cc i) x).2) :=
        fun i => by
          by_cases hi : g i x = 0
          · simp [hi]
          · have hpos : 0 < g i x := lt_of_le_of_ne (hg01 i x).1 (Ne.symm hi)
            exact ⟨(mul_pos hpos ((hact i hi).2.2 h)).le, fun _ => mul_pos hpos ((hact i hi).2.2 h)⟩
      have hf' : 0 < f x := Finset.sum_pos' (fun i _ => (hpos' i).1)
        ⟨j, Finset.mem_univ _, (hpos' j).2 hj⟩
      exact ⟨iff_of_true hf' h, iff_of_false hf'.not_gt h.not_gt⟩
  refine ⟨⋃ s, O s, f, isOpen_iUnion hOo, fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hsO _⟩, hf,
    fun x hx => ?_, fun s hs => ⟨(c ⟨s, hs⟩).restrOpen (O ⟨s, hs⟩) (hOo _),
      ⟨hc ⟨s, hs⟩, hsO ⟨s, hs⟩⟩, fun x hx => mem_iUnion.2 ⟨_, hx.2⟩, fun x hx => ?_⟩⟩
  · obtain ⟨s, hxs⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := hsign s x hxs
    rw [hcS s x (hO s x hxs).1]
    constructor <;> intro h
    · exact le_antisymm (not_lt.1 fun hh => (h1.2 hh).ne' h) (not_lt.1 fun hh => (h2.2 hh).ne h)
    · exact le_antisymm (not_lt.1 fun hh => (h1.1 hh).ne' h) (not_lt.1 fun hh => (h2.1 hh).ne h)
  · obtain ⟨h1, h2⟩ := hsign ⟨s, hs⟩ x hx.2
    constructor
    · rw [← not_lt, ← not_lt]; exact not_congr h2
    · rw [← not_lt, ← not_lt]; exact not_congr h1

/-- A small box of a chart `H² × ℝ` about a point of the middle level: its two halves and the
interior part of its middle level are connected, and the latter is not empty. -/
theorem exists_box (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) {s : M} {W : Set M}
    (hs : s ∈ c.source) (hs0 : (c s).2 = 0) (hW : IsOpen W) (hsW : s ∈ W) :
    ∃ V : Set M, IsOpen V ∧ s ∈ V ∧ V ⊆ c.source ∩ W ∧
      IsPreconnected {x | x ∈ V ∧ 0 < (c x).2} ∧ IsPreconnected {x | x ∈ V ∧ (c x).2 < 0} ∧
      IsPreconnected {x | x ∈ V ∧ (c x).2 = 0 ∧ 0 < (c x).1.1 0} ∧
      {x | x ∈ V ∧ (c x).2 = 0 ∧ 0 < (c x).1.1 0}.Nonempty := by
  obtain ⟨U, J, hU, hJ, hyU, hJ0, hUJ⟩ := isOpen_prod_iff.1
    (c.isOpen_inter_preimage_symm hW) (c s).1 (0 : ℝ) (by
      rw [← hs0]
      exact ⟨c.map_source hs, by rwa [mem_preimage, c.left_inv hs]⟩)
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU' _ hyU
  obtain ⟨δ, hδ, hδJ⟩ := Metric.isOpen_iff.1 hJ _ hJ0
  set B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' Metric.ball (c s).1.1 r
  set R : Set (EuclideanHalfSpace 2 × ℝ) := B ×ˢ Ioo (-δ) δ
  have hR : R ⊆ c.target ∩ c.symm ⁻¹' W := fun p hp => hUJ ⟨hrU hp.1, hδJ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.2 hp.2)⟩
  have himg : ∀ A : Set (EuclideanHalfSpace 2 × ℝ), A ⊆ R → IsPreconnected A →
      IsPreconnected (c.symm '' A) := fun A hA hA' =>
    hA'.image _ (c.continuousOn_symm.mono fun p hp => (hR (hA hp)).1)
  have hset : ∀ P : EuclideanHalfSpace 2 × ℝ → Prop,
      {x | x ∈ c.source ∩ c ⁻¹' R ∧ P (c x)} = c.symm '' {p | p ∈ R ∧ P p} := fun P => by
    ext x
    constructor
    · rintro ⟨⟨hx, hxR⟩, hP⟩
      exact ⟨c x, ⟨hxR, hP⟩, c.left_inv hx⟩
    · rintro ⟨p, ⟨hp, hP⟩, rfl⟩
      refine ⟨⟨c.map_target (hR hp).1, ?_⟩, ?_⟩
      · rw [mem_preimage, c.right_inv (hR hp).1]; exact hp
      · rw [c.right_inv (hR hp).1]; exact hP
  have hval : IsInducing (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
  have hB : IsPreconnected B := by
    rw [← hval.isPreconnected_image, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype]
    exact ((convex_ball _ _).inter (convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 2) =>
      v 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected
  have hB' : IsPreconnected {y | y ∈ B ∧ 0 < y.1 0} := by
    rw [← hval.isPreconnected_image]
    convert ((convex_ball (c s).1.1 r).inter (convex_halfSpace_gt
      (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        0)).isPreconnected using 1
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · rintro ⟨hv, hv'⟩; exact ⟨⟨v, le_of_lt hv'⟩, ⟨hv, hv'⟩, rfl⟩
  refine ⟨c.source ∩ c ⁻¹' R, c.isOpen_inter_preimage ((Metric.isOpen_ball.preimage
      continuous_subtype_val).prod isOpen_Ioo),
    ⟨hs, Metric.mem_ball_self hr, by rw [hs0]; exact ⟨neg_lt_zero.2 hδ, hδ⟩⟩,
    fun x hx => ⟨hx.1, by have := (hR hx.2).2; rwa [mem_preimage, c.left_inv hx.1] at this⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hset fun p => 0 < p.2]
    refine himg _ (fun p hp => hp.1) ?_
    have : {p | p ∈ R ∧ 0 < p.2} = B ×ˢ Ioo 0 δ := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, by linarith [h.2.1], h.2.2⟩, h.2.1⟩⟩
    rw [this]
    exact hB.prod isPreconnected_Ioo
  · rw [hset fun p => p.2 < 0]
    refine himg _ (fun p hp => hp.1) ?_
    have : {p | p ∈ R ∧ p.2 < 0} = B ×ˢ Ioo (-δ) 0 := by
      ext p
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, by linarith [h.2.2]⟩, h.2.2⟩⟩
    rw [this]
    exact hB.prod isPreconnected_Ioo
  · rw [hset fun p => p.2 = 0 ∧ 0 < p.1.1 0]
    refine himg _ (fun p hp => hp.1) ?_
    have : {p | p ∈ R ∧ p.2 = 0 ∧ 0 < p.1.1 0} = {y | y ∈ B ∧ 0 < y.1 0} ×ˢ {(0 : ℝ)} := by
      ext p
      exact ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.2.1⟩, fun h => ⟨⟨h.1.1, by
        rw [show p.2 = 0 from h.2]; exact ⟨neg_lt_zero.2 hδ, hδ⟩⟩, h.2, h.1.2⟩⟩
    rw [this]
    exact hB'.prod isPreconnected_singleton
  · let v : EuclideanSpace ℝ (Fin 2) := (c s).1.1 + EuclideanSpace.single 0 (r / 2)
    have hv0 : 0 < v 0 := by
      simp [v]
      linarith [(c s).1.2]
    let p : EuclideanHalfSpace 2 × ℝ := (⟨v, hv0.le⟩, 0)
    have hp : p ∈ R := ⟨by
      show v ∈ Metric.ball _ r
      simp [v, abs_of_pos hr]
      linarith, neg_lt_zero.2 hδ, hδ⟩
    refine ⟨c.symm p, ⟨c.map_target (hR hp).1, ?_⟩, ?_⟩
    · rw [mem_preimage, c.right_inv (hR hp).1]; exact hp
    · rw [c.right_inv (hR hp).1]; exact ⟨rfl, hv0⟩

variable {D : Set M} {h : D × I → M}

/-- The homotopy arrives at `x` from the positive side of the chart. -/
def ArrivesFrom (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) (h : D × I → M) (e : ℝ)
    (x : D) : Prop :=
  ∀ᶠ t in 𝓝[<] (1 : I), h (x, t) ∈ c.source ∧ 0 < e * (c (h (x, t))).2

/-- The approaching side is locally constant along the surface, and it is one of the two. -/
theorem eventually_arrivesFrom (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ))
    (hcD : ∀ y ∈ c.source, y ∈ D ↔ (c y).2 = 0) (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x)
    (hoff : ∀ x t, t ≠ 1 → h (x, t) ∉ D) (x : D) (hx : (x : M) ∈ c.source) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ᶠ y in 𝓝 x, ArrivesFrom c h e y := by
  obtain ⟨W, T, hW, hT, hxW, h1T, hWT⟩ := isOpen_prod_iff.1 (c.open_source.preimage hh) x 1
    (by rw [mem_preimage, h1]; exact hx)
  obtain ⟨a, ha, haT⟩ := exists_Ioc_subset_of_mem_nhds (hT.mem_nhds h1T) ⟨0, zero_lt_one⟩
  obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ : I, a < t₀ ∧ t₀ < 1 := exists_between ha
  let H : D → I → ℝ := fun y t => (c (h (y, t))).2
  have hne : ∀ y ∈ W, ∀ t ∈ Ioo a (1 : I), H y t ≠ 0 := fun y hy t ht h0 =>
    hoff y t ht.2.ne ((hcD _ (hWT ⟨hy, haT ⟨ht.1, ht.2.le⟩⟩)).2 h0)
  have hcont : ContinuousOn (fun p : D × I => H p.1 p.2) (W ×ˢ Ioc a 1) :=
    continuous_snd.comp_continuousOn (c.continuousOn.comp hh.continuousOn fun p hp =>
      hWT ⟨hp.1, haT hp.2⟩)
  obtain ⟨e, he, he0⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * H x t₀ := by
    rcases lt_or_gt_of_ne (hne x hxW t₀ ⟨ht₀, ht₀'⟩) with h0 | h0
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hcont₀ : ContinuousAt (fun y => e * H y t₀) x :=
    continuousAt_const.mul (ContinuousOn.continuousAt
      (ContinuousOn.comp (f := fun y : D => (y, t₀)) hcont (by fun_prop)
        fun y hy => ⟨hy, ht₀, ht₀'.le⟩) (hW.mem_nhds hxW))
  refine ⟨e, he, ?_⟩
  filter_upwards [hW.mem_nhds hxW, hcont₀.eventually_const_lt he0] with y hy hy0
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  refine ⟨hWT ⟨hy, haT ⟨ht.1, ht.2.le⟩⟩, lt_of_not_ge fun hle => ?_⟩
  have hpre : IsPreconnected ((fun u => e * H y u) '' Ioo a (1 : I)) :=
    isPreconnected_Ioo.image _ (continuousOn_const.mul
      (ContinuousOn.comp (f := fun u : I => (y, u)) hcont (by fun_prop)
        fun u hu => ⟨hy, hu.1, hu.2.le⟩))
  obtain ⟨u, hu, hu0⟩ := hpre.ordConnected.out (mem_image_of_mem _ ht)
    (mem_image_of_mem _ ⟨ht₀, ht₀'⟩) ⟨hle, hy0.le⟩
  rcases mul_eq_zero.1 hu0 with h0 | h0
  · rcases he with rfl | rfl <;> norm_num at h0
  · exact hne y hy u hu h0

/-- The two approaching sides exclude each other. -/
theorem not_arrivesFrom_neg (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ)) {x : D}
    {e : ℝ} (hp : ArrivesFrom c h e x) : ¬ ArrivesFrom c h (-e) x := fun hn => by
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨t, ⟨-, h1⟩, -, h2⟩ := (hp.and hn).exists
  linarith

/-- **A surface pushed off itself is two-sided.** -/
theorem isTwoSided_of_pushOff (hM : IsTopologicalManifoldWithBoundary 3 M) (hD : IsCompact D)
    (hDp : TopManifold.IsProperSubmanifold 3 2 D) (hh : Continuous h) (h1 : ∀ x, h (x, 1) = x)
    (hoff : ∀ x t, t ≠ 1 → h (x, t) ∉ D) : IsTwoSided D := by
  classical
  have := hM.t2Space
  have := hM.secondCountable
  -- at each point a chart into whose positive side the homotopy arrives
  have hchart : ∀ s : D, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      (s : M) ∈ c.source ∧ (∀ y ∈ c.source, y ∈ D ↔ (c y).2 = 0) ∧
        ∀ x : D, (x : M) ∈ c.source → 0 < (c x).1.1 0 → ArrivesFrom c h 1 x := by
    intro s
    obtain ⟨c, hsc, hcD⟩ := hDp.exists_middleLevelChart s.2
    obtain ⟨V, hV, hsV, hVc, -, -, hT, hTne⟩ :=
      exists_box c hsc ((hcD _ hsc).1 s.2) isOpen_univ trivial
    set T : Set D := {x : D | (x : M) ∈ V ∧ 0 < (c (x : M)).1.1 0}
    have hTD : Subtype.val '' T = {y | y ∈ V ∧ (c y).2 = 0 ∧ 0 < (c y).1.1 0} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.1, (hcD _ (hVc hx.1).1).1 x.2, hx.2⟩
      · rintro ⟨hy, h0, hy0⟩
        exact ⟨⟨y, (hcD y (hVc hy).1).2 h0⟩, ⟨hy, hy0⟩, rfl⟩
    have hTc : IsPreconnected T := by rwa [← IsInducing.subtypeVal.isPreconnected_image, hTD]
    obtain ⟨e, he, heT⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ x ∈ T, ArrivesFrom c h e x := by
      have hopen : ∀ e : ℝ, (e = 1 ∨ e = -1) →
          IsOpen {x : D | (x : M) ∈ c.source ∧ ArrivesFrom c h e x} := fun e he => by
        refine isOpen_iff_eventually.2 fun x ⟨hx, hxe⟩ => ?_
        obtain ⟨e', he', hev⟩ := eventually_arrivesFrom c hcD hh h1 hoff x hx
        obtain rfl : e' = e := by
          by_contra hne
          have : e' = -e := by
            rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | norm_num at *
          exact not_arrivesFrom_neg c hxe (this ▸ hev.self_of_nhds)
        exact ((c.open_source.preimage continuous_subtype_val).eventually_mem hx).and hev
      rcases hTc.subset_or_subset (hopen 1 (Or.inl rfl)) (hopen (-1) (Or.inr rfl))
        (disjoint_left.2 fun x hx hx' => not_arrivesFrom_neg c hx.2 hx'.2) (fun x hx => by
          obtain ⟨e, he, hev⟩ := eventually_arrivesFrom c hcD hh h1 hoff x (hVc hx.1).1
          rcases he with rfl | rfl
          exacts [Or.inl ⟨(hVc hx.1).1, hev.self_of_nhds⟩,
            Or.inr ⟨(hVc hx.1).1, hev.self_of_nhds⟩]) with hsub | hsub
      exacts [⟨1, Or.inl rfl, fun x hx => (hsub hx).2⟩, ⟨-1, Or.inr rfl, fun x hx => (hsub hx).2⟩]
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨(c.restrOpen V hV).transHomeomorph
      ((Homeomorph.refl _).prodCongr (Homeomorph.mulLeft₀ e he0)), ⟨hsc, hsV⟩,
      fun y hy => ?_, fun x hx hx0 => ?_⟩
    · show y ∈ D ↔ e * (c y).2 = 0
      rw [mul_eq_zero, or_iff_right he0]
      exact hcD y hy.1
    · filter_upwards [heT x ⟨hx.2, hx0⟩,
        (Continuous.tendsto' (by fun_prop : Continuous fun t : I => h (x, t)) 1 _ (h1 x)).mono_left
          nhdsWithin_le_nhds |>.eventually (hV.eventually_mem hx.2)] with t ht htV
      refine ⟨⟨ht.1, htV⟩, ?_⟩
      show 0 < 1 * (e * (c (h (x, t))).2)
      rw [one_mul]
      exact ht.2
  choose c hc hcD harr using hchart
  obtain ⟨N, f, hN, hDN, hf, hz, hloc⟩ := exists_height_of_coherent hM hD c hc hcD
    fun p q s hp hq => by
      obtain ⟨V, hV, hsV, hVc, hpos, hneg, -, ⟨y, hyV, hy0, hy1⟩⟩ :=
        exists_box (c p) hp ((hcD p _ hp).1 s.2) (c q).open_source hq
      have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
      set x : D := ⟨y, (hcD p y (hVc hyV).1).2 hy0⟩
      have hxq : 0 < (c q y).1.1 0 := by
        have hb := mem_manifoldBoundary_iff_chart (c p) (hVc hyV).1
        rw [mem_manifoldBoundary_iff_chart (c q) (hVc hyV).2] at hb
        exact (c q y).1.2.lt_of_ne fun h0 => hy1.ne' (hb.1 h0.symm)
      obtain ⟨t, ⟨⟨-, htp⟩, -, htq⟩, htV⟩ := (((harr p x (hVc hyV).1 hy1).and
        (harr q x (hVc hyV).2 hxq)).and
          ((Continuous.tendsto' (by fun_prop : Continuous fun t : I => h (x, t)) 1 _
            (h1 x)).mono_left nhdsWithin_le_nhds |>.eventually (hV.eventually_mem hyV))).exists
      rw [one_mul] at htp htq
      have hne : ∀ z ∈ V, (c p z).2 ≠ 0 → (c q z).2 ≠ 0 := fun z hz h0 h0' =>
        h0 ((hcD p z (hVc hz).1).1 ((hcD q z (hVc hz).2).2 h0'))
      have hsame : ∀ A : Set M, IsPreconnected A → A ⊆ V → (∀ z ∈ A, (c p z).2 ≠ 0) →
          (∀ z ∈ A, 0 < (c q z).2) ∨ ∀ z ∈ A, (c q z).2 < 0 := by
        intro A hA hAV hA0
        have himg := hA.image (fun z => (c q z).2) (continuous_snd.comp_continuousOn
          ((c q).continuousOn.mono fun z hz => (hVc (hAV hz)).2))
        rcases himg.subset_or_subset isOpen_Iio isOpen_Ioi
          (disjoint_left.2 fun r (h : r < 0) (h' : 0 < r) => lt_asymm h h')
          (by
            rintro _ ⟨z, hz, rfl⟩
            exact lt_or_gt_of_ne (hne z (hAV hz) (hA0 z hz))) with h | h
        exacts [Or.inr fun z hz => h (mem_image_of_mem _ hz),
          Or.inl fun z hz => h (mem_image_of_mem _ hz)]
      have hP : ∀ z ∈ {z | z ∈ V ∧ 0 < (c p z).2}, 0 < (c q z).2 :=
        (hsame _ hpos (fun z hz => hz.1) fun z hz => hz.2.ne').resolve_right fun hn =>
          (hn _ ⟨htV, htp⟩).not_gt htq
      have hQ : ∀ z ∈ {z | z ∈ V ∧ (c p z).2 < 0}, (c q z).2 < 0 := by
        refine (hsame _ hneg (fun z hz => hz.1) fun z hz => hz.2.ne).resolve_left fun hp' => ?_
        have hmem : ((c q s).1, (0 : ℝ)) ∈ (c q).target ∩ (c q).symm ⁻¹' V := by
          rw [show ((c q s).1, (0 : ℝ)) = c q s from Prod.ext rfl ((hcD q _ hq).1 s.2).symm]
          exact ⟨(c q).map_source hq, by rwa [mem_preimage, (c q).left_inv hq]⟩
        obtain ⟨U, J, -, hJ, hU, hJ0, hUJ⟩ :=
          isOpen_prod_iff.1 ((c q).isOpen_inter_preimage_symm hV) _ _ hmem
        obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ _ hJ0
        have hm := hUJ (show ((c q s).1, -(ε / 2)) ∈ U ×ˢ J from ⟨hU, hεJ (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
          linarith)⟩)
        set z := (c q).symm ((c q s).1, -(ε / 2))
        have hzq : (c q z).2 = -(ε / 2) := by rw [(c q).right_inv hm.1]
        rcases lt_trichotomy (c p z).2 0 with h0 | h0 | h0
        · linarith [hp' z ⟨hm.2, h0⟩]
        · have := (hcD q z (hVc hm.2).2).1 ((hcD p z (hVc hm.2).1).2 h0)
          linarith
        · linarith [hP z ⟨hm.2, h0⟩]
      filter_upwards [hV.eventually_mem hsV] with z hz
      rcases lt_trichotomy (c p z).2 0 with h0 | h0 | h0
      · exact iff_of_false h0.not_gt (hQ z ⟨hz, h0⟩).not_gt
      · exact iff_of_false (by rw [h0]; exact lt_irrefl _)
          (by rw [(hcD q z (hVc hz).2).1 ((hcD p z (hVc hz).1).2 h0)]; exact lt_irrefl _)
      · exact iff_of_true h0 (hP z ⟨hz, h0⟩)
  exact isTwoSided_of_height hM hN hD hDN
    (isProperlyEmbeddedSurface_of_charts hDp.2.1 fun p hp => hDp.exists_middleLevelChart hp)
    hf.continuousOn hz hloc

end Canon.SurfaceSide

namespace Manifold3

/-- In a compact 3-manifold the boundary of a tubular neighbourhood of a surface is two-sided, by a
bicollar that respects the boundary of the manifold. -/
theorem IsTubularBoundary.isTwoSided_other {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {S D : Set M} (hSD : IsTubularBoundary S D)
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hD : TopManifold.IsProperSubmanifold 3 2 D) : Canon.IsTwoSided D := by
  obtain ⟨τ, h, -, -, hh, -, h1, hinj, -, -⟩ := hSD
  refine Canon.SurfaceSide.isTwoSided_of_pushOff hM hD.2.1.isCompact hD hh h1 fun x t ht hxt => ?_
  exact ht ((hinj x ⟨_, hxt⟩ t 1).1 (h1 ⟨_, hxt⟩).symm).1

end Manifold3
