/-
A system of tetrahedra cut along some of its faces.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Mathlib.Topology.ExtendFrom
import Mathlib.Analysis.Convex.Topology

/-!
# Cutting a system along faces

A continuous map onto the space of a system with finite fibres, one point over every open
tetrahedron, lifts every tetrahedron: near a point of the boundary the inside of a tetrahedron is
connected, so its lift has only one limit there.  The lifts make a system upstairs in which the
glued faces that have come apart are free.

## Main definitions

* `FieldTheoryResults.Orbifold.cutMate`: the faces that stay glued.
* `FieldTheoryResults.Orbifold.cutSet`: the free faces.
* `FieldTheoryResults.Orbifold.cutSystem`: the system upstairs.

## Main results

* `FieldTheoryResults.Orbifold.exists_lift_of_dense`: maps lift through maps with finite fibres.
* `FieldTheoryResults.Orbifold.exists_cellLift`: the tetrahedra lift.
-/

open Set Function Filter Topology
open DefectTQFT

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The coordinates of a point of a face. -/
private theorem stdSimplex.map_succAbove_apply (j : Fin 4) (q : stdSimplex ℝ (Fin 3))
    (l : Fin 3) : stdSimplex.map j.succAbove q (j.succAbove l) = q l := by
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- The coordinate opposite to a face vanishes on it. -/
private theorem stdSimplex.map_succAbove_apply_self (j : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map j.succAbove q j = 0 := by
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.succAbove_ne]

/-- A point with a zero coordinate is on the opposite face. -/
private theorem stdSimplex.exists_map_succAbove_eq (j : Fin 4) (y : stdSimplex ℝ (Fin 4))
    (hj : y j = 0) : ∃ q : stdSimplex ℝ (Fin 3), stdSimplex.map j.succAbove q = y := by
  refine ⟨⟨fun l => y (j.succAbove l), fun l => y.2.1 _, ?_⟩, ?_⟩
  · have h : y j + ∑ l : Fin 3, y (j.succAbove l) = 1 :=
      (Fin.sum_univ_succAbove (fun i => y i) j).symm.trans (stdSimplex.sum_eq_one y)
    rw [hj, zero_add] at h
    exact h
  · refine stdSimplex.ext (funext fun i => ?_)
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
    · exact (stdSimplex.map_succAbove_apply_self _ _).trans hj.symm
    · exact stdSimplex.map_succAbove_apply j _ m

/-- The points of the inside of the tetrahedron. -/
def openSimplex : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∀ i, 0 < y i}

/-- The inside of the tetrahedron is dense. -/
theorem dense_openSimplex : Dense openSimplex := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min (ε / 2) 1
  have hs : 0 < s := lt_min (half_pos hε) one_pos
  have hs1 : s ≤ 1 := min_le_right _ _
  refine ⟨⟨fun i => (1 - s) * y i + s / 4, fun i =>
    add_nonneg (mul_nonneg (by linarith) (y.2.1 i)) (by positivity), ?_⟩, fun i => ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, stdSimplex.sum_eq_one y]
    simp
    ring
  · show 0 < (1 - s) * y i + s / 4
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (y.2.1 i)) (by positivity)
  · rw [Subtype.dist_eq]
    refine ((dist_pi_le_iff hs.le).2 fun i => ?_).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
    show dist (y i) ((1 - s) * y i + s / 4) ≤ s
    rw [Real.dist_eq, abs_le]
    have h0 : 0 ≤ y i := stdSimplex.zero_le y i
    have h1 : y i ≤ 1 := stdSimplex.le_one y i
    constructor <;> nlinarith [mul_nonneg hs.le h0, mul_le_mul_of_nonneg_left h1 hs.le]

/-- Near every point the inside of the tetrahedron is connected. -/
theorem exists_nhds_preconnected (y : stdSimplex ℝ (Fin 4)) {V : Set (stdSimplex ℝ (Fin 4))}
    (hV : V ∈ 𝓝 y) : ∃ V' ∈ 𝓝 y, V' ⊆ V ∧ IsPreconnected (V' ∩ openSimplex) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε, hball, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have e : Subtype.val '' (Metric.ball y ε ∩ openSimplex) =
      Metric.ball (y : Fin 4 → ℝ) ε ∩ (stdSimplex ℝ (Fin 4) ∩ {z | ∀ i, 0 < z i}) := by
    ext z
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨Metric.mem_ball.2 (Metric.mem_ball.1 hz), z.2, hz'⟩
    · rintro ⟨hz, hzs, hz'⟩
      exact ⟨⟨z, hzs⟩, ⟨Metric.mem_ball.2 (Metric.mem_ball.1 hz), hz'⟩, rfl⟩
  rw [e]
  refine ((convex_ball _ _).inter ((convex_stdSimplex ℝ _).inter ?_)).isPreconnected
  simp only [ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

/-- **Maps lift through maps with finite fibres**: a map on a dense set that is connected near
every point extends when its image downstairs does. -/
theorem exists_lift_of_dense {S X M : Type*} [TopologicalSpace S] [TopologicalSpace X]
    [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] (c : C(X, M))
    (hfin : ∀ m, (c ⁻¹' {m}).Finite) {D : Set S} (hD : Dense D)
    (hconn : ∀ y, ∀ V ∈ 𝓝 y, ∃ V' ∈ 𝓝 y, V' ⊆ V ∧ IsPreconnected (V' ∩ D)) {g : S → X}
    (hg : ContinuousOn g D) (G : C(S, M)) (hG : ∀ y ∈ D, c (g y) = G y) :
    ∃ ℓ : C(S, X), (∀ y ∈ D, ℓ y = g y) ∧ ∀ y, c (ℓ y) = G y := by
  have key : ∀ y, ∃ x, Tendsto g (𝓝[D] y) (𝓝 x) := fun y => by
    have : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD y)
    obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (Filter.map g (𝓝[D] y))
    refine ⟨x, tendsto_nhds.2 fun N hN hxN => ?_⟩
    obtain ⟨O, hO, hdisj⟩ := (hfin (G y)).t2_separation
    classical
    let O' : X → Set X := fun z => if z = x then O z ∩ N else O z
    have hO' : ∀ z, IsOpen (O' z) ∧ z ∈ O' z := fun z => by
      by_cases h : z = x
      · simp only [O', h, ↓reduceIte]
        exact ⟨(hO x).2.inter hN, (hO x).1, hxN⟩
      · simp only [O', h, ↓reduceIte]
        exact ⟨(hO z).2, (hO z).1⟩
    have hsub : ∀ z, O' z ⊆ O z := fun z => by
      by_cases h : z = x <;> simp [O', h]
    set C := (⋃ z ∈ c ⁻¹' {G y}, O' z)ᶜ
    have hC : IsClosed (c '' C) :=
      ((isOpen_biUnion fun z _ => (hO' z).1).isClosed_compl.isCompact.image c.continuous).isClosed
    have hy : G y ∉ c '' C := fun ⟨z, hz, e⟩ => hz (mem_biUnion (mem_preimage.2 e) (hO' z).2)
    obtain ⟨V, hV, hVV, hVc⟩ :=
      hconn y (G ⁻¹' (c '' C)ᶜ) (G.continuous.continuousAt (hC.isOpen_compl.mem_nhds hy))
    have himg : g '' (V ∩ D) ⊆ ⋃ z ∈ c ⁻¹' {G y}, O' z := by
      rintro _ ⟨s, ⟨hs, hsD⟩, rfl⟩
      by_contra h
      exact hVV hs ⟨g s, h, hG s hsD⟩
    have hxc : c x = G y := by
      have h₁ : ClusterPt (c x) (Filter.map c (Filter.map g (𝓝[D] y))) :=
        hx.map c.continuous.continuousAt tendsto_map
      rw [Filter.map_map] at h₁
      refine eq_of_nhds_neBot (h₁.mono ?_)
      refine Tendsto.congr' ?_ (G.continuous.tendsto y |>.mono_left nhdsWithin_le_nhds)
      exact eventually_nhdsWithin_of_forall fun s hs => (hG s hs).symm
    -- the connected image meets the open set at the cluster point only
    have hone : g '' (V ∩ D) ⊆ O' x := by
      refine IsPreconnected.subset_left_of_subset_union (v := ⋃ z ∈ c ⁻¹' {G y} \ {x}, O' z)
        (hO' x).1 (isOpen_biUnion fun z _ => (hO' z).1) ?_ ?_ ?_
        (hVc.image g (hg.mono inter_subset_right))
      · refine disjoint_iUnion₂_right.2 fun z hz => (hdisj ?_ hz.1 (Ne.symm hz.2)).mono
          (hsub x) (hsub z)
        exact hxc
      · intro w hw
        obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (himg hw)
        by_cases h : z = x
        · exact Or.inl (h ▸ hwz)
        · exact Or.inr (mem_biUnion ⟨hz, h⟩ hwz)
      · obtain ⟨w, hw, hw'⟩ := clusterPt_iff_nonempty.1 hx ((hO' x).1.mem_nhds (hO' x).2)
          (image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin))
        exact ⟨w, hw', hw⟩
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin)
      fun s hs => ?_
    have := hone ⟨s, hs, rfl⟩
    simp only [O', ↓reduceIte] at this
    exact this.2
  have hext : Continuous (extendFrom D g) := continuous_extendFrom hD key
  have heq : ∀ y ∈ D, extendFrom D g y = g y := fun y hy =>
    extendFrom_eq (subset_closure hy) (hg y hy)
  refine ⟨⟨_, hext⟩, heq, fun y => ?_⟩
  refine congrFun (Continuous.ext_on hD (c.continuous.comp hext) G.continuous fun s hs => ?_) y
  show c (extendFrom D g s) = G s
  rw [heq s hs, hG s hs]

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {B : Set M}
  {T : TetraSystem M B} {c : C(X, M)}

/-- **The tetrahedra lift** through a map with finite fibres and one point over every inside
point. -/
theorem exists_cellLift [T2Space X] [CompactSpace X] [T2Space M] (hsurj : Surjective c)
    (hfin : ∀ m, (c ⁻¹' {m}).Finite)
    (hone : ∀ t, ∀ y ∈ openSimplex, ∀ x x', c x = T.cell t y → c x' = T.cell t y → x = x')
    (t : Fin T.card) : ∃ ℓ : C(stdSimplex ℝ (Fin 4), X), ∀ y, c (ℓ y) = T.cell t y := by
  let g : stdSimplex ℝ (Fin 4) → X := fun y => (hsurj (T.cell t y)).choose
  have hgc : ∀ y, c (g y) = T.cell t y := fun y => (hsurj (T.cell t y)).choose_spec
  have hg : ContinuousOn g openSimplex := fun y hy => by
    refine tendsto_nhds_of_unique_mapClusterPt fun x hx => ?_
    refine hone t y hy x _ ?_ (hgc y)
    have h₁ := hx.continuousAt_comp c.continuous.continuousAt
    rw [show c ∘ g = T.cell t from funext hgc] at h₁
    exact eq_of_nhds_neBot (ClusterPt.mono h₁
      ((T.cell t).continuous.tendsto y |>.mono_left nhdsWithin_le_nhds))
  obtain ⟨ℓ, -, hℓ⟩ := exists_lift_of_dense c hfin dense_openSimplex
    (fun y _ hV => exists_nhds_preconnected y hV) hg (T.cell t) fun y _ => hgc y
  exact ⟨ℓ, hℓ⟩

variable (T)

open scoped Classical in
/-- The face glued to a face upstairs: that downstairs, unless the two have come apart. -/
def cutMate (ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)) (a : Fin T.card × Fin 4) :
    Option (Fin T.card × Fin 4) :=
  (T.mate a).filter fun b => decide (∀ q : stdSimplex ℝ (Fin 3),
    ℓ a.1 (stdSimplex.map a.2.succAbove q) = ℓ b.1 (stdSimplex.map b.2.succAbove q))

/-- The free faces upstairs. -/
def cutSet (ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)) : Set X :=
  ⋃ (a) (_ : cutMate T ℓ a = none),
    range fun q : stdSimplex ℝ (Fin 3) => ℓ a.1 (stdSimplex.map a.2.succAbove q)

variable {T}

/-- Two faces glued upstairs are glued downstairs and agree. -/
theorem cutMate_eq_some_iff {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)}
    {a b : Fin T.card × Fin 4} :
    cutMate T ℓ a = some b ↔ T.mate a = some b ∧ ∀ q : stdSimplex ℝ (Fin 3),
      ℓ a.1 (stdSimplex.map a.2.succAbove q) = ℓ b.1 (stdSimplex.map b.2.succAbove q) := by
  simp [cutMate, Option.filter_eq_some_iff]

/-- A point with one zero coordinate at most is an open point of that face. -/
theorem exists_open_point {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) {j : Fin 4} (hj : y j = 0) :
    ∃ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) ∧ stdSimplex.map j.succAbove q = y := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j y hj
  refine ⟨q, fun l => lt_of_le_of_ne (q.2.1 l) fun e => ?_, rfl⟩
  exact Fin.succAbove_ne j l (Finset.card_le_one.1 hy _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (stdSimplex.map_succAbove_apply j q l).trans e.symm⟩) _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))

variable {ℓ : Fin T.card → C(stdSimplex ℝ (Fin 4), X)} (hℓ : ∀ t y, c (ℓ t y) = T.cell t y)
  (hagree : ∀ a b, T.mate a = some b → (∀ q : stdSimplex ℝ (Fin 3),
      ℓ a.1 (stdSimplex.map a.2.succAbove q) = ℓ b.1 (stdSimplex.map b.2.succAbove q)) ∨
    ∀ q : stdSimplex ℝ (Fin 3), (∀ l, 0 < q l) →
      ℓ a.1 (stdSimplex.map a.2.succAbove q) ≠ ℓ b.1 (stdSimplex.map b.2.succAbove q))
include hℓ hagree

/-- Open points upstairs are identified by the faces that stay glued only. -/
theorem cut_injective (t t' : Fin T.card) (y y' : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) (e : ℓ t y = ℓ t' y') :
    (t = t' ∧ y = y') ∨ ∃ j j', cutMate T ℓ (t, j) = some (t', j') ∧ y j = 0 ∧ y' j' = 0 ∧
      ∀ i, y (j.succAbove i) = y' (j'.succAbove i) := by
  have e' : T.cell t y = T.cell t' y' := by rw [← hℓ, ← hℓ, e]
  refine (T.cell_injective t t' y y' hy e').imp_right ?_
  rintro ⟨j, j', hm, hj, hj', hi⟩
  refine ⟨j, j', cutMate_eq_some_iff.2 ⟨hm, ?_⟩, hj, hj', hi⟩
  refine (hagree _ _ hm).resolve_right fun hne => ?_
  obtain ⟨q, hq, rfl⟩ := exists_open_point hy hj
  refine hne q hq (e.trans (congrArg (ℓ t') (stdSimplex.ext (funext fun i => ?_))))
  rcases Fin.eq_self_or_eq_succAbove j' i with rfl | ⟨m, rfl⟩
  · exact hj'.trans (stdSimplex.map_succAbove_apply_self i q).symm
  · exact (hi m).symm.trans ((stdSimplex.map_succAbove_apply j q m).trans
      (stdSimplex.map_succAbove_apply j' q m).symm)

/-- **The system upstairs**, with free faces where the glued faces have come apart. -/
def cutSystem (hcover : ∀ x, ∃ t y, ℓ t y = x) : TetraSystem X (cutSet T ℓ) where
  card := T.card
  cell := ℓ
  positive := T.positive
  mate := cutMate T ℓ
  mate_symm a b h := by
    obtain ⟨hm, hq⟩ := cutMate_eq_some_iff.1 h
    exact cutMate_eq_some_iff.2 ⟨T.mate_symm a b hm, fun q => (hq q).symm⟩
  mate_ne a h := T.mate_ne a (cutMate_eq_some_iff.1 h).1
  cell_face a b h := (cutMate_eq_some_iff.1 h).2
  direction a b h := T.direction a b (cutMate_eq_some_iff.1 h).1
  cell_injective := cut_injective hℓ hagree
  cell_surjective := hcover
  mem_boundary t y hy := by
    refine ⟨fun hb => ?_, fun ⟨j, hj, hm⟩ => ?_⟩
    · obtain ⟨a, ha, q, e⟩ : ∃ a, cutMate T ℓ a = none ∧ ∃ q : stdSimplex ℝ (Fin 3),
          ℓ a.1 (stdSimplex.map a.2.succAbove q) = ℓ t y := by
        simpa [cutSet] using hb
      rcases cut_injective hℓ hagree t a.1 y _ hy e.symm with
        ⟨rfl, rfl⟩ | ⟨j, j', hm, hj, hj', hi⟩
      · exact ⟨a.2, stdSimplex.map_succAbove_apply_self _ q, ha⟩
      · obtain ⟨r, hr, rfl⟩ := exists_open_point hy hj
        obtain rfl : a.2 = j' := by
          by_contra hne
          obtain ⟨m, hm'⟩ := Fin.exists_succAbove_eq hne
          have h₁ := hi m
          rw [hm'] at h₁
          exact (hr m).ne' ((stdSimplex.map_succAbove_apply j r m).symm.trans
            (h₁.trans (stdSimplex.map_succAbove_apply_self a.2 q)))
        obtain ⟨hm₁, hm₂⟩ := cutMate_eq_some_iff.1 hm
        have h : cutMate T ℓ (a.1, a.2) = some (t, j) :=
          cutMate_eq_some_iff.2 ⟨T.mate_symm _ _ hm₁, fun q => (hm₂ q).symm⟩
        rw [Prod.mk.eta, ha] at h
        exact absurd h (Option.some_ne_none _).symm
    · obtain ⟨q, -, rfl⟩ := exists_open_point hy hj
      exact mem_iUnion₂.2 ⟨(t, j), hm, q, rfl⟩

end FieldTheoryResults.Orbifold

end
