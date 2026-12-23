import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.DiscEmbedding.HandleModel.Cone
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thickened pieces

Finitely many compact pieces with normal coordinates, agreeing where their bases agree and
injective near each common point, make one product neighbourhood of their union: collisions of
thin points happen only near collisions of bases.

## Main results

* `DiscEmbedding.StageEmbedding.exists_collision_radius`: thin collisions come from near ones.
* `DiscEmbedding.StageEmbedding.eventually_eq_of_regular`: regular maps are injective near a point.
* `DiscEmbedding.StageEmbedding.exists_thickened`: the product neighbourhood of the union.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

variable {M : Type*} [TopologicalSpace M]

/-- Two thickened maps collide near their compact cores only in the ways in which they collide near
the points where the cores meet. -/
theorem exists_collision_radius [T2Space M] {P Q : Type*} [PseudoMetricSpace P]
    [PseudoMetricSpace Q] {A A' : Set P} {B B' : Set Q} (hA : IsCompact A) (hB : IsCompact B)
    (hAA : A ⊆ A') (hBB : B ⊆ B') {f : P × ℂ → M} {g : Q × ℂ → M} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (A' ×ˢ closedBall 0 r)) (hg : ContinuousOn g (B' ×ˢ closedBall 0 r))
    {R : (P × ℂ) × Q × ℂ → Prop}
    (hloc : ∀ a ∈ A, ∀ b ∈ B, f (a, 0) = g (b, 0) → ∀ᶠ q in 𝓝 ((a, (0 : ℂ)), (b, (0 : ℂ))),
      q.1.1 ∈ A' → q.2.1 ∈ B' → f q.1 = g q.2 → R q) :
    ∃ κ > 0, κ ≤ r ∧ ∀ q : (P × ℂ) × Q × ℂ, q.1.1 ∈ A' → q.2.1 ∈ B' →
      (∃ a ∈ A, dist q.1.1 a < κ) → (∃ b ∈ B, dist q.2.1 b < κ) → ‖q.1.2‖ < κ → ‖q.2.2‖ < κ →
      f q.1 = g q.2 → R q := by
  set K : Set ((P × ℂ) × Q × ℂ) := (A ×ˢ {0}) ×ˢ (B ×ˢ {0})
  have hK : IsCompact K := (hA.prod isCompact_singleton).prod (hB.prod isCompact_singleton)
  have hin : K ⊆ interior {q | q.1.1 ∈ A' → q.2.1 ∈ B' → f q.1 = g q.2 → R q} := by
    rintro ⟨⟨a, v⟩, ⟨b, w⟩⟩ ⟨⟨ha, hv : v = 0⟩, ⟨hb, hw : w = 0⟩⟩
    subst hv hw
    rw [mem_interior_iff_mem_nhds]
    by_cases he : f (a, 0) = g (b, 0)
    · exact hloc a ha b hb he
    have h1 : ContinuousWithinAt f (A' ×ˢ closedBall 0 r) (a, 0) :=
      hf _ ⟨hAA ha, mem_closedBall_self hr.le⟩
    have h2 : ContinuousWithinAt g (B' ×ˢ closedBall 0 r) (b, 0) :=
      hg _ ⟨hBB hb, mem_closedBall_self hr.le⟩
    obtain ⟨U, V, hU, hV, hfU, hgV, hUV⟩ := t2_separation he
    have e1 := eventually_nhdsWithin_iff.1 (h1.preimage_mem_nhdsWithin (hU.mem_nhds hfU))
    have e2 := eventually_nhdsWithin_iff.1 (h2.preimage_mem_nhdsWithin (hV.mem_nhds hgV))
    have e3 : ∀ᶠ z : P × ℂ in 𝓝 (a, 0), z.2 ∈ closedBall (0 : ℂ) r :=
      continuous_snd.continuousAt.eventually (closedBall_mem_nhds 0 hr)
    have e4 : ∀ᶠ z : Q × ℂ in 𝓝 (b, 0), z.2 ∈ closedBall (0 : ℂ) r :=
      continuous_snd.continuousAt.eventually (closedBall_mem_nhds 0 hr)
    filter_upwards [(e1.and e3).prod_nhds (e2.and e4)] with q ⟨⟨q1, q3⟩, q2, q4⟩ ha' hb' hfg
    exact (disjoint_left.1 hUV (q1 ⟨ha', q3⟩) (hfg ▸ q2 ⟨hb', q4⟩)).elim
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open isOpen_interior hin
  refine ⟨min r (δ / 2), lt_min hr (half_pos hδ), min_le_left _ _,
    fun q ha hb ⟨a, haA, hda⟩ ⟨b, hbB, hdb⟩ hv hw he => interior_subset (hsub ?_) ha hb he⟩
  refine mem_thickening_iff.2 ⟨((a, 0), (b, 0)), ⟨⟨haA, rfl⟩, hbB, rfl⟩, ?_⟩
  simp only [Prod.dist_eq, dist_zero_right, max_lt_iff]
  have := min_le_right r (δ / 2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two continuous readings in a regular map are equal near a point at which they are. -/
theorem eventually_eq_of_regular {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
    [IsManifold J ∞ M] {D : ℂ × ℂ → M} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hD : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ D O) {p : ℂ × ℂ} (hp : p ∈ O)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J D p)) (hi : D p ∈ J.interior M) {X : Type*}
    [TopologicalSpace X] {x₀ : X} {s : Set X} {u v : X → ℂ × ℂ} (hu : ContinuousWithinAt u s x₀)
    (hv : ContinuousWithinAt v s x₀) (hu₀ : u x₀ = p) (hv₀ : v x₀ = p) :
    ∀ᶠ x in 𝓝[s] x₀, D (u x) = D (v x) → u x = v x := by
  obtain ⟨e, he, -, heq⟩ := exists_openPartialHomeomorph hO hD hp hb hi
  filter_upwards [hu.preimage_mem_nhdsWithin (e.open_source.mem_nhds (hu₀ ▸ he)),
    hv.preimage_mem_nhdsWithin (e.open_source.mem_nhds (hv₀ ▸ he))] with x h1 h2 h
  exact e.injOn h1 h2 ((heq h1).trans (h.trans (heq h2).symm))

/-- **Thickened pieces make a product neighbourhood.** -/
theorem exists_thickened [T2Space M] {ι P : Type*} [Finite ι] [PseudoMetricSpace P] [T2Space P]
    {A : ι → Set P} (hA : ∀ i, IsCompact (A i)) {Ψ : ι → P × ℂ → M} {r : ℝ} (hr : 0 < r)
    (hc : ∀ i, ContinuousOn (Ψ i) (A i ×ˢ closedBall 0 r))
    (hseam : ∀ i j, ∀ a ∈ A i, ∀ b ∈ A j, Ψ i (a, 0) = Ψ j (b, 0) →
      ∀ v : ℂ, ‖v‖ ≤ r → Ψ i (a, v) = Ψ j (b, v))
    (hloc : ∀ i j, ∀ a ∈ A i, ∀ b ∈ A j, Ψ i (a, 0) = Ψ j (b, 0) →
      ∀ᶠ q in 𝓝 ((a, (0 : ℂ)), (b, (0 : ℂ))), q.1.1 ∈ A i → q.2.1 ∈ A j → Ψ i q.1 = Ψ j q.2 →
        Ψ i (q.1.1, 0) = Ψ j (q.2.1, 0) ∧ q.1.2 = q.2.2) :
    ∃ (N : M × ℂ → M) (κ : ℝ), 0 < κ ∧ κ ≤ r ∧
      IsCompact (⋃ i, (fun a => Ψ i (a, 0)) '' A i) ∧
      ContinuousOn N ((⋃ i, (fun a => Ψ i (a, 0)) '' A i) ×ˢ closedBall 0 κ) ∧
      InjOn N ((⋃ i, (fun a => Ψ i (a, 0)) '' A i) ×ˢ closedBall 0 κ) ∧
      (∀ x ∈ ⋃ i, (fun a => Ψ i (a, 0)) '' A i, N (x, 0) = x) ∧
      ∀ i, ∀ a ∈ A i, ∀ v : ℂ, ‖v‖ ≤ κ → N (Ψ i (a, 0), v) = Ψ i (a, v) := by
  classical
  have hrad : ∀ ij : ι × ι, ∃ κ > 0, κ ≤ r ∧ ∀ a ∈ A ij.1, ∀ b ∈ A ij.2, ∀ v w : ℂ, ‖v‖ < κ →
      ‖w‖ < κ → Ψ ij.1 (a, v) = Ψ ij.2 (b, w) → Ψ ij.1 (a, 0) = Ψ ij.2 (b, 0) ∧ v = w := by
    rintro ⟨i, j⟩
    obtain ⟨κ, hκ, hκr, h⟩ := exists_collision_radius (hA i) (hA j) Subset.rfl Subset.rfl hr
      (hc i) (hc j)
      (R := fun q => Ψ i (q.1.1, 0) = Ψ j (q.2.1, 0) ∧ q.1.2 = q.2.2) (hloc i j)
    exact ⟨κ, hκ, hκr, fun a ha b hb v w hv hw => h ((a, v), (b, w)) ha hb
      ⟨a, ha, by simpa using hκ⟩ ⟨b, hb, by simpa using hκ⟩ hv hw⟩
  choose k hk hkr hkeq using hrad
  obtain ⟨κ, ⟨hκr, hκk⟩, hκ⟩ := ((((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (eventually_all.2 fun ij => (eventually_lt_nhds (hk ij)).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ∈ Ioi 0)).exists
  let f : ι → P × ℂ → (M × ℂ) × M := fun i z => ((Ψ i (z.1, 0), z.2), Ψ i z)
  have hzero : ∀ i, ContinuousOn (fun a => Ψ i (a, 0)) (A i) := fun i =>
    (hc i).comp (continuousOn_id.prodMk continuousOn_const) fun a ha =>
      ⟨ha, mem_closedBall_self hr.le⟩
  have hsub : ∀ i, A i ×ˢ closedBall (0 : ℂ) κ ⊆ A i ×ˢ closedBall 0 r := fun i =>
    prod_mono Subset.rfl (closedBall_subset_closedBall hκr.le)
  set G : Set ((M × ℂ) × M) := ⋃ i, f i '' (A i ×ˢ closedBall 0 κ)
  have hG : IsCompact G := isCompact_iUnion fun i =>
    ((hA i).prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((((hzero i).comp continuousOn_fst fun z hz => hz.1).prodMk continuousOn_snd).prodMk
        ((hc i).mono (hsub i)))
  have hboth : ∀ x ∈ G, ∀ y ∈ G, x.1 = y.1 ↔ x.2 = y.2 := by
    intro x hx y hy
    obtain ⟨i, ⟨a, v⟩, ⟨ha, hv⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, ⟨b, w⟩, ⟨hb, hw⟩, rfl⟩ := mem_iUnion.1 hy
    rw [mem_closedBall_zero_iff] at hv hw
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      show Ψ i (a, v) = Ψ j (b, w)
      obtain rfl : v = w := h2
      exact hseam i j a ha b hb h1 v (hv.trans hκr.le)
    · intro he
      obtain ⟨h1, h2⟩ := hkeq (i, j) a ha b hb v w (hv.trans_lt (hκk _)) (hw.trans_lt (hκk _)) he
      exact Prod.ext h1 h2
  set S := ⋃ i, (fun a => Ψ i (a, 0)) '' A i
  have hS : IsCompact S := isCompact_iUnion fun i => (hA i).image_of_continuousOn (hzero i)
  rcases S.eq_empty_or_nonempty with he | ⟨x₀, -⟩
  · refine ⟨Prod.fst, κ, hκ, hκr.le, hS, continuousOn_fst, ?_, fun x _ => rfl, fun i a ha => ?_⟩
    · rintro x ⟨hx, -⟩
      exact (Set.eq_empty_iff_forall_notMem.1 he x.1 hx).elim
    · exact ((Set.eq_empty_iff_forall_notMem.1 he) (Ψ i (a, 0))
        (mem_iUnion.2 ⟨i, a, ha, rfl⟩)).elim
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨N, hNc, hNb, hNv⟩ := exists_bijOn_of_graph hG
    (fun x hx y hy he => Prod.ext he ((hboth x hx y hy).1 he))
    (fun x hx y hy he => Prod.ext ((hboth x hx y hy).2 he) he)
  have hfst : Prod.fst '' G = S ×ˢ closedBall (0 : ℂ) κ := by
    ext ⟨x, v⟩
    simp only [G, S, f, mem_image, mem_iUnion, mem_prod]
    exact ⟨fun ⟨_, ⟨i, z, hz, rfl⟩, he⟩ => ⟨⟨i, z.1, hz.1, congrArg Prod.fst he⟩,
      (show v ∈ closedBall (0 : ℂ) κ from (show z.2 = v from congrArg Prod.snd he) ▸ hz.2)⟩,
      fun ⟨⟨i, a, ha, he⟩, hv⟩ => ⟨_, ⟨i, (a, v), ⟨ha, hv⟩, rfl⟩, Prod.ext he rfl⟩⟩
  rw [hfst] at hNc hNb
  have hval : ∀ i, ∀ a ∈ A i, ∀ v : ℂ, ‖v‖ ≤ κ → N (Ψ i (a, 0), v) = Ψ i (a, v) :=
    fun i a ha v hv =>
      hNv _ (mem_iUnion.2 ⟨i, (a, v), ⟨ha, mem_closedBall_zero_iff.2 hv⟩, rfl⟩)
  refine ⟨N, κ, hκ, hκr.le, hS, hNc, hNb.injOn, fun x hx => ?_, hval⟩
  obtain ⟨i, a, ha, rfl⟩ := mem_iUnion.1 hx
  exact hval i a ha 0 (by simpa using (mem_Ioi.1 hκ).le)

end DiscEmbedding.StageEmbedding
