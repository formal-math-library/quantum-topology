/-
A graph clasper with one node, three leaves and no disk-leaf whose surface is not connected.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.MoebiusLoop
import Canon.Lemmas.Clasper.PairOfPants

/-!
# One node and three leaves need not be connected

A node has three places for ends of edges and a leaf has one, so a graph clasper with one node,
three leaves and no disk-leaf has three edges.  If it is connected, each edge joins the node with
a leaf.  Otherwise one edge joins the node with itself, one joins it with a leaf, and the third
joins the two other leaves.  Such a clasper is put together here from the node and the leaf, bent
by the fold of the Möbius loop, and from a pair of pants far away from them.

## Main results

* `ComplementaryLemmas.GraphClasper.isAtlas_openLeaves`: for the empty link, disk-leaves may be replaced
  by leaves.
* `ComplementaryLemmas.GraphClasper.exists_disconnected`: the clasper.
-/

open Set Clasper
open scoped Manifold ContDiff

namespace ComplementaryLemmas.GraphClasper

/-- The exchange of the first two of three kinds. -/
def exchangeKinds {α β δ : Type*} : α ⊕ β ⊕ δ ≃ β ⊕ α ⊕ δ where
  toFun := Sum.elim (fun a => Sum.inr (Sum.inl a)) (Sum.map id Sum.inr)
  invFun := Sum.elim (fun b => Sum.inr (Sum.inl b)) (Sum.map id Sum.inr)
  left_inv := by rintro (a | b | c) <;> rfl
  right_inv := by rintro (a | b | c) <;> rfl

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Disk-leaves opened to leaves.**  In an atlas of star charts of a surface without leaves, in
standard position with respect to the empty link, every disk-leaf may be replaced by the image of
the standard annulus under its chart: the result is an atlas of a surface with leaves in the
place of the disk-leaves, and with the same nodes, edges, incidences and twists. -/
theorem isAtlas_openLeaves {nd nn ne : ℕ} {leaf : Fin 0 → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin 0 ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin 0 ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o ∅ leaf diskLeaf node edge ends twist χ) :
    IsAtlas o ∅ (fun d => χ (Sum.inr (Sum.inl d)) '' stdAnnulus) leaf node edge
      (exchangeKinds.trans ends) twist (fun c => χ (exchangeKinds c)) := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -, -, -⟩ := h
  have hdom : ∀ c : Fin nd ⊕ Fin 0 ⊕ Fin nn, chartDomain c ⊆ chartDomain (exchangeKinds c) := by
    rintro (d | l | v)
    · exact fun p hp => hp.1
    · exact l.elim0
    · exact Subset.rfl
  have hcon : ∀ x : Fin nd ⊕ Fin 0 ⊕ Fin nn × Fin 3,
      endConstituent (exchangeKinds x) = exchangeKinds (endConstituent x) := by
    rintro (d | l | ⟨v, k⟩) <;> rfl
  have hslot : ∀ x : Fin nd ⊕ Fin 0 ⊕ Fin nn × Fin 3,
      endSlot (exchangeKinds x) = endSlot x := by
    rintro (d | l | ⟨v, k⟩) <;> rfl
  refine ⟨fun c => (h1 _).mono (hdom c), fun c p hp => h2 _ p (hdom c hp), fun _ => rfl,
    fun l => l.elim0, h5, fun x => ?_, fun c c' p p' hp hp' => ?_, fun _ _ _ => notMem_empty _,
    fun _ _ _ => notMem_empty _, fun l => l.elim0⟩
  · have h := h6 (exchangeKinds x)
    rw [hcon, hslot] at h
    exact h
  · refine (h7 _ _ p p' (hdom c hp) (hdom c' hp')).trans
      (or_congr (and_congr_left' exchangeKinds.injective.eq_iff) ?_)
    constructor
    · rintro ⟨x, y, hxy, he, hx, hy, q, hq, e1, e2⟩
      obtain ⟨x, rfl⟩ := exchangeKinds.surjective x
      obtain ⟨y, rfl⟩ := exchangeKinds.surjective y
      rw [hcon] at hx hy
      rw [hslot] at e1 e2
      exact ⟨x, y, fun h => hxy (congrArg _ h), he, exchangeKinds.injective hx,
        exchangeKinds.injective hy, q, hq, e1, e2⟩
    · rintro ⟨x, y, hxy, he, rfl, rfl, q, hq, e1, e2⟩
      exact ⟨exchangeKinds x, exchangeKinds y, exchangeKinds.injective.ne hxy, he, hcon x, hcon y,
        q, hq, by rw [hslot]; exact e1, by rw [hslot]; exact e2⟩

end Open

/-- The first lattice coordinate of the centres of the charts of a pair of pants far away from the
origin: its leaves are centred at `52` and at `286/5`. -/
def farPantsRe : Fin 2 ⊕ Fin 0 ⊕ Fin 0 → ℤ := fun c => flatPantsRe c + 20

/-- The image of the region of the chart domains under the fold lies over the half plane
`Re ζ < 30`. -/
theorem re_moebiusFold_lt {p : ℝ × ℂ} (hp : p ∈ moebiusRegion) : (moebiusFold p).2.re < 30 := by
  obtain ⟨h1, h2, h3, -⟩ := hp
  have e : (moebiusFold p).2 = ((moebiusRadius p : ℝ) : ℂ) *
      Complex.exp (((2 * (moebiusRate * p.2.im) : ℝ) : ℂ) * Complex.I) := rfl
  refine (Complex.re_le_norm _).trans_lt ?_
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hu : |(p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im)| ≤ 107 / 10 := by
    rw [abs_mul]
    have h4 : |p.2.re + 13 / 10| ≤ 107 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [Real.abs_cos_le_one (moebiusRate * p.2.im), abs_nonneg (p.2.re + 13 / 10),
      abs_nonneg (Real.cos (moebiusRate * p.2.im))]
  have hv : |p.1 * Real.sin (moebiusRate * p.2.im)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h1.le (abs_nonneg _) (Real.abs_sin_le_one _)
  unfold moebiusRadius
  rw [abs_lt]
  rw [abs_le] at hu hv
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The charts of the node and of the leaf of the folded clasper, then those of the pair of pants
far away. -/
noncomputable def disconnectedChart : Fin (1 + 2) ⊕ Fin (0 + 0) ⊕ Fin (1 + 0) → ℝ × ℂ → ℝ × ℂ :=
  sumChart (fun c => moebiusFold ∘ moebiusPlace (exchangeKinds c))
    fun c => hexChart (flatPantsDir c) (farPantsRe c) 0

/-- The first charts lie over the half plane `Re ζ < 30`. -/
theorem re_disconnectedChart_sumInl (c : Fin 1 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : (disconnectedChart (sumInl c) p).2.re < 30 := by
  rw [disconnectedChart, sumChart_sumInl]
  rcases c with d | l | v
  · exact re_moebiusFold_lt (moebiusPlace_mem_moebiusRegion (Sum.inr (Sum.inl d)) hp.1)
  · exact l.elim0
  · exact re_moebiusFold_lt (moebiusPlace_mem_moebiusRegion (Sum.inr (Sum.inr v)) hp)

/-- The last charts lie over the half plane `30 < Re ζ`. -/
theorem re_disconnectedChart_sumInr (c : Fin 2 ⊕ Fin 0 ⊕ Fin 0) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : 30 < (disconnectedChart (sumInr c) p).2.re := by
  rw [disconnectedChart, sumChart_sumInr]
  have h1 : ‖hexDir (flatPantsDir c) * p.2‖ < 21 / 5 := by
    rw [norm_mul, norm_hexDir, one_mul]
    exact norm_lt_of_mem_chartDomain c hp
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  have h3 : ∀ c, (20 : ℤ) ≤ farPantsRe c := by decide
  have h4 : (20 : ℝ) ≤ farPantsRe c := by exact_mod_cast h3 c
  show 30 < (hexDir (flatPantsDir c) * p.2).re + 13 / 5 * (farPantsRe c : ℝ)
  linarith

/-- **A graph clasper with one node and three leaves which is not connected.**  An edge joins the
node with itself, another one joins it with a leaf, and the third edge joins the two other leaves
with each other. -/
theorem exists_disconnected :
    ∃ G : Clasper.GraphClasper Clasper.stdOr (∅ : Set (ℝ × ℂ)), G.numNodes = 1 ∧
      G.numLeaves = 3 ∧ G.numDiskLeaves = 0 ∧ ¬ IsConnected G.carrier := by
  have h := (isAtlas_openLeaves isAtlas_moebius).sum
    (isAtlas_hexLattice ∅ flatPantsEnds flatPantsDir farPantsRe (fun _ => 0) (by decide)
      (fun _ _ _ => notMem_empty _) (fun _ _ _ => notMem_empty _) fun d => d.elim0)
    fun c p c' p' hp hp' he => by
      have h1 := re_disconnectedChart_sumInl c hp
      have h2 := re_disconnectedChart_sumInr c' hp'
      rw [disconnectedChart, sumChart_sumInl] at h1
      rw [disconnectedChart, sumChart_sumInr] at h2
      exact lt_asymm h1 (h2.trans_eq (congrArg (fun q : ℝ × ℂ => q.2.re) he.symm))
  refine ⟨⟨1 + 2, 0 + 0, 1 + 0, 2 + 1, _, _, _, _, _, _, _, h⟩, rfl, rfl, rfl, fun hc => ?_⟩
  have hc' : IsConnected (⋃ c, disconnectedChart c '' stdStar c) :=
    (congrArg IsConnected h.iUnion_image_stdStar).mpr hc
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have hp : ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus := ⟨two_mem_stdDisc, by norm_num⟩
  have hpl : ((0 : ℝ), (2 : ℂ)) ∈ leafDomain :=
    ⟨stdDisc_subset_diskLeafDomain hp.1, by norm_num⟩
  have hsub : (⋃ c, disconnectedChart c '' stdStar c) ⊆
      {p : ℝ × ℂ | p.2.re < 30} ∪ {p : ℝ × ℂ | 30 < p.2.re} := by
    refine iUnion_subset (forall_sumConstituent (fun c => ?_) fun c => ?_) <;>
      rintro _ ⟨p, hp, rfl⟩
    · exact Or.inl (re_disconnectedChart_sumInl c
        (chartDomain_sumInl c ▸ stdStar_subset_chartDomain _ hp))
    · exact Or.inr (re_disconnectedChart_sumInr c
        (chartDomain_sumInr c ▸ stdStar_subset_chartDomain _ hp))
  obtain ⟨x, -, hx, hx'⟩ := hc'.isPreconnected _ _ (isOpen_lt hre continuous_const)
    (isOpen_lt continuous_const hre) hsub
    ⟨_, mem_iUnion.2 ⟨sumInl (Sum.inl 0), _, Or.inl hp, rfl⟩,
      re_disconnectedChart_sumInl (Sum.inl 0) hpl⟩
    ⟨_, mem_iUnion.2 ⟨sumInr (Sum.inl 0), _, Or.inl hp, rfl⟩,
      re_disconnectedChart_sumInr (Sum.inl 0) hpl⟩
  exact lt_asymm (show x.2.re < 30 from hx) hx'

end ComplementaryLemmas.GraphClasper
