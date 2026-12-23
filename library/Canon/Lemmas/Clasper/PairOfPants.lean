/-
Graph claspers made of two leaves and one edge: their surface is a pair of pants.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.NodeSweep

/-!
# Two leaves joined by an edge form a pair of pants

The standard pair of pants is the union of the standard annulus, the standard band and the copy
of the standard annulus at the other end of the band; it lies in the plane of height `0` of
`ℝ × ℂ`, and its boundary consists of three circles.  The surface of a graph clasper whose
constituents are two leaves, with one edge, is an embedded copy of it.

## Main definitions and results

* `Clasper.stdPants`: the standard pair of pants; it is compact and connected.
* `Clasper.IsAtlas.exists_pants`, `Clasper.GraphClasper.exists_pants`: the surface of a graph
  clasper with two leaves, one edge and no other constituents is the image of the standard pair
  of pants under a map that is continuous and injective on it; the leaves are the images of the
  two annuli and the edge is the image of the band.
* `Clasper.GraphClasper.two_mul_numEdges_eq`: the count of the ends of the edges.
* `Clasper.flatPants`: the standard pair of pants as a graph clasper for the empty set in
  `ℝ × ℂ`.
-/

namespace Clasper

open Set
open scoped Manifold ContDiff

/-! ### The standard pair of pants -/

/-- The standard pair of pants: the standard annulus, the standard band, and the image of the
standard annulus under the half turn about the vertical axis through the midpoint of the band.
It lies in the plane of height `0`. -/
def stdPants : Set (ℝ × ℂ) := stdAnnulus ∪ stdBand ∪ stdFlip false '' stdAnnulus

/-- The conjugate of the direction of a slot is the direction of a slot. -/
theorem exists_conj_slotDir (k : Fin 3) :
    ∃ k' : Fin 3, (starRingEnd ℂ) (slotDir k) = slotDir k' := by
  have hconj : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hper : ∀ θ : ℝ, Complex.exp (((2 * Real.pi + θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    intro θ
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have h1 : (starRingEnd ℂ) (slotDir 1) = slotDir 2 := by
    unfold slotDir
    rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, show ((2 : Fin 3) : ℕ) = 2 from rfl, hconj, ← hper]
    congr 2
    push_cast
    ring
  have h2 : (starRingEnd ℂ) (slotDir 2) = slotDir 1 := by
    rw [← h1, Complex.conj_conj]
  fin_cases k
  · exact ⟨0, by simp [slotDir]⟩
  · exact ⟨2, h1⟩
  · exact ⟨1, h2⟩

/-- The standard annulus is symmetric under the reflection of the plane in the real axis. -/
theorem conj_mem_stdAnnulus {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) :
    (-p.1, (starRingEnd ℂ) p.2) ∈ stdAnnulus := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
  refine ⟨⟨by simp [h1], by simpa using h2, fun k => ?_⟩, by simpa using h4⟩
  obtain ⟨k', hk'⟩ := exists_conj_slotDir k
  have h := h3 k'
  rw [← hk', Complex.conj_conj] at h
  have e : ((starRingEnd ℂ) (slotDir k) * (starRingEnd ℂ) p.2).re = (slotDir k * p.2).re := by
    rw [← map_mul, Complex.conj_re]
  show ((starRingEnd ℂ) (slotDir k) * (starRingEnd ℂ) p.2).re ≤ 2
  rw [e]
  exact h

/-- Both symmetries of the band carry the standard annulus onto the same annulus at the other
end of the band. -/
theorem stdFlip_image_stdAnnulus (b : Bool) :
    stdFlip b '' stdAnnulus = stdFlip false '' stdAnnulus := by
  cases b
  · rfl
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, conj_mem_stdAnnulus hp, by simp [stdFlip]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, conj_mem_stdAnnulus hp, by simp [stdFlip]⟩

/-- A symmetry of the band maps the annulus at the other end of the band to the standard
annulus. -/
theorem stdFlip_mem_stdAnnulus (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdFlip false '' stdAnnulus) :
    stdFlip b p ∈ stdAnnulus := by
  rw [← stdFlip_image_stdAnnulus b] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rwa [stdFlip_stdFlip]

/-- The real part of a point of the standard annulus is at most `2`. -/
theorem re_le_of_mem_stdAnnulus {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) : p.2.re ≤ 2 := by
  have h := hp.1.2.2 0
  rwa [slotDir_zero, map_one, one_mul] at h

/-- The standard annulus and the standard band lie in the domain of the star chart of a
leaf. -/
theorem stdAnnulus_union_stdBand_subset_leafDomain : stdAnnulus ∪ stdBand ⊆ leafDomain := by
  rintro p (hp | hp)
  · exact stdPiece_subset_chartDomain (nl := 1) (nd := 0) (nn := 0) (Sum.inl 0) hp
  · have h := slotRot_image_stdBand_subset_chartDomain (nl := 1) (nd := 0) (nn := 0) (Sum.inl 0)
      (mem_image_of_mem _ hp)
    rwa [show endSlot (nl := 1) (nd := 0) (nn := 0) (Sum.inl 0) = 0 from rfl, slotRot_zero] at h

/-- The box around the standard band lies in the domain of the star chart of a leaf. -/
theorem stdOverlap_subset_leafDomain : stdOverlap ⊆ leafDomain := by
  rintro p ⟨h1, h2, h3, h4⟩
  refine ⟨Or.inr ⟨h1, by linarith, h3, h4⟩, ?_⟩
  have h5 : p.2.re ≤ ‖p.2‖ := Complex.re_le_norm p.2
  linarith

/-- A point of the standard annulus or of the standard band which also lies on the annulus at
the other end of the band lies in the box around the band. -/
theorem mem_stdOverlap_of_mem_inter {p : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand)
    (hp' : p ∈ stdFlip false '' stdAnnulus) : p ∈ stdOverlap := by
  obtain ⟨q, hq, rfl⟩ := hp'
  have hq2 := re_le_of_mem_stdAnnulus hq
  have hre : (stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [stdFlip]
  rcases hp with hp | hp
  · have := re_le_of_mem_stdAnnulus hp
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨by rw [h1]; simp, by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩

/-- The standard pair of pants is compact. -/
theorem isCompact_stdPants : IsCompact stdPants :=
  (isCompact_stdAnnulus.union isCompact_stdBand).union
    (isCompact_stdAnnulus.image (continuous_stdFlip false))

/-- The point `2` of the plane of height `0` lies on the standard annulus and on the standard
band. -/
theorem two_mem_stdAnnulus_inter_stdBand : ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus ∩ stdBand :=
  ⟨⟨two_mem_stdDisc, by norm_num⟩, two_mem_stdBand⟩

/-- The point `16/5` of the plane of height `0` lies on the standard band and on the annulus at
its other end. -/
theorem mem_stdBand_inter_stdFlip_image :
    ((0 : ℝ), (16 / 5 : ℂ)) ∈ stdBand ∩ stdFlip false '' stdAnnulus := by
  have h : stdFlip false ((0 : ℝ), (2 : ℂ)) = ((0 : ℝ), (16 / 5 : ℂ)) := by
    rw [stdFlip_false]
    norm_num
  rw [← h]
  exact ⟨stdFlip_mem_stdBand false two_mem_stdBand,
    mem_image_of_mem _ two_mem_stdAnnulus_inter_stdBand.1⟩

/-- The standard pair of pants is connected. -/
theorem isConnected_stdPants : IsConnected stdPants := by
  refine ⟨⟨_, Or.inl (Or.inl two_mem_stdAnnulus_inter_stdBand.1)⟩, ?_⟩
  have h1 : IsPreconnected (stdAnnulus ∪ stdBand) :=
    isPreconnected_stdAnnulus.union _ two_mem_stdAnnulus_inter_stdBand.1
      two_mem_stdAnnulus_inter_stdBand.2 convex_stdBand.isPreconnected
  exact h1.union _ (Or.inr mem_stdBand_inter_stdFlip_image.1) mem_stdBand_inter_stdFlip_image.2
    (isPreconnected_stdAnnulus.image _ (continuous_stdFlip false).continuousOn)

/-- The standard annulus and the annulus at the other end of the band are disjoint. -/
theorem disjoint_stdAnnulus_stdFlip_image :
    Disjoint stdAnnulus (stdFlip false '' stdAnnulus) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨q, hq, rfl⟩
  have h1 := re_le_of_mem_stdAnnulus hp
  have h2 := re_le_of_mem_stdAnnulus hq
  have hre : (stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [stdFlip]
  linarith

/-! ### A surface made of two leaves and one edge is a pair of pants -/

section Pants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A surface with an atlas of star charts which is made of two leaves and one edge is the image
of the standard pair of pants under a map that is continuous and injective on it: the two leaves
are the images of the two annuli, and the edge is the image of the band. -/
theorem IsAtlas.exists_pants {γ : Set M} {leaf : Fin 2 → Set M} {diskLeaf : Fin 0 → Set M}
    {node : Fin 0 → Set M} {edge : Fin 1 → Set M}
    {ends : Fin 2 ⊕ Fin 0 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool} {twist : Fin 1 → Bool}
    {χ : Fin 2 ⊕ Fin 0 ⊕ Fin 0 → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ (Φ : ℝ × ℂ → M) (l₀ l₁ : Fin 2), l₀ ≠ l₁ ∧ ContinuousOn Φ stdPants ∧ InjOn Φ stdPants ∧
      leaf l₀ = Φ '' stdAnnulus ∧ leaf l₁ = Φ '' (stdFlip false '' stdAnnulus) ∧
      ∀ e, edge e = Φ '' stdBand := by
  obtain ⟨hsm, -, hleaf, -, -, hedge, hiff, -⟩ := h
  have hplace : ∀ x : Fin 2 ⊕ Fin 0 ⊕ Fin 0 × Fin 3, ∃ l : Fin 2, x = Sum.inl l := by
    rintro (l | d | ⟨v, -⟩)
    · exact ⟨l, rfl⟩
    · exact d.elim0
    · exact v.elim0
  obtain ⟨l₀, hl₀⟩ := hplace (ends.symm (0, false))
  obtain ⟨l₁, hl₁⟩ := hplace (ends.symm (0, true))
  have he₀ : ends (Sum.inl l₀) = (0, false) := by rw [← hl₀]; simp
  have he₁ : ends (Sum.inl l₁) = (0, true) := by rw [← hl₁]; simp
  have hne : l₀ ≠ l₁ := by
    rintro rfl
    rw [he₀] at he₁
    simp at he₁
  have hD : stdAnnulus ∪ stdBand ⊆ leafDomain := stdAnnulus_union_stdBand_subset_leafDomain
  -- the two charts agree on the box around the band, through the symmetry of the band
  have hglue : ∀ q ∈ stdOverlap, χ (Sum.inl l₀) q = χ (Sum.inl l₁) (stdFlip (twist 0) q) := by
    intro q hq
    refine (hiff (Sum.inl l₀) (Sum.inl l₁) q (stdFlip (twist 0) q)
      (stdOverlap_subset_leafDomain hq)
      (stdOverlap_subset_leafDomain (stdOverlap_stdFlip_mem _ hq))).2 (Or.inr ?_)
    refine ⟨Sum.inl l₀, Sum.inl l₁, ?_, ?_, rfl, rfl, q, hq, ?_, ?_⟩
    · simpa using hne
    · rw [he₀, he₁]
    · exact (slotRot_zero q).symm
    · show stdFlip (twist 0) q = slotRot 0 (stdFlip (twist (ends (Sum.inl l₀)).1) q)
      rw [slotRot_zero, he₀]
  -- each chart is injective
  have hinj : ∀ (l : Fin 2) (p p' : ℝ × ℂ), p ∈ leafDomain → p' ∈ leafDomain →
      χ (Sum.inl l) p = χ (Sum.inl l) p' → p = p' := by
    intro l p p' hp hp' heq
    rcases (hiff (Sum.inl l) (Sum.inl l) p p' hp hp').1 heq with
      ⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
    · exact h
    · obtain ⟨lx, rfl⟩ := hplace x
      obtain ⟨ly, rfl⟩ := hplace y
      have hl : lx = ly :=
        Sum.inl.inj (show (Sum.inl lx : Fin 2 ⊕ Fin 0 ⊕ Fin 0) = Sum.inl ly from hx.trans hy.symm)
      exact absurd (by rw [hl]) hxy
  -- the two charts meet only through the symmetry of the band
  have hcross : ∀ p p' : ℝ × ℂ, p ∈ leafDomain → p' ∈ leafDomain →
      χ (Sum.inl l₀) p = χ (Sum.inl l₁) p' → p' = stdFlip (twist 0) p := by
    intro p p' hp hp' heq
    rcases (hiff (Sum.inl l₀) (Sum.inl l₁) p p' hp hp').1 heq with
      ⟨h, -⟩ | ⟨x, y, -, -, hx, hy, q, -, hpq, hpq'⟩
    · exact absurd (Sum.inl.inj h) hne
    · obtain ⟨lx, rfl⟩ := hplace x
      obtain ⟨ly, rfl⟩ := hplace y
      obtain rfl : lx = l₀ := Sum.inl.inj hx
      obtain rfl : ly = l₁ := Sum.inl.inj hy
      have e1 : p = q := hpq.trans (slotRot_zero q)
      have e2 : p' = stdFlip (twist (ends (Sum.inl lx)).1) q := hpq'.trans (slotRot_zero _)
      rw [e2, e1, he₀]
  classical
  let Φ : ℝ × ℂ → M := fun p =>
    if p ∈ stdAnnulus ∪ stdBand then χ (Sum.inl l₀) p else χ (Sum.inl l₁) (stdFlip (twist 0) p)
  have hΦ₀ : ∀ p ∈ stdAnnulus ∪ stdBand, Φ p = χ (Sum.inl l₀) p := fun p hp => if_pos hp
  have hΦ₁ : ∀ p ∈ stdFlip false '' stdAnnulus,
      Φ p = χ (Sum.inl l₁) (stdFlip (twist 0) p) := by
    intro p hp
    by_cases h0 : p ∈ stdAnnulus ∪ stdBand
    · rw [hΦ₀ p h0]
      exact hglue p (mem_stdOverlap_of_mem_inter h0 hp)
    · exact if_neg h0
  have hF : ∀ p ∈ stdFlip false '' stdAnnulus, stdFlip (twist 0) p ∈ leafDomain := fun p hp =>
    hD (Or.inl (stdFlip_mem_stdAnnulus _ hp))
  refine ⟨Φ, l₀, l₁, hne, ?_, ?_, ?_, ?_, ?_⟩
  · have hc₀ : ContinuousOn Φ (stdAnnulus ∪ stdBand) :=
      ((hsm (Sum.inl l₀)).continuousOn.mono hD).congr hΦ₀
    have hc₁ : ContinuousOn Φ (stdFlip false '' stdAnnulus) :=
      (((hsm (Sum.inl l₁)).continuousOn).comp (continuous_stdFlip _).continuousOn hF).congr hΦ₁
    exact hc₀.union_of_isClosed hc₁ (isCompact_stdAnnulus.union isCompact_stdBand).isClosed
      (isCompact_stdAnnulus.image (continuous_stdFlip false)).isClosed
  · rintro p (hp | hp) p' (hp' | hp') heq
    · rw [hΦ₀ p hp, hΦ₀ p' hp'] at heq
      exact hinj l₀ p p' (hD hp) (hD hp') heq
    · rw [hΦ₀ p hp, hΦ₁ p' hp'] at heq
      have h1 := congrArg (stdFlip (twist 0)) (hcross p _ (hD hp) (hF p' hp') heq)
      rw [stdFlip_stdFlip, stdFlip_stdFlip] at h1
      exact h1.symm
    · rw [hΦ₁ p hp, hΦ₀ p' hp'] at heq
      have h1 := congrArg (stdFlip (twist 0)) (hcross p' _ (hD hp') (hF p hp) heq.symm)
      rw [stdFlip_stdFlip, stdFlip_stdFlip] at h1
      exact h1
    · rw [hΦ₁ p hp, hΦ₁ p' hp'] at heq
      have h1 := congrArg (stdFlip (twist 0)) (hinj l₁ _ _ (hF p hp) (hF p' hp') heq)
      rwa [stdFlip_stdFlip, stdFlip_stdFlip] at h1
  · rw [hleaf l₀]
    exact image_congr fun p hp => (hΦ₀ p (Or.inl hp)).symm
  · rw [hleaf l₁]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : stdFlip (twist 0) q ∈ stdFlip false '' stdAnnulus := by
        rw [← stdFlip_image_stdAnnulus (twist 0)]
        exact mem_image_of_mem _ hq
      exact ⟨stdFlip (twist 0) q, hq', by rw [hΦ₁ _ hq', stdFlip_stdFlip]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨stdFlip (twist 0) p, stdFlip_mem_stdAnnulus _ hp, (hΦ₁ p hp).symm⟩
  · intro e
    obtain rfl : e = 0 := Subsingleton.elim _ _
    have h1 := hedge (Sum.inl l₀)
    rw [he₀] at h1
    have h2 : slotRot (endSlot (Sum.inl l₀ : Fin 2 ⊕ Fin 0 ⊕ Fin 0 × Fin 3)) '' stdBand =
        stdBand := by
      show slotRot 0 '' stdBand = stdBand
      ext q
      simp [slotRot_zero]
    rw [h1, h2]
    exact image_congr fun p hp => (hΦ₀ p (Or.inr hp)).symm

namespace GraphClasper

/-- The surface of a graph clasper with two leaves, one edge and no other constituents is the
image of the standard pair of pants under a map which is continuous and injective on it; the two
leaves are the images of the two annuli, and the edge is the image of the band. -/
theorem exists_pants {γ : Set M} (G : GraphClasper o γ) (h2 : G.numLeaves = 2)
    (h1 : G.numEdges = 1) (hd : G.numDiskLeaves = 0) (hn : G.numNodes = 0) :
    ∃ (Φ : ℝ × ℂ → M) (l₀ l₁ : Fin G.numLeaves), l₀ ≠ l₁ ∧ ContinuousOn Φ stdPants ∧
      InjOn Φ stdPants ∧ G.leaf l₀ = Φ '' stdAnnulus ∧
      G.leaf l₁ = Φ '' (stdFlip false '' stdAnnulus) ∧ (∀ e, G.edge e = Φ '' stdBand) ∧
      G.carrier = Φ '' stdPants := by
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  change nl = 2 at h2
  change ne = 1 at h1
  change nd = 0 at hd
  change nn = 0 at hn
  subst h2 h1 hd hn
  obtain ⟨ends, twist, χ, hχ⟩ := hat
  obtain ⟨Φ, l₀, l₁, hne, hc, hi, h0, h1, he⟩ := hχ.exists_pants
  refine ⟨Φ, l₀, l₁, hne, hc, hi, h0, h1, he, ?_⟩
  have hl' : ∀ a b : Fin 2, a ≠ b → ∀ l : Fin 2, l = a ∨ l = b := by decide
  have hl := hl' l₀ l₁ hne
  show (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e = Φ '' stdPants
  rw [stdPants, image_union, image_union, ← h0, ← h1, ← he 0]
  ext y
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (((⟨l, hy⟩ | ⟨d, -⟩) | ⟨v, -⟩) | ⟨e, hy⟩)
    · rcases hl l with rfl | rfl
      · exact Or.inl (Or.inl hy)
      · exact Or.inr hy
    · exact d.elim0
    · exact v.elim0
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      exact Or.inl (Or.inr hy)
  · rintro ((hy | hy) | hy)
    · exact Or.inl (Or.inl (Or.inl ⟨l₀, hy⟩))
    · exact Or.inr ⟨0, hy⟩
    · exact Or.inl (Or.inl (Or.inl ⟨l₁, hy⟩))

/-- The ends of the edges of a graph clasper are as many as the places at its constituents: one
at each leaf and at each disk-leaf, and three at each node. -/
theorem two_mul_numEdges_eq {γ : Set M} (G : GraphClasper o γ) :
    2 * G.numEdges = G.numLeaves + G.numDiskLeaves + 3 * G.numNodes := by
  obtain ⟨ends, -, -, -⟩ := G.exists_atlas'
  have h := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

end GraphClasper

end Pants

/-! ### The standard pair of pants as a graph clasper -/

/-- The incidences of the flat pair of pants: its edge runs from the leaf `0` to the leaf `1`. -/
def flatPantsEnds : Fin 2 ⊕ Fin 0 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun l => (0, decide (l = 1)))
    (Sum.elim (fun d => d.elim0) (fun vs => vs.1.elim0))
  invFun eb := Sum.inl (if eb.2 then 1 else 0)
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of the flat pair of pants: the leaf `0` faces the direction `1`
and the leaf `1` the direction `-1`. -/
def flatPantsDir : Fin 2 ⊕ Fin 0 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun l => if l = 1 then 3 else 0) (Sum.elim (fun d => d.elim0) (fun v => v.elim0))

/-- The first lattice coordinate of the centres of the charts of the flat pair of pants: the
leaf `0` is centred at `0` and the leaf `1` at `26/5`. -/
def flatPantsRe : Fin 2 ⊕ Fin 0 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun l => if l = 1 then 2 else 0) (Sum.elim (fun d => d.elim0) (fun v => v.elim0))

/-- The flat pair of pants: the graph clasper for the empty set in `ℝ × ℂ` made of the standard
annulus and its copy centred at `26/5`, which are its two leaves, and of the standard band, its
edge. -/
def flatPants : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  hexLatticeClasper ∅ flatPantsEnds flatPantsDir flatPantsRe (fun _ => 0) (by decide)
    (fun _ _ _ => Set.notMem_empty _) (fun _ _ _ => Set.notMem_empty _) (fun d => d.elim0)

/-- The star chart centred at `26/5` and facing the direction `-1` is the half turn of the band
about the vertical axis through its midpoint. -/
theorem hexChart_three_two_zero : hexChart 3 2 0 = stdFlip false := by
  funext p
  have h : hexPoint 2 0 = 26 / 5 := by
    apply Complex.ext <;> simp [hexPoint]
    norm_num
  rw [stdFlip_false]
  show (p.1, hexDir 3 * p.2 + hexPoint 2 0) = (p.1, 26 / 5 - p.2)
  rw [hexDir_three, h]
  congr 1
  ring

/-- The leaf `0` of the flat pair of pants is the standard annulus. -/
theorem flatPants_leaf_zero : flatPants.leaf (0 : Fin 2) = stdAnnulus := by
  show hexChart 0 0 0 '' stdAnnulus = stdAnnulus
  rw [hexChart_zero, image_id]

/-- The leaf `1` of the flat pair of pants is the copy of the standard annulus centred at
`26/5`. -/
theorem flatPants_leaf_one : flatPants.leaf (1 : Fin 2) = stdFlip false '' stdAnnulus := by
  show hexChart 3 2 0 '' stdAnnulus = stdFlip false '' stdAnnulus
  rw [hexChart_three_two_zero]

/-- The edge of the flat pair of pants is the standard band. -/
theorem flatPants_edge : flatPants.edge (0 : Fin 1) = stdBand := by
  have h := hexLatticeClasper_edge (γ := ∅) (ends := flatPantsEnds) (k := flatPantsDir)
    (m := flatPantsRe) (n := fun _ => 0) (h := by decide)
    (hl := fun _ _ _ => Set.notMem_empty _) (hn := fun _ _ _ => Set.notMem_empty _)
    (hd := fun d => d.elim0) (Sum.inl (0 : Fin 2))
  have h3 : flatPants.edge (0 : Fin 1) = hexChart 0 0 0 '' (slotRot 0 '' stdBand) := h
  rw [h3, hexChart_zero, image_id]
  ext q
  simp [slotRot_zero]

/-- The surface of the flat pair of pants is the standard pair of pants. -/
theorem flatPants_carrier : flatPants.carrier = stdPants := by
  show (⋃ l, flatPants.leaf l) ∪ (⋃ d, flatPants.diskLeaf d) ∪ (⋃ v, flatPants.node v) ∪
    (⋃ e, flatPants.edge e) = stdPants
  have h2 : ∀ l : Fin 2, l = 0 ∨ l = 1 := by decide
  have h1 : ∀ e : Fin 1, e = 0 := by decide
  ext y
  simp only [mem_union, mem_iUnion, stdPants]
  constructor
  · rintro (((⟨l, hy⟩ | ⟨d, -⟩) | ⟨v, -⟩) | ⟨e, hy⟩)
    · rcases h2 l with rfl | rfl
      · exact Or.inl (Or.inl (flatPants_leaf_zero.subset hy))
      · exact Or.inr (flatPants_leaf_one.subset hy)
    · exact Fin.elim0 d
    · exact Fin.elim0 v
    · obtain rfl := h1 e
      exact Or.inl (Or.inr (flatPants_edge.subset hy))
  · rintro ((hy | hy) | hy)
    · exact Or.inl (Or.inl (Or.inl ⟨(0 : Fin 2), flatPants_leaf_zero.superset hy⟩))
    · exact Or.inr ⟨(0 : Fin 1), flatPants_edge.superset hy⟩
    · exact Or.inl (Or.inl (Or.inl ⟨(1 : Fin 2), flatPants_leaf_one.superset hy⟩))

/-- The two vertical lines through the centres of the leaves of the flat pair of pants do not
meet its surface: each of them runs through the hole of one leaf. -/
theorem flatPants_carrier_disjoint_stdLines : Disjoint flatPants.carrier stdLines := by
  rw [flatPants_carrier, Set.disjoint_left]
  have h0 : ∀ p ∈ stdAnnulus ∪ stdBand, p.2 ≠ 0 ∧ p.2 ≠ 26 / 5 := by
    rintro p (hp | hp)
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := hp.2
        rw [h, norm_zero] at h1
        norm_num at h1
      · have h1 := re_le_of_mem_stdAnnulus hp
        rw [h] at h1
        norm_num at h1
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 := hp.2.1
        rw [h] at h1
        norm_num at h1
      · have h1 := hp.2.2.1
        rw [h] at h1
        norm_num at h1
  rintro p (hp | ⟨q, hq, rfl⟩) hγ
  · rcases hγ with h | h
    · exact (h0 p hp).1 h
    · exact (h0 p hp).2 h
  · have hq0 := h0 q (Or.inl hq)
    rw [stdFlip_false] at hγ
    rcases hγ with h | h
    · exact hq0.2 (by linear_combination -h)
    · exact hq0.1 (by linear_combination -h)

/-! ### Two disjoint pairs of pants -/

/-- The incidences of two pairs of pants: the edge `0` runs from the leaf `0` to the leaf `1`,
and the edge `1` from the leaf `2` to the leaf `3`. -/
def twoPantsEnds : Fin 4 ⊕ Fin 0 ⊕ Fin 0 × Fin 3 ≃ Fin 2 × Bool where
  toFun := Sum.elim ![(0, false), (0, true), (1, false), (1, true)]
    (Sum.elim (fun d => d.elim0) (fun vs => vs.1.elim0))
  invFun eb := Sum.inl (if eb.1 = 0 then (if eb.2 then 1 else 0) else (if eb.2 then 3 else 2))
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of two pairs of pants: the leaves `0` and `2` face the
direction `1`, the leaves `1` and `3` the direction `-1`. -/
def twoPantsDir : Fin 4 ⊕ Fin 0 ⊕ Fin 0 → ℤ :=
  Sum.elim ![0, 3, 0, 3] (Sum.elim (fun d => d.elim0) (fun v => v.elim0))

/-- The first lattice coordinate of the centres of the charts of two pairs of pants: the leaves
are centred at `0`, `26/5`, `26` and `156/5`. -/
def twoPantsRe : Fin 4 ⊕ Fin 0 ⊕ Fin 0 → ℤ :=
  Sum.elim ![0, 2, 10, 12] (Sum.elim (fun d => d.elim0) (fun v => v.elim0))

/-- Two disjoint pairs of pants: the graph clasper for the empty set in `ℝ × ℂ` made of the flat
pair of pants and of its translate by `26`; it has four leaves and two edges. -/
def twoPants : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  hexLatticeClasper ∅ twoPantsEnds twoPantsDir twoPantsRe (fun _ => 0) (by decide)
    (fun _ _ _ => Set.notMem_empty _) (fun _ _ _ => Set.notMem_empty _) (fun d => d.elim0)

end Clasper
