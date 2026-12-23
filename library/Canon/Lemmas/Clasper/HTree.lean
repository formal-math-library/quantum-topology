/-
The H-tree: a flat tree clasper with two nodes and four leaves, and the surgery on it.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.ModelEmbedding
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.YSurgery

/-!
# Surgery on a tree clasper with two nodes and trivial leaves

The H-tree `Clasper.hTree` is the flat tree clasper in `ℝ × ℂ` with two nodes, joined by an
edge, and four leaves, two at each node; it is laid out on the hexagonal lattice.  Each of its
leaves bounds a disc that meets nothing else.  Its framed link has ten components, in five
clasped pairs, one for each edge.  The surgery on the pair of an edge between a node and a leaf
is realised by a map which moves only points near the component at the node and near the disc of
the leaf; after these four surgeries the pair of the edge between the two nodes is a clasped pair
which meets none of the regions where the four maps move points, and the surgery on it is
realised by a fifth map.  The composite of the five maps realises the surgery on the H-tree
inside the model space (`Clasper.IsSupportedExchange.comp`), and it is the identity outside a
compact set.  So the surgery gives back every oriented 3-manifold in which the H-tree is placed
by an orientation-preserving embedding of the model space.

## Main definitions and results

* `Clasper.isPreconnected_carrier_hexLatticeClasper`: the surface of a flat graph clasper on the
  hexagonal lattice is connected when its constituents are joined to one another by edges.
* `Clasper.isSurgeryTube_hexLatticeClasper`: solid tori of a flat graph clasper on the hexagonal
  lattice, from the charts.
* `Clasper.isSupportedExchange_slotSurgery`: the surgery on the clasped pair at a slot of a node.
* `Clasper.hTree`: the H-tree; `Clasper.isConnected_hTree_carrier`.
* `Clasper.hTube`, `Clasper.isSurgeryTube_hTree`: its ten solid tori.
* `Clasper.exists_isSupportedExchange_hTube`: the surgery along them is realised inside the model
  space by a map which is the identity outside a compact set.
* `Clasper.isSurgeryResult_map_hTree`: the image of the H-tree in an oriented 3-manifold has the
  manifold itself as a surgery result.
* `Clasper.isYSurgery_two_self`: every non-empty closed oriented 3-manifold is obtained from
  itself by a `Y_2`-surgery.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Flat graph claspers on the hexagonal lattice: connectedness and solid tori -/

section HexLattice

variable {nl nd nn ne : ℕ} {γ : Set (ℝ × ℂ)}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {k m n : Fin nl ⊕ Fin nd ⊕ Fin nn → ℤ}
  {h : IsHexLayout ends k m n}
  {hl : ∀ l, ∀ p ∈ leafDomain,
      hexChart (k (Sum.inl l)) (m (Sum.inl l)) (n (Sum.inl l)) p ∉ γ}
  {hn : ∀ v, ∀ p ∈ nodeDomain, hexChart (k (Sum.inr (Sum.inr v))) (m (Sum.inr (Sum.inr v)))
      (n (Sum.inr (Sum.inr v))) p ∉ γ}
  {hd : ∀ d, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain,
      hexChart (k (Sum.inr (Sum.inl d))) (m (Sum.inr (Sum.inl d))) (n (Sum.inr (Sum.inl d))) p ∈
        γ ↔ p.2 ∈ F}

/-- The surface of a flat graph clasper on the hexagonal lattice is connected as soon as every
constituent is reached from one constituent through constituents joined by edges. -/
theorem isPreconnected_carrier_hexLatticeClasper (c₀ : Fin nl ⊕ Fin nd ⊕ Fin nn)
    (hc : ∀ c, Relation.ReflTransGen (IsJoined ends) c₀ c) :
    IsPreconnected (hexLatticeClasper γ ends k m n h hl hn hd).carrier :=
  (isAtlas_hexLattice γ ends k m n h hl hn hd).isPreconnected_carrier c₀ hc

/-- A family of solid tori which follows the standard solid tori in the charts of a flat graph
clasper on the hexagonal lattice is a system of solid tori around its framed link, inside the
union of the images of the chart domains. -/
theorem isSurgeryTube_hexLatticeClasper (κ : Fin ne × Bool → ℝ × ℂ → ℝ × ℂ)
    (hκ : ∀ x t w, ‖w‖ ≤ 1 → κ (ends x) (t, w) =
      hexChart (k (endConstituent x)) (m (endConstituent x)) (n (endConstituent x))
        (slotRot (endSlot x) (stdTube (t, w)))) :
    (hexLatticeClasper γ ends k m n h hl hn hd).IsSurgeryTube
      (⋃ c, hexChart (k c) (m c) (n c) '' chartDomain c) κ :=
  ⟨ends, fun _ => false, fun c => hexChart (k c) (m c) (n c),
    isAtlas_hexLattice γ ends k m n h hl hn hd, rfl, hκ⟩

end HexLattice

/-! ### The clasped pair at a slot of a node -/

/-- The cores of the two solid tori at a slot of a node form a closed set. -/
theorem isClosed_tubeCores_slotTube (k : Fin 3) :
    IsClosed (GraphClasper.tubeCores fun b : Bool => slotTube (k, b)) := by
  refine isClosed_iUnion_of_finite fun b => ?_
  have h1 : Continuous fun t : ℝ => stdTube (t, 0) :=
    contDiff_stdTube.continuous.comp (by fun_prop)
  have hc : Continuous fun t : ℝ => slotTube (k, b) (t, 0) := by
    cases b
    · exact (contDiff_slotRot k).continuous.comp h1
    · exact (contDiff_slotRot k).continuous.comp (contMDiff_stdFlip_false.continuous.comp h1)
  have hp : Function.Periodic (fun t : ℝ => slotTube (k, b) (t, 0)) (2 * Real.pi) := fun t => by
    show slotTube (k, b) (t + 2 * Real.pi, 0) = slotTube (k, b) (t, 0)
    simp only [slotTube, stdTube_add_two_pi]
  exact (hp.compact_of_continuous Real.two_pi_pos.ne' hc).isClosed

/-- The surgery on the clasped pair at the slot `k` of a node is realised by the map
`Clasper.slotSurgery k` within the rotated closed set `Clasper.claspSupport`. -/
theorem isSupportedExchange_slotSurgery (k : Fin 3) :
    IsSupportedExchange stdOr (fun b : Bool => slotTube (k, b)) (fun b => slotNu (k, b))
      (slotSurgery k) (slotRot k '' claspSupport) where
  exchange := isTubeRegluing_of_t2
    ⟨fun p hp => (smoothPosAt_slotSurgery k hp).contMDiffAt.contMDiffWithinAt,
    injOn_slotSurgery k, fun p hp => (smoothPosAt_slotSurgery k hp).preservesAt,
    fun b q hq =>
      (smoothPosAt_slotNu (k, b) (mem_ball_zero_iff.1 hq.2)).contMDiffAt.contMDiffWithinAt,
    fun b q hq => (smoothPosAt_slotNu (k, b) (mem_ball_zero_iff.1 hq.2)).preservesAt,
    fun b b' q hq q' hq' h => slotNu_inj k b b' hq hq' h, fun b s => slotNu_core_not_mem k b s,
    slotSurgery_cover k, fun b t φ r hr => slotSurgery_slotTube k b t φ r hr⟩
  isCompact := isCompact_claspSupport.image (contDiff_slotRot k).continuous
  isClosed_cores := isClosed_tubeCores_slotTube k
  apply_of_notMem p hp := slotSurgery_of_not_mem k hp
  tube_mem b t w hw := slotTube_mem (k, b) t hw.le
  tube_notMem_cores b t w hw h0 := slotTube_not_mem_cores k b t (hw.le.trans (by norm_num)) h0

/-- The closed set around the clasp at a slot other than `0` lies in the half space
`Re ζ < 2`. -/
theorem re_lt_two_of_mem_slotRot_claspSupport {k : Fin 3} (hk : k ≠ 0) {p : ℝ × ℂ}
    (hp : p ∈ slotRot k '' claspSupport) : p.2.re < 2 := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hr2 : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  have main : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      slotDir k = (⟨-1 / 2, σ * (Real.sqrt 3 / 2)⟩ : ℂ) → (slotDir k * q.2).re < 2 := by
    intro σ hσ hz
    have hR : (slotDir k * q.2).re = -1 / 2 * q.2.re - σ * (Real.sqrt 3 / 2) * q.2.im := by
      rw [hz, Complex.mul_re]
    rw [hR]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rcases hq with ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ | ⟨-, c2, -, c4⟩
    · obtain ⟨-, a2, a3⟩ := stdTube_coords t' w'
      obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem
        ((mem_closedBall_zero_iff.1 hw').trans (by norm_num : (1 : ℝ) ≤ 2))
      rw [a2, a3]
      have e1 := Real.cos_sq_add_sin_sq t'
      set c := Real.cos t'
      set s := Real.sin t'
      set u : ℝ := -1 / 2 * c - σ * (Real.sqrt 3 / 2) * s with hu
      have hu2 : u ^ 2 ≤ 1 := by
        have : 1 - u ^ 2 = (Real.sqrt 3 / 2 * c - σ * (1 / 2) * s) ^ 2 := by
          rw [hu]
          linear_combination (-1 : ℝ) * e1 - s ^ 2 * hσ2 - (c ^ 2 + σ ^ 2 * s ^ 2) / 4 * hr
        nlinarith [sq_nonneg (Real.sqrt 3 / 2 * c - σ * (1 / 2) * s)]
      have hu1 : u ≤ 1 := by
        by_contra hc
        have hc := not_le.1 hc
        nlinarith [sq_nonneg (u - 1)]
      have e2 : -1 / 2 * (1 + (2 + w'.re / 20) * c) -
          σ * (Real.sqrt 3 / 2) * ((2 + w'.re / 20) * s) = -1 / 2 + (2 + w'.re / 20) * u := by
        rw [hu]
        ring
      rw [e2]
      nlinarith [mul_le_mul_of_nonneg_left hu1 (by linarith : (0 : ℝ) ≤ 2 + w'.re / 20)]
    · rw [abs_le] at c4
      rcases hσ with rfl | rfl
      · nlinarith [mul_nonneg hr0 (by linarith [c4.1] : (0 : ℝ) ≤ q.2.im + 3)]
      · nlinarith [mul_nonneg hr0 (sub_nonneg.2 c4.2)]
  show (slotDir k * q.2).re < 2
  rcases slotDir_eq_mul_of_ne (Ne.symm hk) with h | h
  · exact main 1 (Or.inl rfl) (by rw [h, slotDir_zero, one_mul, one_mul])
  · refine main (-1) (Or.inr rfl) ?_
    rw [h, slotDir_zero, one_mul]
    congr 1
    ring

/-- The half turn of the band exchanges the two solid tori at the slot `0`. -/
theorem stdFlip_slotTube_zero (b : Bool) (p : ℝ × ℂ) :
    stdFlip false (slotTube (0, b) p) = slotTube (0, !b) p := by
  cases b
  · show stdFlip false (slotRot 0 (stdTube p)) = slotRot 0 (stdFlip false (stdTube p))
    rw [slotRot_zero, slotRot_zero]
  · show stdFlip false (slotRot 0 (stdFlip false (stdTube p))) = slotRot 0 (stdTube p)
    rw [slotRot_zero, slotRot_zero, stdFlip_stdFlip]

/-- The half turn of the band is injective. -/
theorem stdFlip_false_injective : Function.Injective (stdFlip false) :=
  Function.LeftInverse.injective (g := stdFlip false) (stdFlip_stdFlip false)

/-! ### The H-tree -/

/-- The incidences of the H-tree: the edge `0` joins slot `0` of the node `0`, at its end
`false`, with slot `0` of the node `1`, at its end `true`; the edges `1` and `2` join the slots
`1` and `2` of the node `0` with the leaves `0` and `1`, and the edges `3` and `4` join the slots
`1` and `2` of the node `1` with the leaves `2` and `3`. -/
def hEnds : Fin 4 ⊕ Fin 0 ⊕ Fin 2 × Fin 3 ≃ Fin 5 × Bool where
  toFun := Sum.elim (fun l => (Fin.succ l, true))
    (Sum.elim (fun d => d.elim0)
      (fun vs => if vs.1 = 0 then (Fin.castLE (by norm_num) vs.2, false)
        else if vs.2 = 0 then (0, true) else if vs.2 = 1 then (3, false) else (4, false)))
  invFun eb := if eb.1 = 0 then Sum.inr (Sum.inr (if eb.2 then 1 else 0, 0))
    else if eb.2 then
      Sum.inl (if eb.1 = 1 then 0 else if eb.1 = 2 then 1 else if eb.1 = 3 then 2 else 3)
    else Sum.inr (Sum.inr (if eb.1 = 1 then (0, 1) else if eb.1 = 2 then (0, 2)
      else if eb.1 = 3 then (1, 1) else (1, 2)))
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of the H-tree. -/
def hDir : Fin 4 ⊕ Fin 0 ⊕ Fin 2 → ℤ :=
  Sum.elim (fun l => if l = 0 then 5 else if l = 1 then 7 else if l = 2 then 8 else 10)
    (Sum.elim (fun d => d.elim0) (fun v => if v = 0 then 0 else 3))

/-- The first lattice coordinate of the centres of the charts of the H-tree. -/
def hRe : Fin 4 ⊕ Fin 0 ⊕ Fin 2 → ℤ :=
  Sum.elim (fun l => if l = 0 then -1 else if l = 1 then -1 else 3)
    (Sum.elim (fun d => d.elim0) (fun v => if v = 0 then 0 else 2))

/-- The second lattice coordinate of the centres of the charts of the H-tree. -/
def hIm : Fin 4 ⊕ Fin 0 ⊕ Fin 2 → ℤ :=
  Sum.elim (fun l => if l = 0 then 1 else if l = 1 then -1 else if l = 2 then -1 else 1)
    (Sum.elim (fun d => d.elim0) (fun _ => 0))

/-- The charts of the H-tree are laid out on the hexagonal lattice. -/
theorem isHexLayout_hTree : IsHexLayout hEnds hDir hRe hIm := by decide

/-- The H-tree: the flat tree clasper in `ℝ × ℂ` with two nodes and four leaves.  The node `0`
is centred at the origin and the node `1` at the point `26/5`; they are joined by an edge at
their slots `0`, and each carries a leaf at its slots `1` and `2`. -/
def hTree : GraphClasper
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
    (∅ : Set (ℝ × ℂ)) :=
  hexLatticeClasper ∅ hEnds hDir hRe hIm isHexLayout_hTree (fun _ _ _ => id) (fun _ _ _ => id)
    fun d => d.elim0

/-- The surface of the H-tree is connected. -/
theorem isConnected_hTree_carrier : IsConnected hTree.carrier := by
  refine ⟨⟨hexChart (hDir (Sum.inr (Sum.inr 0))) (hRe (Sum.inr (Sum.inr 0)))
    (hIm (Sum.inr (Sum.inr 0))) (slotRot 0 (0, 2)),
    Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(0 : Fin 2), _, (slotRot_two_mem_stdAnnulus 0).1, rfl⟩))⟩,
    isPreconnected_carrier_hexLatticeClasper (Sum.inr (Sum.inr 0)) ?_⟩
  have h01 : IsJoined hEnds (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) := by decide
  have h0 : ∀ c, IsJoined hEnds (Sum.inr (Sum.inr 0)) c ∨
      IsJoined hEnds (Sum.inr (Sum.inr 1)) c := by
    decide
  intro c
  rcases h0 c with hc | hc
  · exact Relation.ReflTransGen.single hc
  · exact (Relation.ReflTransGen.single h01).tail hc

/-! ### The charts of the H-tree -/

/-- The chart of a constituent one step away from the origin in the direction of the slot `d`,
with its slot `0` pointing back. -/
theorem hexChart_eq_slotRot_stdFlip (d : Fin 3) {k m n : ℤ} (hk : k = 2 * ((d : ℕ) : ℤ) + 3)
    (hm : m = hexRe (2 * ((d : ℕ) : ℤ))) (hn : n = hexIm (2 * ((d : ℕ) : ℤ))) (p : ℝ × ℂ) :
    hexChart k m n p = slotRot d (stdFlip false p) := by
  subst hk hm hn
  rw [stdFlip_false]
  show (p.1, hexDir (2 * ((d : ℕ) : ℤ) + 3) * p.2 +
    hexPoint (hexRe (2 * ((d : ℕ) : ℤ))) (hexIm (2 * ((d : ℕ) : ℤ)))) =
      (p.1, slotDir d * (26 / 5 - p.2))
  rw [hexPoint_hexRe_hexIm, hexDir_add, hexDir_three, hexDir_two_mul]
  congr 1
  ring

/-- The chart of a constituent, turned by the half turn of the band. -/
theorem hexChart_eq_stdFlip_hexChart {k m n k' m' n' : ℤ} (hk : k' = k + 3) (hm : m' = 2 - m)
    (hn : n' = 0 - n) (p : ℝ × ℂ) : hexChart k' m' n' p = stdFlip false (hexChart k m n p) := by
  subst hk hm hn
  rw [stdFlip_false]
  show (p.1, hexDir (k + 3) * p.2 + hexPoint (2 - m) (0 - n)) =
    (p.1, 26 / 5 - (hexDir k * p.2 + hexPoint m n))
  have h2 : hexPoint 2 0 = 26 / 5 := by
    apply Complex.ext
    · simp [hexPoint]
      norm_num
    · simp [hexPoint]
  rw [hexPoint_sub, h2, hexDir_add, hexDir_three]
  congr 1
  ring

/-! ### The solid tori of the H-tree -/

/-- The ten solid tori of the H-tree in the order in which the surgeries are performed: the
pairs at the slots `1` and `2` of the node `0`, their images under the half turn of the band,
which are the pairs at the slots `1` and `2` of the node `1`, and the pair of the edge between
the two nodes. -/
def hPairs : (((Bool ⊕ Bool) ⊕ Bool) ⊕ Bool) ⊕ Bool → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun b => slotTube (1, b)) (fun b => slotTube (2, b)))
    (fun b => stdFlip false ∘ slotTube (1, b))) (fun b => stdFlip false ∘ slotTube (2, b)))
    (fun b => slotTube (0, b))

/-- The ends of the edges of the H-tree, grouped by edges in the order of the surgeries. -/
def hIdx : Fin 5 × Bool ≃ (((Bool ⊕ Bool) ⊕ Bool) ⊕ Bool) ⊕ Bool where
  toFun x := if x.1 = 0 then Sum.inr x.2
    else if x.1 = 1 then Sum.inl (Sum.inl (Sum.inl (Sum.inl x.2)))
    else if x.1 = 2 then Sum.inl (Sum.inl (Sum.inl (Sum.inr x.2)))
    else if x.1 = 3 then Sum.inl (Sum.inl (Sum.inr x.2)) else Sum.inl (Sum.inr x.2)
  invFun := Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun b => (1, b)) (fun b => (2, b)))
    (fun b => (3, b))) (fun b => (4, b))) (fun b => (0, b))
  left_inv := by decide
  right_inv := by decide

/-- The solid tori of the H-tree: at the end `b` of the edges `0`, `1`, `2` the solid tori
`Clasper.slotTube (k, b)` at the slots `k = 0`, `1`, `2` of the node `0`, and at the end `b` of
the edges `3`, `4` the images of the solid tori at the slots `1`, `2` under the half turn of the
band. -/
def hTube (x : Fin 5 × Bool) : ℝ × ℂ → ℝ × ℂ := hPairs (hIdx x)

/-- The ten solid tori `Clasper.hTube` are a system of solid tori around the framed link of the
H-tree. -/
theorem isSurgeryTube_hTree :
    hTree.IsSurgeryTube (⋃ c, hexChart (hDir c) (hRe c) (hIm c) '' chartDomain c) hTube := by
  refine isSurgeryTube_hexLatticeClasper hTube ?_
  rintro (l | d | ⟨v, s⟩) t w -
  · fin_cases l
    · show slotRot 1 (stdFlip false (stdTube (t, w))) =
        hexChart 5 (-1) 1 (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero, hexChart_eq_slotRot_stdFlip 1 (by decide) (by decide) (by decide)]
    · show slotRot 2 (stdFlip false (stdTube (t, w))) =
        hexChart 7 (-1) (-1) (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero, hexChart_eq_slotRot_stdFlip 2 (by decide) (by decide) (by decide)]
    · show stdFlip false (slotRot 1 (stdFlip false (stdTube (t, w)))) =
        hexChart 8 3 (-1) (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero, hexChart_eq_stdFlip_hexChart (k := 5) (m := -1) (n := 1) (by decide)
        (by decide) (by decide), hexChart_eq_slotRot_stdFlip 1 (by decide) (by decide) (by decide)]
    · show stdFlip false (slotRot 2 (stdFlip false (stdTube (t, w)))) =
        hexChart 10 3 1 (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero, hexChart_eq_stdFlip_hexChart (k := 7) (m := -1) (n := -1) (by decide)
        (by decide) (by decide), hexChart_eq_slotRot_stdFlip 2 (by decide) (by decide) (by decide)]
  · exact d.elim0
  · fin_cases v
    · fin_cases s
      · show slotRot 0 (stdTube (t, w)) = hexChart 0 0 0 (slotRot 0 (stdTube (t, w)))
        rw [hexChart_zero]
        rfl
      · show slotRot 1 (stdTube (t, w)) = hexChart 0 0 0 (slotRot 1 (stdTube (t, w)))
        rw [hexChart_zero]
        rfl
      · show slotRot 2 (stdTube (t, w)) = hexChart 0 0 0 (slotRot 2 (stdTube (t, w)))
        rw [hexChart_zero]
        rfl
    · fin_cases s
      · show slotRot 0 (stdFlip false (stdTube (t, w))) =
          hexChart 3 2 0 (slotRot 0 (stdTube (t, w)))
        rw [slotRot_zero, slotRot_zero, hexChart_eq_stdFlip_hexChart (k := 0) (m := 0) (n := 0)
          (by decide) (by decide) (by decide), hexChart_zero]
        rfl
      · show stdFlip false (slotRot 1 (stdTube (t, w))) =
          hexChart 3 2 0 (slotRot 1 (stdTube (t, w)))
        rw [hexChart_eq_stdFlip_hexChart (k := 0) (m := 0) (n := 0) (by decide) (by decide)
          (by decide), hexChart_zero]
        rfl
      · show stdFlip false (slotRot 2 (stdTube (t, w))) =
          hexChart 3 2 0 (slotRot 2 (stdTube (t, w)))
        rw [hexChart_eq_stdFlip_hexChart (k := 0) (m := 0) (n := 0) (by decide) (by decide)
          (by decide), hexChart_zero]
        rfl

/-! ### The surgery on the H-tree -/

/-- The surgery along the ten solid tori of the H-tree is realised inside the model space, by a
map which is the identity outside a compact set: the composite of the surgery maps of the four
clasps between a node and a leaf and of the surgery map of the clasp between the two nodes. -/
theorem exists_isSupportedExchange_hTube :
    ∃ (ν : Fin 5 × Bool → ℝ × ℂ → ℝ × ℂ) (f : ℝ × ℂ → ℝ × ℂ) (S : Set (ℝ × ℂ)),
      IsSupportedExchange stdOr hTube ν f S := by
  have hF := stdFlip_false_injective
  have h0 := isSupportedExchange_slotSurgery 0
  have h1 := isSupportedExchange_slotSurgery 1
  have h2 := isSupportedExchange_slotSurgery 2
  have g1 := h1.map contMDiff_stdFlip_false hF preservesAt_stdFlip_false
  have g2 := h2.map contMDiff_stdFlip_false hF preservesAt_stdFlip_false
  have d12 : Disjoint (slotRot 1 '' claspSupport) (slotRot 2 '' claspSupport) :=
    disjoint_slotRot_claspSupport (by decide)
  have d10 : Disjoint (slotRot 1 '' claspSupport) (slotRot 0 '' claspSupport) :=
    disjoint_slotRot_claspSupport (by decide)
  have d20 : Disjoint (slotRot 2 '' claspSupport) (slotRot 0 '' claspSupport) :=
    disjoint_slotRot_claspSupport (by decide)
  have r1 : ∀ {p : ℝ × ℂ}, p ∈ slotRot 1 '' claspSupport → p.2.re < 2 :=
    re_lt_two_of_mem_slotRot_claspSupport (by decide)
  have r2 : ∀ {p : ℝ × ℂ}, p ∈ slotRot 2 '' claspSupport → p.2.re < 2 :=
    re_lt_two_of_mem_slotRot_claspSupport (by decide)
  have hflip : ∀ {p : ℝ × ℂ}, p.2.re < 2 → ¬ (stdFlip false p).2.re < 2 := fun {p} hp h => by
    rw [stdFlip_false] at h
    have e : ((26 / 5 : ℂ) - p.2).re = 26 / 5 - p.2.re := by simp
    have h' : ((26 / 5 : ℂ) - p.2).re < 2 := h
    rw [e] at h'
    linarith
  -- the pairs at the slots `1` and `2` of the node `0`
  have h12 := h1.comp h2 fun b t w hw hmem =>
    Set.disjoint_left.1 d12 hmem (slotTube_mem (2, b) t hw.le)
  -- the pair at the slot `1` of the node `1`
  have h123 := h12.comp g1 fun b t w hw hmem =>
    hflip (r1 (slotTube_mem (1, b) t hw.le)) (hmem.elim (fun h => r1 h) fun h => r2 h)
  -- the pair at the slot `2` of the node `1`
  have h1234 := h123.comp g2 fun b t w hw hmem => by
    rcases hmem with hmem | ⟨q, hq, hqe⟩
    · exact hflip (r2 (slotTube_mem (2, b) t hw.le)) (hmem.elim (fun h => r1 h) fun h => r2 h)
    · rw [hF hqe] at hq
      exact Set.disjoint_left.1 d12 hq (slotTube_mem (2, b) t hw.le)
  -- the pair of the edge between the two nodes
  have hall := h1234.comp h0 fun b t w hw hmem => by
    have hm : ∀ b, slotTube (0, b) (t, w) ∈ slotRot 0 '' claspSupport := fun b =>
      slotTube_mem (0, b) t hw.le
    have hflipmem : ∀ k : Fin 3,
        slotTube (0, b) (t, w) ∈ stdFlip false '' (slotRot k '' claspSupport) →
          slotTube (0, !b) (t, w) ∈ slotRot k '' claspSupport := by
      rintro k ⟨q, hq, hqe⟩
      rw [← stdFlip_slotTube_zero, ← hqe, stdFlip_stdFlip]
      exact hq
    rcases hmem with ((hmem | hmem) | hmem) | hmem
    · exact Set.disjoint_left.1 d10 hmem (hm b)
    · exact Set.disjoint_left.1 d20 hmem (hm b)
    · exact Set.disjoint_left.1 d10 (hflipmem 1 hmem) (hm _)
    · exact Set.disjoint_left.1 d20 (hflipmem 2 hmem) (hm _)
  exact ⟨_, _, _, hall.reindex hIdx⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **Surgery on a tree clasper with two nodes and unknotted, unlinked leaves gives the manifold
back.**  The image of the H-tree under a smooth injective map `j` of the model space into an
oriented 3-manifold `(M, oM)` which preserves orientation has `(M, oM)` itself as a surgery
result: each of the four leaves bounds a disc in the image of `j` which meets nothing else, and
the surgery along the ten solid tori of the clasper is realised by a map of `M` which moves only
points of the image of a compact set. -/
theorem isSurgeryResult_map_hTree {γ : Set M} {j : ℝ × ℂ → M}
    (hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ j) (hinj : Function.Injective j)
    (hor : stdOr.Preserves oM j) (hint : ∀ x, j x ∈ (𝓡 3).interior M)
    (hγ : ∀ x, j x ∈ γ ↔ x ∈ (∅ : Set (ℝ × ℂ))) :
    (hTree.map oM γ j hj hinj hor hint hγ).IsSurgeryResult oM := by
  obtain ⟨ν, f, S, h⟩ := exists_isSupportedExchange_hTube
  exact isSurgeryTube_hTree.isSurgeryResult_map_of_isTubeExchange h.exchange h.isCompact
    h.apply_of_notMem hj hinj hor hint hγ

end Manifold

/-- Every non-empty closed oriented 3-manifold is obtained from itself by a `Y_2`-surgery: the
surgery on a tree clasper with two nodes in a coordinate ball whose four leaves are unknotted
and unlinked. -/
theorem isYSurgery_two_self (M : BordismB.ClosedOrientedManifold 3) [Nonempty M.carrier] :
    IsYSurgery 2 M M := by
  obtain ⟨j, hj, hinj, hor, -⟩ :=
    exists_modelEmbedding M.orientation (Classical.arbitrary M.carrier)
  have hint : ∀ x, j x ∈ (𝓡 3).interior M.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hcon : IsConnected (hTree.map M.orientation (∅ : Set M.carrier) j hj hinj hor hint
      (fun _ => Iff.rfl)).carrier := by
    rw [GraphClasper.carrier_map]
    exact isConnected_hTree_carrier.image _ hj.continuous.continuousOn
  exact ⟨_, hcon, (GraphClasper.isAllowable_iff_of_isConnected hcon).2 ⟨rfl, Nat.zero_lt_two⟩,
    rfl, isSurgeryResult_map_hTree hj hinj hor hint fun _ => Iff.rfl⟩

end Clasper
