/-
A tree clasper has one edge less than it has constituents.
-/
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Topology.SqrtSection

/-!
# The count of a tree clasper

A tree clasper is a connected graph clasper whose nodes and edges form a simply connected set.
This file proves that it has exactly one edge less than it has constituents (leaves, disk-leaves
and nodes), in a Hausdorff manifold.  Counting the ends of the edges, a tree clasper with `n`
nodes has `n + 2` leaves and disk-leaves; a strict tree clasper of degree `k`, which has `k - 1`
nodes, has `k + 1` disk-leaves.

That a connected graph clasper has at least as many edges as constituents but one is
`Clasper.IsAtlas.card_le`.  The other inequality says that no edge lies on a cycle, and is
proved as follows.  Fix an edge `e`.

* The turn along the band of `e` (`Clasper.bandPos`) defines a continuous map from the union of
  the nodes and the edges to the circle, which is `1` off the middle third of the band and winds
  once along it (`Clasper.IsAtlas.continuousOn_exp_bandPos`).
* Cut the band through its middle third (`Clasper.cutPiece`).  If the two thirds of the band
  that remain were linked by a chain of pieces, nodes and bands, each meeting the next, there
  would be a path from the one to the other along which the map to the circle is `1`; together
  with the path through the middle third it would give two paths with the same end points whose
  images in the circle have lifts with different end points.  This is impossible in a simply
  connected set (`Clasper.IsAtlas.not_eqvGen_cutPiece`).
* So for every edge there is a function on the constituents with different values at its two
  ends and equal values at the two ends of every other edge.  The coboundary map from the
  functions on the constituents to the functions on the edges is then onto, and its kernel
  contains the constants (`Clasper.card_add_one_le_of_bridges`).

## Main results

* `Clasper.IsAtlas.numEdges_add_one_le`: the inequality, for a surface with an atlas of star
  charts.
* `Clasper.GraphClasper.IsTree.numEdges_add_one`: a tree clasper has one edge less than
  constituents.
* `Clasper.GraphClasper.IsTree.numLeaves_add_numDiskLeaves`: a tree clasper with `n` nodes has
  `n + 2` leaves and disk-leaves.
* `Clasper.GraphClasper.IsTree.numDiskLeaves_eq`: a strict tree clasper with `n` nodes has
  `n + 2` disk-leaves.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Three general facts -/

/-- In a simply connected space, two paths with the same end points whose images under a map to
the circle are lifted by `θ` and `θ'`, starting at the same number, are lifted to paths with the
same end point. -/
theorem eq_of_circle_lift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (ρ : C(X, Circle)) {a b : X} (p p' : Path a b) (θ θ' : C(unitInterval, ℝ))
    (h : ∀ t, ρ (p t) = Circle.exp (θ t)) (h' : ∀ t, ρ (p' t) = Circle.exp (θ' t))
    (h0 : θ 0 = θ' 0) : θ 1 = θ' 1 := by
  have cov := Circle.isCoveringMap_exp
  have hp : p.Homotopic p' := SimplyConnectedSpace.paths_homotopic p p'
  have hmap : (p.map ρ.continuous).Homotopic (p'.map ρ.continuous) := hp.map _
  have hrel : ContinuousMap.HomotopicRel (p.map ρ.continuous).toContinuousMap
      (p'.map ρ.continuous).toContinuousMap {0, 1} := hmap
  have h₀ : (p.map ρ.continuous).toContinuousMap 0 = Circle.exp (θ 0) := by
    simpa using h 0
  have h₁ : (p'.map ρ.continuous).toContinuousMap 0 = Circle.exp (θ 0) := by
    rw [h0]
    simpa using h' 0
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel (θ 0) h₀ h₁
  have e₀ : θ = cov.liftPath (p.map ρ.continuous).toContinuousMap (θ 0) h₀ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (h t).symm, rfl⟩
  have e₁ : θ' = cov.liftPath (p'.map ρ.continuous).toContinuousMap (θ 0) h₁ := by
    rw [cov.eq_liftPath_iff']
    exact ⟨funext fun t => (h' t).symm, h0.symm⟩
  rw [← e₀, ← e₁] at key
  exact key

/-- Two points of two sets of a family of path connected sets are joined in the union of the
family when the two sets are linked by a chain of sets of the family, each meeting the next. -/
theorem joinedIn_iUnion_of_eqvGen {X : Type*} [TopologicalSpace X] {ι : Type*} {P : ι → Set X}
    (hP : ∀ i, IsPathConnected (P i)) {i j : ι}
    (h : Relation.EqvGen (fun i j => (P i ∩ P j).Nonempty) i j) {a b : X} (ha : a ∈ P i)
    (hb : b ∈ P j) : JoinedIn (⋃ i, P i) a b := by
  induction h generalizing a b with
  | rel i j hij =>
    obtain ⟨z, hzi, hzj⟩ := hij
    exact (((hP i).joinedIn a ha z hzi).mono (subset_iUnion P i)).trans
      (((hP j).joinedIn z hzj b hb).mono (subset_iUnion P j))
  | refl i => exact ((hP i).joinedIn a ha b hb).mono (subset_iUnion P i)
  | symm i j _ ih => exact (ih hb ha).symm
  | trans i k j _ _ ih1 ih2 =>
    obtain ⟨z, hz⟩ := (hP k).nonempty
    exact (ih1 ha hz).trans (ih2 hz hb)

/-- A finite family of edges between the points of a nonempty finite set, in which every edge is
a bridge: for each edge some real function on the points takes different values, say with
difference `1`, at its two ends and equal values at the two ends of every other edge.  Then there
are fewer edges than points. -/
theorem card_add_one_le_of_bridges {V : Type*} [Fintype V] [Nonempty V] {n : ℕ}
    (s t : Fin n → V)
    (h : ∀ e, ∃ f : V → ℝ, f (t e) - f (s e) = 1 ∧ ∀ e', e' ≠ e → f (t e') = f (s e')) :
    n + 1 ≤ Fintype.card V := by
  classical
  choose f hf1 hf2 using h
  let δ : (V → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun g e => g (t e) - g (s e)
      map_add' := fun g g' => by
        funext e
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c g => by
        funext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hsurj : Function.Surjective δ := by
    intro g
    refine ⟨∑ e, g e • f e, ?_⟩
    funext e'
    show (∑ e, g e • f e) (t e') - (∑ e, g e • f e) (s e') = g e'
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e']
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, hf1 e', mul_one]
    · intro e _ hne
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hf2 e e' (fun h => hne h.symm), sub_self]
    · intro h
      exact absurd (Finset.mem_univ e') h
  have hrank := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
  have hker : 0 < Module.finrank ℝ (LinearMap.ker δ) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨fun _ => 1, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      funext e
      show (1 : ℝ) - 1 = 0
      ring
    · intro h0
      have h1 := congrArg (fun x : LinearMap.ker δ => (x : V → ℝ) (Classical.arbitrary V)) h0
      simp at h1
  omega

/-! ### The standard band and the slots -/

/-- The standard band lies in the box on which the charts at the two ends of an edge overlap. -/
theorem mem_stdOverlap_of_mem_stdBand {p : ℝ × ℂ} (hp : p ∈ stdBand) : p ∈ stdOverlap :=
  ⟨by rw [hp.1]; simp, by linarith [hp.2.1], by linarith [hp.2.2.1],
    lt_of_le_of_lt hp.2.2.2 (by norm_num)⟩

/-- The boxes around the bands at two distinct slots are disjoint: if the rotations to two slots
carry two points of the box to the same point, the slots are the same. -/
theorem slot_eq_of_slotRot_eq {k k' : Fin 3} {q q' : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (hq' : q' ∈ stdOverlap) (h : slotRot k q = slotRot k' q') : k = k' := by
  by_contra hne
  have h2 : slotDir k * q.2 = slotDir k' * q'.2 := congrArg Prod.snd h
  have h3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  obtain ⟨-, a1, -, a2⟩ := hq
  obtain ⟨-, b1, -, b2⟩ := hq'
  rw [abs_lt] at b2
  rcases slotDir_eq_mul_of_ne hne with hd | hd
  · rw [hd, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    have h5 : q.2.re = -1 / 2 * q'.2.re - Real.sqrt 3 / 2 * q'.2.im := by
      rw [h4, Complex.mul_re]
    nlinarith
  · rw [hd, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    have h5 : q.2.re = -1 / 2 * q'.2.re - -(Real.sqrt 3 / 2) * q'.2.im := by
      rw [h4, Complex.mul_re]
    nlinarith

/-- A point of the plane of height `0` at distance at most `2` from the axis, turned to any slot,
lies in the standard disc. -/
theorem slotRot_mem_stdDisc_of_norm_le_two (k : Fin 3) {p : ℝ × ℂ} (h1 : p.1 = 0)
    (h2 : ‖p.2‖ ≤ 2) : slotRot k p ∈ stdDisc := by
  have hn : ‖slotDir k * p.2‖ = ‖p.2‖ := by rw [norm_mul, norm_slotDir, one_mul]
  refine ⟨h1, ?_, fun k' => ?_⟩
  · show ‖slotDir k * p.2‖ ≤ 29 / 10
    rw [hn]
    linarith
  · show ((starRingEnd ℂ) (slotDir k') * (slotDir k * p.2)).re ≤ 2
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hn, RCLike.norm_conj, norm_slotDir, one_mul]
    exact h2

/-- A point of the standard band which, turned to a slot, lies in the standard disc lies on the
chord along which the band is attached. -/
theorem re_eq_two_of_slotRot_mem_stdDisc {k : Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdBand)
    (h : slotRot k q ∈ stdDisc) : q.2.re = 2 := by
  have h1 : ((starRingEnd ℂ) (slotDir k) * (slotDir k * q.2)).re ≤ 2 := h.2.2 k
  have h2 : (starRingEnd ℂ) (slotDir k) * (slotDir k * q.2) = q.2 := by
    rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (slotDir k)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_slotDir]
    simp
  rw [h2] at h1
  linarith [hq.2.1]

/-- The symmetries of the band reverse the coordinate along the band about its middle `13/5`. -/
theorem re_snd_stdFlip (b : Bool) (q : ℝ × ℂ) : (stdFlip b q).2.re = 26 / 5 - q.2.re := by
  cases b <;> simp [stdFlip]

/-- A point of the standard band whose image under a symmetry of the band, turned to a slot, lies
in the standard disc lies on the far short side of the band. -/
theorem re_eq_of_slotRot_stdFlip_mem_stdDisc {k : Fin 3} {b : Bool} {q : ℝ × ℂ}
    (hq : q ∈ stdBand) (h : slotRot k (stdFlip b q) ∈ stdDisc) : q.2.re = 16 / 5 := by
  have h1 := re_eq_two_of_slotRot_mem_stdDisc (stdFlip_mem_stdBand b hq) h
  rw [re_snd_stdFlip] at h1
  linarith

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-! ### The band of an edge in the charts at its two ends -/

/-- A point of the band at a place `x`, seen in the chart at `x`, is seen in another chart only
as the same point of the same chart, or in the chart at the other end of the edge as its image
under the symmetry of the band. -/
theorem IsAtlas.eq_or_of_band_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand)
    {c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p' : ℝ × ℂ} (hp' : p' ∈ chartDomain c')
    (heq : χ (endConstituent x) (slotRot (endSlot x) q) = χ c' p') :
    (c' = endConstituent x ∧ p' = slotRot (endSlot x) q) ∨
      ∃ y, y ≠ x ∧ (ends y).1 = (ends x).1 ∧ endConstituent y = c' ∧
        p' = slotRot (endSlot y) (stdFlip (twist (ends x).1) q) := by
  have hp : slotRot (endSlot x) q ∈ chartDomain (endConstituent x) :=
    slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq)
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hp hp').1 heq with
    ⟨hc, hpp⟩ | ⟨x', y, hne, hedge, hcx, hcy, q₀, hq₀, e1, e2⟩
  · exact Or.inl ⟨hc.symm, hpp.symm⟩
  · have hk : endSlot x = endSlot x' :=
      slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hq) hq₀ e1
    obtain rfl : x' = x := eq_of_endConstituent_eq_of_endSlot_eq hcx hk.symm
    obtain rfl : q = q₀ := slotRot_injective _ e1
    exact Or.inr ⟨y, hne.symm, hedge.symm, hcy, e2⟩

/-- A point of the band of an edge, seen in the charts at the two ends of the edge. -/
theorem IsAtlas.band_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hne : x ≠ y) (hxy : (ends x).1 = (ends y).1)
    {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    χ (endConstituent x) (slotRot (endSlot x) q) =
      χ (endConstituent y) (slotRot (endSlot y) (stdFlip (twist (ends x).1) q)) := by
  have hp : slotRot (endSlot x) q ∈ chartDomain (endConstituent x) :=
    slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq)
  have hp' : slotRot (endSlot y) (stdFlip (twist (ends x).1) q) ∈
      chartDomain (endConstituent y) :=
    slotRot_image_stdBand_subset_chartDomain y (mem_image_of_mem _ (stdFlip_mem_stdBand _ hq))
  exact (h.2.2.2.2.2.2.1 _ _ _ _ hp hp').2
    (Or.inr ⟨x, y, hne, hxy, rfl, rfl, q, mem_stdOverlap_of_mem_stdBand hq, rfl, rfl⟩)

/-- The chart at a place is injective on the band at that place. -/
theorem IsAtlas.band_injOn (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    InjOn (fun q => χ (endConstituent x) (slotRot (endSlot x) q)) stdBand := by
  intro q hq q' hq' heq
  have hp' : slotRot (endSlot x) q' ∈ chartDomain (endConstituent x) :=
    slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq')
  rcases h.eq_or_of_band_eq x hq hp' heq with ⟨-, e⟩ | ⟨y, hne, -, hc, e⟩
  · exact (slotRot_injective _ e).symm
  · have hk : endSlot x = endSlot y := slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hq')
      (mem_stdOverlap_of_mem_stdBand (stdFlip_mem_stdBand _ hq)) e
    exact absurd (eq_of_endConstituent_eq_of_endSlot_eq hc hk.symm) hne

/-- The band at a place meets a node only along its two short sides. -/
theorem IsAtlas.band_re_of_mem_node (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand) {v : Fin nn}
    (hv : χ (endConstituent x) (slotRot (endSlot x) q) ∈ node v) :
    q.2.re = 2 ∨ q.2.re = 16 / 5 := by
  rw [h.2.2.2.2.1 v] at hv
  obtain ⟨p', hp', e⟩ := hv
  rcases h.eq_or_of_band_eq x hq
    (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)) hp') e.symm with ⟨-, e'⟩ | ⟨y, -, -, -, e'⟩
  · rw [e'] at hp'
    exact Or.inl (re_eq_two_of_slotRot_mem_stdDisc hq hp')
  · rw [e'] at hp'
    exact Or.inr (re_eq_of_slotRot_stdFlip_mem_stdDisc hq hp')

/-- The bands of two distinct edges are disjoint. -/
theorem IsAtlas.band_notMem_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand) {e' : Fin ne}
    (he' : e' ≠ (ends x).1) : χ (endConstituent x) (slotRot (endSlot x) q) ∉ edge e' := by
  intro hmem
  have h6 := h.2.2.2.2.2.1 (ends.symm (e', false))
  rw [Equiv.apply_symm_apply] at h6
  rw [h6] at hmem
  obtain ⟨_, ⟨q', hq', rfl⟩, e⟩ := hmem
  have hp' : slotRot (endSlot (ends.symm (e', false))) q' ∈
      chartDomain (endConstituent (ends.symm (e', false))) :=
    slotRot_image_stdBand_subset_chartDomain _ (mem_image_of_mem _ hq')
  have key : ∀ y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, (ends y).1 = (ends x).1 →
      y ≠ ends.symm (e', false) := by
    intro y hy heq
    rw [heq, Equiv.apply_symm_apply] at hy
    exact he' hy
  rcases h.eq_or_of_band_eq x hq hp' e.symm with ⟨hc, e1⟩ | ⟨y, -, hy, hc, e1⟩
  · have hk := slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hq')
      (mem_stdOverlap_of_mem_stdBand hq) e1
    exact key x rfl (eq_of_endConstituent_eq_of_endSlot_eq hc hk).symm
  · have hk := slot_eq_of_slotRot_eq (mem_stdOverlap_of_mem_stdBand hq')
      (mem_stdOverlap_of_mem_stdBand (stdFlip_mem_stdBand _ hq)) e1
    exact key y hy (eq_of_endConstituent_eq_of_endSlot_eq hc.symm hk).symm

/-! ### The turn along the band of an edge -/

/-- The turn along the standard band: `0` on the third of the band next to its own chord, `1` on
the third next to the far chord, and increasing from `0` to `1` in between. -/
def bandTurn (q : ℝ × ℂ) : ℝ := max 0 (min 1 (5 / 2 * (q.2.re - 12 / 5)))

/-- The turn along the standard band is continuous. -/
theorem continuous_bandTurn : Continuous bandTurn :=
  continuous_const.max (continuous_const.min
    (continuous_const.mul ((Complex.continuous_re.comp continuous_snd).sub continuous_const)))

/-- The turn is `0` on the third of the band next to its own chord. -/
theorem bandTurn_of_re_le {q : ℝ × ℂ} (h : q.2.re ≤ 12 / 5) : bandTurn q = 0 := by
  unfold bandTurn
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

/-- The turn is `1` on the third of the band next to the far chord. -/
theorem bandTurn_of_le_re {q : ℝ × ℂ} (h : 14 / 5 ≤ q.2.re) : bandTurn q = 1 := by
  unfold bandTurn
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

open Classical in
/-- The turn along the band at the place `x`, as a function on the manifold: the turn of the
point of the standard band that the chart at `x` carries to the given point, and `0` off the
band. -/
def bandPos (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (y : M) : ℝ :=
  if hy : ∃ q ∈ stdBand, χ (endConstituent x) (slotRot (endSlot x) q) = y then
    bandTurn (Classical.choose hy) else 0

/-- The turn along the band at a place, at the image of a point of the standard band under the
chart at that place. -/
theorem IsAtlas.bandPos_apply (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    bandPos χ x (χ (endConstituent x) (slotRot (endSlot x) q)) = bandTurn q := by
  have hy : ∃ q' ∈ stdBand, χ (endConstituent x) (slotRot (endSlot x) q') =
      χ (endConstituent x) (slotRot (endSlot x) q) := ⟨q, hq, rfl⟩
  rw [bandPos, dif_pos hy]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hy
  rw [h.band_injOn x h1 hq h2]

/-- The circle-valued turn along the band at the place `x` is `1` at the points of the nodes. -/
theorem IsAtlas.exp_bandPos_of_mem_node (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {v : Fin nn} {y : M} (hy : y ∈ node v) :
    Circle.exp (2 * Real.pi * bandPos χ x y) = 1 := by
  by_cases hq : ∃ q ∈ stdBand, χ (endConstituent x) (slotRot (endSlot x) q) = y
  · obtain ⟨q, hq, rfl⟩ := hq
    rw [h.bandPos_apply x hq]
    rcases h.band_re_of_mem_node x hq hy with h2 | h2
    · rw [bandTurn_of_re_le (by linarith), mul_zero, Circle.exp_zero]
    · rw [bandTurn_of_le_re (by linarith), mul_one, Circle.exp_two_pi]
  · rw [bandPos, dif_neg hq, mul_zero, Circle.exp_zero]

/-- The circle-valued turn along the band at the place `x` is `1` at the points of the other
edges. -/
theorem IsAtlas.exp_bandPos_of_mem_edge (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {e' : Fin ne} (he' : e' ≠ (ends x).1) {y : M}
    (hy : y ∈ edge e') : Circle.exp (2 * Real.pi * bandPos χ x y) = 1 := by
  have hq : ¬ ∃ q ∈ stdBand, χ (endConstituent x) (slotRot (endSlot x) q) = y := by
    rintro ⟨q, hq, rfl⟩
    exact h.band_notMem_edge x hq he' hy
  rw [bandPos, dif_neg hq, mul_zero, Circle.exp_zero]

/-- The circle-valued turn along the band at a place is continuous on the union of the nodes and
the edges. -/
theorem IsAtlas.continuousOn_exp_bandPos [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ContinuousOn (fun y => Circle.exp (2 * Real.pi * bandPos χ x y))
      ((⋃ v, node v) ∪ ⋃ e, edge e) := by
  have hcont : ContinuousOn (fun q => χ (endConstituent x) (slotRot (endSlot x) q)) stdBand :=
    ((h.1 (endConstituent x)).continuousOn.comp (contDiff_slotRot _).continuous.continuousOn
      fun q hq => slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq))
  have hnode : ∀ v, IsClosed (node v) := fun v => by
    rw [h.2.2.2.2.1 v]
    exact (isCompact_stdDisc.image_of_continuousOn ((h.1 _).continuousOn.mono
      (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v))))).isClosed
  have hedgec : ∀ e, IsClosed (edge e) := fun e => by
    have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h6
    rw [h6]
    exact ((isCompact_stdBand.image (contDiff_slotRot _).continuous).image_of_continuousOn
      ((h.1 _).continuousOn.mono (slotRot_image_stdBand_subset_chartDomain _))).isClosed
  have e1 : ((⋃ v, node v) ∪ ⋃ e, edge e) =
      ⋃ i : Fin nn ⊕ Fin ne, Sum.elim node edge i := by
    ext y
    simp only [mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
  rw [e1]
  refine (locallyFinite_of_finite _).continuousOn_iUnion ?_ ?_
  · rintro (v | e)
    · exact hnode v
    · exact hedgec e
  · rintro (v | e)
    · exact continuousOn_const.congr fun y hy => h.exp_bandPos_of_mem_node x hy
    · by_cases he : e = (ends x).1
      · subst he
        have h6 := h.2.2.2.2.2.1 x
        show ContinuousOn _ (edge (ends x).1)
        rw [h6, image_image]
        refine SqrtSection.continuousOn_image_of_comp isCompact_stdBand hcont ?_
        have e2 : ∀ q ∈ stdBand, ((fun y => Circle.exp (2 * Real.pi * bandPos χ x y)) ∘
            fun q => χ (endConstituent x) (slotRot (endSlot x) q)) q =
            Circle.exp (2 * Real.pi * bandTurn q) := fun q hq => by
          show Circle.exp (2 * Real.pi * bandPos χ x _) = _
          rw [h.bandPos_apply x hq]
        refine ContinuousOn.congr ?_ e2
        exact (Circle.exp.continuous.comp (continuous_const.mul continuous_bandTurn)).continuousOn
      · exact continuousOn_const.congr fun y hy => h.exp_bandPos_of_mem_edge x he hy

/-! ### The union of the nodes and the edges, cut through the middle of an edge -/

/-- The pieces of the union of the nodes and the edges after the band of the edge `e` has been
cut through its middle third: for a place `x`, the band at `x`, or only its third next to `x`
when it is the band of `e`; and the nodes. -/
def cutPiece (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (node : Fin nn → Set M)
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (e : Fin ne) :
    (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Fin nn → Set M :=
  Sum.elim (fun x => (fun q => χ (endConstituent x) (slotRot (endSlot x) q)) ''
    {q | q ∈ stdBand ∧ ((ends x).1 = e → q.2.re ≤ 12 / 5)}) node

/-- The index of the piece at a constituent: its band for a leaf and for a disk-leaf, itself
for a node. -/
def cutPieceIndex : Fin nl ⊕ Fin nd ⊕ Fin nn → (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Fin nn :=
  Sum.elim (fun l => Sum.inl (Sum.inl l))
    (Sum.elim (fun d => Sum.inl (Sum.inr (Sum.inl d))) (fun v => Sum.inr v))

/-- The pieces of the cut surface are path connected. -/
theorem IsAtlas.isPathConnected_cutPiece (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (e : Fin ne) (i : (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Fin nn) :
    IsPathConnected (cutPiece χ node ends e i) := by
  rcases i with x | v
  · have hconv : Convex ℝ {q : ℝ × ℂ | q ∈ stdBand ∧ ((ends x).1 = e → q.2.re ≤ 12 / 5)} := by
      by_cases he : (ends x).1 = e
      · have e1 : {q : ℝ × ℂ | q ∈ stdBand ∧ ((ends x).1 = e → q.2.re ≤ 12 / 5)} =
            stdBand ∩ {q | q.2.re ≤ 12 / 5} := by
          ext q
          simp [he]
        rw [e1]
        refine convex_stdBand.inter ?_
        intro p hp q hq a b ha hb hab
        have e2 : (a • p + b • q).2.re = a * p.2.re + b * q.2.re := by simp
        show (a • p + b • q).2.re ≤ 12 / 5
        rw [e2]
        have hp' : p.2.re ≤ 12 / 5 := hp
        have hq' : q.2.re ≤ 12 / 5 := hq
        nlinarith
      · have e1 : {q : ℝ × ℂ | q ∈ stdBand ∧ ((ends x).1 = e → q.2.re ≤ 12 / 5)} = stdBand := by
          ext q
          simp [he]
        rw [e1]
        exact convex_stdBand
    refine (hconv.isPathConnected ⟨(0, 2), two_mem_stdBand, fun _ => ?_⟩).image' ?_
    · show ((0 : ℝ), (2 : ℂ)).2.re ≤ 12 / 5
      norm_num
    · exact ((h.1 (endConstituent x)).continuousOn.comp
        (contDiff_slotRot _).continuous.continuousOn
        fun q hq => slotRot_image_stdBand_subset_chartDomain x (mem_image_of_mem _ hq)).mono
        fun q hq => hq.1
  · show IsPathConnected (node v)
    rw [h.2.2.2.2.1 v]
    exact (convex_stdDisc.isPathConnected ⟨_, zero_mem_stdDisc⟩).image'
      ((h.1 _).continuousOn.mono (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v))))

/-- The pieces of the cut surface lie in the union of the nodes and the edges. -/
theorem IsAtlas.cutPiece_subset (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (e : Fin ne) (i : (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Fin nn) :
    cutPiece χ node ends e i ⊆ (⋃ v, node v) ∪ ⋃ e, edge e := by
  rcases i with x | v
  · rintro _ ⟨q, hq, rfl⟩
    refine Or.inr (mem_iUnion.2 ⟨(ends x).1, ?_⟩)
    rw [h.2.2.2.2.2.1 x]
    exact mem_image_of_mem _ (mem_image_of_mem _ hq.1)
  · exact fun y hy => Or.inl (mem_iUnion.2 ⟨v, hy⟩)

/-- The circle-valued turn along the band of the edge `e`, seen from its first end, is `1` on
every piece of the cut surface. -/
theorem IsAtlas.exp_bandPos_of_mem_cutPiece
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (e : Fin ne)
    (i : (Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ⊕ Fin nn) {y : M}
    (hy : y ∈ cutPiece χ node ends e i) :
    Circle.exp (2 * Real.pi * bandPos χ (ends.symm (e, false)) y) = 1 := by
  have hx₁ : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  rcases i with x | v
  · obtain ⟨q, ⟨hq, hq'⟩, rfl⟩ := hy
    by_cases he : (ends x).1 = e
    · by_cases hx : x = ends.symm (e, false)
      · subst hx
        rw [h.bandPos_apply _ hq, bandTurn_of_re_le (hq' he), mul_zero, Circle.exp_zero]
      · show Circle.exp (2 * Real.pi * bandPos χ (ends.symm (e, false))
          (χ (endConstituent x) (slotRot (endSlot x) q))) = 1
        rw [h.band_eq hx (he.trans hx₁.symm) hq,
          h.bandPos_apply _ (stdFlip_mem_stdBand _ hq), bandTurn_of_le_re, mul_one,
          Circle.exp_two_pi]
        rw [re_snd_stdFlip]
        linarith [hq' he]
    · refine h.exp_bandPos_of_mem_edge _ (e' := (ends x).1) ?_ ?_
      · rw [hx₁]
        exact he
      · rw [h.2.2.2.2.2.1 x]
        exact mem_image_of_mem _ (mem_image_of_mem _ hq)
  · exact h.exp_bandPos_of_mem_node _ hy

/-- The piece at a constituent is linked with the band at each of its places. -/
theorem IsAtlas.eqvGen_cutPieceIndex (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (e : Fin ne) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    Relation.EqvGen (fun i j => (cutPiece χ node ends e i ∩ cutPiece χ node ends e j).Nonempty)
      (cutPieceIndex (endConstituent x)) (Sum.inl x) := by
  rcases x with l | d | ⟨v, k⟩
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.refl _
  · refine Relation.EqvGen.rel _ _ ⟨χ (Sum.inr (Sum.inr v)) (slotRot k (0, 2)), ?_, ?_⟩
    · show _ ∈ node v
      rw [h.2.2.2.2.1 v]
      exact mem_image_of_mem _ (slotRot_mem_stdDisc_of_norm_le_two k rfl (by simp))
    · refine ⟨(0, 2), ⟨two_mem_stdBand, fun _ => ?_⟩, rfl⟩
      show ((0 : ℝ), (2 : ℂ)).2.re ≤ 12 / 5
      norm_num

/-- The bands at the two ends of an edge other than `e` are the same piece. -/
theorem IsAtlas.eqvGen_cutPiece_of_ne (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {e e' : Fin ne} (he : e' ≠ e) :
    Relation.EqvGen (fun i j => (cutPiece χ node ends e i ∩ cutPiece χ node ends e j).Nonempty)
      (Sum.inl (ends.symm (e', false))) (Sum.inl (ends.symm (e', true))) := by
  have h1 : (ends (ends.symm (e', false))).1 = e' := by rw [Equiv.apply_symm_apply]
  have h2 : (ends (ends.symm (e', true))).1 = e' := by rw [Equiv.apply_symm_apply]
  have hne : ends.symm (e', false) ≠ ends.symm (e', true) := fun h' => by
    have := ends.symm.injective h'
    simp at this
  refine Relation.EqvGen.rel _ _ ⟨_, ⟨(0, 2), ⟨two_mem_stdBand, fun h' => ?_⟩, rfl⟩,
    ⟨_, ⟨stdFlip_mem_stdBand _ two_mem_stdBand, fun h' => ?_⟩,
      (h.band_eq hne (h1.trans h2.symm) two_mem_stdBand).symm⟩⟩
  · exact absurd (h1.symm.trans h') he
  · exact absurd (h2.symm.trans h') he

/-- The midpoints of the cross sections of the middle third of the standard band. -/
def bandMid (t : ℝ) : ℝ × ℂ := (0, ((12 / 5 + 2 / 5 * t : ℝ) : ℂ))

/-- The midpoints of the cross sections of the middle third lie in the standard band. -/
theorem bandMid_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : bandMid t ∈ stdBand := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show (2 : ℝ) ≤ (((12 / 5 + 2 / 5 * t : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    linarith
  · show (((12 / 5 + 2 / 5 * t : ℝ) : ℂ)).re ≤ 16 / 5
    rw [Complex.ofReal_re]
    linarith
  · show |(((12 / 5 + 2 / 5 * t : ℝ) : ℂ)).im| ≤ 21 / 10
    rw [Complex.ofReal_im, abs_zero]
    norm_num

/-- The coordinate along the band of the midpoints of the cross sections. -/
theorem bandMid_snd_re (t : ℝ) : (bandMid t).2.re = 12 / 5 + 2 / 5 * t := Complex.ofReal_re _

/-- The turn increases from `0` to `1` along the midpoints of the cross sections of the middle
third. -/
theorem bandTurn_bandMid {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : bandTurn (bandMid t) = t := by
  unfold bandTurn
  rw [bandMid_snd_re]
  have e : 5 / 2 * (12 / 5 + 2 / 5 * t - 12 / 5) = t := by ring
  rw [e, min_eq_right h1, max_eq_right h0]

/-- Cutting the band of an edge of a surface whose nodes and edges form a simply connected set
separates the two ends of the edge: the thirds of the band next to its two ends are not linked
by a chain of pieces of the cut surface.  Otherwise a path through these pieces and the path
through the middle of the band would be two paths with the same end points, along which the turn
of the band changes by `0` and by `1`. -/
theorem IsAtlas.not_eqvGen_cutPiece [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    [SimplyConnectedSpace ↥((⋃ v, node v) ∪ ⋃ e, edge e)] (e : Fin ne) :
    ¬ Relation.EqvGen
      (fun i j => (cutPiece χ node ends e i ∩ cutPiece χ node ends e j).Nonempty)
      (Sum.inl (ends.symm (e, false))) (Sum.inl (ends.symm (e, true))) := by
  intro hgen
  have h1 : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
  have h2 : (ends (ends.symm (e, true))).1 = e := by rw [Equiv.apply_symm_apply]
  have hne : ends.symm (e, false) ≠ ends.symm (e, true) := fun h' => by
    have := ends.symm.injective h'
    simp at this
  have hcont : ContinuousOn (fun q => χ (endConstituent (ends.symm (e, false)))
      (slotRot (endSlot (ends.symm (e, false))) q)) stdBand :=
    ((h.1 _).continuousOn.comp (contDiff_slotRot _).continuous.continuousOn
      fun q hq => slotRot_image_stdBand_subset_chartDomain _ (mem_image_of_mem _ hq))
  have ha : χ (endConstituent (ends.symm (e, false)))
      (slotRot (endSlot (ends.symm (e, false))) (bandMid 0)) ∈
      cutPiece χ node ends e (Sum.inl (ends.symm (e, false))) := by
    refine ⟨bandMid 0, ⟨bandMid_mem le_rfl zero_le_one, fun _ => ?_⟩, rfl⟩
    rw [bandMid_snd_re]
    norm_num
  have hb : χ (endConstituent (ends.symm (e, false)))
      (slotRot (endSlot (ends.symm (e, false))) (bandMid 1)) ∈
      cutPiece χ node ends e (Sum.inl (ends.symm (e, true))) := by
    rw [h.band_eq hne (h1.trans h2.symm) (bandMid_mem zero_le_one le_rfl)]
    refine ⟨_, ⟨stdFlip_mem_stdBand _ (bandMid_mem zero_le_one le_rfl), fun _ => ?_⟩, rfl⟩
    rw [re_snd_stdFlip, bandMid_snd_re]
    norm_num
  have hJ := joinedIn_iUnion_of_eqvGen (h.isPathConnected_cutPiece e) hgen ha hb
  have hsub : (⋃ i, cutPiece χ node ends e i) ⊆ (⋃ v, node v) ∪ ⋃ e, edge e :=
    iUnion_subset (h.cutPiece_subset e)
  have hmem : ∀ t : unitInterval, χ (endConstituent (ends.symm (e, false)))
      (slotRot (endSlot (ends.symm (e, false))) (bandMid t)) ∈
        (⋃ v, node v) ∪ ⋃ e, edge e := fun t => by
    refine Or.inr (mem_iUnion.2 ⟨e, ?_⟩)
    have h6 := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [h1] at h6
    rw [h6]
    exact mem_image_of_mem _ (mem_image_of_mem _ (bandMid_mem t.2.1 t.2.2))
  let μ : Path (⟨_, hsub (mem_iUnion.2 ⟨_, ha⟩)⟩ : ↥((⋃ v, node v) ∪ ⋃ e, edge e))
      ⟨_, hsub (mem_iUnion.2 ⟨_, hb⟩)⟩ :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (hcont.comp_continuous ?_ fun t => bandMid_mem t.2.1 t.2.2) _
        unfold bandMid
        fun_prop
      source' := by simp
      target' := by simp }
  let γ' : Path (⟨_, hsub (mem_iUnion.2 ⟨_, ha⟩)⟩ : ↥((⋃ v, node v) ∪ ⋃ e, edge e))
      ⟨_, hsub (mem_iUnion.2 ⟨_, hb⟩)⟩ :=
    { toFun := fun t => ⟨hJ.somePath t, hsub (hJ.somePath_mem t)⟩
      continuous_toFun := hJ.somePath.continuous.subtype_mk _
      source' := Subtype.ext hJ.somePath.source
      target' := Subtype.ext hJ.somePath.target }
  let ρ : C(↥((⋃ v, node v) ∪ ⋃ e, edge e), Circle) :=
    ⟨fun y => Circle.exp (2 * Real.pi * bandPos χ (ends.symm (e, false)) y.1),
      continuousOn_iff_continuous_domRestrict.1 (h.continuousOn_exp_bandPos _)⟩
  have key := eq_of_circle_lift ρ μ γ' ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
    (ContinuousMap.const _ 0) (fun t => ?_) (fun t => ?_) (by simp)
  · have h3 : 2 * Real.pi * ((1 : unitInterval) : ℝ) = 0 := key
    rw [Set.Icc.coe_one, mul_one] at h3
    linarith [Real.pi_pos]
  · show Circle.exp (2 * Real.pi * bandPos χ (ends.symm (e, false))
      (χ (endConstituent (ends.symm (e, false)))
        (slotRot (endSlot (ends.symm (e, false))) (bandMid t)))) = Circle.exp (2 * Real.pi * t)
    rw [h.bandPos_apply _ (bandMid_mem t.2.1 t.2.2), bandTurn_bandMid t.2.1 t.2.2]
  · show Circle.exp (2 * Real.pi * bandPos χ (ends.symm (e, false)) (hJ.somePath t)) =
      Circle.exp 0
    rw [Circle.exp_zero]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hJ.somePath_mem t)
    exact h.exp_bandPos_of_mem_cutPiece e i hi

/-- **The count of a simply connected graph.**  If the union of the nodes and the edges of a
surface with an atlas of star charts, in a Hausdorff manifold, is simply connected, then the
surface has fewer edges than constituents: every edge is a bridge. -/
theorem IsAtlas.numEdges_add_one_le [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    [SimplyConnectedSpace ↥((⋃ v, node v) ∪ ⋃ e, edge e)] (hV : 0 < nl + nd + nn) :
    ne + 1 ≤ nl + nd + nn := by
  classical
  have hne : Nonempty (Fin nl ⊕ Fin nd ⊕ Fin nn) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have := Fintype.card_eq_zero_iff.2 hemp
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  have key := card_add_one_le_of_bridges (V := Fin nl ⊕ Fin nd ⊕ Fin nn) (n := ne)
    (fun e => endConstituent (ends.symm (e, false)))
    (fun e => endConstituent (ends.symm (e, true))) (fun e => ?_)
  · simpa only [Fintype.card_sum, Fintype.card_fin, add_assoc] using key
  · refine ⟨fun c => if Relation.EqvGen
      (fun i j => (cutPiece χ node ends e i ∩ cutPiece χ node ends e j).Nonempty)
      (cutPieceIndex c) (Sum.inl (ends.symm (e, false))) then 0 else 1, ?_, fun e' he' => ?_⟩
    · beta_reduce
      rw [if_pos (h.eqvGen_cutPieceIndex e _), if_neg, sub_zero]
      intro h'
      exact h.not_eqvGen_cutPiece e
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (h.eqvGen_cutPieceIndex e _)) h'))
    · have h' : Relation.EqvGen
          (fun i j => (cutPiece χ node ends e i ∩ cutPiece χ node ends e j).Nonempty)
          (cutPieceIndex (endConstituent (ends.symm (e', true))))
          (cutPieceIndex (endConstituent (ends.symm (e', false)))) :=
        Relation.EqvGen.trans _ _ _ (h.eqvGen_cutPieceIndex e _)
          (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.symm _ _ (h.eqvGen_cutPiece_of_ne he'))
            (Relation.EqvGen.symm _ _ (h.eqvGen_cutPieceIndex e _)))
      beta_reduce
      refine if_congr ⟨fun h'' => ?_, fun h'' => ?_⟩ rfl rfl
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h') h''
      · exact Relation.EqvGen.trans _ _ _ h' h''

end Atlas

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **A tree clasper has one edge less than it has constituents**, in a Hausdorff manifold: the
leaves, the disk-leaves and the nodes, joined by the edges, form a tree. -/
theorem IsTree.numEdges_add_one [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree) :
    G.numEdges + 1 = G.numLeaves + G.numDiskLeaves + G.numNodes := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hsc : SimplyConnectedSpace ↥((⋃ v, G.node v) ∪ ⋃ e, G.edge e) := hT.2
  have h1 := h.card_le hT.1
  have h2 := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  have hV : 0 < G.numLeaves + G.numDiskLeaves + G.numNodes := by
    by_contra h0
    have hl : G.numLeaves = 0 := by omega
    have hd : G.numDiskLeaves = 0 := by omega
    have hn : G.numNodes = 0 := by omega
    have he : G.numEdges = 0 := by omega
    obtain ⟨y, hy⟩ := hT.1.nonempty
    rcases hy with ((hy | hy) | hy) | hy
    · obtain ⟨l, -⟩ := mem_iUnion.1 hy
      exact (hl ▸ l).elim0
    · obtain ⟨d, -⟩ := mem_iUnion.1 hy
      exact (hd ▸ d).elim0
    · obtain ⟨v, -⟩ := mem_iUnion.1 hy
      exact (hn ▸ v).elim0
    · obtain ⟨e, -⟩ := mem_iUnion.1 hy
      exact (he ▸ e).elim0
  have h3 := h.numEdges_add_one_le hV
  omega

/-- A tree clasper with `n` nodes has `n + 2` leaves and disk-leaves, in a Hausdorff manifold. -/
theorem IsTree.numLeaves_add_numDiskLeaves [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree) :
    G.numLeaves + G.numDiskLeaves = G.numNodes + 2 := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have h1 := hT.numEdges_add_one
  have h2 := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  omega

/-- A strict tree clasper with `n` nodes has `n + 2` disk-leaves, in a Hausdorff manifold: a
strict tree clasper of degree `k` has `k - 1` nodes and `k + 1` disk-leaves. -/
theorem IsTree.numDiskLeaves_eq [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree)
    (hS : G.IsStrict) : G.numDiskLeaves = G.numNodes + 2 := by
  have h1 := hT.numLeaves_add_numDiskLeaves
  have h2 := hS.2
  omega

end GraphClasper

end Clasper
