/-
Tree claspers in `ℝ × ℂ` stacked on one another: a flat tree clasper and, above it, a translate
of another one.
-/
import Canon.Clasper.TreeClasper
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.TreeExamples
import Canon.Lemmas.Clasper.SchemeExamples
import Canon.Lemmas.Clasper.PairOfPants
import Canon.Lemmas.Clasper.HTree
import Canon.Lemmas.Clasper.MoebiusLoop

/-!
# Stacked tree claspers

Two graph claspers for the same set are apart if they have atlases covering disjoint
neighbourhoods; their union is then a graph clasper.  The flat tree claspers of the model space
`ℝ × ℂ` lie between the heights `-1` and `1`, with their neighbourhoods.  A set of vertical
lines, or the empty set, is preserved by the translation by `3` upwards, so a tree clasper for
such a set has a translate for the same set, and any flat tree clasper is apart from the
translate of another one.

## Main definitions and results

* `Clasper.GraphClasper.isCompact_carrier`: the surface of a graph clasper is compact.
* `Clasper.GraphClasper.Apart`, `Clasper.TreeClasper.pairwise_disjoint_pair`: graph claspers
  that are apart, and the disjointness of two tree claspers that are apart.
* `Clasper.raiseMap`, `Clasper.TreeClasper.raise`: the translation by `3` upwards, and the
  translate of a tree clasper.
* `Clasper.TreeClasper.freeEdge`, `Clasper.TreeClasper.freePants`, `Clasper.TreeClasper.freeY`:
  for the empty set, the edge between two disk-leaves, the edge between two leaves and the
  Y-tree, with a node and three disk-leaves.
* `Clasper.TreeClasper.stdEdge`, `Clasper.TreeClasper.stdLeafEdge`: for the two lines
  `Clasper.stdLines`, the edge between two disk-leaves and the edge from a leaf to a disk-leaf.
* `Clasper.TreeClasper.apart_stdEdge_raise_stdEdge`,
  `Clasper.TreeClasper.apart_stdEdge_raise_stdLeafEdge`,
  `Clasper.TreeClasper.apart_freeEdge_raise_freePants`,
  `Clasper.TreeClasper.apart_freeEdge_raise_freeY`: each of these tree claspers is apart from the
  translate of the other one.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Surfaces, families of pieces, and claspers that are apart -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The surface of a graph clasper is compact: it is the union of the images of the standard
stars of its constituents, which are compact, under the star charts. -/
theorem GraphClasper.isCompact_carrier (G : GraphClasper o γ) : IsCompact G.carrier := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hc : G.carrier = ⋃ c, χ c '' stdStar c := h.iUnion_image_stdStar.symm
  rw [hc]
  exact isCompact_iUnion fun c => (isCompact_stdStar c).image_of_continuousOn
    ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))

omit [TopologicalSpace M] in
/-- If the pieces of one kind of a surface are those of the members of a family of surfaces, then
their union is the union of the pieces of that kind of all the members. -/
theorem iUnion_eq_of_range_eq {ι : Type*} {n : ℕ} {m : ι → ℕ} {f : Fin n → Set M}
    {g : ∀ i, Fin (m i) → Set M} (h : range f = ⋃ i, range (g i)) :
    (⋃ l, f l) = ⋃ i, ⋃ l, g i l := by
  rw [← sUnion_range, h, sUnion_iUnion]
  exact iUnion_congr fun i => sUnion_range _

omit [TopologicalSpace M] in
/-- A family indexed by `Fin n` has no member exactly when `n = 0`. -/
theorem range_fin_eq_empty_iff {n : ℕ} (f : Fin n → Set M) : range f = ∅ ↔ n = 0 := by
  rw [range_eq_empty_iff]
  exact ⟨fun h => by_contra fun hn => h.false ⟨0, Nat.pos_of_ne_zero hn⟩,
    fun h => ⟨fun i => by have := i.pos; omega⟩⟩

omit [TopologicalSpace M] in
/-- The pieces of one kind of the union of two surfaces are those of the two surfaces. -/
theorem range_append_eq {m n : ℕ} {k : Fin 2 → ℕ} {g : ∀ i, Fin (k i) → Set M}
    (u : Fin m → Set M) (v : Fin n → Set M) (h0 : range u = range (g 0))
    (h1 : range v = range (g 1)) : range (Fin.append u v) = ⋃ i, range (g i) := by
  ext s
  rw [mem_iUnion, Fin.exists_fin_two, ← h0, ← h1]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left u v i).symm⟩
    | right i => exact Or.inr ⟨i, (Fin.append_right u v i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, Fin.append_left u v i⟩
    · exact ⟨Fin.natAdd m i, Fin.append_right u v i⟩

/-- Two graph claspers for the same set are apart if they have atlases covering disjoint
neighbourhoods.  This is what their union, `Clasper.GraphClasper.sum`, asks for. -/
def GraphClasper.Apart (G₁ G₂ : GraphClasper o γ) : Prop :=
  ∃ (N₁ : Set M) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → M) (N₂ : Set M)
    (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → M),
    G₁.IsSurgeryTube N₁ κ₁ ∧ G₂.IsSurgeryTube N₂ κ₂ ∧ Disjoint N₁ N₂

/-- The surfaces of two graph claspers that are apart are disjoint. -/
theorem GraphClasper.Apart.disjoint_carrier {G₁ G₂ : GraphClasper o γ} (h : G₁.Apart G₂) :
    Disjoint G₁.carrier G₂.carrier := by
  obtain ⟨N₁, κ₁, N₂, κ₂, h₁, h₂, hd⟩ := h
  exact hd.mono h₁.carrier_subset_tube h₂.carrier_subset_tube

/-- Two tree claspers that are apart form a family of two tree claspers with pairwise disjoint
surfaces. -/
theorem TreeClasper.pairwise_disjoint_pair {T₁ T₂ : TreeClasper o γ}
    (h : T₁.toGraphClasper.Apart T₂.toGraphClasper) :
    Pairwise fun i j : Fin 2 => Disjoint (![T₁, T₂] i).carrier (![T₁, T₂] j).carrier := by
  have h12 : Disjoint T₁.carrier T₂.carrier := h.disjoint_carrier
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h12
  · exact h12.symm
  · exact (hij rfl).elim

end General

/-! ### The translation upwards -/

/-- The translation of `ℝ × ℂ` by `3` upwards. -/
def raiseMap (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + 3, p.2)

/-- The translation upwards as the addition of a vector. -/
theorem raiseMap_eq_add : raiseMap = fun p : ℝ × ℂ => p + ((3 : ℝ), (0 : ℂ)) := by
  funext p
  exact Prod.ext rfl (add_zero _).symm

/-- The translation upwards is smooth. -/
theorem contMDiff_raiseMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ raiseMap :=
  ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff

/-- The translation upwards is injective. -/
theorem injective_raiseMap : Function.Injective raiseMap := fun p q h => by
  have h1 : (raiseMap p).1 = (raiseMap q).1 := congrArg Prod.fst h
  have h2 : (raiseMap p).2 = (raiseMap q).2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel (b := (3 : ℝ)) h1) h2

/-- The translation upwards is a topological embedding. -/
theorem isEmbedding_raiseMap : Topology.IsEmbedding raiseMap := by
  have h : raiseMap = Homeomorph.addRight ((3 : ℝ), (0 : ℂ)) := raiseMap_eq_add
  rw [h]
  exact (Homeomorph.addRight _).isEmbedding

/-- The translation upwards preserves the standard orientation of `ℝ × ℂ`. -/
theorem preserves_raiseMap : stdOr.Preserves stdOr raiseMap := fun z => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [raiseMap_eq_add, fderiv_add_const, fderiv_fun_id]
  have : ((ContinuousLinearMap.id ℝ (ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.id := rfl
  rw [ContinuousLinearMap.det, this, LinearMap.det_id]
  exact one_pos

/-- The translation upwards takes its values in the interior of the model space, which has no
boundary. -/
theorem raiseMap_mem_interior (x : ℝ × ℂ) : raiseMap x ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ _

/-- The translate by `3` upwards of a tree clasper for `γ` in `ℝ × ℂ`: a tree clasper for every
set `γ'` whose preimage under the translation is `γ`, such as `γ` itself if the translation
preserves it. -/
def TreeClasper.raise {γ γ' : Set (ℝ × ℂ)} (T : TreeClasper stdOr γ)
    (hγ : ∀ x, raiseMap x ∈ γ' ↔ x ∈ γ) : TreeClasper stdOr γ' where
  toGraphClasper := T.toGraphClasper.map stdOr γ' raiseMap contMDiff_raiseMap injective_raiseMap
    preserves_raiseMap raiseMap_mem_interior hγ
  isTree := GraphClasper.IsTree.map contMDiff_raiseMap injective_raiseMap preserves_raiseMap
    raiseMap_mem_interior hγ T.isTree isEmbedding_raiseMap

section Raise

variable {γ γ' : Set (ℝ × ℂ)} (T : TreeClasper stdOr γ) (hγ : ∀ x, raiseMap x ∈ γ' ↔ x ∈ γ)

/-- The disk-leaves of the translate of a tree clasper are the translates of its disk-leaves. -/
theorem TreeClasper.diskLeaf_raise (d : Fin T.numDiskLeaves) :
    (T.raise hγ).diskLeaf d = raiseMap '' T.diskLeaf d := rfl

/-- A disk-leaf of the translate of a tree clasper meets the set of the translate in the
translate of the points in which the disk-leaf meets the set of the tree clasper. -/
theorem TreeClasper.diskLeaf_raise_inter (d : Fin T.numDiskLeaves) :
    (T.raise hγ).diskLeaf d ∩ γ' = raiseMap '' (T.diskLeaf d ∩ γ) := by
  rw [T.diskLeaf_raise hγ d]
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, ⟨hq, (hγ q).1 hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (hγ q).2 hq'⟩

/-- The translate of a simple tree clasper is a simple tree clasper. -/
theorem TreeClasper.IsSimple.raise {T : TreeClasper stdOr γ} (h : T.IsSimple) :
    (T.raise hγ).IsSimple := by
  refine ⟨h.1, fun d => ?_⟩
  obtain ⟨x, hx⟩ := h.2 d
  exact ⟨raiseMap x, by rw [T.diskLeaf_raise_inter hγ d, hx, image_singleton]⟩

/-- A tree clasper between the heights `-1` and `1`, with a neighbourhood that an atlas covers,
is apart from the translate of another such tree clasper. -/
theorem TreeClasper.apart_raise {T₁ : TreeClasper stdOr γ'} {T₂ : TreeClasper stdOr γ}
    {N₁ N₂ : Set (ℝ × ℂ)} {κ₁ : Fin T₁.numEdges × Bool → ℝ × ℂ → ℝ × ℂ}
    {κ₂ : Fin T₂.numEdges × Bool → ℝ × ℂ → ℝ × ℂ} (h₁ : T₁.IsSurgeryTube N₁ κ₁)
    (h₂ : T₂.IsSurgeryTube N₂ κ₂) (hN₁ : ∀ p ∈ N₁, |p.1| < 1) (hN₂ : ∀ p ∈ N₂, |p.1| < 1) :
    T₁.toGraphClasper.Apart (T₂.raise hγ).toGraphClasper := by
  refine ⟨N₁, κ₁, raiseMap '' N₂, fun x => raiseMap ∘ κ₂ x, h₁,
    GraphClasper.IsSurgeryTube.map contMDiff_raiseMap injective_raiseMap preserves_raiseMap
      raiseMap_mem_interior hγ h₂, disjoint_left.2 ?_⟩
  rintro p hp ⟨q, hq, rfl⟩
  have h1 := abs_lt.1 (hN₁ _ hp)
  have h2 := abs_lt.1 (hN₂ q hq)
  have h3 : (raiseMap q).1 = q.1 + 3 := rfl
  linarith [h1.2, h2.1]

end Raise

/-! ### Neighbourhoods between the heights `-1` and `1` -/

/-- The domain of the star chart of a disk-leaf lies between the heights `-1` and `1`. -/
theorem abs_fst_lt_one_of_mem_diskLeafDomain {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    |p.1| < 1 := by
  rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h

/-- The neighbourhood of the edge between two disk-leaves lies between the heights `-1` and
`1`. -/
theorem abs_fst_lt_one_of_mem_edgeTree_nhd {p : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain) : |p.1| < 1 := by
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact abs_fst_lt_one_of_mem_diskLeafDomain hp
  · rw [stdFlip_false]
    exact (abs_fst_lt_one_of_mem_diskLeafDomain hq : |q.1| < 1)

/-- The neighbourhood of the edge from a leaf to a disk-leaf lies between the heights `-1` and
`1`. -/
theorem abs_fst_lt_one_of_mem_leafEdge_nhd' {p : ℝ × ℂ}
    (hp : p ∈ leafDomain ∪ stdFlip false '' diskLeafDomain) : |p.1| < 1 := by
  rcases hp with hp | ⟨q, hq, rfl⟩
  · exact abs_fst_lt_one_of_mem_diskLeafDomain hp.1
  · rw [stdFlip_false]
    exact (abs_fst_lt_one_of_mem_diskLeafDomain hq : |q.1| < 1)

/-! ### The Y-tree is a tree clasper -/

/-- The direction of the slot `1`. -/
theorem slotDir_one_eq : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have h : (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  unfold slotDir
  rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

/-- The direction of the slot `2`. -/
theorem slotDir_two_eq : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h : (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by push_cast; ring
  unfold slotDir
  rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

/-- A point between the centre of the standard disc and the band at the slot `k`, on the near
side of the chord at that slot, lies on the near side of all three chords. -/
theorem re_conj_slotDir_mul_le (j k : Fin 3) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h2 : ζ.re ≤ 2)
    (hi : |ζ.im| ≤ 21 / 10) : ((starRingEnd ℂ) (slotDir j) * (slotDir k * ζ)).re ≤ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3le : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  rw [abs_le] at hi
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, slotDir_zero, slotDir_one_eq,
      slotDir_two_eq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_one,
      one_mul] <;>
    nlinarith

/-- The standard disc together with the three bands that leave it is star-shaped about its
centre: the segment from the centre to a point of a band runs through the disc up to the chord
at which the band is attached, and then through the band. -/
theorem starConvex_stdDisc_union_stdBand :
    StarConvex ℝ ((0 : ℝ), (0 : ℂ)) (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand) := by
  have h00 : ((0 : ℝ), (0 : ℂ)) = 0 := rfl
  rw [h00, starConvex_zero_iff]
  rintro p (hp | hp) a ha0 ha1
  · exact Or.inl ((starConvex_zero_iff.1 (h00 ▸ convex_stdDisc.starConvex zero_mem_stdDisc)) hp
      ha0 ha1)
  · obtain ⟨k, q, ⟨hq1, hq2, hq3, hq4⟩, rfl⟩ := mem_iUnion.1 hp
    have hsm : a • slotRot k q = slotRot k (a • q) := by
      refine Prod.ext rfl ?_
      show a • (slotDir k * q.2) = slotDir k * (a • q.2)
      rw [mul_smul_comm]
    have hre : (a • q).2.re = a * q.2.re := by simp
    have him : (a • q).2.im = a * q.2.im := by simp
    have hi' : |a * q.2.im| ≤ 21 / 10 := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc a * |q.2.im| ≤ 1 * (21 / 10) := mul_le_mul ha1 hq4 (abs_nonneg _) zero_le_one
        _ = 21 / 10 := one_mul _
    rw [hsm]
    rcases le_or_gt 2 (a * q.2.re) with h | h
    · refine Or.inr (mem_iUnion.2 ⟨k, a • q, ⟨?_, ?_, ?_, ?_⟩, rfl⟩)
      · show a • q.1 = 0
        rw [hq1, smul_zero]
      · rw [hre]; exact h
      · rw [hre]; nlinarith
      · rw [him]; exact hi'
    · refine Or.inl ⟨?_, ?_, fun j => ?_⟩
      · show a • q.1 = 0
        rw [hq1, smul_zero]
      · show ‖slotDir k * (a • q).2‖ ≤ 29 / 10
        rw [norm_mul, norm_slotDir, one_mul]
        have hsq : ‖(a • q).2‖ ^ 2 ≤ (29 / 10) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          have hy := abs_le.1 hi'
          have hx0 : 0 ≤ a * q.2.re := mul_nonneg ha0 (by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hy.2) (neg_le_iff_add_nonneg'.1 hy.1),
            mul_nonneg hx0 (sub_nonneg.2 h.le), sub_nonneg.2 h.le]
        exact abs_le_of_sq_le_sq' hsq (by norm_num) |>.2
      · refine re_conj_slotDir_mul_le j k ?_ ?_ ?_
        · rw [hre]; nlinarith
        · rw [hre]; exact h.le
        · rw [him]; exact hi'

/-- The Y-tree, with one node, three edges and three disk-leaves, is a tree clasper: its surface
is connected, and its node with its three edges is star-shaped. -/
theorem isTree_yTree_of_starConvex {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
    {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F} :
    (yTree γ hn hd).IsTree := by
  refine ⟨isConnected_yTree_carrier, ?_⟩
  have h : (⋃ v, (yTree γ hn hd).node v) ∪ ⋃ e, (yTree γ hn hd).edge e =
      stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand := by
    have h2 : (⋃ v, (yTree γ hn hd).node v) = stdDisc := by
      ext p
      simp only [mem_iUnion]
      exact ⟨fun ⟨v, h⟩ => (yTree_node v).subset h,
        fun h => ⟨(0 : Fin 1), (yTree_node 0).superset h⟩⟩
    rw [h2]
    exact congrArg _ (iUnion_congr fun e => yTree_edge e)
  rw [h]
  have := starConvex_stdDisc_union_stdBand.contractibleSpace ⟨_, Or.inl zero_mem_stdDisc⟩
  infer_instance

/-! ### The pair of pants is a tree clasper -/

/-- The flat pair of pants, two leaves joined by an edge, is a tree clasper: its surface is
connected, and it has no node, so that its nodes and edges form the standard band. -/
theorem isTree_flatPants : flatPants.IsTree := by
  refine ⟨by rw [flatPants_carrier]; exact isConnected_stdPants, ?_⟩
  have hedge : ∀ e : Fin 1, flatPants.edge e = stdBand := fun e => by
    rw [Subsingleton.elim e 0]
    exact flatPants_edge
  have h : (⋃ v, flatPants.node v) ∪ ⋃ e, flatPants.edge e = stdBand := by
    ext p
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨v, -⟩ | ⟨e, he⟩)
      · exact v.elim0
      · exact (hedge e).subset he
    · exact fun h => Or.inr ⟨(0 : Fin 1), flatPants_edge.superset h⟩
  rw [h]
  have := convex_stdBand.contractibleSpace ⟨_, two_mem_stdBand⟩
  infer_instance

/-- The flat pair of pants has a system of solid tori in a neighbourhood between the heights
`-1` and `1`. -/
theorem exists_isSurgeryTube_flatPants :
    ∃ (N : Set (ℝ × ℂ)) (κ : Fin flatPants.numEdges × Bool → ℝ × ℂ → ℝ × ℂ),
      flatPants.IsSurgeryTube N κ ∧ ∀ p ∈ N, |p.1| < 1 := by
  refine ⟨_, fun x p => hexChart (flatPantsDir (endConstituent (flatPantsEnds.symm x)))
      (flatPantsRe (endConstituent (flatPantsEnds.symm x))) 0
      (slotRot (endSlot (flatPantsEnds.symm x)) (stdTube p)),
    isSurgeryTube_hexLatticeClasper _ fun x t w _ => by rw [Equiv.symm_apply_apply], ?_⟩
  intro p hp
  obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
  exact (abs_fst_lt_one_of_mem_chartDomain c hq : |q.1| < 1)

/-! ### Tree claspers -/

namespace TreeClasper

/-- The edge between two disk-leaves, as a tree clasper for the empty set in `ℝ × ℂ`: a strict
tree clasper without nodes. -/
def freeEdge : TreeClasper stdOr (∅ : Set (ℝ × ℂ)) := ⟨freeEdgeTree, isTree_edgeTree _ _⟩

/-- The edge between two leaves, as a tree clasper for the empty set in `ℝ × ℂ`: a tree clasper
without disk-leaves. -/
def freePants : TreeClasper stdOr (∅ : Set (ℝ × ℂ)) := ⟨flatPants, isTree_flatPants⟩

/-- The Y-tree, as a tree clasper for the empty set in `ℝ × ℂ`: a strict tree clasper with one
node and three disk-leaves. -/
def freeY : TreeClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  ⟨yTree ∅ (fun _ _ h => h) fun _ => ⟨∅, by simp, by simp⟩, isTree_yTree_of_starConvex⟩

/-- The edge between two disk-leaves, as a tree clasper for the two lines `stdLines` in `ℝ × ℂ`,
one through the centre of each disk-leaf: a simple strict tree clasper without nodes. -/
def stdEdge : TreeClasper stdOr stdLines := ⟨stdTree, isTree_edgeTree _ _⟩

/-- The edge from a leaf to a disk-leaf, as a tree clasper for the two lines `stdLines` in
`ℝ × ℂ`, one through the hole of the leaf and one through the centre of the disk-leaf. -/
def stdLeafEdge : TreeClasper stdOr stdLines := ⟨Clasper.stdLeafEdge, isTree_stdLeafEdge⟩

/-- The edge between two disk-leaves is a simple tree clasper for the two lines: one line crosses
each of its two disk-leaves. -/
theorem isSimple_stdEdge : stdEdge.IsSimple := ⟨⟨Nat.two_pos, rfl⟩, stdTree_isSimple⟩

end TreeClasper

/-! ### Tree claspers apart from a translate -/

/-- The translation upwards preserves the two lines. -/
theorem raiseMap_mem_stdLines (x : ℝ × ℂ) : raiseMap x ∈ stdLines ↔ x ∈ stdLines := Iff.rfl

/-- The translation upwards preserves the empty set. -/
theorem raiseMap_mem_empty (x : ℝ × ℂ) :
    raiseMap x ∈ (∅ : Set (ℝ × ℂ)) ↔ x ∈ (∅ : Set (ℝ × ℂ)) := Iff.rfl

namespace TreeClasper

/-- The edge between two disk-leaves, for the two lines, is apart from its translate. -/
theorem apart_stdEdge_raise_stdEdge :
    stdEdge.toGraphClasper.Apart (stdEdge.raise raiseMap_mem_stdLines).toGraphClasper :=
  apart_raise _ (isSurgeryTube_edgeTree stdLines exChart_mem_stdLines)
    (isSurgeryTube_edgeTree stdLines exChart_mem_stdLines)
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd

/-- The edge between two disk-leaves, for the two lines, is apart from the translate of the edge
from a leaf to a disk-leaf. -/
theorem apart_stdEdge_raise_stdLeafEdge :
    stdEdge.toGraphClasper.Apart (stdLeafEdge.raise raiseMap_mem_stdLines).toGraphClasper :=
  apart_raise _ (isSurgeryTube_edgeTree stdLines exChart_mem_stdLines)
    (isSurgeryTube_leafEdge : Clasper.stdLeafEdge.IsSurgeryTube _ _)
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) fun _ => abs_fst_lt_one_of_mem_leafEdge_nhd'

/-- The edge between two disk-leaves, for the empty set, is apart from the translate of the edge
between two leaves. -/
theorem apart_freeEdge_raise_freePants :
    freeEdge.toGraphClasper.Apart (freePants.raise raiseMap_mem_empty).toGraphClasper := by
  obtain ⟨N, κ, h, hN⟩ := exists_isSurgeryTube_flatPants
  exact apart_raise _ (isSurgeryTube_edgeTree ∅ fun _ => ⟨∅, by simp, by simp⟩) h
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) hN

/-- The edge between two disk-leaves, for the empty set, is apart from the translate of the
Y-tree. -/
theorem apart_freeEdge_raise_freeY :
    freeEdge.toGraphClasper.Apart (freeY.raise raiseMap_mem_empty).toGraphClasper :=
  apart_raise _ (isSurgeryTube_edgeTree ∅ fun _ => ⟨∅, by simp, by simp⟩)
    (isSurgeryTube_yTree (γ := ∅) (hn := fun _ _ h => h)
      (hd := fun _ => ⟨∅, by simp, by simp⟩))
    (fun _ => abs_fst_lt_one_of_mem_edgeTree_nhd) fun p hp => by
      rcases hp with hp | hp
      · exact abs_fst_lt_one_of_mem_chartDomain (Sum.inr (Sum.inr (0 : Fin 1)) :
          Fin 0 ⊕ Fin 0 ⊕ Fin 1) hp
      · obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hp
        show |(slotRot d (stdFlip false q)).1| < 1
        rw [stdFlip_false]
        exact (abs_fst_lt_one_of_mem_diskLeafDomain hq : |q.1| < 1)

end TreeClasper

end Clasper
