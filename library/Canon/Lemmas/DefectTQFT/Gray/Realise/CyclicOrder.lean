/-
The cyclic order of the vertices of a decorated circle.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Connected.Clopen

/-!
# The vertices of a decorated circle in their cyclic order

The sphere around a line in defect data of dimension three is a circle whose vertices come in a
cyclic order, increasing along the orientation. Every vertex is either in a region, then so are
its two edges, or on a surface, whose two regions the edges then carry according to the sign of
the point.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.CyclicOrder`: such an enumeration of the vertices.
* `DefectTQFT.StratifiedComplex.exists_cyclicOrder_of_isSignedPair`,
  `DefectTQFT.StratifiedComplex.exists_cyclicOrder`
* `DefectTQFT.StratifiedComplex.CyclicOrder.label_cases`
-/

open Set

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

section Link

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {S : StratifiedComplex L c} {v w : ℕ}

/-- A vertex of a link is the other end of an edge. -/
theorem label_link_singleton (h : v ≠ w) : (S.link v).label {w} = S.label {v, w} := by
  simp [link, h]

theorem mem_vertices_link : w ∈ (S.link v).vertices ↔ v ≠ w ∧ {v, w} ∈ S.faces := by
  simp only [vertices, Set.mem_ofPred_eq, mem_faces]
  rcases eq_or_ne v w with rfl | h
  · simp [link]
  · simp [label_link_singleton h, h]

end Link

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 2}

/-- The vertices of a circle listed along its orientation, with a period. -/
structure CyclicOrder (S : StratifiedComplex L 2) where
  /-- The number of vertices. -/
  size : ℕ
  /-- The vertices. -/
  vertex : ℕ → ℕ
  three_le : 3 ≤ size
  periodic : Function.Periodic vertex size
  injOn : InjOn vertex (Iio size)
  isSome_label : ∀ s, (S.label s).isSome ↔
    ∃ i < size, s = {vertex i} ∨ s = {vertex i, vertex (i + 1)}
  orient_edge : ∀ i, S.orient {vertex i, vertex (i + 1)} =
    if vertex i < vertex (i + 1) then 1 else -1

/-- The sign of a vertex of a link. -/
theorem orient_link_singleton {v w : ℕ} (hw : w ∈ (S.link v).vertices) :
    (S.link v).orient {w} = S.orient {v, w} * if v < w then -1 else 1 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hw
  have htop := (eq_singleton_of_label hx).2.2
  simp only [IsTop, link] at htop ⊢
  simp only [topOrient]
  rw [if_pos htop]
  simp only [shuffleSign, Finset.singleton_product_singleton, Finset.filter_singleton]
  split_ifs <;> simp

/-- The two ends of an edge see each other with opposite signs. -/
theorem orient_link_swap {v w : ℕ} (hw : w ∈ (S.link v).vertices) :
    v ∈ (S.link w).vertices ∧ (S.link w).orient {v} = -(S.link v).orient {w} := by
  obtain ⟨hne, hf⟩ := mem_vertices_link.1 hw
  have hv : v ∈ (S.link w).vertices :=
    mem_vertices_link.2 ⟨hne.symm, by rwa [Finset.pair_comm]⟩
  refine ⟨hv, ?_⟩
  rw [orient_link_singleton hw, orient_link_singleton hv, Finset.pair_comm]
  rcases hne.lt_or_gt with h | h <;> simp [h, h.not_gt]

variable {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)} {src tgt : L 2 → L 3}

/-- The link of a vertex of a decorated circle: both points in the region of the vertex, or in
the two regions beside its surface, the positive one on the source side of a positive point. -/
theorem link_cases (hmod : ∀ v ∈ S.vertices, IsModelledAt adj S v)
    (hadj : ∀ y, adj 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y))) {v : ℕ}
    (hv : v ∈ S.vertices) :
    (∃ u, S.label {v} = some ⟨3, u⟩ ∧ IsSignedPair (S.link v) fun _ => ⟨3, u⟩) ∨
      ∃ y, S.label {v} = some ⟨2, y⟩ ∧ IsSignedPair (S.link v)
        fun σ => ⟨3, if S.orient {v} * σ = 1 then src y else tgt y⟩ := by
  obtain ⟨x, o, hx, hcx, h⟩ := hmod v hv
  rcases h with ⟨hn, -, he⟩ | ⟨i, y, ε, S', hxy, hS', ho, hε, -, he⟩
  · obtain ⟨j, u⟩ := x
    obtain rfl : j = 3 := hn
    exact Or.inl ⟨u, hx,
      (isSignedPair_joinSphere_region u o).of_equivalent (equivalence_equivalent.symm he)⟩
  · subst hxy
    obtain rfl : i = 2 := Fin.ext (by
      change (i : ℕ) = 2
      have h1 := i.isLt
      have h2 : 2 ≤ (i : ℕ) := hcx
      omega)
    obtain rfl : ε = 1 := hε (by decide)
    have hpair := ((isSignedPair_twoPointSphere (src y) (tgt y)).of_equivalent
      (equivalence_equivalent.symm (class_mk_eq_mk_iff.1 (hS'.trans (hadj y))))).joinSphere y o
    refine Or.inr ⟨y, hx, ?_⟩
    rw [show S.orient {v} = o by rw [← ho rfl, mul_one]]
    convert hpair.of_equivalent (equivalence_equivalent.symm he) using 2 with σ
    rcases Int.units_eq_one_or o with rfl | rfl <;>
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The realisation of a decorated circle is connected. -/
theorem preconnectedSpace_of_isDefectSphere (h : IsDefectSphere adj (i := 1) S) :
    PreconnectedSpace S.Space := by
  obtain ⟨-, o, ⟨e⟩⟩ := h
  have hpts : S.points = S.underlying.points := by
    have hV : S.underlying.vertexFinset = S.vertexFinset := by
      ext v
      simp [vertexFinset, Set.Finite.mem_toFinset, vertices, mem_faces, underlying]
    ext w
    simp only [points, support, hV, mem_faces, Set.mem_ofPred_eq]
    simp [underlying]
  set T := joinSphere 2 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} 3) (3 + 1))
  have hT : ∀ s, (T.label s).isSome ↔
      ∃ i < 3 * 1, s = {2 * i} ∨ s = {2 * i, 2 * ((i + 1) % (3 * 1))} := by
    intro s
    simp only [T, joinSphere, joinLabel, StratifiedComplex.empty]
    constructor
    · intro h
      split_ifs at h with h1 h2
      · simp at h
      · simp only [not_or, not_not] at h1
        have hu := eq_union_parts s
        rw [h2, Finset.image_empty, Finset.union_empty] at hu
        have hne : evenPart s ≠ ∅ := fun h0 => h1.1 (by rw [hu, h0, Finset.image_empty])
        have hcases : ∀ E ∈ (Finset.range 3).powerset, E ≠ ∅ → E ≠ Finset.range 3 →
            ∃ i < 3, E.image (2 * ·) = {2 * i} ∨
              E.image (2 * ·) = {2 * i, 2 * ((i + 1) % 3)} := by decide
        rw [hu]
        simpa using hcases _ (Finset.mem_powerset.2 h1.2.1.1) hne h1.2.1.ne
      · simp at h
    · rintro ⟨i, hi, rfl | rfl⟩ <;> interval_cases i <;> simp <;> decide
  obtain ⟨g, hg, hr, -⟩ := exists_loop_embedding (P := T) one_pos
    (f := (2 * ·)) (fun a b hab => by simpa using hab) hT
  have hc : Continuous (evalAt T g) := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
  have hloop : Continuous triangleLoop := by
    unfold triangleLoop
    fun_prop
  have hTc : IsPreconnected (univ : Set T.Space) := by
    rw [← (hc.isClosedEmbedding hg).isEmbedding.isInducing.isPreconnected_image, image_univ, hr]
    exact isPreconnected_Ico.image _ hloop.continuousOn
  have hSc := hTc.image _
    ((Homeomorph.setCongr hpts).trans e.toHomeomorph).symm.continuous.continuousOn
  rw [image_univ, ((Homeomorph.setCongr hpts).trans e.toHomeomorph).symm.range_coe] at hSc
  exact ⟨hSc⟩

/-- In a connected complex a set of vertices closed under edges is empty or contains all of
them. -/
theorem mem_of_adjacent {n c : ℕ} {L' : Fin (n + 1) → Type u} {P : StratifiedComplex L' c}
    (hconn : PreconnectedSpace P.Space) {O : Set ℕ} {v w : ℕ} (hv : v ∈ P.vertices) (hvO : v ∈ O)
    (hclosed : ∀ a b, {a, b} ∈ P.faces → a ∈ O → b ∈ O) (hw : w ∈ P.vertices) : w ∈ O := by
  by_contra hwO
  let Z : Set ℕ → Set P.Space := fun A => ⋂ u ∈ A, {x | x.1 u = 0}
  have hZ : ∀ A, IsClosed (Z A) := fun A => isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply u).comp continuous_subtype_val) continuous_const
  have hpt : ∀ (u : ℕ) (_ : u ∈ P.vertices) (A : Set ℕ), u ∉ A →
      ((univ : Set P.Space) ∩ Z A).Nonempty := fun u hu A huA =>
    ⟨⟨_, mem_points_of_mem_faces (s := {u}) hu (x := Pi.single u 1)
      (fun z => by rcases eq_or_ne z u with rfl | hz <;> simp [*])
      (fun z hz => Pi.single_eq_of_ne (by simpa using hz) _) (by simp)⟩, mem_univ _,
      mem_iInter₂.2 fun z hz => Pi.single_eq_of_ne (fun e => huA (by rwa [← e])) _⟩
  have hcover : (univ : Set P.Space) ⊆ Z Oᶜ ∪ Z O := by
    intro x _
    by_cases hA : ∃ a ∈ O, x.1 a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hA
      refine Or.inl (mem_iInter₂.2 fun b hb => by_contra fun hb0 =>
        hb (hclosed a b (P.isSome_of_subset x.2.2.2.1 ?_ (by simp)) ha))
      exact Finset.insert_subset ((ne_zero_iff_mem_support x a).1 ha0)
        (Finset.singleton_subset_iff.2 ((ne_zero_iff_mem_support x b).1 hb0))
    · push Not at hA
      exact Or.inr (mem_iInter₂.2 hA)
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected_univ _ _ (hZ _)
    (hZ _) hcover (hpt v hv Oᶜ (not_not.2 hvO)) (hpt w hw O hwO)
  obtain ⟨u, hu⟩ := nonempty_of_mem_faces x.2.2.2.1
  have hu0 := (ne_zero_iff_mem_support x u).2 hu
  by_cases huO : u ∈ O
  · exact hu0 (mem_iInter₂.1 hxB u huO)
  · exact hu0 (mem_iInter₂.1 hxA u huO)

/-- The vertices of a connected complex come in a cyclic order when each has one neighbour before
and one behind it. -/
theorem exists_cyclicOrder_of_isSignedPair (hconn : PreconnectedSpace S.Space)
    (hne : S.vertices.Nonempty) (hpair : ∀ v : S.vertices, ∃ Λ, IsSignedPair (S.link v) Λ) :
    Nonempty (CyclicOrder S) := by
  classical
  choose Λ hΛ using hpair
  choose nxt hnl hno hnu using fun v => hΛ v (-1)
  choose prv hpl hpo hpu using fun v => hΛ v 1
  have hnv : ∀ v : S.vertices, nxt v ∈ (S.link (v : ℕ)).vertices := fun v =>
    Option.isSome_iff_exists.2 ⟨_, hnl v⟩
  have hface : ∀ v : S.vertices, ({(v : ℕ), nxt v} : Finset ℕ) ∈ S.faces := fun v =>
    (mem_vertices_link.1 (hnv v)).2
  let σ : S.vertices → S.vertices := fun v =>
    ⟨nxt v, mem_vertices_of_mem (hface v) (by simp)⟩
  have hprev : ∀ v : S.vertices, prv (σ v) = v := fun v => by
    obtain ⟨hm, ho⟩ := orient_link_swap (hnv v)
    exact (hpu (σ v) v hm (ho.trans (by rw [hno v, neg_neg]))).symm
  have hσ : Function.Injective σ := fun a b hab => Subtype.ext (by
    rw [← hprev a, hab, hprev b])
  have : Finite S.vertices := S.finite_vertices.to_subtype
  obtain ⟨v₀⟩ := hne.to_subtype
  have hper : v₀ ∈ Function.periodicPts σ := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k => σ^[k] v₀
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    exact Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt)
      (Function.iterate_cancel hσ he.symm)
  let f : ℕ → ℕ := fun i => σ^[i] v₀
  set N := Function.minimalPeriod σ v₀ with hN
  have hN0 : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hfs : ∀ i, f (i + 1) = nxt (σ^[i] v₀) := fun i => by
    simp only [f, Function.iterate_succ_apply']
    rfl
  have hperiod : Function.Periodic f N := fun i => congrArg Subtype.val (by
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod])
  have h3 : 3 ≤ N := by
    by_contra hlt
    push Not at hlt
    have h2 : f 2 = f 0 := by
      rcases (by omega : N = 1 ∨ N = 2) with h1 | h1
      · have := hperiod 1
        have h0 := hperiod 0
        rw [h1] at this h0
        exact this.trans h0
      · have := hperiod 0
        rwa [h1] at this
    have hnn : nxt (σ v₀) = v₀ := by
      have := hfs 1
      rw [Function.iterate_one, h2] at this
      exact this.symm
    have h1 := hno (σ v₀)
    rw [hnn] at h1
    have h4 := hpo (σ v₀)
    rw [hprev v₀, h1] at h4
    exact absurd h4 (by decide)
  have hO : ∀ v : S.vertices, ∃ i < N, f i = v := by
    suffices hO : ∀ v : S.vertices, ∃ i, f i = v from fun v => by
      obtain ⟨i, hi⟩ := hO v
      exact ⟨i % N, Nat.mod_lt _ hN0, (hperiod.map_mod_nat i).trans hi⟩
    intro v
    refine mem_of_adjacent hconn (O := range f) v₀.2 ⟨0, rfl⟩ ?_ v.2
    rintro a b hab ⟨i, rfl⟩
    rcases eq_or_ne (f i) b with hne | hne
    · exact ⟨i, hne⟩
    have hb : b ∈ (S.link (f i)).vertices := mem_vertices_link.2 ⟨hne, hab⟩
    rcases Int.units_eq_one_or ((S.link (f i)).orient {b}) with ho | ho
    · refine ⟨i + (N - 1), ?_⟩
      have h1 : σ^[i + (N - 1) + 1] v₀ = σ^[i] v₀ :=
        Subtype.ext (by rw [show i + (N - 1) + 1 = i + N by omega]; exact hperiod i)
      rw [Function.iterate_succ_apply'] at h1
      calc f (i + (N - 1)) = prv (σ (σ^[i + (N - 1)] v₀)) := (hprev _).symm
        _ = prv (σ^[i] v₀) := by rw [h1]
        _ = b := (hpu (σ^[i] v₀) b hb ho).symm
    · exact ⟨i + 1, by rw [hfs, ← hnu (σ^[i] v₀) b hb ho]⟩
  refine ⟨⟨N, f, h3, hperiod, fun i hi j hj hij =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 (Subtype.ext hij),
    fun s => ⟨fun hs => ?_, ?_⟩,
    fun i => ?_⟩⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have hc := S.card_le hx
    have hx3 := x.1.is_le
    have hc1 := Finset.card_pos.2 (nonempty_of_mem_faces hs)
    rcases (by omega : s.card = 1 ∨ s.card = 2) with hc2 | hc2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc2
      obtain ⟨i, hi, hiv⟩ := hO ⟨v, hs⟩
      exact ⟨i, hi, Or.inl (by rw [hiv])⟩
    · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 hc2
      have hw : w ∈ (S.link v).vertices := mem_vertices_link.2 ⟨hvw, hs⟩
      have key : ∀ a b (ha : a ∈ S.vertices), nxt ⟨a, ha⟩ = b →
          ∃ i < N, ({a, b} : Finset ℕ) = {f i} ∨ ({a, b} : Finset ℕ) = {f i, f (i + 1)} := by
        intro a b ha hab
        obtain ⟨i, hi, hia⟩ := hO ⟨a, ha⟩
        refine ⟨i, hi, Or.inr ?_⟩
        rw [hfs, show σ^[i] v₀ = ⟨a, ha⟩ from Subtype.ext hia, hab, hia]
      have hvV := mem_vertices_of_mem (v := v) hs (by simp)
      have hwV := mem_vertices_of_mem (v := w) hs (by simp)
      rcases Int.units_eq_one_or ((S.link v).orient {w}) with ho | ho
      · obtain ⟨hm, ho'⟩ := orient_link_swap hw
        rw [ho] at ho'
        rw [Finset.pair_comm]
        exact key w v hwV (hnu ⟨w, hwV⟩ v hm ho').symm
      · exact key v w hvV (hnu ⟨v, hvV⟩ w hw ho).symm
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact (σ^[i] v₀).2
    · rw [hfs]
      exact hface _
  · rw [hfs]
    have h1 := hno (σ^[i] v₀)
    rw [orient_link_singleton (hnv _)] at h1
    simp only [f]
    split_ifs at h1 ⊢ with hlt
    · simpa [neg_eq_iff_eq_neg] using h1
    · simpa using h1

/-- A decorated circle has a cyclic order of its vertices. -/
theorem exists_cyclicOrder (h : IsDefectSphere adj (i := 1) S)
    (hadj : ∀ y, adj 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y))) :
    Nonempty (CyclicOrder S) := by
  refine exists_cyclicOrder_of_isSignedPair (preconnectedSpace_of_isDefectSphere h) ?_ fun v => ?_
  · obtain ⟨-, o, ⟨e⟩⟩ := h
    have h0 : ({0} : Finset ℕ) ∈ (joinSphere 2 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o
        (empty (bulkLabels.{u} 3) (3 + 1))).faces := by
      simp [mem_faces, joinSphere, joinLabel, evenPart, oddPart, Finset.filter_singleton,
        Finset.ssubset_iff_subset_ne]
      decide
    let x := e.toHomeomorph.symm ⟨_, mem_points_of_mem_faces h0 (x := Pi.single 0 1)
      (fun v => by rcases eq_or_ne v 0 with rfl | hv <;> simp [*])
      (fun v hv => Pi.single_eq_of_ne (by simpa using hv) _) (by simp)⟩
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
    exact ⟨v, by simpa [vertices, mem_faces, underlying] using mem_vertices_of_mem x.2.2.2.1 hv⟩
  · rcases link_cases h.1 hadj v.2 with ⟨u, -, hp⟩ | ⟨y, -, hp⟩ <;> exact ⟨_, hp⟩

namespace CyclicOrder

variable (C : CyclicOrder S)

theorem size_pos : 0 < C.size := by
  have := C.three_le
  omega

theorem vertex_eq_iff {i j : ℕ} : C.vertex i = C.vertex j ↔ i % C.size = j % C.size := by
  rw [← C.periodic.map_mod_nat i, ← C.periodic.map_mod_nat j]
  exact ⟨fun h => C.injOn (Nat.mod_lt _ C.size_pos) (Nat.mod_lt _ C.size_pos) h,
    fun h => by rw [h]⟩

theorem vertex_ne_succ (i : ℕ) : C.vertex i ≠ C.vertex (i + 1) := fun h => by
  have h1 := C.vertex_eq_iff.1 h
  have h3 := C.three_le
  rw [← Nat.mod_add_mod] at h1
  have hlt := Nat.mod_lt i C.size_pos
  rcases (by omega : i % C.size + 1 < C.size ∨ i % C.size + 1 = C.size) with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h1; omega
  · rw [h', Nat.mod_self] at h1; omega

theorem edge_mem (i : ℕ) : ({C.vertex i, C.vertex (i + 1)} : Finset ℕ) ∈ S.faces := by
  refine mem_faces.2 ((C.isSome_label _).2 ⟨i % C.size, Nat.mod_lt _ C.size_pos, Or.inr ?_⟩)
  rw [C.periodic.map_mod_nat,
    C.vertex_eq_iff.2 (Nat.mod_add_mod i C.size 1 : (i % C.size + 1) % C.size = (i + 1) % C.size)]

theorem vertex_mem (i : ℕ) : C.vertex i ∈ S.vertices :=
  mem_vertices_of_mem (C.edge_mem i) (by simp)

/-- The neighbours of a vertex: the one before is positive and the one after negative in the
link. -/
theorem mem_link (i : ℕ) :
    (C.vertex i ∈ (S.link (C.vertex (i + 1))).vertices ∧
        (S.link (C.vertex (i + 1))).orient {C.vertex i} = 1) ∧
      C.vertex (i + 1) ∈ (S.link (C.vertex i)).vertices ∧
        (S.link (C.vertex i)).orient {C.vertex (i + 1)} = -1 := by
  have hm : C.vertex (i + 1) ∈ (S.link (C.vertex i)).vertices :=
    mem_vertices_link.2 ⟨C.vertex_ne_succ i, C.edge_mem i⟩
  have ho : (S.link (C.vertex i)).orient {C.vertex (i + 1)} = -1 := by
    rw [orient_link_singleton hm, C.orient_edge]
    split_ifs <;> simp
  obtain ⟨hm', ho'⟩ := orient_link_swap hm
  exact ⟨⟨hm', by rw [ho', ho, neg_neg]⟩, hm, ho⟩

/-- A vertex lies in the region of both its edges, or on a surface whose two regions they
carry, the one before on the source side if the point is positive. -/
theorem label_cases (hmod : ∀ v ∈ S.vertices, IsModelledAt adj S v)
    (hadj : ∀ y, adj 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y))) (i : ℕ) :
    (∃ u, S.label {C.vertex (i + 1)} = some ⟨3, u⟩ ∧
        S.label {C.vertex i, C.vertex (i + 1)} = some ⟨3, u⟩ ∧
        S.label {C.vertex (i + 1), C.vertex (i + 2)} = some ⟨3, u⟩) ∨
      ∃ y, S.label {C.vertex (i + 1)} = some ⟨2, y⟩ ∧
        S.label {C.vertex i, C.vertex (i + 1)} =
          some ⟨3, if S.orient {C.vertex (i + 1)} = 1 then src y else tgt y⟩ ∧
        S.label {C.vertex (i + 1), C.vertex (i + 2)} =
          some ⟨3, if S.orient {C.vertex (i + 1)} = 1 then tgt y else src y⟩ := by
  obtain ⟨⟨hp, hpo⟩, -⟩ := C.mem_link i
  obtain ⟨-, hn, hno⟩ := C.mem_link (i + 1)
  have lab : ∀ {Λ}, IsSignedPair (S.link (C.vertex (i + 1))) Λ →
      S.label {C.vertex i, C.vertex (i + 1)} = some (Λ 1) ∧
        S.label {C.vertex (i + 1), C.vertex (i + 2)} = some (Λ (-1)) := fun {Λ} hΛ => by
    have h1 := hΛ.label_eq hp
    have h2 := hΛ.label_eq hn
    rw [hpo, label_link_singleton (C.vertex_ne_succ i).symm, Finset.pair_comm] at h1
    rw [hno, label_link_singleton (C.vertex_ne_succ (i + 1))] at h2
    exact ⟨h1, h2⟩
  rcases link_cases hmod hadj (C.vertex_mem (i + 1)) with ⟨u, hu, hp'⟩ | ⟨y, hy, hp'⟩
  · exact Or.inl ⟨u, hu, lab hp'⟩
  · refine Or.inr ⟨y, hy, ?_⟩
    obtain ⟨h1, h2⟩ := lab hp'
    rcases Int.units_eq_one_or (S.orient {C.vertex (i + 1)}) with ho | ho <;>
      simp [ho] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

end CyclicOrder

end DefectTQFT.StratifiedComplex

end
