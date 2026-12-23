/-
The cover of the triangulated Fermat surface by the open stars.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Basic
import Canon.Lemmas.CassonGordon.CyclicSurface.CoverPrimitive

/-!
# The cover of the Fermat surface by stars

The stars of each colour give an open set; the components of the intersections of these three
sets are the stars of the edges and of the triangles, and all of them contract linearly.  Hence
cocycles are exact on them, also in a product with a second space once they are exact on a slice.

## Main definitions

* `Knot.CassonGordon.CyclicSurface.face`: the common star of vertices of given colours.
* `Knot.CassonGordon.CyclicSurface.colourSet`, `edgeStar`, `edgeSet`, `triangleStar`,
  `tripleSet`: the sets of the cover and their intersections.
* `Knot.CassonGordon.CyclicSurface.pieceCochain`: locally constant cochains.

## Main results

* `Knot.CassonGordon.CyclicSurface.exists_primitive_face`,
  `Knot.CassonGordon.CyclicSurface.exists_primitive_prod_face`: exactness on the pieces.
-/

open Set Function AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ}

/-- The common star of the vertices `x k` for the colours `k` in `K`. -/
def face (K : Finset (Fin 3)) (x : Fin 3 → ZMod N) : Set (CyclicSurface N) :=
  ⋂ k ∈ K, star k (x k)

/-- A common star is open. -/
theorem isOpen_face (K : Finset (Fin 3)) (x : Fin 3 → ZMod N) : IsOpen (face K x) :=
  isOpen_biInter_finset fun k _ => isOpen_star k (x k)

/-- The centre of the face of a triangle on the colours `K`. -/
def faceCentre (K : Finset (Fin 3)) (hK : K.Nonempty) (t : Triangle N) : CyclicSurface N :=
  point t ⟨fun k => if k ∈ K then (K.card : ℝ)⁻¹ else 0,
    fun k => by simp only; split_ifs <;> positivity,
    by simp [Finset.sum_ite_mem, hK.card_ne_zero]⟩

/-- The centre of a face lies in the common star of its vertices. -/
theorem faceCentre_mem (K : Finset (Fin 3)) (hK : K.Nonempty) (t : Triangle N) :
    faceCentre K hK t ∈ face K t.vertex :=
  mem_iInter₂.2 fun k hk => point_mem_star.2
    ⟨rfl, by simp only [hk, if_true]; have := hK.card_pos; positivity⟩

/-- **The common stars contract.** -/
theorem exists_contraction [NeZero N] (K : Finset (Fin 3)) (hK : K.Nonempty) (t₀ : Triangle N) :
    ∃ H : C(I × ↥(face K t₀.vertex), ↥(face K t₀.vertex)),
      ∀ p, H (0, p) = p ∧ (H (1, p) : CyclicSurface N) = faceCentre K hK t₀ := by
  set c := faceCentre K hK t₀
  have hseg : ∀ (s : I) (p : ↥(face K t₀.vertex)), ∃ q : ↥(face K t₀.vertex),
      (q : CyclicSurface N).1 = (1 - (s : ℝ)) • (p : CyclicSurface N).1 + (s : ℝ) • c.1 := by
    rintro s ⟨p, hp⟩
    obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
    have hv : ∀ k ∈ K, t₀.vertex k = t.vertex k ∧ 0 < l.1 k := fun k hk =>
      point_mem_star.1 (mem_iInter₂.1 hp k hk)
    obtain ⟨m, hm, hcm⟩ : ∃ m : stdSimplex ℝ (Fin 3), (∀ k ∈ K, 0 < m.1 k) ∧ c = point t m := by
      refine ⟨⟨fun k => if k ∈ K then (K.card : ℝ)⁻¹ else 0,
        fun k => by simp only; split_ifs <;> positivity,
        by simp [Finset.sum_ite_mem, hK.card_ne_zero]⟩, fun k hk => ?_, ?_⟩
      · simp only [hk, if_true]
        have := hK.card_pos
        positivity
      · refine point_eq_point_iff.2 ⟨rfl, fun k hk => ?_⟩
        by_cases h : k ∈ K
        · exact (hv k h).1
        · simp [h] at hk
    let n : stdSimplex ℝ (Fin 3) :=
      ⟨(1 - (s : ℝ)) • l.1 + (s : ℝ) • m.1,
        (convex_stdSimplex ℝ (Fin 3)) l.2 m.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
    refine ⟨⟨point t n, mem_iInter₂.2 fun k hk => point_mem_star.2 ⟨(hv k hk).1, ?_⟩⟩, ?_⟩
    · show 0 < (1 - (s : ℝ)) * l.1 k + (s : ℝ) * m.1 k
      nlinarith [(hv k hk).2, hm k hk, s.2.1, s.2.2,
        mul_nonneg s.2.1 (hm k hk).le, mul_nonneg (sub_nonneg.2 s.2.2) (hv k hk).2.le]
    · funext k x
      simp only [hcm, point_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, n]
      split_ifs <;> ring
  choose q hq using hseg
  have hval : ∀ z : I × ↥(face K t₀.vertex), ((q z.1 z.2 : CyclicSurface N)).1 =
      (1 - (z.1 : ℝ)) • (z.2 : CyclicSurface N).1 + (z.1 : ℝ) • c.1 := fun z => hq z.1 z.2
  refine ⟨⟨fun z => q z.1 z.2, ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · refine Topology.IsInducing.continuous_iff (g := fun q : ↥(face K t₀.vertex) =>
      (q : CyclicSurface N).1) (Topology.IsInducing.subtypeVal.comp
        Topology.IsInducing.subtypeVal) |>.2 ?_
    simp only [comp_def, hval]
    fun_prop
  · refine Subtype.ext (Subtype.ext ?_)
    exact (hval (0, p)).trans (by simp)
  · refine Subtype.ext ?_
    exact (hval (1, p)).trans (by simp [c])

/-- **Cocycles are exact on a common star.** -/
theorem exists_primitive_face [NeZero N] (K : Finset (Fin 3)) (hK : K.Nonempty) (t₀ : Triangle N)
    {k : ℕ}
    {φ : singularCochain (CyclicSurface N) ℚ (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ (k + 1) φ) (face K t₀.vertex)) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N) ℚ k a)
      (face K t₀.vertex) := by
  obtain ⟨H, hH⟩ := exists_contraction K hK t₀
  let i : C(PUnit, ↥(face K t₀.vertex)) :=
    ContinuousMap.const _ ⟨faceCentre K hK t₀, faceCentre_mem K hK t₀⟩
  have hhom : (i.comp (ContinuousMap.const _ PUnit.unit)).Homotopic (ContinuousMap.id _) :=
    ⟨(⟨H, fun p => (hH p).1, fun p => Subtype.ext (hH p).2⟩ : ContinuousMap.Homotopy _ _).symm⟩
  have hz : singularCochainMap ℚ ℚ (k + 1) ((subsetInclusion _).comp i) φ ∈
      singularCocyclesB ℚ PUnit ℚ (k + 1) := by
    rw [mem_singularCocycles_iff, ← singularCochainMap_singularCoboundary,
      singularCochainMap_comp, LinearMap.comp_apply,
      (isVanishingOn_iff_restriction_eq_zero (R := ℚ) _).1 hφ, map_zero]
  obtain ⟨b, hb⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    ((subsingleton_singularCohomology_of_subsingleton (R := ℚ) (X := PUnit) (A := ℚ)
      k.succ_ne_zero).elim (Submodule.Quotient.mk ⟨_, hz⟩) 0))
  exact exists_primitive_of_homotopy i _ hhom hφ hb.symm

/-- A cochain of degree zero closed on a common star is constant there. -/
theorem eq_centre_of_mem_face [NeZero N] (K : Finset (Fin 3)) (hK : K.Nonempty) (t₀ : Triangle N)
    {φ : singularCochain (CyclicSurface N) ℚ 0}
    (hφ : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 0 φ) (face K t₀.vertex))
    {p : CyclicSurface N} (hp : p ∈ face K t₀.vertex) :
    φ (SingularSimplex.vertexAt p) = φ (SingularSimplex.vertexAt (faceCentre K hK t₀)) := by
  obtain ⟨H, hH⟩ := exists_contraction K hK t₀
  exact eq_of_path_of_isVanishingOn hφ
    { toFun := fun s => H (s, ⟨p, hp⟩)
      continuous_toFun := by fun_prop
      source' := congrArg Subtype.val (hH ⟨p, hp⟩).1
      target' := (hH ⟨p, hp⟩).2 } fun s => (H (s, ⟨p, hp⟩)).2

section Product

variable {Y : Type} [TopologicalSpace Y]

/-- The slice `{p} × Y`. -/
def slice (p : CyclicSurface N) : C(Y, CyclicSurface N × Y) :=
  (ContinuousMap.const Y p).prodMk (ContinuousMap.id Y)

/-- The value of a slice. -/
@[simp]
theorem slice_apply (p : CyclicSurface N) (y : Y) : slice p y = (p, y) := rfl

/-- **Over a common star cocycles are exact when they are exact on the central slice.** -/
theorem exists_primitive_prod_face [NeZero N] (K : Finset (Fin 3)) (hK : K.Nonempty)
    (t₀ : Triangle N)
    {k : ℕ} {φ : singularCochain (CyclicSurface N × Y) ℚ (k + 1)}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ (k + 1) φ)
      (Prod.fst ⁻¹' face K t₀.vertex))
    {b : singularCochain Y ℚ k} (hb : singularCochainMap ℚ ℚ (k + 1)
      (slice (faceCentre K hK t₀)) φ = singularCoboundary ℚ Y ℚ k b) :
    ∃ a, IsVanishingOn (φ - singularCoboundary ℚ (CyclicSurface N × Y) ℚ k a)
      (Prod.fst ⁻¹' face K t₀.vertex) := by
  obtain ⟨H, hH⟩ := exists_contraction K hK t₀
  let S : Set (CyclicSurface N × Y) := Prod.fst ⁻¹' face K t₀.vertex
  let i : C(Y, ↥S) := ⟨fun y => ⟨(faceCentre K hK t₀, y), faceCentre_mem K hK t₀⟩, by fun_prop⟩
  let r : C(↥S, Y) := ⟨fun z => z.1.2, by fun_prop⟩
  let G : C(I × ↥S, ↥S) :=
    ⟨fun z => ⟨((H (z.1, ⟨z.2.1.1, z.2.2⟩) : CyclicSurface N), z.2.1.2),
      (H (z.1, ⟨z.2.1.1, z.2.2⟩)).2⟩, by fun_prop⟩
  have hhom : (i.comp r).Homotopic (ContinuousMap.id _) :=
    ⟨(⟨G, fun z => Subtype.ext (Prod.ext (congrArg Subtype.val (hH ⟨z.1.1, z.2⟩).1) rfl),
      fun z => Subtype.ext (Prod.ext (hH ⟨z.1.1, z.2⟩).2 rfl)⟩ :
        ContinuousMap.Homotopy _ _).symm⟩
  exact exists_primitive_of_homotopy i r hhom hφ (by
    rw [← hb]
    rfl)

/-- A cochain of degree zero closed over a common star is constant there. -/
theorem eq_centre_of_mem_prod_face [NeZero N] [PathConnectedSpace Y] (K : Finset (Fin 3))
    (hK : K.Nonempty)
    (t₀ : Triangle N) {φ : singularCochain (CyclicSurface N × Y) ℚ 0}
    (hφ : IsVanishingOn (singularCoboundary ℚ _ ℚ 0 φ) (Prod.fst ⁻¹' face K t₀.vertex))
    {z : CyclicSurface N × Y} (hz : z.1 ∈ face K t₀.vertex) (y₀ : Y) :
    φ (SingularSimplex.vertexAt z) = φ (SingularSimplex.vertexAt (faceCentre K hK t₀, y₀)) := by
  obtain ⟨H, hH⟩ := exists_contraction K hK t₀
  let γ := PathConnectedSpace.somePath z.2 y₀
  exact eq_of_path_of_isVanishingOn hφ
    { toFun := fun s => ((H (s, ⟨z.1, hz⟩) : CyclicSurface N), γ s)
      continuous_toFun := by fun_prop
      source' := Prod.ext (congrArg Subtype.val (hH ⟨z.1, hz⟩).1) γ.source
      target' := Prod.ext (hH ⟨z.1, hz⟩).2 γ.target } fun s => (H (s, ⟨z.1, hz⟩)).2

end Product

/-- The union of the stars of the colour `k`. -/
def colourSet (k : Fin 3) : Set (CyclicSurface N) := ⋃ x, star k x

/-- The first colour of the edges of kind `k`. -/
def fstColour : Fin 3 → Fin 3 := ![0, 1, 0]

/-- The second colour of the edges of kind `k`. -/
def sndColour : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The star of the edge of kind `k` between the vertices `q`. -/
def edgeStar (k : Fin 3) (q : ZMod N × ZMod N) : Set (CyclicSurface N) :=
  star (fstColour k) q.1 ∩ star (sndColour k) q.2

/-- The intersection of the sets of the colours of the edges of kind `k`. -/
def edgeSet (k : Fin 3) : Set (CyclicSurface N) :=
  colourSet (fstColour k) ∩ colourSet (sndColour k)

/-- The star of a triangle. -/
def triangleStar (t : Triangle N) : Set (CyclicSurface N) := face Finset.univ t.vertex

/-- The intersection of the sets of the three colours. -/
def tripleSet : Set (CyclicSurface N) := colourSet 0 ∩ colourSet 1 ∩ colourSet 2

/-- The sets of the colours are open. -/
theorem isOpen_colourSet (k : Fin 3) : IsOpen (colourSet (N := N) k) :=
  isOpen_iUnion fun x => isOpen_star k x

/-- The three colours cover the surface. -/
theorem colourSet_union : colourSet 0 ∪ colourSet 1 ∪ colourSet 2 =
    (univ : Set (CyclicSurface N)) :=
  eq_univ_of_forall fun p => by
    obtain ⟨k, x, h⟩ := exists_mem_star p
    have : p ∈ colourSet k := mem_iUnion.2 ⟨x, h⟩
    fin_cases k
    exacts [Or.inl (Or.inl this), Or.inl (Or.inr this), Or.inr this]

/-- An intersection of two colours is the union of the stars of its edges. -/
theorem edgeSet_eq (k : Fin 3) :
    edgeSet k = ⋃ q : ZMod N × ZMod N, edgeStar k q := by
  rw [edgeSet, colourSet, colourSet, iUnion_inter_iUnion, iUnion_prod']
  rfl

/-- The stars of the edges are open. -/
theorem isOpen_edgeStar (k : Fin 3) (q : ZMod N × ZMod N) : IsOpen (edgeStar k q) :=
  (isOpen_star _ _).inter (isOpen_star _ _)

/-- The stars of distinct edges of one kind are disjoint. -/
theorem pairwise_disjoint_edgeStar (k : Fin 3) :
    Pairwise (onFun Disjoint (edgeStar (N := N) k)) := fun q q' h => by
  by_cases h1 : q.1 = q'.1
  · exact (disjoint_star _ fun h2 => h (Prod.ext h1 h2)).mono inter_subset_right inter_subset_right
  · exact (disjoint_star _ h1).mono inter_subset_left inter_subset_left

/-- Every edge lies in a triangle. -/
theorem exists_vertex_eq (k : Fin 3) (q : ZMod N × ZMod N) :
    ∃ t : Triangle N, t.vertex (fstColour k) = q.1 ∧ t.vertex (sndColour k) = q.2 := by
  fin_cases k
  · exact ⟨((q.1, q.2), false), rfl, rfl⟩
  · refine ⟨((-q.1 - q.2, q.1), false), rfl, ?_⟩
    simp [sndColour, Triangle.vertex, Triangle.level]
  · refine ⟨((q.1, -q.1 - q.2), false), rfl, ?_⟩
    simp [sndColour, Triangle.vertex, Triangle.level]

/-- The star of an edge is a common star. -/
theorem edgeStar_eq_face {k : Fin 3} {q : ZMod N × ZMod N} {t : Triangle N}
    (h₁ : t.vertex (fstColour k) = q.1) (h₂ : t.vertex (sndColour k) = q.2) :
    edgeStar k q = face {fstColour k, sndColour k} t.vertex := by
  simp [edgeStar, face, h₁, h₂]

/-- The star of a vertex is a common star. -/
theorem exists_star_eq_face (k : Fin 3) (x : ZMod N) :
    ∃ t : Triangle N, star k x = face {k} t.vertex := by
  refine ⟨![((x, 0), false), ((0, x), false), ((-x, 0), false)] k, ?_⟩
  fin_cases k <;> simp [face, Triangle.vertex, Triangle.level]

/-- The stars of distinct triangles are disjoint. -/
theorem pairwise_disjoint_triangleStar [Fact (1 < N)] :
    Pairwise (onFun Disjoint (triangleStar (N := N))) := fun t t' h => by
  refine disjoint_left.2 fun p hp hp' => h ?_
  obtain ⟨⟨s, l⟩, rfl⟩ := surjective_point p
  have hv : ∀ k, t.vertex k = t'.vertex k := fun k =>
    (point_mem_star.1 (mem_iInter₂.1 hp k (Finset.mem_univ k))).1.trans
      (point_mem_star.1 (mem_iInter₂.1 hp' k (Finset.mem_univ k))).1.symm
  refine Triangle.ext_vertex (hv 0) (hv 1) ?_
  have hl : t.level = t'.level := by
    rw [← Triangle.sum_vertex, ← Triangle.sum_vertex, Finset.sum_congr rfl fun k _ => hv k]
  rcases t with ⟨q, _ | _⟩ <;> rcases t' with ⟨q', _ | _⟩ <;>
    first | rfl | simp [Triangle.level] at hl

/-- The triple intersection is the union of the stars of the triangles. -/
theorem tripleSet_eq : tripleSet = ⋃ t : Triangle N, triangleStar t := by
  ext p
  refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ?_, fun h => ?_⟩
  · obtain ⟨⟨s, l⟩, rfl⟩ := surjective_point p
    simp only [colourSet, mem_iUnion] at h0 h1 h2
    refine mem_iUnion.2 ⟨s, mem_iInter₂.2 fun k _ => point_mem_star.2 ⟨rfl, ?_⟩⟩
    obtain ⟨_, h0⟩ := h0
    obtain ⟨_, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    fin_cases k
    exacts [(point_mem_star.1 h0).2, (point_mem_star.1 h1).2, (point_mem_star.1 h2).2]
  · obtain ⟨t, ht⟩ := mem_iUnion.1 h
    exact ⟨⟨mem_iUnion.2 ⟨_, mem_iInter₂.1 ht 0 (Finset.mem_univ _)⟩,
      mem_iUnion.2 ⟨_, mem_iInter₂.1 ht 1 (Finset.mem_univ _)⟩⟩,
      mem_iUnion.2 ⟨_, mem_iInter₂.1 ht 2 (Finset.mem_univ _)⟩⟩

open Classical in
/-- The locally constant cochain with the values `a` on the pieces `s`. -/
def pieceCochain {ι : Type*} [Fintype ι] (s : ι → Set (CyclicSurface N)) (a : ι → ℚ) :
    singularCochain (CyclicSurface N) ℚ 0 :=
  fun τ => ∑ i, if SingularSimplex.toMap τ default ∈ s i then a i else 0

/-- The value of a locally constant cochain on a piece. -/
theorem pieceCochain_apply {ι : Type*} [Fintype ι] {s : ι → Set (CyclicSurface N)}
    (hd : Pairwise (onFun Disjoint s)) (a : ι → ℚ) {i : ι} {p : CyclicSurface N} (hp : p ∈ s i) :
    pieceCochain s a (SingularSimplex.vertexAt p) = a i := by
  classical
  simp only [pieceCochain, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap,
    ContinuousMap.const_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun h => disjoint_left.1 (hd hj) h hp)
    (by simp)]
  exact if_pos hp

/-- A locally constant cochain is closed on the union of its pieces. -/
theorem isVanishingOn_coboundary_pieceCochain {ι : Type*} [Fintype ι]
    {s : ι → Set (CyclicSurface N)} (hs : ∀ i, IsOpen (s i)) (hd : Pairwise (onFun Disjoint s))
    (a : ι → ℚ) :
    IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 0 (pieceCochain s a)) (⋃ i, s i) :=
  isVanishingOn_coboundary_iUnion hs hd a fun _ _ hp => pieceCochain_apply hd a hp

end Knot.CassonGordon.CyclicSurface
