/-
Single simplices as labelled complexes, and their homeomorphisms with subsets of space.
-/
import Canon.DefectTQFT.Bord.Complex
import Mathlib.Topology.Homeomorph.Defs

/-!
# Single simplices

A simplex that lies in one stratum, with one label of each index, is a labelled complex. A vertex, a
segment and a triangle have homeomorphisms with the origin of space, an upright segment and a
vertical triangle.

## Main definitions

* `DefectTQFT.PlainSimplex.simplex`: the simplex as a complex.
* `DefectTQFT.PlainSimplex.dotMap`, `uprightMap`, `triangleMap`: the homeomorphisms.
-/

noncomputable section

namespace DefectTQFT.PlainSimplex

open StratifiedComplex

/-- One label of each kind. -/
abbrev Labels : Fin 4 → Type := fun _ => Unit

/-- The labels of a simplex inside one stratum: all nonempty subsets of the first `N` vertices
have the label of index `i`. -/
def simplexLabel (N : ℕ) (i : Fin 4) (s : Finset ℕ) : Option (Σ i, Labels i) :=
  if s.Nonempty ∧ s ⊆ Finset.range N then some ⟨i, ()⟩ else none

/-- A simplex on the vertices below `N` that is top in a stratum of index `i`, with the
orientation `ε` in their increasing order. -/
def simplex (N c : ℕ) (i : Fin 4) (ε : ℤˣ) (h : N + c = i + 1) :
    StratifiedComplex Labels c where
  label := simplexLabel N i
  label_empty := by simp [simplexLabel]
  finite_faces := (Finset.range N).powerset.finite_toSet.subset fun s hs => by
    simp only [Set.mem_ofPred_eq, simplexLabel] at hs
    split_ifs at hs with h'
    · exact Finset.mem_coe.2 (Finset.mem_powerset.2 h'.2)
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    simp only [simplexLabel] at hs ⊢
    split_ifs at hs with h'
    · rw [if_pos ⟨ht, hts.trans h'.2⟩]; rfl
    · simp at hs
  card_le s x hx := by
    simp only [simplexLabel] at hx
    split_ifs at hx with h'
    obtain rfl := Option.some_inj.1 hx
    have := Finset.card_le_card h'.2
    simp only [Finset.card_range] at this
    change s.card + c ≤ i + 1
    omega
  orient s := if s.Nonempty ∧ s = Finset.range N then ε else 1
  orient_eq_one s hs := by
    refine if_neg fun h' => hs ⟨i, ()⟩ (by simp [simplexLabel, h'.1, h'.2.le]) ?_
    change s.card + c = i + 1
    rw [h'.2, Finset.card_range, h]

section

variable {N c : ℕ} {i : Fin 4} {ε : ℤˣ} {h : N + c = i + 1}

/-- The vertices of the simplex. -/
theorem simplex_vertexFinset : (simplex N c i ε h).vertexFinset = Finset.range N := by
  ext v
  simp only [vertexFinset, Set.Finite.mem_toFinset]
  simp [vertices, faces, simplex, simplexLabel]

/-- The coordinates outside the simplex vanish and those inside add up to one. -/
theorem simplex_point (x : (simplex N c i ε h).Space) :
    (∀ v, N ≤ v → x.1 v = 0) ∧ ∑ v ∈ Finset.range N, x.1 v = 1 := by
  exact ⟨fun v hv => x.2.2.1 v (by simp [simplex_vertexFinset, hv]),
    simplex_vertexFinset (h := h) ▸ x.2.2.2.2⟩

/-- All points of the simplex are in its stratum. -/
theorem simplex_labelAt (x : (simplex N c i ε h).Space) :
    (simplex N c i ε h).labelAt x = some ⟨i, ()⟩ := by
  have hx := mem_faces.1 x.2.2.2.1
  simp only [labelAt, simplex, simplexLabel] at hx ⊢
  split_ifs at hx ⊢
  · rfl
  · simp at hx

/-- The only top simplex is the whole one. -/
theorem simplex_isTop {s : Finset ℕ} (hs : (simplex N c i ε h).IsTop s) :
    s = Finset.range N ∧ s.Nonempty := by
  obtain ⟨y, hy, hc⟩ := hs
  simp only [simplex, simplexLabel] at hy
  split_ifs at hy with h'
  obtain rfl := Option.some_inj.1 hy
  refine ⟨Finset.eq_of_subset_of_card_le h'.2 ?_, h'.1⟩
  change s.card + c = i + 1 at hc
  rw [Finset.card_range]
  omega

/-- It has all the vertices, in their order, and the given orientation. -/
theorem simplex_top {s : Finset ℕ} (hs : (simplex N c i ε h).IsTop s) {k : ℕ} (hk : s.card = k) :
    k = N ∧ (simplex N c i ε h).orient s = ε ∧ ∀ a, s.orderEmbOfFin hk a = a := by
  obtain ⟨rfl, h0⟩ := simplex_isTop hs
  obtain rfl : N = k := (Finset.card_range N).symm.trans hk
  exact ⟨rfl, if_pos ⟨h0, rfl⟩, fun a => (congrFun (Finset.orderEmbOfFin_unique hk
    (fun a => Finset.mem_range.2 a.2) fun _ _ h => h) a).symm⟩

/-- Nonnegative coordinates inside the simplex that add up to one are a point. -/
theorem mem_simplex {w : ℕ → ℝ} (h0 : ∀ v, 0 ≤ w v) (hN : ∀ v, N ≤ v → w v = 0)
    (h1 : ∑ v ∈ Finset.range N, w v = 1) : w ∈ (simplex N c i ε h).points := by
  refine ⟨h0, fun v hv => hN v (by simpa [simplex_vertexFinset] using hv), ?_,
    (simplex_vertexFinset (h := h)).symm ▸ h1⟩
  obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  simp only [faces, Set.mem_ofPred_eq, support, simplex_vertexFinset]
  change (simplexLabel N i _).isSome
  rw [simplexLabel, if_pos ⟨⟨v, Finset.mem_filter.2 ⟨hv, hne⟩⟩, Finset.filter_subset _ _⟩]
  rfl

end

/-- A single vertex as a piece of dimension zero of a stratum of index `i`, oriented by `ε`. -/
abbrev dot (i : Fin 4) (ε : ℤˣ) : StratifiedComplex Labels i :=
  simplex 1 i i ε (Nat.add_comm _ _)

/-- The vertex as the origin. -/
def dotMap {i : Fin 4} {ε : ℤˣ} : (dot i ε).Space ≃ₜ ({0} : Set (Fin 3 → ℝ)) where
  toFun _ := ⟨0, rfl⟩
  invFun _ := ⟨Pi.single 0 1, mem_simplex (Pi.single_nonneg.2 zero_le_one : (0 : ℕ → ℝ) ≤ _)
    (fun v hv => Pi.single_eq_of_ne (by omega) _) (by simp)⟩
  left_inv x := by
    obtain ⟨h0, h1⟩ := simplex_point x
    refine Subtype.ext (funext fun v => ?_)
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simpa using h1.symm
    · simp [h0 v hv, hv.ne']
  right_inv r := Subtype.ext r.2.symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- A segment of a line, oriented from its first vertex to its second. -/
abbrev lineSegment : StratifiedComplex Labels 0 := simplex 2 0 1 1 rfl

/-- A segment of bulk as a one-dimensional stratum. -/
abbrev segment : StratifiedComplex Labels 2 := simplex 2 2 3 1 rfl

/-- The point of a segment with the weight `t` on the second vertex. -/
def segmentPoint {c : ℕ} {i : Fin 4} {h : 2 + c = i + 1} (t : Set.Icc (0 : ℝ) 1) :
    (simplex 2 c i 1 h).Space :=
  ⟨fun v => if v = 0 then 1 - t.1 else if v = 1 then t.1 else 0,
    mem_simplex (fun v => by
        have := t.2.1
        have := t.2.2
        split_ifs <;> linarith)
      (fun v hv => (if_neg (by omega)).trans (if_neg (by omega)))
      (by simp [Finset.sum_range_succ])⟩

/-- The weight depends continuously on the point. -/
theorem continuous_segmentPoint {c : ℕ} {i : Fin 4} {h : 2 + c = i + 1} :
    Continuous (segmentPoint (c := c) (i := i) (h := h)) := by
  refine continuous_induced_rng.2 (continuous_pi fun v => ?_)
  change Continuous fun t : Set.Icc (0 : ℝ) 1 =>
    if v = 0 then 1 - t.1 else if v = 1 then t.1 else 0
  split_ifs <;> fun_prop

/-- The upright unit segment. -/
def upright : Set (Fin 3 → ℝ) :=
  {q | q 0 = 0 ∧ q 1 = 0 ∧ q 2 ∈ Set.Icc (0 : ℝ) 1}

/-- The segment on the upright one, its second vertex at the top. -/
def uprightMap {c : ℕ} {i : Fin 4} {h : 2 + c = i + 1} :
    (simplex 2 c i 1 h).Space ≃ₜ upright where
  toFun x := ⟨![0, 0, x.1 1], rfl, rfl, x.2.1 1, by
    have h := (simplex_point x).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    change x.1 1 ≤ 1
    linarith [x.2.1 0]⟩
  invFun r := segmentPoint ⟨r.1 2, r.2.2.2⟩
  left_inv x := by
    obtain ⟨h0, h1⟩ := simplex_point x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    refine Subtype.ext (funext fun v => ?_)
    rcases v with _ | _ | v
    · simp [segmentPoint]; linarith
    · simp [segmentPoint]
    · simp [segmentPoint, h0]
  right_inv r := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact r.2.1.symm
    · exact r.2.2.1.symm
    · simp [segmentPoint]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => by
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun := continuous_segmentPoint.comp (Continuous.subtype_mk
    ((continuous_apply 2).comp continuous_subtype_val) _)

/-- This is the straight drawing with the first vertex at the origin. -/
theorem uprightMap_apply {c : ℕ} {i : Fin 4} {h : 2 + c = i + 1} (x : (simplex 2 c i 1 h).Space) :
    (uprightMap x).1 = ∑ v ∈ (simplex 2 c i 1 h).vertexFinset,
      x.1 v • if v = 1 then ![0, 0, 1] else 0 := by
  rw [simplex_vertexFinset]
  funext j
  fin_cases j <;> simp [uprightMap, Finset.sum_range_succ]

/-- A point of the segment of bulk. -/
abbrev bulkPoint (t : Set.Icc (0 : ℝ) 1) : segment.Space := segmentPoint t

/-- An arc of a parabola. -/
def parabola : Set (Fin 3 → ℝ) :=
  {q | q 0 ∈ Set.Icc (0 : ℝ) 1 ∧ q 1 = q 0 ^ 2 ∧ q 2 = 0}

/-- A triangle as a piece of surface, oriented by the order of its vertices. -/
abbrev surfaceTriangle : StratifiedComplex Labels 0 := simplex 3 0 2 1 rfl

/-- A vertical triangle. -/
def triangle : Set (Fin 3 → ℝ) := {q | q 0 = 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ q 1 + q 2 ≤ 1}

/-- The triangle on the vertical one: its first vertex in the corner, the second above it and the
third beside it. -/
def triangleMap : surfaceTriangle.Space ≃ₜ triangle where
  toFun x := ⟨![0, x.1 2, x.1 1], rfl, x.2.1 2, x.2.1 1, by
    have h := (simplex_point x).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    change x.1 2 + x.1 1 ≤ 1
    linarith [x.2.1 0]⟩
  invFun r := ⟨fun v => if v = 0 then 1 - r.1 1 - r.1 2 else if v = 1 then r.1 2 else
      if v = 2 then r.1 1 else 0,
    mem_simplex (fun v => by
        obtain ⟨-, h1, h2, h3⟩ := r.2
        split_ifs <;> linarith)
      (fun v hv => by rw [if_neg, if_neg, if_neg] <;> omega)
      (by simp [Finset.sum_range_succ])⟩
  left_inv x := by
    obtain ⟨h0, h1⟩ := simplex_point x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    refine Subtype.ext (funext fun v => ?_)
    rcases v with _ | _ | _ | v
    · simp; linarith
    · simp
    · simp
    · simp [h0]
  right_inv r := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact r.2.1.symm
    · simp
    · simp
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => by
    fin_cases j
    · exact continuous_const
    · exact (continuous_apply 2).comp continuous_subtype_val
    · exact (continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun v => by
    have h (j : Fin 3) : Continuous fun r : triangle => r.1 j :=
      (continuous_apply j).comp continuous_subtype_val
    split_ifs
    exacts [(continuous_const.sub (h 1)).sub (h 2), h 2, h 1, continuous_const]) _

/-- This is the straight drawing with the first vertex at the origin. -/
theorem triangleMap_apply (x : surfaceTriangle.Space) :
    (triangleMap x).1 = ∑ v ∈ surfaceTriangle.vertexFinset,
      x.1 v • if v = 1 then ![0, 0, 1] else if v = 2 then ![0, 1, 0] else 0 := by
  rw [simplex_vertexFinset]
  funext j
  fin_cases j <;> simp [triangleMap, Finset.sum_range_succ]

end DefectTQFT.PlainSimplex

end
