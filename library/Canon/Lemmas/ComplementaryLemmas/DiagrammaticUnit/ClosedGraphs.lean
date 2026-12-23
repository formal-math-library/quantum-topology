import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Generators
import Canon.Lemmas.ComplementaryLemmas.DiagrammaticUnit.Vertices

/-!
# The localization matrix of a closed graph is a polynomial

The localization matrix of a Soergel graph maps coordinates of elements of Bott–Samelson bimodules
to such coordinates. For a graph without strands at the bottom and at the top this says that its
only entry is a polynomial, whose degree is the degree of the graph.
-/

noncomputable section

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace ComplementaryLemmas.DiagrammaticUnit

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- All generators map coordinates to coordinates. -/
theorem preservesCoordinates (hd : P.IsDemazureSurjective)
    (hF : ∀ s t : B, s ≠ t → M s t ≠ 0 → HasPointFunction P cs s t) (g : P.Generator) :
    PreservesCoordinates cs g := by
  cases g with
  | startDot s => exact preservesCoordinates_startDot s
  | endDot s => exact preservesCoordinates_endDot s
  | merge s => exact preservesCoordinates_merge (fractionRoot_ne_zero hd s)
  | split s => exact preservesCoordinates_split s
  | vertex s t hst hm =>
    exact preservesCoordinates_vertex (fractionRoot_ne_zero hd) hst hm (hF s t hst hm)
  | box i p => exact preservesCoordinates_box i p

/-- The localization matrix of a graph maps coordinates to coordinates. -/
theorem IsCoordinate.graph (hg : ∀ g : P.Generator, PreservesCoordinates cs g)
    {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n) {m : ℤ}
    {v : List Bool → FractionRing (SymmetricAlgebra k (Dual k h))} (hv : IsCoordinate P cs x m v) :
    IsCoordinate P cs y (m + n + y.length - x.length) fun f =>
      ∑ e ∈ bitLists x.length, v e * wordEntry cs ls e f := by
  induction hls using IsGraph.induction generalizing m v with
  | nil x =>
    rw [add_zero, add_sub_cancel_right]
    refine hv.congr fun f hf => ?_
    simp only [wordEntry, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', if_pos (mem_bitLists.2 hf)]
  | @cons a ls y n hls ih =>
    obtain ⟨l, g, r⟩ := a
    have h1 := ih (IsCoordinate.layer (hg g) l r hv)
    have h2 : m + g.degree + g.top.length - g.bottom.length + n + y.length -
        (Layer.top (l, g, r)).length =
          m + ((Layer.gen (l, g, r)).degree + n) + y.length - (Layer.bottom (l, g, r)).length := by
      simp only [Layer.top, Layer.bottom, Layer.left_mk, Layer.gen_mk, Layer.right_mk,
        List.length_append]
      push_cast
      ring
    rw [h2] at h1
    refine h1.congr fun f _ => ?_
    simp only [wordEntry, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    exact mul_assoc _ _ _

/-- The matrix of a combination of closed graphs is a polynomial. -/
theorem exists_matrixEntry_eq (hg : ∀ g : P.Generator, PreservesCoordinates cs g) {n : ℤ}
    {c : P.LayerAlgebra} (hc : c ∈ P.graphCombinations [] [] n) :
    ∃ p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) n,
      matrixEntry cs [] [] c = algebraMap _ _ p := by
  induction hc using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p, hp, ha⟩ := ha
    obtain ⟨q, hq, hb⟩ := hb
    exact ⟨p + q, add_mem hp hq, by rw [map_add, map_add, ha, hb]⟩
  | smul t a _ ha =>
    obtain ⟨p, hp, ha⟩ := ha
    exact ⟨t • p, Submodule.smul_mem _ t hp, by
      rw [map_smul, ha, Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply]⟩
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    have h1 : IsCoordinate P cs [] 0 (fun _ => 1) :=
      ⟨1, SetLike.one_mem_graded _, (map_one _).symm⟩
    obtain ⟨p, hp, h2⟩ := h1.graph hg hls
    refine ⟨p, by simpa using hp, ?_⟩
    rw [matrixEntry_word, ← h2]
    simp [bitLists]

end ComplementaryLemmas.DiagrammaticUnit
