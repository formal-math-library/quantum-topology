/-
Drawings of decorated spheres from two rows of points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Words
import Canon.Lemmas.FurtherTheory.RTDefect.StrandEnds
import Canon.Lemmas.Supplements.RTDefect.DrawnEquator
import Canon.Lemmas.Supplements.RTDefect.Punctured

/-!
# Drawings of decorated spheres from two rows of points

If the tangent vectors at points of lines and walls point along two rows of edges in the regions,
with the same ends, the sphere has a drawing with these points as punctures and these rows as
equator.

## Main results

* `DefectTQFT.RTDefect.IsTangentOf.exists_isPuncture`: a point with a tangent vector is a puncture.
* `DefectTQFT.RTDefect.IsRowed.exists_isEquator`: the drawing with its equator.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  {S : StratifiedComplex (HigherLabel P E) 1}

/-- A point of a line or a wall with a tangent vector into a region is a puncture. -/
theorem IsTangentOf.exists_isPuncture {X : StrandLabel P E I} {ε : ℤˣ} {p v : ℕ}
    {τ : Set (ℕ × ℤˣ)} (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (h : IsTangentOf S X ε p v) (hv : ∃ c, S.label {p, v} = some ⟨3, c⟩) (hτ : (p, ε) ∈ τ) :
    ∃ ends, IsPuncture S τ p X v ε ends := by
  obtain ⟨l, h₁, h₂⟩ := h
  refine exists_isPuncture_of_isStar hS h₁ ?_ h₂.label_ends hv
  have hX := h₂.label_point
  match X with
  | .inl x => exact hX
  | .inr w => exact ⟨hX, hτ⟩

/-- **Two rows of points of lines and walls are an equator** of a drawing of the sphere, if this
triangulates a smooth surface. -/
theorem IsRowed.exists_isEquator {left right : ℕ} {row : Bool → List ℕ} {X : ℕ → StrandLabel P E I}
    (h : IsRowed S left right row X) (hK : IsRealisable S)
    (hI : ∀ i, i ∈ I ↔ ∃ s, S.label s = some ⟨3, i⟩)
    (hr : ∀ b, ∀ v ∈ row b, ∀ c, S.label {v} ≠ some ⟨3, c⟩) :
    ∃ (d : SphereDrawing P E) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (_ : IsEquator d left right back) (hI : d.regions = I), d.sphere = S ∧ d.marks = row ∧
        ∀ b i, X (d.marks b)[i] = hI ▸ d.strand b i := by
  have hl := (List.nodup_cons.1 h.nodup).1
  have hn := h.nodup.of_cons.of_cons
  have next (b : Bool) (i : Fin (row b).length) : ∃ v, [(row b)[i], v] <:+: row b ++ [right] := by
    obtain ⟨A, B, e⟩ := List.append_of_mem (List.getElem_mem i.2)
    obtain ⟨v, B', hB⟩ := List.exists_cons_of_ne_nil (List.concat_ne_nil right B)
    exact ⟨v, A, B', ((congrArg (· ++ [right]) e).trans (by simp [hB])).symm⟩
  choose tangent ht using next
  have hb (b : Bool) : decide ((if b then 1 else -1 : ℤˣ) = 1) = b := by cases b <;> rfl
  have key (b : Bool) (i : Fin (row b).length) : ∃ ends, IsPuncture S
      {q | q.1 ∈ row (decide (q.2 = 1))} (row b)[i] (X (row b)[i]) (tangent b i)
        (if b then 1 else -1) ends := by
    refine (h.isTangentOf b _ _ (ht b i) (hr b _ (List.getElem_mem i.2))).exists_isPuncture
      h.isDefectSphere ?_ ?_
    · exact List.isChain_pair.1 (List.IsChain.infix (h.isChain b)
        ((ht b i).trans (List.suffix_cons left _).isInfix))
    · rw [Set.mem_ofPred_eq, hb b]
      exact List.getElem_mem i.2
  choose around hP using key
  let d : SphereDrawing P E :=
    { sphere := S
      mem_defectSpheres := ⟨S, rfl, h.isDefectSphere⟩
      regions := I
      mem_regions := hI
      marks := row
      nodup_marks := hn
      mem_marks := h.mem_row
      exists_mark := fun u w hu => by
        obtain ⟨p, b, hp, -, h⟩ := h.exists_mem u w hu
        exact ⟨p, b, hp, h⟩
      strand := fun b i => X (row b)[i]
      tangent := tangent
      around := around
      isPuncture := hP
      surface := hK.punctured hn (fun b i => (X (row b)[i]).obj) tangent
      isPunctured := hK.isPunctured_punctured .. }
  have hd : ∃ back, IsEquator d left right back := by
    obtain ⟨d', hd, rfl, rfl⟩ := exists_equatorialSphere d (List.ne_of_not_mem_cons hl)
      h.label_ends h.isChain ht
    exact hd ▸ ⟨_, d'.isEquator⟩
  obtain ⟨back, hd⟩ := hd
  exact ⟨d, back, hd, rfl, rfl, rfl, fun b i => rfl⟩

end DefectTQFT.RTDefect

end
