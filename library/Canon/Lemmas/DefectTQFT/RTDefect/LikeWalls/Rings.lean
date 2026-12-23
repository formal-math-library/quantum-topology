/-
The rings around two trees on a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.Contour
import Canon.Lemmas.DefectTQFT.RTDefect.LikeWalls.RegionEdges

/-!
# The rings around two trees

If there is room for rows around two trees on a decorated sphere, there is a ring around the larger
tree and then one around the smaller tree.

## Main results

* `DefectTQFT.RTDefect.IsTreePair.exists_areRings`: the two rings.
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
  {S : StratifiedComplex (HigherLabel P E) 1} {A B : List ℕ} {a x y : ℕ} {t : ℕ → ℕ}

/-- The order of the edges around a tree can begin at any edge. -/
theorem IsContour.exists_isRotated (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    {T : List ℕ} {c : List (ℕ × ℕ)} (h : IsContour S T c) (ha : a ∈ T) (hx : x ∉ T) (hy : y ∉ T)
    (hxy : IsTri S 1 a x y) : ∃ c', IsContour S T ((a, y) :: c' ++ [(a, x)]) := by
  have third {a b x y : ℕ} (h : IsTri S 1 a b x) (h' : IsTri S 1 a b y) : x = y :=
    eq_of_triangles hS.1 h.1 h'.1 h.2 h'.2
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ((h.mem_iff (a, y)).2
    ⟨ha, hy, S.isSome_of_subset hxy.2.1 (by grind) (by simp)⟩)
  have hr : s ++ (a, y) :: t ~r (a, y) :: (t ++ s) := List.isRotated_append
  obtain ⟨hn, hc, hch⟩ := h
  rw [hr.nodup_iff] at hn
  simp only [hr.mem_iff] at hc
  rw [Cycle.coe_eq_coe.2 hr] at hch
  generalize t ++ s = c at *
  have hxc : (a, x) ∈ c := by
    refine (List.mem_cons.1 ((hc (a, x)).2 ⟨ha, hx, S.isSome_of_subset hxy.2.1 (by grind)
      (by simp)⟩)).resolve_left fun e => ?_
    obtain rfl : x = y := (Prod.mk.inj e).2
    simpa using hxy.1
  rcases c.eq_nil_or_concat' with rfl | ⟨c', e, rfl⟩
  · simp at hxc
  have he := (hc e).1 (by simp)
  obtain rfl : e = (a, x) := by
    have hl : ((a, y) :: (c' ++ [e])).getLast? = some e := by
      rw [← List.cons_append, List.getLast?_concat]
    rcases (chain_coe_iff.1 hch).2 e hl (a, y) rfl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁] at h₂
      exact Prod.ext h₁ (third h₂.rotate hxy.rotate)
    · rw [h₁] at h₂
      exact absurd he.1 (third h₂.rotate.rotate hxy.rotate ▸ hx)
  exact ⟨c', hn, hc, hch⟩

/-- **The rings around two trees.** -/
theorem IsTreePair.exists_areRings (h : IsTreePair S I A B) (h' : HasRoom S A B a x y t) :
    ∃ S₁ c l S₂ d u, AreRings S I A B a x y t S₁ c l S₂ d u := by
  have hAB : A ⊆ B := fun v hv => (h.mem_iff v).2 (.inl hv)
  obtain ⟨c, hc⟩ := h.right.exists_isContour (D := higherData P E) h.isDefectSphere
  obtain ⟨c, hc⟩ := hc.exists_isRotated h.isDefectSphere (hAB h'.mem_left) h'.notMem_right.1
    h'.notMem_right.2 h'.isTri
  obtain ⟨S₁, l, hl⟩ := exists_isRing h.isDefectSphere (fun e he => (hc.mem_iff e).1 he) hc.nodup
    (chain_coe_iff.1 hc.chain).1
  have hS₁ : IsDefectSphere (higherData P E).adjacency (i := 0) S₁ :=
    isDefectSphere_of_isEdgeCut (D := higherData P E) h.isDefectSphere hl.isEdgeCut
  have hA {v : ℕ} (hv : v ∈ A) : v ∈ S.vertices := h.left.mem_vertices hv
  have hT : IsInducedTree S₁ A := h.left.congr fun u hu v hv => by
    rw [mem_faces, mem_faces, hl.label_pair u (hA hu) v (hA hv) fun e he huv => ?_]
    have he' : e.2 ∈ ({u, v} : Finset ℕ) := huv ▸ by simp
    rcases Finset.mem_insert.1 he' with h | h
    · exact ((hc.mem_iff e).1 he).2.1 (h ▸ hAB hu)
    · exact ((hc.mem_iff e).1 he).2.1 (Finset.mem_singleton.1 h ▸ hAB hv)
  obtain ⟨d, hd⟩ := hT.exists_isContour (D := higherData P E) hS₁
  have hm {e : ℕ × ℕ} (he : e ∈ (a, y) :: c ++ [(a, x)]) : l e ∉ A :=
    fun h => hl.notMem e he (hA h)
  obtain ⟨d, hd⟩ := hd.exists_isRotated hS₁ h'.mem_left (hm (by simp))
    (hm (by simp)) (hl.isTri (a, y) rfl (a, x) (by rw [List.getLast?_concat]; rfl) rfl h'.isTri)
  obtain ⟨S₂, u, hu⟩ := exists_isRing hS₁ (fun e he => (hd.mem_iff e).1 he) hd.nodup
    (chain_coe_iff.1 hd.chain).1
  exact ⟨S₁, c, l, S₂, d, u, ⟨h, h', hc, hl, hd, hu⟩⟩

end DefectTQFT.RTDefect

end
