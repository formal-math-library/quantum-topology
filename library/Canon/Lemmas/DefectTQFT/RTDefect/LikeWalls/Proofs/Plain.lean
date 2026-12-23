/-
Decorated spheres in one region.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.Realisable
import Canon.Lemmas.Supplements.RTDefect.Surfaces

/-!
# Decorated spheres in one region

A decorated sphere without lines and walls has no punctures, and any edge is an equator.

## Main results

* `DefectTQFT.RTDefect.exists_plain_equator`: the drawing and the equator.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.StratifiedComplex
open FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect Supplements

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (HigherLabel P E) 1}

/-- A sphere in one region has an equator without punctures. -/
theorem exists_plain_equator (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
    (hw : ∀ v ∈ S.vertices, ∃ c, S.label {v} = some ⟨3, c⟩) :
    ∃ (d : SphereDrawing P E) (left right : ℕ) (back : ∀ b, Fin (d.marks b).length → ℕ)
      (_ : IsEquator d left right back), Class.mk d.sphere = Class.mk S ∧
        HasLikeWalls d.around d.sphere d.strand := by
  have hn {u w : ℕ} (h : IsWallEdge S u w) : False := by
    obtain ⟨c, hc⟩ := hw u (mem_vertices_of_mem (mem_faces.2 (by rw [h.2.choose_spec]; rfl))
      (Finset.mem_insert_self u _))
    rcases label_of_isWallEdge hS.1 h with ⟨w, hw⟩ | ⟨x, hx⟩
    · simpa using hc.symm.trans hw
    · simpa using hc.symm.trans hx
  obtain ⟨d, rfl, hd⟩ := exists_sphereDrawing (P := P) (E := E) hS
    (isRealisable_of_isDefectSphere hS) (Set.eq_empty_iff_forall_notMem.2 fun x hx => hn hx.2.1)
    (τ := ∅) (by simp) (by simp) fun u w h => (hn h).elim
  have hm (b : Bool) : d.marks b = [] := List.eq_nil_iff_forall_not_mem.2 fun p hp => by
    obtain ⟨⟨x, hx⟩, -⟩ | h := (hd b p).1 hp
    · obtain ⟨c, hc⟩ := hw p (mem_faces.2 (by rw [hx]; rfl))
      simpa using hc.symm.trans hx
    · exact h
  have hm' (b : Bool) (i : Fin (d.marks b).length) : False := by
    simpa [hm b] using i.2
  -- an edge
  obtain ⟨f⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
  have z := (f.symm ⟨EuclideanSpace.single 0 1, by simp⟩).2.2.2.1
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces z
  have ha := mem_vertices_of_mem z ha
  obtain ⟨C⟩ := nonempty_cyclicOrder hS ha
  have hf : {a, C.vertex 0} ∈ d.sphere.faces :=
    d.sphere.isSome_of_subset (C.triangle 0).1 (by simp [Finset.insert_subset_iff]) (by simp)
  have he : ∃ c, d.sphere.label {a, C.vertex 0} = some ⟨3, c⟩ := by
    obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
    have hc := d.sphere.card_le hx
    rw [Finset.card_pair (ne_vertex C 0)] at hc
    fin_cases i
    · exact x.elim
    · norm_num at hc
    · exact (hn ⟨ne_vertex C 0, x, hx⟩).elim
    · exact ⟨x, hx⟩
  refine ⟨d, a, C.vertex 0, fun _ _ => 0, ⟨ne_vertex C 0, ?_, ?_, fun b i => (hm' b i).elim⟩, rfl,
    fun _ _ _ _ _ _ => ⟨1, fun q => (hm' q.1 q.2).elim⟩⟩
  · simpa using ⟨hw _ ha, hw _ (mem_vertices_of_mem hf (by simp))⟩
  · simpa [hm] using ⟨he, Finset.pair_comm a _ ▸ he⟩

end DefectTQFT.RTDefect
