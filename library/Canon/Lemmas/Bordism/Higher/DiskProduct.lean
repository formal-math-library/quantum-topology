import Canon.Bordism.Higher.ChiralValue

/-!
# Products with disks through translations along the disk

A framed bordism is a product with a disk exactly when it has one interval in each direction of
the disk and moving a point of it along the disk, inside the intervals, keeps it on the bordism
and changes neither its tangent vectors nor their values under the framing.

## Main results

* `HigherBord.PBordFrGamma.mem_intervals_of_mem`: a bordism lies in the box of its intervals.
* `HigherBord.PBordFrGamma.isProductWithDisk_of_forall_mem`: a bordism closed under the
  translations along the disk is a product with the disk.
* `HigherBord.PBordFrGamma.IsProductWithDisk.mem`: a product with a disk is closed under them.
-/

open CategoryTheory Opposite Bundle
open scoped Simplicial

namespace HigherBord

namespace PBordFrGamma

variable {n m : ℕ} {K : Fin n → SimplexCategory}
  {x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}

/-- The points of a framed bordism lie between the first and the last end of its intervals. -/
theorem mem_intervals_of_mem {z} (hz : z ∈ x.1.2 0) (d : Fin n) :
    leftEnd x d 0 < z.1.1.2.1 d ∧ z.1.1.2.1 d < rightEnd x d (Fin.last _) := by
  obtain ⟨⟨r, h⟩, -⟩ := x.2
  obtain ⟨τ, hI, hG⟩ := h 0
  rw [← hG] at hz
  obtain ⟨q, rfl⟩ := hz
  have h' := (hI ▸ τ.subset_box q.1.1 q.2.1) d
  rwa [ExtSimplex.eq_vertex_zero q.1.1.2.2] at h'

/-- A point of a bordism with one interval in each direction of the disk has its coordinates
there in the disk. -/
theorem snd_mem_disk_of_mem (h0 : ∀ d : Fin n, m ≤ (d : ℕ) → (K d).len = 0) {z}
    (hz : z ∈ x.1.2 0) : z.1.1.2.1 ∈ disk m x := fun d hd =>
  ⟨(mem_intervals_of_mem hz d).1, by
    rw [show (0 : Fin ((K d).len + 1)) = Fin.last _ from Fin.ext (h0 d hd).symm]
    exact (mem_intervals_of_mem hz d).2⟩

/-- A bordism with one interval in each direction of the disk that is closed under the
translations along the disk is a product with the disk. -/
theorem isProductWithDisk_of_forall_mem (h0 : ∀ d : Fin n, m ≤ (d : ℕ) → (K d).len = 0)
    (h : ∀ z ∈ x.1.2 0, ∀ y : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < m → y d = z.1.1.2.1 d) →
      (∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < y d ∧ y d < rightEnd x d 0) →
      (((z.1.1.1, y, z.1.1.2.2), z.1.2), z.2) ∈ x.1.2 0) :
    IsProductWithDisk m x := by
  refine ⟨h0, (fun z => diskShift m z 0) '' x.1.2 0, ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩ d hd
    exact if_neg (not_lt.2 hd)
  · ext w
    constructor
    · intro hw
      refine ⟨_, ⟨w, hw, rfl⟩, w.1.1.2.1, snd_mem_disk_of_mem h0 hw, ?_⟩
      have e : (fun d : Fin n => if (d : ℕ) < m then
          (diskShift m w 0).1.1.2.1 d else w.1.1.2.1 d) = w.1.1.2.1 := by
        funext d
        split_ifs with hd
        · exact if_pos hd
        · rfl
      change (((w.1.1.1, fun d : Fin n => if (d : ℕ) < m then
          (diskShift m w 0).1.1.2.1 d else w.1.1.2.1 d, w.1.1.2.2), w.1.2), w.2) = w
      rw [e]
    · rintro ⟨_, ⟨z, hz, rfl⟩, y, hy, rfl⟩
      refine h z hz _ (fun d hd => ?_) fun d hd => ?_
      · exact (if_pos hd).trans (if_pos hd)
      · rw [if_neg (not_lt.2 hd)]
        exact hy d hd

/-- A product with a disk is closed under the translations along the disk. -/
theorem IsProductWithDisk.mem (h : IsProductWithDisk m x) {z} (hz : z ∈ x.1.2 0)
    (y : Fin n → ℝ) (hy : ∀ d : Fin n, (d : ℕ) < m → y d = z.1.1.2.1 d)
    (hy' : ∀ d : Fin n, m ≤ (d : ℕ) → leftEnd x d 0 < y d ∧ y d < rightEnd x d 0) :
    (((z.1.1.1, y, z.1.1.2.2), z.1.2), z.2) ∈ x.1.2 0 := by
  obtain ⟨-, M, -, hG⟩ := h
  rw [hG] at hz ⊢
  obtain ⟨w, hw, y₀, -, rfl⟩ := hz
  refine ⟨w, hw, y, hy', ?_⟩
  have e : (fun d : Fin n => if (d : ℕ) < m then w.1.1.2.1 d else y d) = y := by
    funext d
    split_ifs with hd
    · exact ((hy d hd).trans (if_pos hd)).symm
    · rfl
  change (((w.1.1.1, _, w.1.1.2.2), w.1.2), w.2) = _
  rw [e]
  rfl

end PBordFrGamma

end HigherBord
