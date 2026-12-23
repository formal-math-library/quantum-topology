import Canon.Lemmas.ComplementaryLemmas.Toric.Cube
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The toric variety of the cross-polytope is covered by the charts of the vertices of the cube

## Main results

* `exists_mem_basicOpen`: every point of the projective spectrum of the cone over the cube lies in
  the chart of a vertex.
-/

open AlgebraicGeometry AddMonoidAlgebra HomogeneousLocalization CategoryTheory

universe u

namespace ComplementaryLemmas.Toric

variable {d : ℕ} {k : Type u} [CommRing k] (S : AddSubmonoid ((Fin d → ℤ) × ℕ))

/-- Twice a lattice point of positive height in the cone over the cube is the sum of a vertex and a
point of the cone. -/
theorem exists_vertex_add (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) (s : S) (hs : 0 < s.1.2) :
    ∃ (ε : Fin d → ℤ) (he : (ε, 1) ∈ S) (t : S), (∀ i, ε i * ε i = 1) ∧
      s + s = ⟨(ε, 1), he⟩ + t := by
  let ε : Fin d → ℤ := fun i => if 0 ≤ s.1.1 i then 1 else -1
  have hε : ∀ i, ε i * ε i = 1 := fun i => by dsimp only [ε]; split_ifs <;> rfl
  have he : (ε, 1) ∈ S := (hS _).2 fun i => by dsimp only [ε]; split_ifs <;> simp
  refine ⟨ε, he, ⟨(s.1.1 + s.1.1 - ε, 2 * s.1.2 - 1), (hS _).2 fun i => ?_⟩, hε, ?_⟩
  · have h := (hS _).1 s.2 i
    simp only [Pi.sub_apply, Pi.add_apply, abs_le] at h ⊢
    dsimp only [ε]
    split_ifs <;> omega
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (add_sub_cancel _ _).symm
    · change s.1.2 + s.1.2 = 1 + (2 * s.1.2 - 1)
      omega

/-- Every point of the projective spectrum of the cone over the cube is in the chart of a vertex. -/
theorem exists_mem_basicOpen (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) :
    ∀ x : Proj (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype)),
      ∃ (ε : Fin d → ℤ) (he : (ε, 1) ∈ S), (∀ i, ε i * ε i = 1) ∧
        x ∈ Proj.basicOpen (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype))
          (single (⟨(ε, 1), he⟩ : S) (1 : k)) := by
  set deg := (AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype
  intro x
  have hmem : ∀ (s : S) (c : k), single s c ∈ gradeBy k deg s.1.2 := fun s c =>
    single_mem_gradeBy deg s c
  have htop := Proj.iSup_basicOpen_eq_top' (gradeBy k deg)
    (fun s : {s : S // 0 < s.1.2} => single s.1 (1 : k)) (fun s => ⟨_, hmem s.1 1⟩) (by
      rw [eq_top_iff]
      intro a _
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
      | single s c =>
        have h0 : ∀ t : S, t.1.2 = 0 → single t c ∈ Algebra.adjoin (gradeBy k deg 0)
            (Set.range fun s : {s : S // 0 < s.1.2} => single s.1 (1 : k)) := fun t ht =>
          Subalgebra.algebraMap_mem _ (⟨single t c, ht ▸ hmem t c⟩ : gradeBy k deg 0)
        rcases Nat.eq_zero_or_pos s.1.2 with hs | hs
        · exact h0 s hs
        · rw [← zero_add s, ← mul_one c, ← single_mul_single]
          exact mul_mem (h0 0 rfl) (Algebra.subset_adjoin ⟨⟨s, hs⟩, rfl⟩))
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.1 (htop.ge (Set.mem_univ x))
  obtain ⟨ε, he, t, hε, hst⟩ := exists_vertex_add S hS s.1 s.2
  refine ⟨ε, he, hε, ?_⟩
  have h2 : single s.1 (1 : k) * single s.1 1 = single (⟨(ε, 1), he⟩ : S) (1 : k) * single t 1 := by
    rw [single_mul_single, single_mul_single, hst]
  have h3 : x ∈ Proj.basicOpen (gradeBy k deg) (single s.1 (1 : k) * single s.1 1) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hs, hs⟩
  rw [h2, Proj.basicOpen_mul] at h3
  exact h3.1

end ComplementaryLemmas.Toric
