/-
Levels compatible with all disks and triangles of a multi-diagram.
-/
import Canon.FloerAnalysis.TriangleLevels
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains
import Canon.Lemmas.FloerAnalysis.TRI.RationalLevels

/-!
# Levels on a multi-diagram

When the total multiplicity at `z` vanishes on the multi-periodic domains that vanish at the
basepoints, rational levels compatible with all the `w`-free disks and triangles exist, and two
systems of levels differ by a shift.

## Main results

* `FloerAnalysis.MultiDiagram.exists_isLevelSystem_relations`,
  `FloerAnalysis.MultiDiagram.exists_isLevelSystem`: existence.
* `FloerAnalysis.MultiDiagram.isLevelSystem_iff_isLevelShift_sub`: uniqueness up to a shift.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer Set Finsupp

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {z : Finset D.Surface}

/-- **Levels with the value of every domain.**  There are compatible levels that give every
combination of generators that has a domain the total of the domain at `z`. -/
theorem exists_isLevelSystem_relations (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    ∃ A, D.IsLevelSystem z A ∧ ∀ r N, D.IsDomainRelation r N →
      linearCombination ℤ (fun g => A g.1.1 g.1.2 g.2) r = ((∑ p ∈ z, N p : ℤ) : ℚ) := by
  let K := {e : ((Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ) × (D.Surface → ℤ) //
    D.IsDomainRelation e.1 e.2}
  obtain ⟨L, hL⟩ := exists_rat_levels (κ := K) (fun k => k.1.1) (fun k => ∑ p ∈ z, k.1.2 p)
    fun c hc => by
      have h := hvanish _ (D.isMultiPeriodicDomain_sum (fun k : K => k.2) c hc)
      rw [Finset.sum_comm] at h
      rw [linearCombination_apply, Finsupp.sum, ← h]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, Finset.mul_sum]
  refine ⟨fun i j x => L ⟨(i, j), x⟩, ⟨fun i j hij x y φ hφ m hm => ?_,
    fun i j l hij hjl x y v ψ hψ m hm => ?_⟩, fun r N h => hL ⟨(r, N), h⟩⟩
  · obtain ⟨N, hrel, hN⟩ := D.exists_discDomain hij.ne φ hφ
    have h := hL ⟨(_, N), hrel⟩
    simp only [map_sub, linearCombination_single, one_smul] at h
    rw [h, Finset.sum_congr rfl fun p hp => congrArg ((↑) : ℤ → ℚ)
      ((hN p (hz p hp) (m p)).1 (hm p hp))]
    simp
  · obtain ⟨N, hrel, hN⟩ := D.exists_triangleDomain hij.ne hjl.ne (hij.trans hjl).ne ψ hψ
    have h := hL ⟨(_, N), hrel⟩
    simp only [map_sub, map_add, linearCombination_single, one_smul] at h
    rw [h, Finset.sum_congr rfl fun p hp => congrArg ((↑) : ℤ → ℚ)
      ((hN p (hz p hp) (m p)).1 (hm p hp))]
    simp

/-- **Compatible levels exist.** -/
theorem exists_isLevelSystem (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    (hvanish : ∀ φ, D.IsMultiPeriodicDomain φ → ∑ p ∈ z, φ p = 0) :
    ∃ A, D.IsLevelSystem z A :=
  (D.exists_isLevelSystem_relations hz hvanish).imp fun _ h => h.1

/-- **Compatible levels are unique up to a shift.** -/
theorem isLevelSystem_iff_isLevelShift_sub (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, range (D.curve i c))
    {A : ∀ i j, D.Generator i j → ℚ} (hA : D.IsLevelSystem z A)
    (A' : ∀ i j, D.Generator i j → ℚ) :
    D.IsLevelSystem z A' ↔ D.IsLevelShift (A' - A) := by
  refine ⟨fun hA' => ⟨fun i j hij x y φ hφ => ?_, fun i j l hij hjl x y v ψ hψ => ?_⟩,
    fun hs => ⟨fun i j hij x y φ hφ m hm => ?_, fun i j l hij hjl x y v ψ hψ m hm => ?_⟩⟩
  · obtain ⟨N, -, hN⟩ := D.exists_discDomain hij.ne φ hφ
    have h := hA.1 i j hij x y φ hφ N fun p hp => (hN p (hz p hp) _).2 rfl
    have h' := hA'.1 i j hij x y φ hφ N fun p hp => (hN p (hz p hp) _).2 rfl
    simp only [Pi.sub_apply]
    linear_combination h' - h
  · obtain ⟨N, -, hN⟩ := D.exists_triangleDomain hij.ne hjl.ne (hij.trans hjl).ne ψ hψ
    have h := hA.2 i j l hij hjl x y v ψ hψ N fun p hp => (hN p (hz p hp) _).2 rfl
    have h' := hA'.2 i j l hij hjl x y v ψ hψ N fun p hp => (hN p (hz p hp) _).2 rfl
    simp only [Pi.sub_apply]
    linear_combination h' - h
  · have h := hA.1 i j hij x y φ hφ m hm
    have h' := hs.1 i j hij x y φ hφ
    simp only [Pi.sub_apply] at h'
    linear_combination h + h'
  · have h := hA.2 i j l hij hjl x y v ψ hψ m hm
    have h' := hs.2 i j l hij hjl x y v ψ hψ
    simp only [Pi.sub_apply] at h'
    linear_combination h + h'

end MultiDiagram

end FloerAnalysis
