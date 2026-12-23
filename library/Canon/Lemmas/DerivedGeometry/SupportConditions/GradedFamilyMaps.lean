import Canon.Lemmas.DerivedGeometry.SupportConditions.GradedFamily
import Canon.Lemmas.DerivedGeometry.SupportConditions.HomogeneousSubmodule

/-!
# Maps of families of graded pieces

Maps in each degree commuting with the variables give a map of graded modules over the polynomial
algebra on the sums, injective if they are.  A finitely generated graded module vanishes in high
degrees, as the variables lower degrees.

## Main results

* `DerivedGeometry.SupportConditions.GradedFamily.totalMap`, with `totalMap_smul`,
  `totalMap_injective` and `totalMap_mem`.
* `DerivedGeometry.SupportConditions.PolyGrading.exists_piece_eq_bot_above`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SupportConditions

namespace GradedFamily

variable {C : Type u} [CommRing C] {n : ℕ} {F F' : GradedFamily C n}
  (φ : ∀ m, F.obj m →ₗ[C] F'.obj m) (hφ : ∀ i m v, φ (m - 2) (F.x i m v) = F'.x i m (φ m v))

/-- Maps in each degree, on the sums. -/
def totalMap : F.Total →ₗ[C] F'.Total :=
  DirectSum.toModule C ℤ F'.Total fun m => F'.of m ∘ₗ φ m

theorem totalMap_of (m : ℤ) (v : F.obj m) : totalMap φ (F.of m v) = F'.of m (φ m v) :=
  DirectSum.toModule_lof C (M := fun m => F.obj m) m v

include hφ in
/-- Maps commuting with the variables commute with the polynomials. -/
theorem totalMap_smul (p : MvPolynomial (Fin n) C) (z : F.Total) :
    totalMap φ (p • z) = p • totalMap φ z := by
  induction p using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul, map_smul,
      IsScalarTower.algebraMap_smul]
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    rw [mul_smul, mul_smul, hp]
    congr 1
    induction (z : DirectSum ℤ fun m => F.obj m) using DirectSum.induction_on with
    | zero =>
      change totalMap φ ((MvPolynomial.X i : MvPolynomial (Fin n) C) • (0 : F.Total)) =
        (MvPolynomial.X i : MvPolynomial (Fin n) C) • totalMap φ (0 : F.Total)
      rw [smul_zero, map_zero, smul_zero]
    | of m v =>
      change totalMap φ ((MvPolynomial.X i : MvPolynomial (Fin n) C) • F.of m v) =
        (MvPolynomial.X i : MvPolynomial (Fin n) C) • totalMap φ (F.of m v)
      rw [X_smul_of, totalMap_of, totalMap_of, X_smul_of, hφ]
    | add a b ha hb =>
      let a' : F.Total := a
      let b' : F.Total := b
      change totalMap φ ((MvPolynomial.X i : MvPolynomial (Fin n) C) • (a' + b')) =
        (MvPolynomial.X i : MvPolynomial (Fin n) C) • totalMap φ (a' + b')
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) ha hb

/-- Injective maps in each degree are injective on the sums. -/
theorem totalMap_injective (h : ∀ m, Function.Injective (φ m)) :
    Function.Injective (totalMap φ) := by
  classical
  have e : totalMap φ = (DirectSum.lmap φ : (DirectSum ℤ fun m => F.obj m) →ₗ[C] _) :=
    DirectSum.linearMap_ext _ fun m => LinearMap.ext fun v =>
      (totalMap_of φ m v).trans (DirectSum.lmap_lof (f := φ) m v).symm
  rw [e]
  exact (DirectSum.lmap_injective _).2 h

/-- Maps in each degree keep the degrees. -/
theorem totalMap_mem {m : ℤ} {z : F.Total} (hz : z ∈ F.grading.piece m) :
    totalMap φ z ∈ F'.grading.piece m := by
  obtain ⟨v, rfl⟩ := hz
  exact ⟨φ m v, (totalMap_of φ m v).symm⟩

end GradedFamily

namespace PolyGrading

variable {C : Type u} [CommRing C] {n : ℕ} {N : Type u} [AddCommGroup N] [Module C N]
  [Module (MvPolynomial (Fin n) C) N] [IsScalarTower C (MvPolynomial (Fin n) C) N]
  (G : PolyGrading C n N)

/-- A finite graded module vanishes in high degrees. -/
theorem exists_piece_eq_bot_above [Module.Finite (MvPolynomial (Fin n) C) N] :
    ∃ B : ℤ, ∀ m, B < m → G.piece m = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin n) C) (M := N)
  choose f hf using G.exists_sum_component
  obtain ⟨B, hB⟩ := (s.biUnion f).bddAbove
  refine ⟨B, fun m hm => (Submodule.eq_bot_iff _).2 fun v hv => ?_⟩
  let P : Submodule C N := ⨆ e ≤ B, G.piece e
  have hX : ∀ (i : Fin n), ∀ w ∈ P, (MvPolynomial.X i : MvPolynomial (Fin n) C) • w ∈ P :=
    fun i w hw => by
    refine Submodule.iSup_induction _ (motive := fun w =>
      (MvPolynomial.X i : MvPolynomial (Fin n) C) • w ∈ P) hw (fun e y hy => ?_)
      (by simp) fun a b ha hb => by rw [smul_add]; exact add_mem ha hb
    by_cases he : e ≤ B
    · rw [iSup_pos he] at hy
      exact Submodule.mem_iSup_of_mem (e - 2)
        (Submodule.mem_iSup_of_mem (by omega) (G.X_smul_mem i hy))
    · simp only [he, iSup_false, Submodule.mem_bot] at hy
      simp [hy]
  have hp : ∀ (p : MvPolynomial (Fin n) C), ∀ w ∈ P, p • w ∈ P := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro w hw
      rw [← MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
      exact P.smul_mem c hw
    | add p q hp hq =>
      intro w hw
      rw [add_smul]
      exact add_mem (hp w hw) (hq w hw)
    | mul_X p i hp =>
      intro w hw
      rw [mul_smul]
      exact hp _ (hX i w hw)
  have hv' : v ∈ P := by
    have h : v ∈ Submodule.span (MvPolynomial (Fin n) C) (↑s : Set N) := hs ▸ Submodule.mem_top
    clear hv
    induction h using Submodule.span_induction with
    | mem w hw =>
      rw [← hf w]
      exact sum_mem fun e he => Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem
        (hB (Finset.mem_biUnion.2 ⟨w, hw, he⟩)) (G.component_mem e w))
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul p a _ ha => exact hp p a ha
  exact Submodule.disjoint_def.1 (iSupIndep_def.1 G.isInternal.submodule_iSupIndep m) v hv
    ((iSup₂_le fun e he => le_iSup₂_of_le e (by omega) le_rfl : P ≤ ⨆ e ≠ m, G.piece e) hv')

end PolyGrading

end DerivedGeometry.SupportConditions
