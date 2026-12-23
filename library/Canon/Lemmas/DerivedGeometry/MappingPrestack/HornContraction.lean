import Canon.Lemmas.DerivedGeometry.MappingPrestack.ArrowRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# A left horn is a retract of a contraction

The cylinder on a simplex contracts, towards the start of the interval, into the union of its
initial end and the cylinder on a horn; and if the horn misses a face other than the last, the
cylinder retracts onto the simplex carrying that union into the horn.

## Main results

* `SSet.ArrowRetraction.exists_horn_contraction`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

/-- The minimum of two points of the interval. -/
def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ stdSimplex.objMk
    ⟨fun i ↦ min (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i),
      fun _ _ h ↦ min_le_min ((stdSimplex.asOrderHom x.1).monotone h)
        ((stdSimplex.asOrderHom x.2).monotone h)⟩
  naturality _ _ _ := rfl

/-- **A left horn is a retract of a contraction.** There are a subcomplex `E` of the cylinder
on the simplex, a contraction `D` of the cylinder into `E` keeping `E`, and a map `r` back to
the simplex that is the identity at time `1` and carries `E` into the horn. -/
theorem exists_horn_contraction {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1)) :
    ∃ (E : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).Subcomplex)
      (r : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1])
      (D : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[n + 1] ⊗ Δ[1]),
      ι₁ ≫ r = 𝟙 _ ∧ E ≤ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage r ∧
      (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex) ≤ E.preimage ι₁ ∧
      ι₁ ≫ D = 𝟙 _ ∧ Subcomplex.range (ι₀ ≫ D) ≤ E ∧
      Subcomplex.range (E.ι ▷ Δ[1] ≫ D) ≤ E := by
  let C : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let k' : Fin (n + 2) := ⟨k + 1, by
    have := Fin.lt_def.1 hk
    simp only [Fin.val_last] at this
    omega⟩
  have hk' : k' ≠ k := fun h ↦ by simpa [k'] using congrArg Fin.val h
  -- push the vertex after the missing face down at time `0`
  let push : Fin (n + 2) → Fin (n + 2) := fun j ↦ if j = k' then k else j
  have hpush : Monotone push := by
    intro i j hij
    simp only [push]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (Fin.le_def.2 (Nat.le_succ _) : k ≤ k').trans (h₁ ▸ hij)
    · subst h₂
      refine Fin.le_def.2 ?_
      have h₃ : i.val ≠ k.val + 1 := fun h ↦ h₁ (Fin.ext h)
      have h₄ : i.val ≤ k.val + 1 := Fin.le_def.1 hij
      omega
    · exact hij
  have hpush' : ∀ j, push j ≤ j := fun j ↦ by
    simp only [push]
    split_ifs with h
    · exact h ▸ Fin.le_def.2 (Nat.le_succ _)
    · exact le_rfl
  let r : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n + 1] :=
    { app := fun _ ↦ ↾fun x ↦ stdSimplex.objMk
        ⟨fun i ↦ if stdSimplex.asOrderHom x.2 i = 0 then push (stdSimplex.asOrderHom x.1 i)
          else stdSimplex.asOrderHom x.1 i, fun i j hij ↦ by
          have h₁ := (stdSimplex.asOrderHom x.1).monotone hij
          have h₂ := (stdSimplex.asOrderHom x.2).monotone hij
          by_cases hi : stdSimplex.asOrderHom x.2 i = 0 <;>
            by_cases hj : stdSimplex.asOrderHom x.2 j = 0
          · simpa [hi, hj] using hpush h₁
          · simpa [hi, hj] using (hpush' _).trans h₁
          · exact absurd (le_antisymm (hj ▸ h₂) (Fin.zero_le _)) hi
          · simpa [hi, hj] using h₁⟩
      naturality := fun _ _ _ ↦ rfl }
  have hr₁ : ι₁ ≫ r = 𝟙 _ := by
    ext d x
    induction d using Opposite.rec with | _ d =>
    induction d using SimplexCategory.rec with | _ d =>
    refine stdSimplex.ext _ _ fun i ↦ ?_
    change (if (1 : Fin 2) = 0 then push (stdSimplex.asOrderHom x i)
      else stdSimplex.asOrderHom x i) = stdSimplex.asOrderHom x i
    exact if_neg (by decide)
  let E : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex := C.unionProd Λ[1, 0]
  have hrE : E ≤ C.preimage r := by
    rintro ⟨d⟩ ⟨x, τ⟩ h
    induction d using SimplexCategory.rec with | _ d =>
    change r.app _ (x, τ) ∈ C.obj _
    rw [mem_horn_iff_notMem_range]
    obtain hτ | hx := (Subcomplex.mem_unionProd_iff C _ (x, τ)).1 h
    · refine ⟨k', hk', ?_⟩
      rintro ⟨i, hi⟩
      have h0 : τ i = 0 := by
        rw [mem_horn_iff_notMem_range] at hτ
        obtain ⟨j, hj, hj'⟩ := hτ
        obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
        by_contra hne
        exact hj' ⟨i, Fin.eq_one_of_ne_zero _ hne⟩
      have : push (x i) = k' := (if_pos (c := τ i = 0) h0).symm.trans hi
      simp only [push] at this
      split_ifs at this with h'
      · exact hk' this.symm
      · exact h' this
    · rw [mem_horn_iff_notMem_range] at hx
      obtain ⟨j, hj, hj'⟩ := hx
      refine ⟨j, hj, ?_⟩
      rintro ⟨i, hi⟩
      have : (if τ i = 0 then push (x i) else x i) = j := hi
      simp only [push] at this
      split_ifs at this with h₁ h₂
      · exact hj this.symm
      · exact hj' ⟨i, this⟩
      · exact hj' ⟨i, this⟩
  let D : ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[n + 1] ⊗ Δ[1] :=
    (α_ _ _ _).hom ≫ (_ ◁ minMap)
  have hD₁ : ι₁ ≫ D = 𝟙 _ := by
    ext d y
    · rfl
    · induction d using Opposite.rec with | _ d =>
      induction d using SimplexCategory.rec with | _ d =>
      exact stdSimplex.ext _ _ fun i ↦ min_eq_left (Fin.le_last _)
  have hD₀ : Subcomplex.range (ι₀ ≫ D) ≤ E := by
    rintro ⟨d⟩ _ ⟨⟨x, τ⟩, rfl⟩
    induction d using SimplexCategory.rec with | _ d =>
    refine (Subcomplex.mem_unionProd_iff C _ _).2 (Or.inl ?_)
    rw [mem_horn_iff_notMem_range]
    refine ⟨1, by decide, ?_⟩
    rintro ⟨i, hi⟩
    have : min (τ i) (0 : Fin 2) = 1 := hi
    simp at this
  have hDE : Subcomplex.range (E.ι ▷ Δ[1] ≫ D) ≤ E := by
    rintro ⟨d⟩ _ ⟨⟨⟨⟨x, τ⟩, h⟩, s⟩, rfl⟩
    induction d using SimplexCategory.rec with | _ d =>
    refine (Subcomplex.mem_unionProd_iff C _ _).2 ?_
    obtain hτ | hx := (Subcomplex.mem_unionProd_iff C _ (x, τ)).1 h
    · refine Or.inl ?_
      rw [mem_horn_iff_notMem_range] at hτ ⊢
      obtain ⟨j, hj, hj'⟩ := hτ
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      refine ⟨1, by decide, ?_⟩
      rintro ⟨i, hi⟩
      have hmin : min (τ i) (s i) = 1 := hi
      exact hj' ⟨i, le_antisymm (Fin.le_last _) (hmin ▸ min_le_left _ _)⟩
    · exact Or.inr hx
  refine ⟨E, r, D, hr₁, hrE, ?_, hD₁, hD₀, hDE⟩
  intro d x hx
  exact (Subcomplex.mem_unionProd_iff C _ _).2 (Or.inr hx)

end SSet.ArrowRetraction
