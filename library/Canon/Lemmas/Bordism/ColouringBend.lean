/-
The colouring maps of the bent cylinders.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.Colouring

/-!
# The colouring maps of the bent cylinders

The cylinder over a closed manifold `M` has one colouring for every colouring of `M`.  Read as a
bordism from `M̄ ⊔ M` to the empty manifold it therefore pairs two functions on the colourings of
`M` by summing the products of their values; read as a bordism from the empty manifold to
`M ⊔ M̄` it gives the function that is `1` on the colourings of `M ⊔ M̄` with the same restriction
to both copies of `M`, and `0` elsewhere.
-/

open scoped TensorProduct

namespace BordismB

namespace Colouring

variable {m : ℕ} (M : ClosedOrientedManifold m) {κ : Type*} [Finite κ] {k : Type*}
  [CommSemiring k]

/-- A sum over the colourings of the cylinder over `M` of a function of their restrictions to
the two ends is the sum over the colourings of `M`. -/
theorem sum_cylinder [Fintype (LocallyConstant (cylinder M).carrier κ)]
    [Fintype (LocallyConstant M.carrier κ)]
    (h : LocallyConstant M.carrier κ → LocallyConstant M.carrier κ → k) :
    ∑ C : LocallyConstant (cylinder M).carrier κ, h (resOut (cylinder M) C) (resIn (cylinder M) C) =
      ∑ ψ : LocallyConstant M.carrier κ, h ψ ψ := by
  classical
  have key : ∀ ψ : LocallyConstant M.carrier κ,
      (∑ C : LocallyConstant (cylinder M).carrier κ,
        if resOut (cylinder M) C = ψ then h ψ (resIn (cylinder M) C) else 0) = h ψ ψ := fun ψ => by
    have h1 := congrFun (LinearMap.congr_fun (colourMap_cylinder (k := k) (κ := κ) M) (h ψ)) ψ
    rw [colourMap, LinearMap.spanMap_apply] at h1
    exact h1
  calc ∑ C : LocallyConstant (cylinder M).carrier κ,
        h (resOut (cylinder M) C) (resIn (cylinder M) C)
      = ∑ C : LocallyConstant (cylinder M).carrier κ, ∑ ψ : LocallyConstant M.carrier κ,
          if resOut (cylinder M) C = ψ then h ψ (resIn (cylinder M) C) else 0 :=
        Finset.sum_congr rfl fun C _ => by
          rw [Finset.sum_eq_single (resOut (cylinder M) C)]
          · rw [if_pos rfl]
          · intro ψ _ hψ
            rw [if_neg (Ne.symm hψ)]
          · intro h'
            exact absurd (Finset.mem_univ _) h'
    _ = ∑ ψ : LocallyConstant M.carrier κ, h ψ ψ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ψ _ => key ψ

omit [Finite κ] in
/-- The restriction to the incoming end `M̄ ⊔ M` of a colouring of the cylinder with its
outgoing end bent: its restrictions to the outgoing and to the incoming end of the cylinder. -/
theorem sumEquiv_resIn_bendOut (C : LocallyConstant (cylinder M).carrier κ) :
    sumEquiv κ M.reverse M (resIn (cylinder M).bendOut C) =
      (resOut (cylinder M) C, resIn (cylinder M) C) :=
  rfl

omit [Finite κ] in
/-- The restriction to the outgoing end `M ⊔ M̄` of a colouring of the cylinder with its
incoming end bent: its restrictions to the outgoing and to the incoming end of the cylinder. -/
theorem sumEquiv_resOut_bendIn (C : LocallyConstant (cylinder M).carrier κ) :
    sumEquiv κ M M.reverse (resOut (cylinder M).bendIn C) =
      (resOut (cylinder M) C, resIn (cylinder M) C) :=
  rfl

/-- The colouring map of the cylinder over `M` with its outgoing end bent, a bordism from
`M̄ ⊔ M` to the empty manifold, pairs two functions on the colourings of `M`: it sums the
products of their values. -/
theorem colourMap_bendOut_cylinder_tensorMap [Fintype (LocallyConstant M.carrier κ)]
    (f : LocallyConstant M.reverse.carrier κ → k) (g : LocallyConstant M.carrier κ → k)
    (ψ : LocallyConstant (ClosedOrientedManifold.empty m).carrier κ) :
    colourMap k κ (cylinder M).bendOut (tensorMap k κ M.reverse M (f ⊗ₜ[k] g)) ψ =
      ∑ c : LocallyConstant M.carrier κ, f c * g c := by
  classical
  let I : Fintype (LocallyConstant (cylinder M).carrier κ) := Fintype.ofFinite _
  obtain ⟨ψ₀, hψ₀⟩ := exists_forall_eq_empty m κ
  have h := LinearMap.spanMap_apply (k := k) (S := LocallyConstant (cylinder M).carrier κ)
    (resIn (cylinder M).bendOut) (resOut (cylinder M).bendOut)
    (tensorMap k κ M.reverse M (f ⊗ₜ[k] g)) ψ
  refine h.trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun C _ => ?_) (sum_cylinder M fun a b => f a * g b)
  rw [if_pos ((hψ₀ _).trans (hψ₀ ψ).symm)]
  rfl

/-- The colouring map of the cylinder over `M` with its incoming end bent, a bordism from the
empty manifold to `M ⊔ M̄`, sends the scalar `r` to the function with value `r` at the colourings
whose restrictions to the two copies of `M` agree, and `0` at the others. -/
theorem colourMap_bendIn_cylinder_unitMap (r : k)
    (Ψ : LocallyConstant (M.sum M.reverse).carrier κ)
    [Decidable ((sumEquiv κ M M.reverse Ψ).1 = (sumEquiv κ M M.reverse Ψ).2)] :
    colourMap k κ (cylinder M).bendIn (unitMap k κ m r) Ψ =
      if (sumEquiv κ M M.reverse Ψ).1 = (sumEquiv κ M M.reverse Ψ).2 then r else 0 := by
  classical
  let I : Fintype (LocallyConstant (cylinder M).carrier κ) := Fintype.ofFinite _
  let _ := Fintype.ofFinite (LocallyConstant M.carrier κ)
  have h := LinearMap.spanMap_apply (k := k) (S := LocallyConstant (cylinder M).carrier κ)
    (resIn (cylinder M).bendIn) (resOut (cylinder M).bendIn) (unitMap k κ m r) Ψ
  refine h.trans ?_
  have h1 : ∀ C : LocallyConstant (cylinder M).carrier κ,
      (if resOut (cylinder M).bendIn C = Ψ then unitMap k κ m r (resIn (cylinder M).bendIn C)
        else 0) =
      if resOut (cylinder M) C = (sumEquiv κ M M.reverse Ψ).1 ∧
        resIn (cylinder M) C = (sumEquiv κ M M.reverse Ψ).2 then r else 0 := fun C => by
    refine if_congr ⟨fun hC => ?_, fun hC => ?_⟩ rfl rfl
    · subst hC
      exact ⟨rfl, rfl⟩
    · exact (sumEquiv κ M M.reverse).injective (Prod.ext hC.1 hC.2)
  refine Eq.trans (Finset.sum_congr rfl fun C _ => h1 C) ?_
  refine (sum_cylinder M fun a b => if a = (sumEquiv κ M M.reverse Ψ).1 ∧
    b = (sumEquiv κ M M.reverse Ψ).2 then r else 0).trans ?_
  by_cases hΨ : (sumEquiv κ M M.reverse Ψ).1 = (sumEquiv κ M M.reverse Ψ).2
  · rw [if_pos hΨ, Finset.sum_eq_single (sumEquiv κ M M.reverse Ψ).1]
    · rw [if_pos ⟨rfl, hΨ⟩]
    · intro ψ _ hψ
      rw [if_neg fun h => hψ h.1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hΨ]
    exact Finset.sum_eq_zero fun ψ _ => if_neg fun h => hΨ (h.1.symm.trans h.2)

end Colouring

end BordismB
