/-
The surgery exact triangle from a quadruple with compatible levels.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TriangleLevels
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.TriangleInjective
import Canon.Lemmas.FloerAnalysis.SURG.TriangleOrdered

/-!
# The exact triangle of a surgery quadruple

In a quadruple `(α, β, γ, δ)` the generators of `(α, γ)` correspond to those of `(α, β)` and of
`(α, δ)`.  The maps with the two cycles lead each generator to its copy and otherwise lower
compatible levels, and so does the differential of `(α, γ)` between copies of different kinds.
When the product of the cycles vanishes, associativity gives a null homotopy of the composite that
does not raise the levels.  Comparing first the level and then the kind orders the generators, so
that the maps lie in an exact triangle.

## Main results

* `FloerAnalysis.Surgery.exists_exact_triangle_of_levels`: the algebra.
* `FloerAnalysis.Surgery.exists_exact_triangle_of_quadruple`: for the maps of a quadruple.
-/

open scoped Manifold TensorProduct
open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis.Surgery

section Algebra

variable {GA GB GC GT GT' GP : Type*} [Finite GA] [Finite GC]

/-- **The exact triangle from levels.**  `e` matches the middle generators with the outer ones;
`f₁` with `θ` and `f₂` with `θ'` send each generator to its copy and otherwise lower the levels;
the middle differential lowers them from copies of the third kind to those of the first; and the
product `f₄` of the cycles is zero in the identity of associativity with a homotopy that does not
raise the levels. -/
theorem exists_exact_triangle_of_levels (e : GA ⊕ GC ≃ GB)
    {dA : (GA →₀ ZMod 2) →ₗ[ZMod 2] (GA →₀ ZMod 2)} {dB : (GB →₀ ZMod 2) →ₗ[ZMod 2] (GB →₀ ZMod 2)}
    {dC : (GC →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2)} {dT : (GT →₀ ZMod 2) →ₗ[ZMod 2] (GT →₀ ZMod 2)}
    {dT' : (GT' →₀ ZMod 2) →ₗ[ZMod 2] (GT' →₀ ZMod 2)}
    {f₁ : (GA →₀ ZMod 2) ⊗[ZMod 2] (GT →₀ ZMod 2) →ₗ[ZMod 2] (GB →₀ ZMod 2)}
    {f₂ : (GB →₀ ZMod 2) ⊗[ZMod 2] (GT' →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2)}
    {f₃ : (GA →₀ ZMod 2) ⊗[ZMod 2] (GP →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2)}
    {f₄ : (GT →₀ ZMod 2) ⊗[ZMod 2] (GT' →₀ ZMod 2) →ₗ[ZMod 2] (GP →₀ ZMod 2)}
    {AA : GA → ℚ} {AB : GB → ℚ} {AC : GC → ℚ} {AT : GT → ℚ} {AT' : GT' → ℚ} {θ : GT} {θ' : GT'}
    (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0)
    (h₁ : dB ∘ₗ f₁ = f₁ ∘ₗ tensorDifferential dA dT)
    (h₂ : dC ∘ₗ f₂ = f₂ ∘ₗ tensorDifferential dB dT')
    (hassoc : AreFilteredHomotopic (((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne (R := ZMod 2))).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2)))
      (tensorLevel (tensorLevel AA AT) AT') AC
      (tensorDifferential (tensorDifferential dA dT) dT') dC
      (f₂ ∘ₗ f₁.rTensor _)
      ((f₃ ∘ₗ f₄.lTensor _) ∘ₗ (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap))
    (hθ : dT (Finsupp.single θ 1) = 0) (hθ' : dT' (Finsupp.single θ' 1) = 0)
    (hprod : f₄ (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = 0)
    (level₁ : ∀ x, AB (e (Sum.inl x)) = AA x + AT θ)
    (level₂ : ∀ y, AB (e (Sum.inr y)) = AC y - AT' θ')
    (diag₁ : ∀ x, f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) (e (Sum.inl x)) = 1)
    (lower₁ : ∀ x x', x' ≠ x →
      f₁ (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) (e (Sum.inl x')) ≠ 0 →
        AB (e (Sum.inl x')) < AA x + AT θ)
    (diag₂ : ∀ y, f₂ (Finsupp.single (e (Sum.inr y)) 1 ⊗ₜ Finsupp.single θ' 1) y = 1)
    (lower₂ : ∀ y y', y' ≠ y →
      f₂ (Finsupp.single (e (Sum.inr y)) 1 ⊗ₜ Finsupp.single θ' 1) y' ≠ 0 →
        AC y' < AB (e (Sum.inr y)) + AT' θ')
    (lowerB : ∀ y x, dB (Finsupp.single (e (Sum.inr y)) 1) (e (Sum.inl x)) ≠ 0 →
      AB (e (Sum.inl x)) < AB (e (Sum.inr y))) :
    ∃ h : differentialHomology dC →ₗ[ZMod 2] differentialHomology dA,
      Function.Exact (homologyMap (HS.slot f₁ θ) (HS.slot_comm h₁ hθ))
          (homologyMap (HS.slot f₂ θ') (HS.slot_comm h₂ hθ')) ∧
        Function.Exact (homologyMap (HS.slot f₂ θ') (HS.slot_comm h₂ hθ')) h ∧
          Function.Exact h (homologyMap (HS.slot f₁ θ) (HS.slot_comm h₁ hθ)) := by
  obtain ⟨H, hH, hhom⟩ := hassoc
  set c₁ := HS.slot f₁ θ with hc₁
  set c₂ := HS.slot f₂ θ' with hc₂
  have comm₁ : c₁ ∘ₗ dA = dB ∘ₗ c₁ := HS.slot_comm h₁ hθ
  have comm₂ : c₂ ∘ₗ dB = dC ∘ₗ c₂ := HS.slot_comm h₂ hθ'
  -- the null homotopy
  set H' : (GA →₀ ZMod 2) →ₗ[ZMod 2] (GC →₀ ZMod 2) := HS.slot
    (H ∘ₗ (TensorProduct.mk (ZMod 2) ((GA →₀ ZMod 2) ⊗[ZMod 2] (GT →₀ ZMod 2))
      (GT' →₀ ZMod 2)).flip (Finsupp.single θ' 1)) θ with hH'
  have null : dC ∘ₗ H' + H' ∘ₗ dA = c₂ ∘ₗ c₁ := by
    refine LinearMap.ext fun v => ?_
    have h := LinearMap.congr_fun hhom ((v ⊗ₜ Finsupp.single θ 1) ⊗ₜ Finsupp.single θ' 1)
    simp only [tensorDifferential, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, hθ, hθ', hprod, TensorProduct.tmul_zero, map_zero, sub_zero,
      add_zero] at h
    simp only [hH', hc₁, hc₂, LinearMap.add_apply, LinearMap.comp_apply, HS.slot_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    exact h.symm
  have level_H : ∀ x y, H' (Finsupp.single x 1) y ≠ 0 → AC y ≤ AA x + AT θ + AT' θ' :=
    fun x y h => hH ((x, θ), θ') y (Finsupp.mem_support_iff.2 (by
      simpa [Module.Basis.tensorProduct_apply, hH', HS.slot_apply] using h))
  -- the order: the level, then the kind
  set lt : GA ⊕ GC → GA ⊕ GC → Prop := fun u v =>
    AB (e u) < AB (e v) ∨ AB (e u) = AB (e v) ∧ u.isRight ∧ v.isLeft
  have : IsStrictOrder (GA ⊕ GC) lt :=
    { irrefl := fun u h => by
        rcases h with h | ⟨-, h, h'⟩
        · exact lt_irrefl _ h
        · cases u <;> simp_all
      trans := fun u v w h h' => by
        rcases h with h | ⟨h, hu, hv⟩ <;> rcases h' with h' | ⟨h', hv', hw⟩
        · exact Or.inl (h.trans h')
        · exact Or.inl (h' ▸ h)
        · exact Or.inl (h.symm ▸ h')
        · cases v <;> simp_all }
  obtain ⟨h, hx⟩ := exists_exact_triangle_of_ordered e lt c₁ c₂ H' comm₁ comm₂ hA hB null
    diag₁
    (fun x x' hne h => Or.inl ((lower₁ x x' hne h).trans_eq (level₁ x).symm))
    diag₂
    (fun y y' hne h => Or.inl (by
      have := lower₂ y y' hne h
      rw [level₂] at this ⊢
      rw [level₂]
      linarith))
    (fun y x h => Or.inl (lowerB y x h))
    (fun x y h => by
      have := level_H x y h
      rcases lt_or_eq_of_le (show AB (e (Sum.inr y)) ≤ AB (e (Sum.inl x)) by
        rw [level₁, level₂]; linarith) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', rfl, rfl⟩)
  exact ⟨h, hx⟩

end Algebra

variable {D : MultiDiagram 4}
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {A : ∀ i j, D.Generator i j → ℚ} {θ : D.Generator 1 2} {θ' : D.Generator 2 3}

/-- The triangle map of three families of the quadruple `D`. -/
abbrev quadTriangle (D : MultiDiagram 4)
    (K : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (i j l : Fin 4) :=
  triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (K i j l)

/-- **The exact triangle of a quadruple.**  If the triangle maps are filtered chain maps and
associative up to filtered homotopy, the tops are cycles with product zero, and the two maps with
the tops are the identity next to lower entries, the homologies of the pairs `(0, 1)`, `(0, 2)`
and `(0, 3)` form an exact triangle. -/
theorem exists_exact_triangle_of_quadruple (e : D.Generator 0 1 ⊕ D.Generator 0 3 ≃ D.Generator 0 2)
    (hA : (D.pair 0 1 (by decide)).hatDifferential (J 0 1) ∘ₗ
      (D.pair 0 1 (by decide)).hatDifferential (J 0 1) = 0)
    (hB : (D.pair 0 2 (by decide)).hatDifferential (J 0 2) ∘ₗ
      (D.pair 0 2 (by decide)).hatDifferential (J 0 2) = 0)
    (hchain : ∀ i j l (hij : i < j) (hjl : j < l),
      IsFilteredChainMap ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2))) (tensorLevel (A i j) (A j l)) (A i l)
        (tensorDifferential ((D.pair i j hij.ne).hatDifferential (J i j))
          ((D.pair j l hjl.ne).hatDifferential (J j l)))
        ((D.pair i l (hij.trans hjl).ne).hatDifferential (J i l)) (quadTriangle D K i j l))
    (hassoc : AreFilteredHomotopic (((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct
        (Finsupp.basisSingleOne (R := ZMod 2))).tensorProduct
          (Finsupp.basisSingleOne (R := ZMod 2)))
      (tensorLevel (tensorLevel (A 0 1) (A 1 2)) (A 2 3)) (A 0 3)
      (tensorDifferential (tensorDifferential ((D.pair 0 1 (by decide)).hatDifferential (J 0 1))
          ((D.pair 1 2 (by decide)).hatDifferential (J 1 2)))
        ((D.pair 2 3 (by decide)).hatDifferential (J 2 3)))
      ((D.pair 0 3 (by decide)).hatDifferential (J 0 3))
      (quadTriangle D K 0 2 3 ∘ₗ (quadTriangle D K 0 1 2).rTensor _)
      ((quadTriangle D K 0 1 3 ∘ₗ (quadTriangle D K 1 2 3).lTensor _) ∘ₗ
        (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap))
    (hθ : (D.pair 1 2 (by decide)).hatDifferential (J 1 2) (Finsupp.single θ 1) = 0)
    (hθ' : (D.pair 2 3 (by decide)).hatDifferential (J 2 3) (Finsupp.single θ' 1) = 0)
    (hprod : quadTriangle D K 1 2 3 (Finsupp.single θ 1 ⊗ₜ Finsupp.single θ' 1) = 0)
    (level₁ : ∀ x, A 0 2 (e (Sum.inl x)) = A 0 1 x + A 1 2 θ)
    (level₂ : ∀ y, A 0 2 (e (Sum.inr y)) = A 0 3 y - A 2 3 θ')
    (diag₁ : ∀ x,
      quadTriangle D K 0 1 2 (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) (e (Sum.inl x)) = 1)
    (lower₁ : ∀ x x', x' ≠ x →
      quadTriangle D K 0 1 2 (Finsupp.single x 1 ⊗ₜ Finsupp.single θ 1) (e (Sum.inl x')) ≠ 0 →
        A 0 2 (e (Sum.inl x')) < A 0 1 x + A 1 2 θ)
    (diag₂ : ∀ y,
      quadTriangle D K 0 2 3 (Finsupp.single (e (Sum.inr y)) 1 ⊗ₜ Finsupp.single θ' 1) y = 1)
    (lower₂ : ∀ y y', y' ≠ y →
      quadTriangle D K 0 2 3 (Finsupp.single (e (Sum.inr y)) 1 ⊗ₜ Finsupp.single θ' 1) y' ≠ 0 →
        A 0 3 y' < A 0 2 (e (Sum.inr y)) + A 2 3 θ')
    (lowerB : ∀ y x, (D.pair 0 2 (by decide)).hatDifferential (J 0 2)
        (Finsupp.single (e (Sum.inr y)) 1) (e (Sum.inl x)) ≠ 0 →
      A 0 2 (e (Sum.inl x)) < A 0 2 (e (Sum.inr y))) :
    ∃ h : differentialHomology ((D.pair 0 3 (by decide)).hatDifferential (J 0 3)) →ₗ[ZMod 2]
        differentialHomology ((D.pair 0 1 (by decide)).hatDifferential (J 0 1)),
      Function.Exact
          (homologyMap (HS.slot (quadTriangle D K 0 1 2) θ)
            (HS.slot_comm (hchain 0 1 2 (by decide) (by decide)).1 hθ))
          (homologyMap (HS.slot (quadTriangle D K 0 2 3) θ')
            (HS.slot_comm (hchain 0 2 3 (by decide) (by decide)).1 hθ')) ∧
        Function.Exact (homologyMap (HS.slot (quadTriangle D K 0 2 3) θ')
            (HS.slot_comm (hchain 0 2 3 (by decide) (by decide)).1 hθ')) h ∧
          Function.Exact h (homologyMap (HS.slot (quadTriangle D K 0 1 2) θ)
            (HS.slot_comm (hchain 0 1 2 (by decide) (by decide)).1 hθ)) := by
  have := (D.pair 0 1 (by decide)).finite_generator
  have := (D.pair 0 3 (by decide)).finite_generator
  exact exists_exact_triangle_of_levels e hA hB
    (hchain 0 1 2 (by decide) (by decide)).1 (hchain 0 2 3 (by decide) (by decide)).1 hassoc hθ hθ'
    hprod level₁ level₂ diag₁ lower₁ diag₂ lower₂ lowerB

end FloerAnalysis.Surgery
