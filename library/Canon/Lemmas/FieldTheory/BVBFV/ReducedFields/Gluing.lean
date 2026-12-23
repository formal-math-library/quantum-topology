/-
The reduced space of residual fields is glued isomorphically to the residual fields of the whole.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Splitting

/-!
# Gluing of reduced residual fields

Extending classes takes the reduced space isomorphically to the cohomology of the glued manifold,
and preserves the pairings.

## Main results

* `Supplements.classPairing_extension`: the extended classes are orthogonal to each other.
* `BVBFV.SeamSplitting.bijective_gluingA`, `bijective_gluingB`
* `BVBFV.SeamSplitting.classPairing_gluing`
-/

open scoped Manifold ContDiff
open Function Manifold BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

namespace Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

variable (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)

/-- The representative of `a` is continued by a form without residual part. -/
theorem extensionA_spec (a : G.unpairedA p) :
    ∃ θ, IsGluedA G (f₁.repA p a) θ (extensionA G f₁ f₂ p a) ∧
      ∀ k y, P₂.wedgeIntegral (f₂.repB k y).1.1 θ = 0 :=
  (Classical.choose_spec (existsUnique_extensionA f₁ f₂ p)).1 a

/-- The representative of `b` is continued by a form without residual part. -/
theorem extensionB_spec (b : G.unpairedB q) :
    ∃ θ, IsGluedB G θ (f₂.repB q b) (extensionB G f₁ f₂ q b) ∧
      ∀ k x, P₁.wedgeIntegral θ (f₁.repA k x).1.1 = 0 :=
  (Classical.choose_spec (existsUnique_extensionB f₁ f₂ q)).1 b

/-- An extended class restricts to itself. -/
theorem restrictA_extensionA (a : G.unpairedA p) :
    G.restrictA p (extensionA G f₁ f₂ p a) = a := by
  obtain ⟨θ, h, -⟩ := extensionA_spec f₁ f₂ a
  exact h.restrictA_eq.trans (f₁.classA_repA p a)

/-- An extended class restricts to itself. -/
theorem restrictB_extensionB (b : G.unpairedB q) :
    G.restrictB q (extensionB G f₁ f₂ q b) = b := by
  obtain ⟨θ, h, -⟩ := extensionB_spec f₁ f₂ b
  exact h.restrictB_eq.trans (f₂.classB_repB q b)

/-- The integral of the product of two representatives is the pairing of the classes. -/
theorem wedgeIntegral_rep (f : GaugeFixing P) (y : P.cohomologyB q) (x : P.cohomologyA p) :
    P.wedgeIntegral (f.repB q y).1.1 (f.repA p x).1.1 = classPairing P p q y x := by
  rw [← classPairing_apply, f.classB_repB, f.classA_repA]

/-- A class of `H(M, ∂₁M)` is that of the first form of an adapted pair.  The second form has a
residual part. -/
theorem exists_isAdaptedA (x : P.cohomologyA p) :
    ∃ (α : P.closedA p) (θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ)
      (t : P₂.cohomologyA p), G.IsAdaptedA (f₁.repA p (G.restrictA p x)) α θ ∧ P.classA p α = x ∧
        ∀ k y, classPairing P₂ p k y t = P₂.wedgeIntegral (f₂.repB k y).1.1 θ := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA p
  obtain ⟨L, Θ, hL, hA, -⟩ := G.exists_adaptedFormsA f₁ hres
    fun α => G.restrictA_class α _ (hres α)
  obtain ⟨τ, hτ⟩ := f₂.exists_classA_of_pairing Θ
  exact ⟨L x, (Θ x).1, τ x, hA x, hL x, fun k => hτ k x⟩

/-- A class of `H(M, ∂₂M)` is that of the first form of an adapted pair.  The second form has a
residual part. -/
theorem exists_isAdaptedB (y : P.cohomologyB q) :
    ∃ (β : P.closedB q) (θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
      (s : P₁.cohomologyB q), G.IsAdaptedB (f₂.repB q (G.restrictB q y)) β θ ∧ P.classB q β = y ∧
        ∀ k x, classPairing P₁ k q s x = P₁.wedgeIntegral θ (f₁.repA k x).1.1 := by
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionB q
  obtain ⟨L, Θ, hL, hB, -⟩ := G.exists_adaptedFormsB f₂ hres
    fun β => G.restrictB_class β _ (hres β)
  obtain ⟨σ, hσ⟩ := f₁.exists_classB_of_pairing Θ
  exact ⟨L y, (Θ y).1, σ y, hB y, hL y, fun k => hσ k y⟩

/-- A class that is glued without residual part differs from that of an adapted pair by the residual
part of the second form. -/
theorem IsGluedA.add_extendA_eq {a : P₁.closedA p}
    {θ θ' : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} {x x' : P.cohomologyA p}
    (h : IsGluedA G a θ x) (h0 : ∀ k y, P₂.wedgeIntegral (f₂.repB k y).1.1 θ = 0)
    (h' : IsGluedA G a θ' x') {t : P₂.cohomologyA p}
    (ht : ∀ k y, classPairing P₂ p k y t = P₂.wedgeIntegral (f₂.repB k y).1.1 θ') :
    x + G.extendA p t = x' := by
  have g := h.add (f₂.repA p t)
  rw [f₂.classA_repA] at g
  refine g.eq f₂ h' fun k y => ?_
  rw [P₂.wedgeIntegral_add_right (f₂.repB k y).1.2.1 h.1 (f₂.repA p t).1.2.1, h0, zero_add,
    wedgeIntegral_rep, ht]

/-- A class that is glued without residual part differs from that of an adapted pair by the residual
part of the second form. -/
theorem IsGluedB.add_extendB_eq {b : P₂.closedB q}
    {θ θ' : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {y y' : P.cohomologyB q}
    (h : IsGluedB G θ b y) (h0 : ∀ k x, P₁.wedgeIntegral θ (f₁.repA k x).1.1 = 0)
    (h' : IsGluedB G θ' b y') {s : P₁.cohomologyB q}
    (hs : ∀ k x, classPairing P₁ k q s x = P₁.wedgeIntegral θ' (f₁.repA k x).1.1) :
    y + G.extendB q s = y' := by
  have g := h.add (f₁.repB q s)
  rw [f₁.classB_repB] at g
  refine g.eq f₁ h' fun k x => ?_
  rw [P₁.wedgeIntegral_add_left h.1 (f₁.repB q s).1.2.1 (f₁.repA k x).1.2.1, h0, zero_add,
    wedgeIntegral_rep, hs]

/-- **The extended classes are orthogonal to each other.** -/
theorem classPairing_extension (a : G.unpairedA p) (b : G.unpairedB q) :
    classPairing P p q (extensionB G f₁ f₂ q b) (extensionA G f₁ f₂ p a) = 0 := by
  obtain ⟨_, g, g0⟩ := extensionA_spec f₁ f₂ a
  obtain ⟨α, θ, t, h, hα, ht⟩ := exists_isAdaptedA f₁ f₂ (extensionA G f₁ f₂ p a)
  obtain ⟨_, g', g0'⟩ := extensionB_spec f₁ f₂ b
  obtain ⟨β, θ', s, h', hβ, hs⟩ := exists_isAdaptedB f₁ f₂ (extensionB G f₁ f₂ q b)
  rw [restrictA_extensionA] at h
  rw [restrictB_extensionB] at h'
  have e := g.add_extendA_eq f₂ g0 (isGluedA_of_isAdaptedA h) ht
  have e' := g'.add_extendB_eq f₁ g0' (isGluedB_of_isAdaptedB h') hs
  rw [hα, add_eq_left] at e
  rw [hβ, add_eq_left] at e'
  have key := G.classPairing_add_of_adapted f₁ f₂ h h' (hs p _) (ht q _)
  rw [hα, hβ] at key
  rw [← key, ← restrictA_extensionA f₁ f₂ a, ← restrictB_extensionB f₁ f₂ b,
    ← G.classPairing_extendA, ← G.classPairing_extendB, e, e', map_zero, map_zero,
    LinearMap.zero_apply, add_zero]

end Supplements

namespace BVBFV.SeamSplitting

open Supplements

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}
  (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)

/-- The map `h₁` is the sum of the extension of `a₁` and the extension by zero of `a₂`. -/
theorem gluingA_apply (v : G.unpairedA p × C.annihilatorA p) :
    (C.gluing f₁ f₂).1 p v = extensionA G f₁ f₂ p v.1 + G.extendA p v.2 :=
  rfl

/-- The map `h₂` is the sum of the extension by zero of `b₁` and the extension of `b₂`. -/
theorem gluingB_apply (w : C.annihilatorB q × G.unpairedB q) :
    (C.gluing f₁ f₂).2 q w = G.extendB q w.1 + extensionB G f₁ f₂ q w.2 :=
  rfl

/-- The restriction of a glued class to the first piece is the class `a₁`. -/
theorem restrictA_gluing (v : G.unpairedA p × C.annihilatorA p) :
    G.restrictA p ((C.gluing f₁ f₂).1 p v) = v.1 := by
  rw [gluingA_apply, map_add, restrictA_extensionA, G.restrictA_extendA, add_zero]

/-- The restriction of a glued class to the second piece is the class `b₂`. -/
theorem restrictB_gluing (w : C.annihilatorB q × G.unpairedB q) :
    G.restrictB q ((C.gluing f₁ f₂).2 q w) = w.2 := by
  rw [gluingB_apply, map_add, restrictB_extensionB, G.restrictB_extendB, zero_add]

/-- **The reduced fields `a₁` and `a₂` are glued isomorphically** to the classes of `H(M, ∂₁M)`. -/
theorem bijective_gluingA (p : ℕ) : Bijective ((C.gluing f₁ f₂).1 p) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v e => ?_, fun x => ?_⟩
  · have e₁ : v.1 = 0 := Subtype.ext (by
      rw [← C.restrictA_gluing f₁ f₂ v, e, map_zero, Submodule.coe_zero])
    rw [gluingA_apply, e₁, map_zero, zero_add] at e
    exact Prod.ext e₁ (Subtype.ext (C.eq_zero_of_extendA v.2.2 e))
  · let u : G.unpairedA p := ⟨G.restrictA p x, G.exists_restrictA_eq_iff.1 ⟨x, rfl⟩⟩
    obtain ⟨z, hz⟩ := G.exists_extendA_eq (x := x - extensionA G f₁ f₂ p u) (by
      rw [map_sub, restrictA_extensionA, sub_self])
    obtain ⟨z', hz', e⟩ := C.exists_extendA_eq z
    exact ⟨(u, ⟨z', hz'⟩), (congrArg _ (e.trans hz)).trans (add_sub_cancel _ _)⟩

/-- **The reduced fields `b₁` and `b₂` are glued isomorphically** to the classes of `H(M, ∂₂M)`. -/
theorem bijective_gluingB (q : ℕ) : Bijective ((C.gluing f₁ f₂).2 q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun w e => ?_, fun y => ?_⟩
  · have e₂ : w.2 = 0 := Subtype.ext (by
      rw [← C.restrictB_gluing f₁ f₂ w, e, map_zero, Submodule.coe_zero])
    rw [gluingB_apply, e₂, map_zero, add_zero] at e
    exact Prod.ext (Subtype.ext (C.eq_zero_of_extendB w.1.2 e)) e₂
  · let u : G.unpairedB q := ⟨G.restrictB q y, G.exists_restrictB_eq_iff.1 ⟨y, rfl⟩⟩
    obtain ⟨z, hz⟩ := G.exists_extendB_eq (y := y - extensionB G f₁ f₂ q u) (by
      rw [map_sub, restrictB_extensionB, sub_self])
    obtain ⟨z', hz', e⟩ := C.exists_extendB_eq z
    exact ⟨(⟨z', hz'⟩, u), (congrArg (· + _) (e.trans hz)).trans (sub_add_cancel _ _)⟩

/-- **The pairing of two glued classes is that of the fields on the pieces.** -/
theorem classPairing_gluing (v : G.unpairedA p × C.annihilatorA p)
    (w : C.annihilatorB q × G.unpairedB q) :
    classPairing P p q ((C.gluing f₁ f₂).2 q w) ((C.gluing f₁ f₂).1 p v) =
      classPairing P₁ p q w.1 v.1 + classPairing P₂ p q w.2 v.2 := by
  rw [gluingA_apply, map_add, G.classPairing_extendA, C.restrictB_gluing, gluingB_apply, map_add,
    LinearMap.add_apply, G.classPairing_extendB, restrictA_extensionA, classPairing_extension,
    add_zero]

end BVBFV.SeamSplitting
