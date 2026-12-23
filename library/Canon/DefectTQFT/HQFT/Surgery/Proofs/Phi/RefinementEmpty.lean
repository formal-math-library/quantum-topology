/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Refinements without coupons

A refinement without coupons refines a filling without coupons, on whose map it agrees, so the
presentations of the filling present it.

## Main results

* `ShortProofs.SurgeryHQFT.exists_presentation_refinement_of_coupons_eq_zero`: with equal value.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Graphs without coupons in one manifold are equal. -/
theorem ribbonGraph_eq_of_coupons_eq_zero {W : HQFT.Cobordism.{0} 2} (Γ Γ' : RibbonGraph W)
    (h : Γ.coupons = 0) (h' : Γ'.coupons = 0) : Γ = Γ' := by
  obtain ⟨m, sz, hsz, p, c, a, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := Γ
  obtain ⟨m', sz', hsz', p', c', a', k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := Γ'
  simp only at h h'
  subst h h'
  obtain rfl : sz = sz' := funext fun i => i.elim0
  obtain rfl : p = p' := Equiv.ext fun i => i.1.elim0
  obtain rfl : c = c' := funext fun i => i.elim0
  obtain rfl : a = a' := funext fun i => i.1.elim0
  rfl

/-- Colourings of a graph without arcs are equal. -/
theorem colouring_eq_of_isEmpty {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {f : C(↥Γ.supportᶜ, X)} (h : Γ.coupons = 0) (u u' : Colouring S φ Γ f) : u = u' := by
  have : IsEmpty (Fin Γ.coupons) := by rw [h]; infer_instance
  have : IsEmpty Γ.Arc := ⟨fun a => isEmptyElim a.1⟩
  obtain ⟨A, T, d, hd, c, hc, i, hi, o, ho, m⟩ := u
  obtain ⟨A', T', d', hd', c', hc', i', hi', o', ho', m'⟩ := u'
  obtain rfl : A = A' := Subsingleton.elim _ _
  obtain rfl : T = T' := Subsingleton.elim _ _
  obtain rfl : d = d' := Subsingleton.elim _ _
  obtain rfl : c = c' := Subsingleton.elim _ _
  obtain rfl : i = i' := Subsingleton.elim _ _
  obtain rfl : o = o' := Subsingleton.elim _ _
  obtain rfl : m = m' := funext fun a => isEmptyElim a
  rfl

/-- Fillings without coupons in one manifold with one map are equal. -/
theorem filling_eq_of_coupons_eq_zero (bare : XCobordism PUnit.{1} PUnit.unit 2)
    (h₁ h₂ : IsEmpty bare.base₀.M) (Γ Γ' : RibbonGraph bare.toCobordism)
    (f : C(↥Γ.supportᶜ, X)) (f' : C(↥Γ'.supportᶜ, X))
    (hf : ∀ p ∈ bare.base₁.basepoints, ∀ h : bare.incl₁ p ∈ Γ.supportᶜ, f ⟨bare.incl₁ p, h⟩ = x)
    (hf' : ∀ p ∈ bare.base₁.basepoints, ∀ h : bare.incl₁ p ∈ Γ'.supportᶜ,
      f' ⟨bare.incl₁ p, h⟩ = x)
    (u : Colouring S φ Γ f) (u' : Colouring S φ Γ' f') (h : Γ.coupons = 0) (h' : Γ'.coupons = 0)
    (e : ∀ w hw hw', f ⟨w, hw'⟩ = f' ⟨w, hw⟩) :
    (⟨bare, h₁, Γ, f, hf, u⟩ : Filling S φ) = ⟨bare, h₂, Γ', f', hf', u'⟩ := by
  obtain rfl := ribbonGraph_eq_of_coupons_eq_zero Γ Γ' h h'
  obtain rfl : f = f' := ContinuousMap.ext fun p => e p.1 p.2 p.2
  obtain rfl : u = u' := colouring_eq_of_isEmpty h u u'
  rfl

/-- A refinement without coupons is the filling. -/
theorem toFilling_eq {P : Filling S φ} (ρ : Refinement P) (h : ρ.graph.coupons = 0) :
    ρ.toFilling = P := by
  have hP : P.graph.coupons = 0 := by
    by_contra hc
    exact Fin.elim0 (Fin.cast h (ρ.image.index ⟨0, Nat.pos_of_ne_zero hc⟩))
  exact filling_eq_of_coupons_eq_zero P.bare P.isEmpty₀ P.isEmpty₀ ρ.graph P.graph ρ.map P.map
    ρ.map_basepoint P.map_basepoint ρ.colouring P.colouring h hP ρ.image.map_eq

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **A refinement without coupons has the presentations of the filling**, with the same link,
signature and value. -/
theorem exists_presentation_refinement_of_coupons_eq_zero {P : Filling S φ} (ρ : Refinement P)
    (h : ρ.graph.coupons = 0) (Q : SurgeryPresentation P) :
    ∃ Qu : SurgeryPresentation ρ.toFilling, Qu.components = Q.components ∧
      linkSignature Qu = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)),
        Qu.value D N R hR = Q.value D N R hR := by
  have key : ∀ P' : Filling S φ, P' = P → ∃ Qu : SurgeryPresentation P',
      Qu.components = Q.components ∧ linkSignature Qu = linkSignature Q ∧
      ∀ (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C)
        (hR : ∀ a i, S.grading.component a (R a i)),
        Qu.value D N R hR = Q.value D N R hR := by
    rintro _ rfl
    exact ⟨Q, rfl, rfl, fun _ _ _ _ => rfl⟩
  exact key _ (toFilling_eq ρ h)

end ShortProofs.SurgeryHQFT

end
