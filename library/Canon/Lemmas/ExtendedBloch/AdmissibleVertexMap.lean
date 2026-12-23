/-
Equivariant maps of a completed space to the Riemann sphere that separate given pairs of points.
-/
import Canon.Lemmas.ExtendedBloch.CuspVectors

/-!
# Admissible vertex maps

An equivariant map of the completed space to the Riemann sphere with prescribed values at the
ideal points is determined by arbitrary values at one point of each orbit of the space itself.
Since a matrix other than `±1` has at most two fixed points, these values can be chosen so that
finitely many given pairs of different points get different values.

## Main results

* `DecoratedSimplex.SignedVec.finite_setOf_smul_eq`: the fixed points are finitely many.
* `CuspChains.BallSystem.exists_admissible_map`.
-/

noncomputable section

open Hyperbolic Matrix DecoratedSimplex Set
open scoped MatrixGroups

namespace DecoratedSimplex.SignedVec

/-- Minus the identity fixes every point of the sphere. -/
theorem neg_one_smul_point (x : OnePoint ℂ) :
    SpecialLinearGroup.toGL (-1 : SL(2, ℂ)) • x = x := by
  have h : point (mk (PreBloch.coord x) (coord_ne_zero x)) = x :=
    (point_mk _ _).trans (pointOf_coord x)
  rw [← h, ← point_smul, neg_one_smul_signedVec]

/-- A matrix other than `±1` has finitely many fixed points on the sphere. -/
theorem finite_setOf_smul_eq {A : SL(2, ℂ)} (h₁ : A ≠ 1) (h₂ : A ≠ -1) :
    {x : OnePoint ℂ | SpecialLinearGroup.toGL A • x = x}.Finite := by
  open Polynomial in
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.det_coe
    rwa [Matrix.det_fin_two] at this
  let f : ℂ[X] := C (A 1 0) * X ^ 2 + C (A 1 1 - A 0 0) * X + C (-A 0 1)
  have hf : f ≠ 0 := fun h0 => by
    have e : ∀ n, f.coeff n = 0 := fun n => by rw [h0]; simp
    have hc : A 1 0 = 0 := by simpa [f, Polynomial.coeff_X, Polynomial.coeff_X_pow] using e 2
    have had : A 1 1 = A 0 0 := by
      simpa [f, Polynomial.coeff_X, Polynomial.coeff_X_pow, sub_eq_zero] using e 1
    have hb : A 0 1 = 0 := by simpa [f, Polynomial.coeff_X, Polynomial.coeff_X_pow] using e 0
    rcases mul_self_eq_one_iff.1 (show A 0 0 * A 0 0 = 1 by
      rw [had, hb] at hdet; linear_combination hdet) with ha | ha
    · exact h₁ (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, had])
    · exact h₂ (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, had])
  refine Set.Finite.subset (((f.roots.toFinset.finite_toSet.image
    ((↑) : ℂ → OnePoint ℂ))).insert OnePoint.infty) fun x hx => ?_
  induction x using OnePoint.rec with
  | infty => exact mem_insert _ _
  | coe z =>
    refine mem_insert_of_mem _ ⟨z, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf]
    rw [mem_ofPred_eq, OnePoint.smul_some_eq_ite] at hx
    by_cases hd : A 1 0 * z + A 1 1 = 0
    · rw [if_pos (by simpa using hd)] at hx
      exact absurd hx (OnePoint.infty_ne_coe z)
    · rw [if_neg (by simpa using hd), OnePoint.coe_eq_coe, div_eq_iff (by simpa using hd)] at hx
      simp only [SpecialLinearGroup.coe_GL_coe_matrix] at hx
      simp [f, Polynomial.IsRoot]
      linear_combination -hx

end DecoratedSimplex.SignedVec

namespace CuspChains

variable {G : Type*} [Group G] (ρ : ProjectiveLift G)

/-- The action on the sphere through the lift. -/
@[reducible]
def ProjectiveLift.sphereAction : MulAction G (OnePoint ℂ) :=
  let _ : MulAction SL(2, ℂ) (OnePoint ℂ) :=
    MulAction.compHom _ (SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ)
  ρ.compAction SignedVec.neg_one_smul_point

namespace BallSystem

variable {H P : Type*} [TopologicalSpace H] [MulAction G H] [MulAction G P]
  (S : BallSystem G H P)

/-- **An admissible map.** An equivariant map to the sphere with prescribed values at the ideal
points that gives finitely many pairs of different points different values. -/
theorem exists_admissible_map (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hρ : ∀ g, ρ.toFun g = 1 ∨ ρ.toFun g = -1 → g = 1)
    (c : P → OnePoint ℂ) (hc : ∀ g p, c (g • p) = SpecialLinearGroup.toGL (ρ.toFun g) • c p)
    (hcinj : Function.Injective c) {F : Set (S.Hat × S.Hat)} (hF : F.Finite)
    (hne : ∀ e ∈ F, e.1 ≠ e.2) :
    ∃ ψ : S.Hat → OnePoint ℂ,
      (∀ (g : G) x, ψ (g • x) = SpecialLinearGroup.toGL (ρ.toFun g) • ψ x) ∧
      (∀ p, ψ (S.ideal p) = c p) ∧ ∀ e ∈ F, ψ e.1 ≠ ψ e.2 := by
  classical
  let _ : MulAction G (OnePoint ℂ) := ρ.sphereAction
  let Q := MulAction.orbitRel.Quotient G H
  have hrep : ∀ a : H, ∃ g : G, g • (Quotient.out (Quotient.mk'' a : Q)) = a := fun a => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' a : Q)))
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose γ hγ using hrep
  let ψ : (Q → OnePoint ℂ) → S.Hat → OnePoint ℂ := fun z =>
    Sum.elim (fun a => γ a • z (Quotient.mk'' a)) c
  have hψ : ∀ z (g : G) x, ψ z (g • x) = g • ψ z x := fun z g x => by
    rcases x with a | p
    · show γ (g • a) • z (Quotient.mk'' (g • a)) = g • γ a • z (Quotient.mk'' a)
      have hq : (Quotient.mk'' (g • a) : Q) = Quotient.mk'' a :=
        Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
      have : γ (g • a) = g * γ a := by
        refine (inv_mul_eq_one.1 (hfree _ (Quotient.out (Quotient.mk'' a : Q)) ?_)).symm
        rw [mul_smul, inv_smul_eq_iff, mul_smul, hγ a]
        exact (congrArg (γ (g • a) • ·) (congrArg Quotient.out hq).symm).trans (hγ (g • a))
      rw [hq, this, mul_smul]
    · exact hc g p
  have hfix : ∀ g : G, g ≠ 1 → {x : OnePoint ℂ | g • x = x}.Finite := fun g hg =>
    SignedVec.finite_setOf_smul_eq (fun h => hg (hρ g (Or.inl h)))
      fun h => hg (hρ g (Or.inr h))
  let within : Finset Q → S.Hat → Prop := fun T =>
    Sum.elim (fun a => (Quotient.mk'' a : Q) ∈ T) fun _ => True
  suffices key : ∀ T : Finset Q, ∃ z : Q → OnePoint ℂ,
      ∀ e ∈ F, within T e.1 → within T e.2 → ψ z e.1 ≠ ψ z e.2 by
    let orbit : S.Hat → Finset Q := Sum.elim (fun a => {Quotient.mk'' a}) fun _ => ∅
    obtain ⟨z, hz⟩ :=
      key ((hF.toFinset.image Prod.fst ∪ hF.toFinset.image Prod.snd).biUnion orbit)
    have hmem : ∀ x, x ∈ hF.toFinset.image Prod.fst ∪ hF.toFinset.image Prod.snd →
        within ((hF.toFinset.image Prod.fst ∪ hF.toFinset.image Prod.snd).biUnion orbit) x := by
      rintro (a | p) hx
      · exact Finset.mem_biUnion.2 ⟨_, hx, Finset.mem_singleton_self _⟩
      · trivial
    exact ⟨ψ z, fun g x => hψ z g x, fun p => rfl, fun e he => hz e he
      (hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 he))))
      (hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hF.mem_toFinset.2 he))))⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    refine ⟨fun _ => OnePoint.infty, fun e he h₁ h₂ => ?_⟩
    have hne' := hne e he
    rcases e with ⟨a | p, b | q⟩
    · exact (Finset.notMem_empty _ h₁).elim
    · exact (Finset.notMem_empty _ h₁).elim
    · exact (Finset.notMem_empty _ h₂).elim
    · exact fun h => hne' (congrArg Sum.inr (hcinj h))
  | insert q T hq ih =>
    obtain ⟨z, hz⟩ := ih
    -- the values at `q` that would identify a pair
    let bad : S.Hat × S.Hat → Set (OnePoint ℂ) := fun e =>
      {y | within (insert q T) e.1 ∧ within (insert q T) e.2 ∧
        ¬(within T e.1 ∧ within T e.2) ∧
        ψ (Function.update z q y) e.1 = ψ (Function.update z q y) e.2}
    have hupd : ∀ (y : OnePoint ℂ) x, within T x → ψ (Function.update z q y) x = ψ z x := by
      rintro y (a | p) hx
      · exact congrArg (γ a • ·)
          (Function.update_of_ne (fun h => hq (h.subst (motive := (· ∈ T)) hx)) _ _)
      · rfl
    have hone : ∀ (y : OnePoint ℂ) (a : H), (Quotient.mk'' a : Q) = q →
        ψ (Function.update z q y) (Sum.inl a) = γ a • y := fun y a ha => by
      show γ a • Function.update z q y (Quotient.mk'' a) = _
      rw [ha, Function.update_self]
    have hbad : ∀ e ∈ F, (bad e).Finite := by
      intro e he
      have hcases : ∀ x, within (insert q T) x → within T x ∨
          ∃ a, x = Sum.inl a ∧ (Quotient.mk'' a : Q) = q := by
        rintro (a | p) hx
        · rcases Finset.mem_insert.1 hx with h | h
          · exact Or.inr ⟨a, rfl, h⟩
          · exact Or.inl h
        · exact Or.inl trivial
      by_cases h₁ : within (insert q T) e.1
      · by_cases h₂ : within (insert q T) e.2
        · rcases hcases _ h₁ with hx | ⟨a, ha, haq⟩ <;> rcases hcases _ h₂ with hy | ⟨b, hb, hbq⟩
          · exact Set.Finite.subset Set.finite_empty fun y hy' => (hy'.2.2.1 ⟨hx, hy⟩).elim
          · refine Set.Finite.subset (Set.finite_singleton ((γ b)⁻¹ • ψ z e.1)) fun y hy' => ?_
            have h := hy'.2.2.2
            rw [hupd y _ hx, hb, hone y b hbq] at h
            exact eq_inv_smul_iff.2 h.symm
          · refine Set.Finite.subset (Set.finite_singleton ((γ a)⁻¹ • ψ z e.2)) fun y hy' => ?_
            have h := hy'.2.2.2
            rw [hupd y _ hy, ha, hone y a haq] at h
            exact eq_inv_smul_iff.2 h
          · have hab : (γ b)⁻¹ * γ a ≠ 1 := fun h => hne e he (by
              rw [ha, hb, ← hγ a, ← hγ b, haq, hbq, inv_mul_eq_one.1 h])
            refine Set.Finite.subset (hfix _ hab) fun y hy' => ?_
            have h := hy'.2.2.2
            rw [ha, hb, hone y a haq, hone y b hbq] at h
            show ((γ b)⁻¹ * γ a) • y = y
            rw [mul_smul, h, inv_smul_smul]
        · exact Set.Finite.subset Set.finite_empty fun y hy' => (h₂ hy'.2.1).elim
      · exact Set.Finite.subset Set.finite_empty fun y hy' => (h₁ hy'.1).elim
    obtain ⟨y, hy⟩ := (hF.biUnion hbad).exists_notMem
    refine ⟨Function.update z q y, fun e he h₁ h₂ => ?_⟩
    by_cases h : within T e.1 ∧ within T e.2
    · rw [hupd y _ h.1, hupd y _ h.2]
      exact hz e he h.1 h.2
    · exact fun heq => hy (Set.mem_biUnion he ⟨h₁, h₂, h, heq⟩)

end BallSystem

end CuspChains

end
