/-
Wall's triple index of a marked surface under orientation reversal.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.IntegralLagrangianSum

/-!
# Wall's triple index under orientation reversal

Reversing the orientation of a marked surface changes the sign of its cup product pairing, hence
of its real intersection form, and Wall's triple index of three subgroups changes its sign with
the form: the signature of the opposite quadratic form is the opposite integer.

The marked surfaces on the surface of `S` with the opposite orientation are met here as
`BordismB.MarkedSurface.onReverse S P V L hL`, with any marked points, rays and subgroup.

## Main results

* `LinearMap.BilinForm.wallTripleIndex_neg`: Wall's triple index for the opposite form.
* `BordismB.MarkedSurface.cupForm_onReverse`: the cup product pairing for the opposite
  orientation.
* `BordismB.MarkedSurface.wallIndex_onReverse`: Wall's triple index for the opposite
  orientation.
* `BordismB.MarkedSurface.Morphism.weight_comp_onReverse`: the integer of a composite of
  morphisms between marked surfaces with the opposite orientations.
-/

open AlgebraicTopology
open scoped TensorProduct

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The form on Wall's quotient attached to the opposite bilinear form is the opposite form. -/
theorem wallForm_neg (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (hA' : ∀ x ∈ A, ∀ y ∈ A, (-ω) x y = 0)
    (hB' : ∀ x ∈ B, ∀ y ∈ B, (-ω) x y = 0) (hC' : ∀ x ∈ C, ∀ y ∈ C, (-ω) x y = 0) :
    wallForm (-ω) hA' hB' hC' = -wallForm ω hA hB hC := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
  obtain ⟨q, rfl⟩ := wallClass_surjective A B C v
  simp only [wallForm_wallClass, LinearMap.neg_apply]

/-- **Wall's triple index changes its sign with the form**: the triple index of three subspaces
for the opposite bilinear form is the opposite integer. -/
theorem wallTripleIndex_neg (ω : LinearMap.BilinForm ℝ W) {A B C : Submodule ℝ W}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0) (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) (hA' : ∀ x ∈ A, ∀ y ∈ A, (-ω) x y = 0)
    (hB' : ∀ x ∈ B, ∀ y ∈ B, (-ω) x y = 0) (hC' : ∀ x ∈ C, ∀ y ∈ C, (-ω) x y = 0) :
    wallTripleIndex (-ω) hA' hB' hC' = -wallTripleIndex ω hA hB hC := by
  have h : (wallForm (-ω) hA' hB' hC').toQuadraticMap = -(wallForm ω hA hB hC).toQuadraticMap := by
    rw [wallForm_neg ω hA hB hC]
    ext u
    simp
  unfold wallTripleIndex
  rw [h, sigPos_neg, sigNeg_neg]
  ring

end LinearMap.BilinForm

namespace BordismB.MarkedSurface

open scoped Manifold

/-- A marked surface on the surface of `S` with the opposite orientation: its marked points
`P`, its rays `V` and its subgroup `L`, Lagrangian for the opposite orientation, are given. -/
noncomputable abbrev onReverse (S : MarkedSurface) (P : Finset S.surface.carrier)
    (V : ∀ p : P, Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)))
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (hL : S.surface.reverse.IsCupLagrangian L) : MarkedSurface :=
  ⟨S.surface.reverse, P, V, L, hL⟩

variable (S : MarkedSurface) (P : Finset S.surface.carrier)
  (V : ∀ p : P, Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)))
  (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
  (hL : S.surface.reverse.IsCupLagrangian L)

/-- **The cup product pairing for the opposite orientation** is the opposite of the cup product
pairing of the marked surface. -/
theorem cupForm_onReverse : (S.onReverse P V L hL).cupForm = -S.cupForm :=
  (S.onReverse P V L hL).existsUnique_isCupPairing.unique
    (S.onReverse P V L hL).isCupPairing_cupForm S.isCupPairing_cupForm.reverse_neg

/-- The real-bilinear extension of the opposite of an integral bilinear form is the opposite of
the real-bilinear extension of the form. -/
theorem _root_.LinearMap.BilinForm.baseChange_real_neg {M : Type*} [AddCommGroup M] [Module ℤ M]
    (β : LinearMap.BilinForm ℤ M) : (-β).baseChange ℝ = -β.baseChange ℝ := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [LinearMap.BilinForm.baseChange_tmul]
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]

/-- The real intersection form for the opposite orientation is the opposite of the real
intersection form of the marked surface. -/
theorem realForm_onReverse : (S.onReverse P V L hL).realForm = -S.realForm :=
  (congrArg (LinearMap.BilinForm.baseChange ℝ) (S.cupForm_onReverse P V L hL)).trans
    (LinearMap.BilinForm.baseChange_real_neg S.cupForm)

/-- **Wall's triple index changes its sign under orientation reversal**: for three subgroups of
the first cohomology of a marked surface on which the cup product pairing vanishes, the triple
index for the opposite orientation is the opposite of the triple index for the marked
surface. -/
theorem wallIndex_onReverse
    (A B C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0)
    (hA' : ∀ a ∈ A, ∀ b ∈ A, (S.onReverse P V L hL).cupForm a b = 0)
    (hB' : ∀ a ∈ B, ∀ b ∈ B, (S.onReverse P V L hL).cupForm a b = 0)
    (hC' : ∀ a ∈ C, ∀ b ∈ C, (S.onReverse P V L hL).cupForm a b = 0) :
    (S.onReverse P V L hL).wallIndex A B C hA' hB' hC' = -S.wallIndex A B C hA hB hC := by
  unfold wallIndex
  have key : ∀ (β : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1))
      (h : β = -S.realForm) (kA : ∀ x ∈ A.baseChange ℝ, ∀ y ∈ A.baseChange ℝ, β x y = 0)
      (kB : ∀ x ∈ B.baseChange ℝ, ∀ y ∈ B.baseChange ℝ, β x y = 0)
      (kC : ∀ x ∈ C.baseChange ℝ, ∀ y ∈ C.baseChange ℝ, β x y = 0),
      β.wallTripleIndex kA kB kC =
        -S.realForm.wallTripleIndex (S.realForm_apply_eq_zero hA) (S.realForm_apply_eq_zero hB)
          (S.realForm_apply_eq_zero hC) := by
    rintro β rfl kA kB kC
    exact LinearMap.BilinForm.wallTripleIndex_neg _ _ _ _ _ _ _
  exact key _ (S.realForm_onReverse P V L hL) _ _ _

variable {S₁ S₂ S₃ : MarkedSurface} {P₁ : Finset S₁.surface.carrier}
  {V₁ : ∀ p : P₁, Module.RaySpace (TangentSpace (𝓡 2) (p : S₁.surface.carrier))}
  {h₁ : S₁.surface.reverse.IsCupLagrangian S₁.lagrangian} {P₂ : Finset S₂.surface.carrier}
  {V₂ : ∀ p : P₂, Module.RaySpace (TangentSpace (𝓡 2) (p : S₂.surface.carrier))}
  {h₂ : S₂.surface.reverse.IsCupLagrangian S₂.lagrangian} {P₃ : Finset S₃.surface.carrier}
  {V₃ : ∀ p : P₃, Module.RaySpace (TangentSpace (𝓡 2) (p : S₃.surface.carrier))}
  {h₃ : S₃.surface.reverse.IsCupLagrangian S₃.lagrangian}

/-- **The integer of a composite for the opposite orientations.**  Let `φ` and `ψ` be
diffeomorphisms of marked surfaces from `S₁` to `S₂` and from `S₂` to `S₃`, and let `φ'` and `ψ'`
be the same maps, as diffeomorphisms of marked surfaces between marked surfaces on the same
surfaces with the opposite orientations and the same subgroups.  The composite
`(ψ', t') ∘ (φ', s')` has the integer `t' + s' + σ`, where the composite `(ψ, t) ∘ (φ, s)` has
the integer `t + s - σ`: Wall's triple index `σ` of the three subgroups enters the two
composites with opposite signs. -/
theorem Morphism.weight_comp_onReverse (ψ : Morphism.MarkedDiffeo S₂ S₃)
    (φ : Morphism.MarkedDiffeo S₁ S₂)
    (ψ' : Morphism.MarkedDiffeo (S₂.onReverse P₂ V₂ S₂.lagrangian h₂)
      (S₃.onReverse P₃ V₃ S₃.lagrangian h₃))
    (φ' : Morphism.MarkedDiffeo (S₁.onReverse P₁ V₁ S₁.lagrangian h₁)
      (S₂.onReverse P₂ V₂ S₂.lagrangian h₂))
    (hψ : ψ'.1 = ψ.1) (hφ : φ'.1 = φ.1) (t s t' s' : ℤ) :
    ((⟨Quot.mk _ ψ', t'⟩ : Morphism (S₂.onReverse P₂ V₂ S₂.lagrangian h₂)
          (S₃.onReverse P₃ V₃ S₃.lagrangian h₃)).comp
        (⟨Quot.mk _ φ', s'⟩ : Morphism (S₁.onReverse P₁ V₁ S₁.lagrangian h₁)
          (S₂.onReverse P₂ V₂ S₂.lagrangian h₂))).weight =
      t' + s' + (t + s - ((⟨Quot.mk _ ψ, t⟩ : Morphism S₂ S₃).comp
        (⟨Quot.mk _ φ, s⟩ : Morphism S₁ S₂)).weight) := by
  obtain ⟨ψ₀, hψ₀⟩ := ψ
  obtain ⟨φ₀, hφ₀⟩ := φ
  obtain ⟨ψ₁, hψ₁⟩ := ψ'
  obtain ⟨φ₁, hφ₁⟩ := φ'
  obtain rfl : ψ₁ = ψ₀ := hψ
  obtain rfl : φ₁ = φ₀ := hφ
  have key := wallIndex_onReverse S₃ P₃ V₃ S₃.lagrangian h₃
    (Morphism.push (Morphism.compClass (Quot.mk _ (⟨ψ₁, hψ₀⟩ : Morphism.MarkedDiffeo S₂ S₃))
      (Quot.mk _ (⟨φ₁, hφ₀⟩ : Morphism.MarkedDiffeo S₁ S₂))) S₁.lagrangian)
    (Morphism.push (Quot.mk _ (⟨ψ₁, hψ₀⟩ : Morphism.MarkedDiffeo S₂ S₃)) S₂.lagrangian)
    S₃.lagrangian
    (S₃.cupForm_push_apply_eq_zero (Morphism.compClass
      (Quot.mk _ (⟨ψ₁, hψ₀⟩ : Morphism.MarkedDiffeo S₂ S₃))
      (Quot.mk _ (⟨φ₁, hφ₀⟩ : Morphism.MarkedDiffeo S₁ S₂))))
    (S₃.cupForm_push_apply_eq_zero (Quot.mk _ (⟨ψ₁, hψ₀⟩ : Morphism.MarkedDiffeo S₂ S₃)))
    S₃.cupForm_apply_eq_zero
    ((S₃.onReverse P₃ V₃ S₃.lagrangian h₃).cupForm_push_apply_eq_zero
      (S := S₁.onReverse P₁ V₁ S₁.lagrangian h₁) (Morphism.compClass
      (Quot.mk _ (⟨ψ₁, hψ₁⟩ : Morphism.MarkedDiffeo (S₂.onReverse P₂ V₂ S₂.lagrangian h₂)
        (S₃.onReverse P₃ V₃ S₃.lagrangian h₃)))
      (Quot.mk _ (⟨φ₁, hφ₁⟩ : Morphism.MarkedDiffeo (S₁.onReverse P₁ V₁ S₁.lagrangian h₁)
        (S₂.onReverse P₂ V₂ S₂.lagrangian h₂)))))
    ((S₃.onReverse P₃ V₃ S₃.lagrangian h₃).cupForm_push_apply_eq_zero
      (S := S₂.onReverse P₂ V₂ S₂.lagrangian h₂)
      (Quot.mk _ (⟨ψ₁, hψ₁⟩ : Morphism.MarkedDiffeo (S₂.onReverse P₂ V₂ S₂.lagrangian h₂)
        (S₃.onReverse P₃ V₃ S₃.lagrangian h₃))))
    (S₃.onReverse P₃ V₃ S₃.lagrangian h₃).cupForm_apply_eq_zero
  have e : ∀ n : ℤ, t' + s' + n = t' + s' + (t + s - (t + s - n)) := fun n => by ring
  exact ((congrArg (fun n : ℤ => t' + s' - n) key).trans (sub_neg_eq_add _ _)).trans (e _)

end BordismB.MarkedSurface
