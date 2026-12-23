/-
Tests for the line bundle on the square of the Lie algebra of a torus with its lifted lattice
action.
-/
import Canon.Geometry.Torus.LatticeLineBundle
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper

/-!
# Tests for the line bundle on `t × t` with its lifted lattice action

* General facts: the value of the multiplier on pure tensors and at the origin; the lifted
  action covers the translations of `t × t` and is complex linear and isometric on the fibres;
  the elements `(π, 0)` act trivially on the fibres over `t × 0`; the multipliers of `(π, π')`
  and `(π', π)` at the origin multiply to `e(⟨π, π'⟩ / 2)`.
* The torus `ℝ² / ℤ²` with the form of the Cartan matrix of `A₂` and the bilinear form `B` of
  its upper triangular half: `B` refines the form, the form and the zero form do not, the
  lifted action sends the point `1` of a fibre to the points `-1`, `i`, `-i` and `1` listed
  below, and it is not the action that is the identity on the fibres.
* The lifted action agrees with the action of `TwistedSkyscraper.Twisting.Refinement` under the
  map `ℝ ⊗ L → V` of a lattice `L` in a real vector space `V`.
-/

namespace LatticeLineBundle

open scoped TensorProduct

namespace Sanity

section General

variable {Λ : Type*} [AddCommGroup Λ]

/-- On pure tensors: for `g = (π, π')` and the point `(r ⊗ ξ, s ⊗ ξ')` the multiplier is
`e((s B(π, ξ') - r B(ξ, π') + B(π, π')) / 2)`. -/
theorem multiplier_tmul (B : LinearMap.BilinForm ℤ Λ) (π π' ξ ξ' : Λ) (r s : ℝ) :
    multiplier B (π, π') (r ⊗ₜ[ℤ] ξ, s ⊗ₜ[ℤ] ξ') =
      Real.fourierChar ((s * B π ξ' - r * B ξ π' + B π π') / 2) := by
  simp only [multiplier, LinearMap.BilinForm.baseChange_tmul, one_mul, mul_one, zsmul_eq_mul]
  congr 1
  ring

/-- At the origin the multiplier of `(π, π')` is `e(B(π, π') / 2)`. -/
theorem multiplier_origin (B : LinearMap.BilinForm ℤ Λ) (π π' : Λ) :
    multiplier B (π, π') 0 = Real.fourierChar ((B π π' : ℝ) / 2) := by
  simp [multiplier]

/-- The relation with the symmetric form: if `B` refines `form`, the multipliers of `(π, π')`
and of `(π', π)` at the origin multiply to `e(⟨π, π'⟩ / 2)`. -/
theorem multiplier_origin_mul_swap {form B : LinearMap.BilinForm ℤ Λ} (hB : IsRefinement form B)
    (π π' : Λ) :
    multiplier B (π, π') 0 * multiplier B (π', π) 0 = Real.fourierChar ((form π π' : ℝ) / 2) := by
  rw [multiplier_origin, multiplier_origin, ← AddChar.map_add_eq_mul, ← hB π π']
  congr 1
  push_cast
  ring

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {form B : LinearMap.BilinForm ℤ Λ}
  (hform : form.IsSymm) (hB : IsRefinement form B)

/-- The lifted action covers the action of `Λ × Λ` on `t × t` by translations. -/
theorem proj_vadd (g : Λ × Λ)
    (x : Bundle.TotalSpace ℂ (Bundle.Trivial ((ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) ℂ)) :
    ((liftedAction form hform B hB).vadd g x).proj =
      x.proj + ((1 : ℝ) ⊗ₜ[ℤ] g.1, (1 : ℝ) ⊗ₜ[ℤ] g.2) :=
  rfl

/-- The lifted action is complex linear on the fibres. -/
theorem snd_vadd_mul (g : Λ × Λ) (p : (ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) (c z : ℂ) :
    ((liftedAction form hform B hB).vadd g ⟨p, c * z⟩).snd =
      c * ((liftedAction form hform B hB).vadd g ⟨p, z⟩).snd := by
  show (multiplier B g p : ℂ) * (c * z) = c * ((multiplier B g p : ℂ) * z)
  ring

/-- The lifted action preserves the hermitian metric of the fibres. -/
theorem norm_snd_vadd (g : Λ × Λ)
    (x : Bundle.TotalSpace ℂ (Bundle.Trivial ((ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) ℂ)) :
    ‖((liftedAction form hform B hB).vadd g x).snd‖ = ‖x.snd‖ := by
  show ‖(multiplier B g x.proj : ℂ) * x.snd‖ = ‖x.snd‖
  rw [norm_mul, Circle.norm_coe, one_mul]

/-- Over `t × 0` the elements `(π, 0)` act trivially on the fibres: the point `z` of the fibre
at `(r ⊗ ξ, 0)` goes to the point `z` of the fibre at `(r ⊗ ξ + π, 0)`. -/
theorem snd_vadd_fst (π ξ : Λ) (r : ℝ) (z : ℂ) :
    ((liftedAction form hform B hB).vadd (π, 0) ⟨(r ⊗ₜ[ℤ] ξ, 0), z⟩).snd = z := by
  show (multiplier B (π, 0) (r ⊗ₜ[ℤ] ξ, 0) : ℂ) * z = z
  rw [← TensorProduct.tmul_zero Λ (0 : ℝ), multiplier_tmul]
  simp

/-- The action of `Λ × Λ` on the total space of the trivial line bundle that translates the
base points and is the identity on the fibres. -/
@[instance_reducible] noncomputable def translationAction (Λ : Type*) [AddCommGroup Λ] :
    AddAction (Λ × Λ) (Bundle.TotalSpace ℂ (Bundle.Trivial ((ℝ ⊗[ℤ] Λ) × (ℝ ⊗[ℤ] Λ)) ℂ)) where
  vadd g x := ⟨x.proj + ((1 : ℝ) ⊗ₜ[ℤ] g.1, (1 : ℝ) ⊗ₜ[ℤ] g.2), x.snd⟩
  zero_vadd x := by
    apply (Bundle.TotalSpace.toProd _ _).injective
    refine Prod.ext ?_ rfl
    show x.proj + ((1 : ℝ) ⊗ₜ[ℤ] (0 : Λ), (1 : ℝ) ⊗ₜ[ℤ] (0 : Λ)) = x.proj
    simp
  add_vadd g h x := by
    apply (Bundle.TotalSpace.toProd _ _).injective
    refine Prod.ext ?_ rfl
    show x.proj + ((1 : ℝ) ⊗ₜ[ℤ] (g + h).1, (1 : ℝ) ⊗ₜ[ℤ] (g + h).2) =
      x.proj + ((1 : ℝ) ⊗ₜ[ℤ] h.1, (1 : ℝ) ⊗ₜ[ℤ] h.2) + ((1 : ℝ) ⊗ₜ[ℤ] g.1, (1 : ℝ) ⊗ₜ[ℤ] g.2)
    simp only [Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, add_assoc, Prod.mk_add_mk]
    congr 1
    rw [add_comm ((1 : ℝ) ⊗ₜ[ℤ] g.1), add_comm ((1 : ℝ) ⊗ₜ[ℤ] g.2)]

end General

section CartanA2

open CartanFormA2

/-- Example: the upper triangular half of the form of `A₂` refines the form of `A₂`. -/
theorem isRefinement_a2 : IsRefinement form upper :=
  upper_add_flip

/-- Non-example: the form of `A₂` does not refine itself. -/
theorem not_isRefinement_form_self : ¬ IsRefinement form form := fun h => by
  have h1 := h ![1, 0] ![1, 0]
  simp [form_apply] at h1

/-- Non-example: the zero form does not refine the form of `A₂`. -/
theorem not_isRefinement_form_zero : ¬ IsRefinement form 0 := fun h => by
  have h1 := h ![1, 0] ![1, 0]
  simp [form_apply] at h1

/-- Value: the multiplier of `(e₁, e₂)` at the origin is `e(B(e₁, e₂) / 2) = -1`. -/
theorem multiplier_a2_origin : (multiplier upper (![1, 0], ![0, 1]) 0 : ℂ) = -1 := by
  rw [multiplier_origin, upper_apply, ← fourierChar_half]
  congr 2
  norm_num

/-- Value: the multiplier of `(e₁, 0)` at `(0, e₂ / 2)` is `e(B(e₁, e₂ / 2) / 2) = i`. -/
theorem multiplier_a2_fst :
    (multiplier upper (![1, 0], 0) (0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![0, 1]) : ℂ) = Complex.I := by
  rw [← TensorProduct.zero_tmul ℝ (0 : Fin 2 → ℤ), multiplier_tmul, upper_apply, upper_apply,
    upper_apply, ← fourierChar_quarter]
  congr 2
  norm_num

/-- Value: the multiplier of `(0, e₁)` at `(e₁ / 2, 0)` is `e(-B(e₁ / 2, e₁) / 2) = -i`. -/
theorem multiplier_a2_snd :
    (multiplier upper (0, ![1, 0]) ((1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0], 0) : ℂ) = -Complex.I := by
  rw [← TensorProduct.zero_tmul ℝ (0 : Fin 2 → ℤ), multiplier_tmul, upper_apply, upper_apply,
    upper_apply, ← fourierChar_neg_quarter]
  congr 2
  norm_num

/-- Value: `B` is not symmetric, `B(e₂, e₁) = 0`, and the multiplier of `(e₂, 0)` at
`(0, e₁ / 2)` is `1`. -/
theorem multiplier_a2_transpose :
    (multiplier upper (![0, 1], 0) (0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0]) : ℂ) = 1 := by
  rw [← TensorProduct.zero_tmul ℝ (0 : Fin 2 → ℤ), multiplier_tmul, upper_apply, upper_apply,
    upper_apply, ← Circle.coe_one, ← AddChar.map_zero_eq_one Real.fourierChar]
  congr 2
  norm_num

/-- Example: in the line bundle of the torus `ℝ² / ℤ²` with the form of `A₂` the element
`(e₁, e₂)` sends the point `1` of the fibre at the origin to the point `-1` of the fibre at
`(e₁, e₂)`. -/
theorem liftedAction_a2_origin :
    (liftedAction form form_isSymm upper isRefinement_a2).vadd (![1, 0], ![0, 1]) ⟨0, 1⟩ =
      ⟨((1 : ℝ) ⊗ₜ[ℤ] ![1, 0], (1 : ℝ) ⊗ₜ[ℤ] ![0, 1]), -1⟩ := by
  apply (Bundle.TotalSpace.toProd _ _).injective
  refine Prod.ext ?_ ?_
  · show (0 : (ℝ ⊗[ℤ] (Fin 2 → ℤ)) × (ℝ ⊗[ℤ] (Fin 2 → ℤ))) + _ = _
    rw [zero_add]
    rfl
  · show (multiplier upper (![1, 0], ![0, 1]) 0 : ℂ) * 1 = -1
    rw [multiplier_a2_origin, mul_one]

/-- Example: the element `(e₁, 0)` sends the point `1` of the fibre at `(0, e₂ / 2)` to the
point `i` of the fibre at `(e₁, e₂ / 2)`. -/
theorem liftedAction_a2_fst :
    (liftedAction form form_isSymm upper isRefinement_a2).vadd (![1, 0], 0)
        ⟨(0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![0, 1]), 1⟩ =
      ⟨((1 : ℝ) ⊗ₜ[ℤ] ![1, 0], (1 / 2 : ℝ) ⊗ₜ[ℤ] ![0, 1]), Complex.I⟩ := by
  apply (Bundle.TotalSpace.toProd _ _).injective
  refine Prod.ext ?_ ?_
  · show ((0 : ℝ ⊗[ℤ] (Fin 2 → ℤ)), (1 / 2 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ)) +
      ((1 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ), (1 : ℝ) ⊗ₜ[ℤ] (0 : Fin 2 → ℤ)) = _
    rw [TensorProduct.tmul_zero, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  · show (multiplier upper (![1, 0], 0) (0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![0, 1]) : ℂ) * 1 = Complex.I
    rw [multiplier_a2_fst, mul_one]

/-- Example: the element `(0, e₁)` sends the point `1` of the fibre at `(e₁ / 2, 0)` to the
point `-i` of the fibre at `(e₁ / 2, e₁)`. -/
theorem liftedAction_a2_snd :
    (liftedAction form form_isSymm upper isRefinement_a2).vadd (0, ![1, 0])
        ⟨((1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0], 0), 1⟩ =
      ⟨((1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0], (1 : ℝ) ⊗ₜ[ℤ] ![1, 0]), -Complex.I⟩ := by
  apply (Bundle.TotalSpace.toProd _ _).injective
  refine Prod.ext ?_ ?_
  · show ((1 / 2 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ), (0 : ℝ ⊗[ℤ] (Fin 2 → ℤ))) +
      ((1 : ℝ) ⊗ₜ[ℤ] (0 : Fin 2 → ℤ), (1 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) = _
    rw [TensorProduct.tmul_zero, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  · show (multiplier upper (0, ![1, 0]) ((1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0], 0) : ℂ) * 1 = -Complex.I
    rw [multiplier_a2_snd, mul_one]

/-- Example: `B` is not symmetric, and the element `(e₂, 0)` sends the point `1` of the fibre at
`(0, e₁ / 2)` to the point `1` of the fibre at `(e₂, e₁ / 2)`. -/
theorem liftedAction_a2_transpose :
    (liftedAction form form_isSymm upper isRefinement_a2).vadd (![0, 1], 0)
        ⟨(0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0]), 1⟩ =
      ⟨((1 : ℝ) ⊗ₜ[ℤ] ![0, 1], (1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0]), 1⟩ := by
  apply (Bundle.TotalSpace.toProd _ _).injective
  refine Prod.ext ?_ ?_
  · show ((0 : ℝ ⊗[ℤ] (Fin 2 → ℤ)), (1 / 2 : ℝ) ⊗ₜ[ℤ] (![1, 0] : Fin 2 → ℤ)) +
      ((1 : ℝ) ⊗ₜ[ℤ] (![0, 1] : Fin 2 → ℤ), (1 : ℝ) ⊗ₜ[ℤ] (0 : Fin 2 → ℤ)) = _
    rw [TensorProduct.tmul_zero, Prod.mk_add_mk, zero_add, add_zero]
    rfl
  · show (multiplier upper (![0, 1], 0) (0, (1 / 2 : ℝ) ⊗ₜ[ℤ] ![1, 0]) : ℂ) * 1 = 1
    rw [multiplier_a2_transpose, mul_one]

/-- Non-example: the action that translates the base points and is the identity on the fibres
is not the lifted action of the torus `ℝ² / ℤ²` with the form of `A₂`. -/
theorem liftedAction_a2_ne_translationAction :
    liftedAction form form_isSymm upper isRefinement_a2 ≠ translationAction (Fin 2 → ℤ) := by
  intro h
  have h1 := liftedAction_a2_origin
  rw [h] at h1
  have h2 : (1 : ℂ) = -1 := congrArg (fun x => (Bundle.TotalSpace.toProd _ _ x).2) h1
  norm_num at h2

end CartanA2

section Link

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

/-- The map `ℝ ⊗ L → V` of a lattice `L` in a real vector space `V` that sends `r ⊗ l` to
`r • l`. -/
noncomputable def realSpan (L : Submodule ℤ V) : ℝ ⊗[ℤ] L →ₗ[ℤ] V :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℝ) (l : L) => r • (l : V))
    (fun r s l => add_smul r s (l : V)) (fun c r l => smul_assoc c r (l : V))
    (fun r l m => by simp [smul_add]) (fun c r l => by simp [smul_comm r c]))

/-- The map `ℝ ⊗ L → V` sends `r ⊗ l` to `r • l`. -/
theorem realSpan_tmul (r : ℝ) (l : L) : realSpan L (r ⊗ₜ[ℤ] l) = r • (l : V) :=
  rfl

/-- An `ℝ`-bilinear form on `V` whose values on `L` are those of the `ℤ`-bilinear form `B`
pulls back along `ℝ ⊗ L → V` to the `ℝ`-bilinear extension of `B`. -/
theorem baseChange_eq_of_realSpan (β : LinearMap.BilinForm ℝ V) (B : LinearMap.BilinForm ℤ L)
    (hB : ∀ x y : L, (B x y : ℝ) = β x y) (x y : ℝ ⊗[ℤ] L) :
    B.baseChange ℝ x y = β (realSpan L x) (realSpan L y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  | tmul r l =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [h₁, h₂]
    | tmul s m =>
      rw [LinearMap.BilinForm.baseChange_tmul, realSpan_tmul, realSpan_tmul, map_smul, map_smul,
        LinearMap.smul_apply, ← hB, zsmul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring

/-- Link with `TwistedSkyscraper`: for a lattice `L` in a real vector space `V` and a refinement
`b` of a twisting, whose values on `L` are those of the `ℤ`-bilinear form `B`, the multiplier of
`b` at the image in `V × V` of a point of `(ℝ ⊗ L) × (ℝ ⊗ L)` is the multiplier of `B`. -/
theorem multiplier_eq_refinement_multiplier [FiniteDimensional ℝ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : TwistedSkyscraper.Twisting L}
    (b : τ.Refinement) (B : LinearMap.BilinForm ℤ L)
    (hB : ∀ x y : L, (B x y : ℝ) = b.toBilin x y) (g : L × L)
    (p : (ℝ ⊗[ℤ] L) × (ℝ ⊗[ℤ] L)) :
    (multiplier B g p : ℂ) = b.multiplier g (realSpan L p.1, realSpan L p.2) := by
  rw [multiplier, Real.fourierChar_apply, TwistedSkyscraper.Twisting.Refinement.multiplier,
    baseChange_eq_of_realSpan b.toBilin B hB, baseChange_eq_of_realSpan b.toBilin B hB, hB,
    realSpan_tmul, realSpan_tmul, one_smul, one_smul]
  congr 1
  push_cast
  ring

/-- Link with `TwistedSkyscraper`: the map `(ℝ ⊗ L) × (ℝ ⊗ L) → V × V` carries the lifted
action of `B` on the total space of the trivial line bundle to the action of the refinement `b`
on `(V × V) × ℂ`. -/
theorem liftedAction_vadd_eq_refinement_action [FiniteDimensional ℝ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {τ : TwistedSkyscraper.Twisting L}
    (b : τ.Refinement) {form B : LinearMap.BilinForm ℤ L} (hform : form.IsSymm)
    (hB : IsRefinement form B) (hb : ∀ x y : L, (B x y : ℝ) = b.toBilin x y) (g : L × L)
    (x : Bundle.TotalSpace ℂ (Bundle.Trivial ((ℝ ⊗[ℤ] L) × (ℝ ⊗[ℤ] L)) ℂ)) :
    ((realSpan L ((liftedAction form hform B hB).vadd g x).proj.1,
        realSpan L ((liftedAction form hform B hB).vadd g x).proj.2),
      ((liftedAction form hform B hB).vadd g x).snd) =
      b.action.vadd g ((realSpan L x.proj.1, realSpan L x.proj.2), x.snd) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show realSpan L (x.proj.1 + (1 : ℝ) ⊗ₜ[ℤ] g.1) = realSpan L x.proj.1 + (g.1 : V)
    rw [map_add, realSpan_tmul, one_smul]
  · show realSpan L (x.proj.2 + (1 : ℝ) ⊗ₜ[ℤ] g.2) = realSpan L x.proj.2 + (g.2 : V)
    rw [map_add, realSpan_tmul, one_smul]
  · show (multiplier B g x.proj : ℂ) * x.snd =
      b.multiplier g (realSpan L x.proj.1, realSpan L x.proj.2) * x.snd
    rw [multiplier_eq_refinement_multiplier b B hb]

end Link

end Sanity

end LatticeLineBundle
