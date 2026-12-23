/-
The form of Atiyah, Bott and Goldman of a family of holonomies of a closed surface.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBottGoldmanForm
import Canon.Lemmas.SharedLemmasB.SurfaceGeneratorCup
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.HolonomyVelocity
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Families of holonomies of a closed surface

For a closed surface there are two forms: `FlatConnection.atiyahBottGoldmanForm` on the twisted
cohomology at one flat connection, written with the derivative of the relator, and
`Goldman.IsAtiyahBottGoldmanForm` for a family of holonomies, written with cocycles of the whole
group. The second is the pullback of the first along the velocities.

## Main results

* `Checks.ClosedSurfaceForm.exists_cocycle`: a tuple killed by the derivative of the relator comes
  from a cocycle.
* `Checks.ClosedSurfaceForm.isAtiyahBottGoldmanForm_iff`: the comparison.
-/

open scoped Manifold ContDiff commutatorElement
open FlatConnection Goldman SharedLemmasB.SurfaceGeneratorCup

noncomputable section

namespace Checks.ClosedSurfaceForm

section Algebra

variable {k V G π : Type*} [Field k] [AddCommGroup V] [Module k V] [Group G] [Group π]
  {φ : π →* G} {g : ℕ} {s : Fin g × Fin 2 → π}

/-- The linear automorphisms of a representation, as automorphisms of the additive group. -/
def actionHom (A : Representation k G V) : G →* MulAut (Multiplicative V) where
  toFun x := AddEquiv.toMultiplicative
    (AddEquiv.mk' ⟨A x, A x⁻¹, fun v => by simp, fun v => by simp⟩ (map_add (A x)))
  map_one' := MulEquiv.ext fun v =>
    congrArg (fun f : V →ₗ[k] V => Multiplicative.ofAdd (f v.toAdd)) (map_one A)
  map_mul' x y := MulEquiv.ext fun v =>
    congrArg (fun f : V →ₗ[k] V => Multiplicative.ofAdd (f v.toAdd)) (map_mul A x y)

/-- **A tuple killed by the derivative of the relator comes from a cocycle.** -/
theorem exists_cocycle {A : Representation k G V} {c : Fin 0 → π}
    (h : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c)
    {u : Fin g × Fin 2 → V} (hu : u ∈ tangentCocycles A fun x => φ (s x)) :
    ∃ U : π → V, (∀ x y, U (x * y) = U x + A (φ x) (U y)) ∧ ∀ x, U (s x) = u x := by
  let P := SemidirectProduct (Multiplicative V) G (actionHom A)
  let t : Fin g × Fin 2 → P := fun x => ⟨Multiplicative.ofAdd (u x), φ (s x)⟩
  let T : P → V := fun p => p.left.toAdd
  let ρ : P →* G := SemidirectProduct.rightHom
  have hT : ∀ x y, T (x * y) = T x + A (ρ x) (T y) := fun x y => rfl
  have ht : (List.ofFn fun i => ⁅t (i, 0), t (i, 1)⁆).prod * (List.ofFn ![]).prod = 1 := by
    rw [List.ofFn_zero, List.prod_nil, mul_one, ← commutatorPrefix_self, ← lift_surfaceWord]
    refine SemidirectProduct.ext ((sum_termCocycle_apply (φ := ρ) hT t).symm.trans hu) ?_
    change ρ _ = 1
    rw [← MonoidHom.comp_apply, ← lift_comp, show ρ ∘ t = φ ∘ s from rfl, lift_comp,
      MonoidHom.comp_apply, lift_surfaceWord_eq_one h, map_one]
  obtain ⟨Ψ, hΨ⟩ := h.exists_hom ht
  have hgen : ∀ x, Ψ (s x) = t x := fun ⟨i, j⟩ => by
    fin_cases j
    exacts [hΨ (Sum.inl (Sum.inl i)), hΨ (Sum.inl (Sum.inr i))]
  have hright : ∀ x, ρ (Ψ (s x)) = φ (s x) := fun x => congrArg ρ (hgen x)
  have hρ : ρ.comp Ψ = φ := by
    refine (MonoidHom.cancel_right h.1).1 (FreeGroup.ext_hom _ _ fun x => ?_)
    rcases x with (i | i) | i
    · simpa using hright (i, 0)
    · simpa using hright (i, 1)
    · exact i.elim0
  exact ⟨fun x => T (Ψ x), fun x y => (congrArg T (map_mul Ψ x y)).trans
    ((hT _ _).trans (by rw [← hρ]; rfl)), fun x => congrArg T (hgen x)⟩

end Algebra

section Family

universe u w

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  {π : Type} [Group π] {g : ℕ} {s : Fin g × Fin 2 → π} {ℓ : Fin 0 → π}
  (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) ℓ)
  {hol : W → π →* G} (hhol : ∀ γ, ContMDiff J I ∞ fun w => hol w γ)

/-- The velocity of a family of holonomies, as the derivative to the right. -/
theorem holonomyVelocity_eq (w : W) (v : TangentSpace J w) (γ : π) :
    holonomyVelocity I J hol w v γ =
      LieGroup.rightMomentDeriv I J (fun y => hol y γ) w v :=
  LieGroup.pullback_rightMaurerCartan_eq_adjointEquiv (E := E) (fun y => hol y γ) w v

include hhol in
/-- The velocities of a family of holonomies form a cocycle. -/
theorem holonomyVelocity_mul (w : W) (v : TangentSpace J w) (γ δ : π) :
    holonomyVelocity I J hol w v (γ * δ) = holonomyVelocity I J hol w v γ +
      LieGroup.adjointRepresentation I G (hol w γ) (holonomyVelocity I J hol w v δ) := by
  simp only [holonomyVelocity_eq]
  exact LieGroup.rightMomentDeriv_hom_mul
    (fun γ => (hhol γ).mdifferentiable (by simp) w) v γ δ

/-- The velocities along the generators, as a tuple killed by the derivative of the relator. -/
def velocityTuple (w : W) : TangentSpace J w →ₗ[ℝ]
    tangentCocycles (LieGroup.adjointRepresentation I G) fun x => hol w (s x) where
  toFun v := ⟨fun x => holonomyVelocity I J hol w v (s x),
    mem_tangentCocycles hs (holonomyVelocity_mul hhol w v)⟩
  map_add' v v' := Subtype.ext (funext fun x => by
    simp only [holonomyVelocity_eq, map_add]
    rfl)
  map_smul' r v := Subtype.ext (funext fun x => by
    simp only [holonomyVelocity_eq, map_smul]
    rfl)

/-- The class of the velocities in the twisted cohomology of the surface. -/
def velocityClass (w : W) : TangentSpace J w →ₗ[ℝ]
    twistedCohomology (LieGroup.adjointRepresentation I G) fun x => hol w (s x) :=
  Submodule.mkQ _ ∘ₗ velocityTuple hs hhol w

/-- The pairing of cocycles of a closed surface is the form on their values on generators. -/
theorem parabolicCupPairing_eq (m : LieGroup.OrthogonalStructure I G) {z : π × π →₀ ℤ}
    (hz : z - relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) ℓ ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ)) {φ : π →* G}
    {U V : π → GroupLieAlgebra I G}
    (hU : ∀ x y, U (x * y) = U x + LieGroup.adjointRepresentation I G (φ x) (U y))
    (hV : ∀ x y, V (x * y) = V x + LieGroup.adjointRepresentation I G (φ x) (V y))
    (ξ : Fin 0 → GroupLieAlgebra I G) :
    parabolicCupPairing I m.form φ z ℓ ξ U V =
      goldmanForm (LieGroup.adjointRepresentation I G) m.form (fun x => φ (s x))
        (fun x => U (s x)) fun x => V (s x) := by
  have hco := cupProduct_cocycle (ρ := (LieGroup.adjointRepresentation I G).comp φ) (B := m.form)
    (fun w => m.adjoint_invariant (φ w)) hU hV
  have h := linearCombination_eq_zero_of_mem_boundaries₂ (fun x y z => hco x y z) hz
  rw [map_sub, sub_eq_zero] at h
  rw [parabolicCupPairing, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    cupPairing_eq_linearCombination_comp]
  exact h.trans (linearCombination_relatorChain_comp hU hV s ℓ)

include hs in
/-- Cocycles that agree on the generators of a closed surface agree. -/
theorem cocycle_ext {φ : π →* G} {U V : π → GroupLieAlgebra I G}
    (hU : ∀ x y, U (x * y) = U x + LieGroup.adjointRepresentation I G (φ x) (U y))
    (hV : ∀ x y, V (x * y) = V x + LieGroup.adjointRepresentation I G (φ x) (V y))
    (h : ∀ x, U (s x) = V (s x)) (γ : π) : U γ = V γ := by
  refine LieGroup.eq_of_cocycle_of_generators (E := E) (I := I) hs.1 hU hV (fun i => ?_) γ
  rcases i with (i | i) | i
  exacts [h (i, 0), h (i, 1), i.elim0]

/-- **The form of a family of holonomies of a closed surface is the pullback of the symplectic form
on twisted cohomology**: the velocities map every tangent space isomorphically onto the twisted
cohomology at its holonomy, and there the form is `FlatConnection.atiyahBottGoldmanForm`. -/
theorem isAtiyahBottGoldmanForm_iff [FiniteDimensional ℝ E] (m : LieGroup.OrthogonalStructure I G)
    {z : π × π →₀ ℤ} (hz : z - relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) ℓ ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ π ℤ))
    (β : (w : W) → TangentSpace J w [⋀^Fin 2]→L[ℝ] ℝ) :
    IsAtiyahBottGoldmanForm I J m (fun i => s (i, 0)) (fun i => s (i, 1)) ℓ z hol β ↔
      ∀ w, Function.Bijective (velocityClass hs hhol w) ∧ ∀ v v', β w ![v, v'] =
        atiyahBottGoldmanForm m (holonomyPoint hs (hol w)) (velocityClass hs hhol w v)
          (velocityClass hs hhol w v') := by
  set A := LieGroup.adjointRepresentation I G
  have hcob : ∀ (φ : π →* G) (z : GroupLieAlgebra I G) x y, z - A (φ (x * y)) z =
      z - A (φ x) z + A (φ x) (z - A (φ y) z) := fun φ z x y => by
    rw [map_mul, map_mul, Module.End.mul_apply, map_sub]
    abel
  have hclass : ∀ w v (u : tangentCocycles A fun x => hol w (s x)) (U : π → GroupLieAlgebra I G),
      (∀ x y, U (x * y) = U x + A (hol w x) (U y)) → (∀ x, U (s x) = u.1 x) →
      (velocityClass hs hhol w v = Submodule.Quotient.mk u ↔ ∃ z, ∀ γ,
        U γ = holonomyVelocity I J hol w v γ + (z - A (hol w γ) z)) := by
    intro w v u U hU hu
    refine (Submodule.Quotient.eq _).trans ⟨fun ⟨z, hz⟩ => ⟨z, ?_⟩, fun ⟨z, hz⟩ => ⟨z, ?_⟩⟩
    · refine cocycle_ext hs hU (fun x y => ?_) fun x => ?_
      · rw [holonomyVelocity_mul hhol, hcob, map_add]
        abel
      · have h := congrFun hz x
        replace h : A (hol w (s x)) z - z = holonomyVelocity I J hol w v (s x) - u.1 x := h
        rw [hu, ← sub_sub_cancel (holonomyVelocity I J hol w v (s x)) (u.1 x), ← h]
        abel
    · refine funext fun x => ?_
      show A (hol w (s x)) z - z = holonomyVelocity I J hol w v (s x) - u.1 x
      rw [← hu, hz]
      abel
  have hform : ∀ w v v', atiyahBottGoldmanForm m (holonomyPoint hs (hol w))
      (velocityClass hs hhol w v) (velocityClass hs hhol w v') =
        parabolicCupPairing I m.form (hol w) z ℓ (fun j => j.elim0) (holonomyVelocity I J hol w v)
          (holonomyVelocity I J hol w v') := fun w v v' =>
    (parabolicCupPairing_eq m hz (holonomyVelocity_mul hhol w v) (holonomyVelocity_mul hhol w v')
      _).symm
  refine ⟨fun h w => ⟨⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun q => ?_⟩,
    fun v v' => ?_⟩, fun h => ⟨⟨hs, hz⟩,
      ⟨hhol, fun w v => ⟨holonomyVelocity_mul hhol w v, fun j => j.elim0⟩⟩,
      fun w v z hz' => ?_, fun w U hU => ?_, fun w v v' ξ hξ => ?_⟩⟩
  · obtain ⟨z, hz'⟩ := (hclass w v 0 (fun _ => 0) (fun x y => by simp) fun x => rfl).1 hv
    refine h.eq_zero_of_coboundary w v (-z) fun γ => ?_
    rw [map_neg, eq_neg_of_add_eq_zero_left (hz' γ).symm, sub_neg_eq_add, neg_sub, neg_add_eq_sub]
    rfl
  · induction q using Submodule.Quotient.induction_on with
    | H u =>
      obtain ⟨U, hU, hu⟩ := exists_cocycle hs u.2
      obtain ⟨v, hv⟩ := h.exists_velocity w U ⟨hU, fun j => j.elim0⟩
      exact ⟨v, (hclass w v u U hU hu).2 hv⟩
  · rw [hform]
    exact h.apply_eq w v v' _ fun j => j.elim0
  · refine (h w).1.1 (((hclass w v 0 (fun _ => 0) (fun x y => by simp) fun x => rfl).2
      ⟨-z, fun γ => ?_⟩).trans (map_zero _).symm)
    have e : holonomyVelocity I J hol w v γ = z - A (hol w γ) z := hz' γ
    rw [e, map_neg]
    abel
  · have hu : (fun x => U (s x)) ∈ tangentCocycles A fun x => hol w (s x) :=
      mem_tangentCocycles hs hU.1
    obtain ⟨v, hv⟩ := (h w).1.2 (Submodule.Quotient.mk ⟨_, hu⟩)
    exact ⟨v, (hclass w v ⟨_, hu⟩ U hU.1 fun x => rfl).1 hv⟩
  · rw [(h w).2, hform]
    exact congrArg (fun ξ => parabolicCupPairing I m.form (hol w) z ℓ ξ _ _) (Subsingleton.elim _ _)

end Family

end Checks.ClosedSurfaceForm
