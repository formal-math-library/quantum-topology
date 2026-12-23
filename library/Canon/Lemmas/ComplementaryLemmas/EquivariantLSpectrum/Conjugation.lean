import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ThomSpace

/-!
# Composition and conjugation of pairs

Algebraic rules for the composition of pairs `(f, w)` and for their conjugation by a group that acts
by linear isometries.
-/

open CategoryTheory CoordinateFree OnePoint Topology
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

namespace ThomPoint

/-- The composition of pairs is associative. -/
theorem comp_assoc {E₁ E₂ E₃ E₄ : Type} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [NormedAddCommGroup E₃]
    [InnerProductSpace ℝ E₃] [NormedAddCommGroup E₄] [InnerProductSpace ℝ E₄]
    {V₁ : Submodule ℝ E₁} {V₂ : Submodule ℝ E₂} {V₃ : Submodule ℝ E₃} {V₄ : Submodule ℝ E₄}
    (r : ThomPoint V₃ V₄) (q : ThomPoint V₂ V₃) (p : ThomPoint V₁ V₂) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  refine ThomPoint.ext (fun _ => rfl) ?_
  change r.isometry (q.isometry p.vector) + (r.isometry q.vector + r.vector) =
    r.isometry (q.isometry p.vector + q.vector) + r.vector
  exact (add_assoc _ _ _).symm.trans
    (congrArg (· + r.vector) (map_add r.isometry.toLinearIsometry _ _).symm)

variable {G : Type} [Group G] {E F H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {α : G →* (E ≃ₗᵢ[ℝ] E)} {β : G →* (F ≃ₗᵢ[ℝ] F)} {γ : G →* (H ≃ₗᵢ[ℝ] H)}
  {V : Submodule ℝ E} {W : Submodule ℝ F} {Z : Submodule ℝ H}
  {hV : ∀ g, ∀ v ∈ V, α g v ∈ V} {hW : ∀ g, ∀ w ∈ W, β g w ∈ W} {hZ : ∀ g, ∀ z ∈ Z, γ g z ∈ Z}

theorem conj_one (p : ThomPoint V W) : p.conj α β hV hW 1 = p := by
  refine ThomPoint.ext (fun x => ?_) ?_
  · change β 1 (p.isometry (α 1⁻¹ x)) = p.isometry x
    rw [inv_one, map_one, map_one]
    rfl
  · change β 1 p.vector = p.vector
    rw [map_one]
    rfl

theorem conj_mul (g h : G) (p : ThomPoint V W) :
    p.conj α β hV hW (g * h) = (p.conj α β hV hW h).conj α β hV hW g := by
  refine ThomPoint.ext (fun x => ?_) ?_
  · change β (g * h) (p.isometry (α (g * h)⁻¹ x)) = β g (β h (p.isometry (α h⁻¹ (α g⁻¹ x))))
    rw [mul_inv_rev, map_mul, map_mul]
    rfl
  · change β (g * h) p.vector = β g (β h p.vector)
    rw [map_mul]
    rfl

theorem conj_comp (g : G) (q : ThomPoint W Z) (p : ThomPoint V W) :
    (q.comp p).conj α γ hV hZ g = (q.conj β γ hW hZ g).comp (p.conj α β hV hW g) := by
  have h (y : F) : β g⁻¹ (β g y) = y := by
    rw [map_inv]
    exact (β g).symm_apply_apply y
  refine ThomPoint.ext (fun x => ?_) ?_
  · change γ g (q.isometry (p.isometry (α g⁻¹ x))) =
      γ g (q.isometry (β g⁻¹ (β g (p.isometry (α g⁻¹ x)))))
    rw [h]
  · change γ g (q.isometry p.vector + q.vector) =
      γ g (q.isometry (β g⁻¹ (β g p.vector))) + γ g q.vector
    rw [h, map_add]

end ThomPoint

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The sum of invariant subspaces is invariant. -/
theorem sumSubspace_invariant (V₁ V₂ : 𝒰.indexingSet) (g : G)
    (v : PiLp 2 fun _ : Fin 2 => U) (hv : v ∈ sumSubspace V₁.1 V₂.1) :
    diagonalAct 𝒰 2 g v ∈ sumSubspace V₁.1 V₂.1 :=
  ⟨V₁.2.2 g _ hv.1, V₂.2.2 g _ hv.2⟩

/-- The conjugate `(g f g⁻¹, g w)` of a pair over `U ⊕ U`. -/
abbrev ThomPoint.sumConj {V₁ V₂ W : 𝒰.indexingSet} (g : G)
    (p : ThomPoint (sumSubspace V₁.1 V₂.1) W.1) : ThomPoint (sumSubspace V₁.1 V₂.1) W.1 :=
  p.conj (diagonalAct 𝒰 2) 𝒰.act (sumSubspace_invariant V₁ V₂) W.2.2 g

end ComplementaryLemmas
