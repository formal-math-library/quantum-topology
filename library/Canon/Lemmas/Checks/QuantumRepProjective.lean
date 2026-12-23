/-
The quantum representation of a closed surface as a projective action on the state space.
-/
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.QuantumRep.TorusMatrixModel

/-!
# The quantum representation is a projective action on the state space

The quantum representation of a mapping class is defined as an automorphism of the space of
operators of a surface. Let the surface have no boundary and no marked points, and let its
operators be identified with the endomorphisms of a complex vector space `V`, the stacking of links
going to the composition of maps. Then the mapping class group acts on `V` projectively, in exactly
one way for which the quantum representation of `φ` is `C ↦ T C T⁻¹`, for every linear map `T` in
the projective class of `φ` (`Checks.QuantumRepProjective.existsUnique_projectiveAction`). In
particular the operator of the image of a link under a diffeomorphism is the conjugate of the
operator of the link (`Checks.QuantumRepProjective.exists_conj_operator`).
-/

open scoped Manifold ContDiff

namespace Checks.QuantumRepProjective

open QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [IsEmpty (I.boundary S)] {o : Manifold.Orientation I S} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The quantum representation of a mapping class, carried to the endomorphisms of `V`, respects
the composition of maps. -/
theorem rep_symm_mul (e : OperatorSpace o (∅ : Set S) A c d ≃ₗ[ℂ] Module.End ℂ V)
    (he : ∀ L₁ L₂, e (OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) =
      e (OperatorSpace.mk o ∅ A c d L₁) * e (OperatorSpace.mk o ∅ A c d L₂))
    (φ : Surface.Mod o (∅ : Set S)) (x y : OperatorSpace o (∅ : Set S) A c d) :
    e ((rep o ∅ A c d φ) (e.symm (e x * e y))) =
      e ((rep o ∅ A c d φ) x) * e ((rep o ∅ A c d φ) y) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  let F := (rep o ∅ A c d (QuotientGroup.mk f)).toLinearMap
  have h : ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ e.toLinearMap e.toLinearMap).compr₂
        (e.toLinearMap ∘ₗ F ∘ₗ e.symm.toLinearMap) =
      (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (e.toLinearMap ∘ₗ F) (e.toLinearMap ∘ₗ F) := by
    refine LinearMap.ext_on_range (span_range_operatorSpace_mk o ∅ A c d) fun L₁ => ?_
    refine LinearMap.ext_on_range (span_range_operatorSpace_mk o ∅ A c d) fun L₂ => ?_
    obtain ⟨L₁', h₁⟩ := exists_shadow_eq_image f.2 L₁
    obtain ⟨L₂', h₂⟩ := exists_shadow_eq_image f.2 L₂
    change e ((rep o ∅ A c d (QuotientGroup.mk f)) (e.symm (e _ * e _))) =
      e ((rep o ∅ A c d (QuotientGroup.mk f)) _) * e ((rep o ∅ A c d (QuotientGroup.mk f)) _)
    rw [← he, e.symm_apply_apply, rep_mk_stack o A c d f h₁ h₂, he,
      rep_mk_of_shadow (preservesColours_empty d _) f rfl h₁,
      rep_mk_of_shadow (preservesColours_empty d _) f rfl h₂]
  exact congrArg (fun B => B x y) h

/-- **The projective action.** Let the operators of a surface without boundary and without marked
points be the endomorphisms of a vector space `V`, links being stacked as maps are composed. There
is exactly one homomorphism from the mapping class group to the projective linear group of `V` such
that the quantum representation of every mapping class is the conjugation by its image. -/
theorem existsUnique_projectiveAction
    (e : OperatorSpace o (∅ : Set S) A c d ≃ₗ[ℂ] Module.End ℂ V)
    (he : ∀ L₁ L₂, e (OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) =
      e (OperatorSpace.mk o ∅ A c d L₁) * e (OperatorSpace.mk o ∅ A c d L₂)) :
    ∃! ρ : Surface.Mod o (∅ : Set S) →* (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V),
      ∀ (φ : Surface.Mod o (∅ : Set S)) (T : V ≃ₗ[ℂ] V), ρ φ = QuotientGroup.mk T → ∀ x,
        e ((rep o ∅ A c d φ) x) = T.toLinearMap ∘ₗ e x ∘ₗ T.symm.toLinearMap := by
  -- the quantum representation, carried to the endomorphisms of `V`
  let R (φ : Surface.Mod o (∅ : Set S)) : Module.End ℂ V ≃ₗ[ℂ] Module.End ℂ V :=
    e.symm.trans ((rep o ∅ A c d φ).trans e)
  have hR : ∀ φ x, R φ (e x) = e ((rep o ∅ A c d φ) x) := fun φ x =>
    congrArg (fun y => e ((rep o ∅ A c d φ) y)) (e.symm_apply_apply x)
  have hmul : ∀ φ a b, R φ (a * b) = R φ a * R φ b := by
    intro φ a b
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    rw [hR, hR]
    exact rep_symm_mul e he φ x y
  have hone : ∀ φ, R φ 1 = 1 := by
    intro φ
    obtain ⟨a, ha⟩ := (R φ).surjective 1
    have h := hmul φ 1 a
    rw [one_mul, ha, mul_one] at h
    exact h.symm
  let α : Surface.Mod o (∅ : Set S) →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V) :=
    MonoidHom.mk' (fun φ => AlgEquiv.ofLinearEquiv (R φ) (hone φ) (hmul φ)) fun φ ψ => by
      ext a : 1
      obtain ⟨x, rfl⟩ := e.surjective a
      change R (φ * ψ) (e x) = R φ (R ψ (e x))
      rw [hR, hR, hR, rep_mul (preservesColours_empty d φ) (preservesColours_empty d ψ)]
      rfl
  have hα : ∀ φ x, α φ (e x) = e ((rep o ∅ A c d φ) x) := hR
  refine ⟨(LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm.toMonoidHom.comp α, ?_, ?_⟩
  · intro φ T hT x
    have h : α φ = LinearEquiv.conjAlgAut ℂ V T := by
      rw [← LinearEquiv.quotientCenterEquivAlgAut_mk, ← hT]
      exact ((LinearEquiv.quotientCenterEquivAlgAut ℂ V).apply_symm_apply _).symm
    rw [← hα, h, LinearEquiv.conjAlgAut_apply]
  · refine fun ρ hρ => MonoidHom.ext fun φ => ?_
    obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ φ)
    refine ((LinearEquiv.quotientCenterEquivAlgAut ℂ V).symm_apply_eq.2 ?_).symm
    rw [← hT, LinearEquiv.quotientCenterEquivAlgAut_mk]
    ext a : 1
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [hα, hρ φ T hT.symm x, LinearEquiv.conjAlgAut_apply]

/-- **The operator of the image of a link.** Let the operators of a surface without boundary and
without marked points be the endomorphisms of a vector space `V`, links being stacked as maps are
composed. For every diffeomorphism `f` there is a linear automorphism `T` of `V` such that the
operator of the image of a framed link under `f × id` is the conjugate by `T` of the operator of
the link. -/
theorem exists_conj_operator (e : OperatorSpace o (∅ : Set S) A c d ≃ₗ[ℂ] Module.End ℂ V)
    (he : ∀ L₁ L₂, e (OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) =
      e (OperatorSpace.mk o ∅ A c d L₁) * e (OperatorSpace.mk o ∅ A c d L₂))
    (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ T : V ≃ₗ[ℂ] V, ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
        e (OperatorSpace.mk o ∅ A c d L') =
          T.toLinearMap ∘ₗ e (OperatorSpace.mk o ∅ A c d L) ∘ₗ T.symm.toLinearMap := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_projectiveAction e he
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  refine ⟨T, fun L L' h => ?_⟩
  rw [← hρ _ T hT.symm, rep_mk_of_shadow (preservesColours_empty d _) f rfl h]

end Checks.QuantumRepProjective
