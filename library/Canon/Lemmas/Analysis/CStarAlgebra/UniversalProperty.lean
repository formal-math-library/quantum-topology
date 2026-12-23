/-
Universal C*-algebras are determined by their universal property.
-/
import Canon.Analysis.CStarAlgebra.Universal

/-!
# The universal property of a universal C*-algebra

Bounded relations are those for which a universal C*-algebra exists, and this algebra is the only
one with the universal property.

## Main results

* `CStarSeminorm.isBoundedRelations_iff_exists`: relations are bounded exactly when a universal
  algebra exists.
* `UniversalCStarAlgebra.existsUnique_equiv`: every other universal algebra is isomorphic to it by
  exactly one isomorphism that respects the generators.
-/

universe u

variable {X : Type u} {R : Set (FreeStarAlgebra X)}

/-- **Relations are bounded exactly when a universal C*-algebra exists.** -/
theorem CStarSeminorm.isBoundedRelations_iff_exists :
    IsBoundedRelations R ↔ ∃ (A : Type u) (_ : CStarAlgebra A) (g : X → A),
      (∀ r ∈ R, FreeStarAlgebra.eval g r = 0) ∧
        ∀ (B : Type u) [CStarAlgebra B] (b : X → B), (∀ r ∈ R, FreeStarAlgebra.eval b r = 0) →
          ∃! φ : A →⋆ₐ[ℂ] B, ∀ x, φ (g x) = b x := by
  refine ⟨fun h => ⟨_, inferInstance, UniversalCStarAlgebra.gen h, fun r hr => ?_, fun B _ b hb =>
    ⟨_, UniversalCStarAlgebra.lift_gen h b hb, fun ψ hψ => ?_⟩⟩, ?_⟩
  · rw [UniversalCStarAlgebra.eval_gen_eq_mk, UniversalCStarAlgebra.mk_eq_zero h hr]
  · exact UniversalCStarAlgebra.hom_ext h fun x => by rw [hψ, UniversalCStarAlgebra.lift_gen]
  · rintro ⟨A, _, g, -, hA⟩ a
    refine ⟨‖FreeStarAlgebra.eval g a‖, Set.forall_mem_range.2 fun p => ?_⟩
    have hp : ∀ c, FreeStarAlgebra.eval (fun x => p.1.toCompletion (FreeStarAlgebra.gen x)) c =
        p.1.toCompletion c := fun c =>
      DFunLike.congr_fun (FreeStarAlgebra.hom_ext fun x => FreeStarAlgebra.eval_gen _ x) c
    obtain ⟨φ, hφ, -⟩ := hA p.1.Completion (fun x => p.1.toCompletion (FreeStarAlgebra.gen x))
      fun r hr => by rw [hp, ← norm_eq_zero, p.1.norm_toCompletion, p.2 r hr]
    have h : φ (FreeStarAlgebra.eval g a) = p.1.toCompletion a :=
      DFunLike.congr_fun (FreeStarAlgebra.hom_ext (φ := φ.comp (FreeStarAlgebra.eval g))
        (ψ := p.1.toCompletion) fun x => by
          rw [StarAlgHom.comp_apply, FreeStarAlgebra.eval_gen, hφ]) a
    rw [← p.1.norm_toCompletion, ← h]
    exact NonUnitalStarAlgHom.norm_apply_le φ _

/-- **The universal C*-algebra is the only one with the universal property**: another one is
isomorphic to it by exactly one isomorphism that respects the generators. -/
theorem UniversalCStarAlgebra.existsUnique_equiv (hR : CStarSeminorm.IsBoundedRelations R)
    {A : Type u} [CStarAlgebra A] {g : X → A} (hg : ∀ r ∈ R, FreeStarAlgebra.eval g r = 0)
    (hA : ∀ (B : Type u) [CStarAlgebra B] (b : X → B), (∀ r ∈ R, FreeStarAlgebra.eval b r = 0) →
      ∃! φ : A →⋆ₐ[ℂ] B, ∀ x, φ (g x) = b x) :
    ∃! e : UniversalCStarAlgebra hR ≃⋆ₐ[ℂ] A, ∀ x, e (gen hR x) = g x := by
  obtain ⟨φ, hφ, -⟩ := hA (UniversalCStarAlgebra hR) (gen hR) fun r hr => by
    rw [eval_gen_eq_mk, mk_eq_zero hR hr]
  have h1 : φ.comp (lift hR g hg) = .id ℂ _ := hom_ext hR fun x =>
    (congrArg φ (lift_gen hR g hg x)).trans (hφ x)
  have h2 : (lift hR g hg).comp φ = .id ℂ _ := (hA A g hg).unique
    (fun x => by rw [StarAlgHom.comp_apply, hφ, lift_gen]) fun _ => rfl
  exact ⟨.ofStarAlgHom (lift hR g hg) φ h1 h2, lift_gen hR g hg, fun e he =>
    DFunLike.ext _ _ fun a => DFunLike.congr_fun (f := (e : UniversalCStarAlgebra hR →⋆ₐ[ℂ] A))
      (hom_ext hR fun x => (he x).trans (lift_gen hR g hg x).symm) a⟩
