/-
The finger step for the extensions of the renormalised invariant.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Factor
import Canon.DGGPR.Proofs.Spanning.FingerStep
import Canon.DGGPR.Proofs.Spanning.Insertion
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.StrandInsertion

/-!
# The finger step of the invariant extensions

In a finite tensor category one projective colour can be inserted beside every projective strand,
so a surface is spanned by caps over it.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.exists_finger`.
-/

open CategoryTheory MonoidalCategory DGGPR.Universal Canon.SpinTQFT

noncomputable section

universe v

namespace DGGPR.Spanning

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **The finger step.** When the values of closed cube families see only the evaluations, every
surface is spanned by one of the same shape with a projective point in each component. -/
theorem IsInvariantExtension.exists_finger (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hC : TensorCat.IsFiniteTensorCategory k C)
    (hclosed : ∀ (A : C), Projective A → ∀ (E : Fin 2 → RibbonDiagramB C (.of (A, true))
      (.of (A, true))), RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) →
      ∀ V : Fin 2 → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, IsCubeFamily V E → (∀ i, (V i).IsAdmissible) →
          Z (V 0) = Z (V 1))
    (S : DecoratedSurface C) :
    ∃ (R : DecoratedSurface C) (g : (⟨R⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
      HasProjectivePoints R ∧ complexity R = complexity S ∧
        SpansBeside (value hZ.congr) fun _ : Unit => g := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨G, hG, hsplit⟩ := TensorCat.exists_projective_insertion (C := C)
  exact exists_finger_of_insertion hG
    (exists_vector_eq_hasStrandAt θ hZ.congr hsplit hclosed)
    (fun T σ W hW hs => Finger.exists_factor W hW σ hs) S

end DGGPR.Spanning

end
