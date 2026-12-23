import Canon.CategoryTheory.Monoidal.Module.CoendCounit
import Canon.Lemmas.CategoryTheory.Monoidal.InternalEndAction
import Canon.Published3.ModuleCategory.RelativeTensor

/-!
# Maps out of a relative tensor product

The relative tensor product `P ⊗_F N` is the largest quotient of `P ⊙ N` that does not see on which
side the algebra `F` acts.  Over the coend algebra of a braided category, which acts on the unit
object through its counit, `P ⊗_F 𝟙` is the largest quotient of `P` on which every pair `V* ⊗ V`
acts by its evaluation.

## Main results

* `Published3.RelativeTensor.existsUnique_desc`: maps out of the relative tensor product.
* `Published3.RelativeTensor.exists_desc_iff_coend`: the case of the coend algebra.
-/

namespace Published3.RelativeTensor

open CategoryTheory Limits MonoidalCategory MonoidalRightAction MonObj
open InternalEndAction (characterModule existsUnique_ev)

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {M : Type u'} [Category.{v} M]
  [MonoidalRightAction A M]

section

variable [HasCoequalizers M] {F : Mon A} {P : M} [(actionLeft A P).IsLeftAdjoint]
  (ρ : F ⟶ internalEnd P) (N : A) [ModObj F.X N]

/-- The projection from `P ⊙ N` to the relative tensor product. -/
noncomputable def proj : P ⊙ᵣ N ⟶ relativeTensor ρ N :=
  coequalizer.π _ _

/-- It makes no difference on which side `F` acts. -/
theorem condition : (αᵣ P F.X N).hom ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ⊵ᵣ N ≫ proj ρ N =
    P ⊴ᵣ γ[F.X, N] ≫ proj ρ N :=
  (Category.assoc _ _ _).symm.trans (coequalizer.condition _ _)

/-- A map out of `P ⊙ N` that does not see on which side `F` acts factors uniquely. -/
theorem existsUnique_desc {Q : M} (f : P ⊙ᵣ N ⟶ Q)
    (h : (αᵣ P F.X N).hom ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ⊵ᵣ N ≫ f = P ⊴ᵣ γ[F.X, N] ≫ f) :
    ∃! g : relativeTensor ρ N ⟶ Q, proj ρ N ≫ g = f :=
  ⟨coequalizer.desc f ((Category.assoc _ _ _).trans h), coequalizer.π_desc _ _,
    fun _ hg => coequalizer.hom_ext (hg.trans (coequalizer.π_desc _ _).symm)⟩

end

/-- A map out of `P ⊙ 𝟙` does not see whether an algebra acts on `P` or through a character exactly
if the map out of `P` makes the two actions on `P` equal. -/
theorem condition_character_iff {F : Mon A} (ε : F ⟶ Mon.trivial A) {P Q : M} (p : P ⊙ᵣ F.X ⟶ P)
    (f : P ⟶ Q) : letI := characterModule ε
    (αᵣ P F.X (𝟙_ A)).hom ≫ p ⊵ᵣ 𝟙_ A ≫ (ρᵣ P).hom ≫ f = P ⊴ᵣ γ[F.X, 𝟙_ A] ≫ (ρᵣ P).hom ≫ f ↔
      p ≫ f = P ⊴ᵣ ε.hom ≫ (ρᵣ P).hom ≫ f := by
  let e : F.X ⟶ 𝟙_ A := ε.hom
  change _ = P ⊴ᵣ (e ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom) ≫ _ ↔ p ≫ f = P ⊴ᵣ e ≫ _
  rw [unitors_equal, rightUnitor_naturality, actionHomRight_comp, Category.assoc,
    ← actionUnitIso_hom_naturality_assoc, ← reassoc_of% actionHom_rightUnitor (D := M) F.X P]
  exact cancel_epi (P ⊴ᵣ (ρ_ F.X).hom)

variable [BraidedCategory A]

/-- The maps of a coend algebra beside an object with internal morphisms are jointly epimorphic. -/
theorem eq_of_actionHomRight_ι (F : BraidedCategory.CoendAlgebra A) {P Q : M}
    [(actionLeft A P).IsLeftAdjoint] {f g : P ⊙ᵣ F.X ⟶ Q}
    (h : ∀ (V : A) [HasRightDual V], P ⊴ᵣ F.ι V ≫ f = P ⊴ᵣ F.ι V ≫ g) : f = g := by
  obtain ⟨f', rfl, -⟩ := existsUnique_ev f
  obtain ⟨g', rfl, -⟩ := existsUnique_ev g
  suffices f' = g' by rw [this]
  refine (F.universal _ (fun V _ => F.ι V ≫ g') fun V W _ _ φ => ?_).unique (fun V _ => ?_)
    fun _ _ => rfl
  · rw [← Category.assoc, F.dinatural, Category.assoc]
  · refine (existsUnique_ev _).unique rfl ?_
    have e (t : F.X ⟶ internalHom P Q) : P ⊴ᵣ (F.ι V ≫ t) ≫ internalHomEv P Q =
        P ⊴ᵣ F.ι V ≫ P ⊴ᵣ t ≫ internalHomEv P Q := actionHomRight_comp_assoc _ _ _ _
    rw [e, e, h]

/-- Let the coend algebra `F` act on `P` through a map of algebras and on the unit object through
its counit.  The relative tensor product is the largest quotient of `P` on which every pair `V* ⊗ V`
acts by its evaluation. -/
theorem exists_desc_iff_coend [HasCoequalizers M] (F : BraidedCategory.CoendAlgebra A) {P : M}
    [(actionLeft A P).IsLeftAdjoint] (ρ : F.toMon ⟶ internalEnd P) (ε : F.toMon ⟶ Mon.trivial A)
    (hε : F.IsCounit ε) {Q : M} (f : P ⟶ Q) :
    letI := characterModule ε
    (∃ g : relativeTensor ρ (𝟙_ A) ⟶ Q, proj ρ (𝟙_ A) ≫ g = (ρᵣ P).hom ≫ f) ↔
      ∀ (V : A) [HasRightDual V], (P ⊴ᵣ (F.ι V ≫ ρ.hom) ≫ internalHomEv P P) ≫ f =
        P ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ P).hom ≫ f := by
  let := characterModule ε
  have h₁ : (∃ g : relativeTensor ρ (𝟙_ A) ⟶ Q, proj ρ (𝟙_ A) ≫ g = (ρᵣ P).hom ≫ f) ↔
      (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ≫ f = P ⊴ᵣ ε.hom ≫ (ρᵣ P).hom ≫ f := by
    rw [← condition_character_iff ε (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) f]
    refine ⟨?_, fun h => (existsUnique_desc ρ _ _ h).exists⟩
    rintro ⟨g, hg⟩
    rw [← hg]
    exact (reassoc_of% (condition ρ (𝟙_ A))) g
  have h₂ (V : A) [HasRightDual V] : P ⊴ᵣ F.ι V ≫ (P ⊴ᵣ ρ.hom ≫ internalHomEv P P) ≫ f =
      (P ⊴ᵣ (F.ι V ≫ ρ.hom) ≫ internalHomEv P P) ≫ f :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (actionHomRight_comp_assoc _ _ _ _).symm)
  have h₃ (V : A) [HasRightDual V] : P ⊴ᵣ F.ι V ≫ P ⊴ᵣ ε.hom ≫ (ρᵣ P).hom ≫ f =
      P ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ P).hom ≫ f := by
    rw [← hε V]
    exact (actionHomRight_comp_assoc _ _ _ _).symm
  rw [h₁]
  exact ⟨fun e V _ => (h₂ V).symm.trans ((congrArg (P ⊴ᵣ F.ι V ≫ ·) e).trans (h₃ V)),
    fun e => eq_of_actionHomRight_ι F fun V _ => (h₂ V).trans ((e V).trans (h₃ V).symm)⟩

end Published3.RelativeTensor
