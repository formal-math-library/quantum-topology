import Canon.AlgebraicGeometry.Stack.Fpqc
import Canon.AlgebraicGeometry.Stack.Fpqc.Sanity
import Mathlib.CategoryTheory.Sites.Descent.Precoverage

universe u

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace HT.Witnesses.AlgebraicGeometry.Stack.Fpqc

/-- The functor of points `T ↦ Hom(T, X)` of a scheme `X` on affine schemes, as a pseudofunctor
with discrete fibres. -/
noncomputable abbrev pointsStack (X : Scheme.{u}) :
    LocallyDiscrete AffineScheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u} :=
  (AffineScheme.forgetToScheme.op ⋙ yoneda.obj X ⋙ typeToCat).toPseudofunctor'

/-- Key step: a morphism `M : T → X` out of an affine scheme is determined by its restrictions
along an fpqc covering family `R` of `T`, since the fpqc topology on schemes is subcanonical. -/
theorem eq_of_fpqc {X : Scheme.{u}} {S : AffineScheme.{u}} {R : Presieve S}
    (hR : R ∈ Precoverage.comap AffineScheme.forgetToScheme Scheme.fpqcPrecoverage S)
    (M N : AffineScheme.forgetToScheme.obj S ⟶ X)
    (h : ∀ ⦃T : AffineScheme.{u}⦄ (g : T ⟶ S), R g →
      AffineScheme.forgetToScheme.map g ≫ M = AffineScheme.forgetToScheme.map g ≫ N) :
    M = N := by
  have hsh := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := Scheme.fpqcTopology) (yoneda.obj X)).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck (J := Scheme.fpqcPrecoverage) hR)
  refine hsh.isSeparatedFor.ext fun Y f hf => ?_
  rcases hf with ⟨hg⟩
  exact h _ hg

/-- Morphisms in a fibre of `pointsStack X` are unique. -/
theorem pointsStack_hom_ext {X : Scheme.{u}} {T : AffineScheme.{u}}
    {A B : (pointsStack X).obj (.mk (op T))} (f g : A ⟶ B) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

theorem isPrestackFor (X : Scheme.{u}) {S : AffineScheme.{u}} (R : Presieve S)
    (hR : R ∈ Precoverage.comap AffineScheme.forgetToScheme Scheme.fpqcPrecoverage S) :
    (pointsStack X).IsPrestackFor R := by
  rw [← Pseudofunctor.IsPrestackFor_generate_iff, Pseudofunctor.isPrestackFor_iff_isSheafFor]
  intro M N
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨fun _ _ _ _ _ => pointsStack_hom_ext _ _,
    fun x _ => ⟨eqToHom ?_, fun _ _ _ => pointsStack_hom_ext _ _⟩⟩
  have hMN : M.as = N.as := by
    refine eq_of_fpqc hR M.as N.as fun T g hg => ?_
    have hmem : ((Sieve.overEquiv (Over.mk (𝟙 S))).symm (Sieve.generate R)).arrows
        (Over.homMk g : Over.mk g ⟶ Over.mk (𝟙 S)) := by
      rw [Sieve.overEquiv_symm_iff]
      exact Sieve.le_generate R T g hg
    exact (x _ hmem).down.down
  exact congrArg (fun m => (⟨_ ≫ m⟩ : Discrete _)) hMN

theorem isFpqcPrestack_pointsStack (X : Scheme.{u}) : (pointsStack X).IsFpqcPrestack where
  toIsPrestack := Pseudofunctor.IsPrestack.of_precoverage fun _ R hR => isPrestackFor X R hR
  isGroupoid _ := (inferInstance : IsGroupoid (Discrete _))

/-- The affine line `𝔸¹ = Spec ℤ[t]`, through its functor of points `T ↦ Hom(T, 𝔸¹) = Γ(T, O_T)`
on affine schemes, is an fpqc prestack (fpqc descent for morphisms into a scheme).
Catalogue: ht-def-prestack-3. -/
theorem prestackA1 :
    Pseudofunctor.IsFpqcPrestack (pointsStack (Spec (CommRingCat.of (Polynomial ℤ)))) :=
  isFpqcPrestack_pointsStack _

/-- The affine line `𝔸¹_ℤ = Spec ℤ[t] → Spec ℤ` as an object over `Spec ℤ`. -/
noncomputable abbrev affineLineOver : Over (Spec (CommRingCat.of ℤ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ)))

/-- The stack over `Spec ℤ` represented by the affine line: `(T → Spec ℤ) ↦ Hom_ℤ(T, 𝔸¹)`, with
discrete fibres. -/
noncomputable abbrev affineLineStack :
    LocallyDiscrete (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  (yoneda.obj affineLineOver ⋙ typeToCat).toPseudofunctor'

/-- The structure sheaf `O_{𝔸¹}` of the affine line over `Spec ℤ`, as a quasi-coherent sheaf on
the stack `affineLineStack`: `O(u) = A` for `u : Spec A → 𝔸¹`, with restriction `φ : A → B` along
`Spec B → Spec A`, so that `B ⊗_A A → B` is an isomorphism.
Catalogue: ht-def-quasi-coherent-sheaf. -/
noncomputable def qcohA1 : affineLineStack.QuasiCoherentSheaf where
  toPresheafOfModules := PresheafOfModules.unit _
  isIso_baseChange _ :=
    Pseudofunctor.FpqcSanity.isIso_homEquiv_symm_of_apply _ _ (fun _ => rfl)

end HT.Witnesses.AlgebraicGeometry.Stack.Fpqc
