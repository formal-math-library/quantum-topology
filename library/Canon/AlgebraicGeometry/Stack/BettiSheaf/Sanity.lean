import Canon.AlgebraicGeometry.Stack.BettiSheaf
import Canon.Lemmas.ComplementaryLemmas.BettiSheaf.ConstantComplex
import Canon.Lemmas.ComplementaryLemmas.BettiSheaf.NilpotentSheaf

/-!
# Tests for Betti sheaves on prestacks

On the point a Betti sheaf is a complex of vector spaces: its cohomology sheaves on the complex
points of all affine schemes are constant. The complexes of sheaves without the condition on inverse
images are more: the nilpotent functions on affine schemes give one that is not a Betti sheaf.

The constant sheaf on a prestack with a complex point is constructible exactly if it has finite rank
and all complex points of the prestack factor through one affine scheme.
-/

namespace ComplementaryLemmas.BettiSheafSanity

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

universe w

section Point

/-- The point has one complex point. -/
@[instance_reducible]
noncomputable def uniquePoint : Unique ((complexPointDiagram (ClassicalPrestack.base ℂ)).obj
    (op (AsSmall.up.obj (CommAlgCat.of ℂ ℂ)))) where
  default := ULift.up ⟨𝟙 _, Category.id_comp _⟩
  uniq := fun ⟨p, hp⟩ => ULift.ext _ _ (Subtype.ext (by
    obtain ⟨f, rfl⟩ := Spec.map_surjective p
    refine (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_) : f = 𝟙 _)).trans
      (Spec.map_id _)
    exact ConcreteCategory.congr_hom (Spec.map_injective ((Spec.map_comp _ _).trans hp) :
      CommRingCat.ofHom (algebraMap ℂ ℂ) ≫ f = _) c))

variable {e : Type} [Field e]
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram (ClassicalPrestack.base ℂ))
    (ULift.{1} e))]

/-- **On the point** a Betti sheaf is a complex of vector spaces: its cohomology sheaves on the
complex points of every affine scheme are constant. -/
theorem nonempty_cohomology_iso_constant (F : BettiSheaf (ClassicalPrestack.base ℂ) e) (n : ℤ) :
    ∃ A : ModuleCat.{1} (ULift.{1} e), ∀ a, Nonempty
      (MicrolocalSheaf.constantSheafObj (ULift.{1} e) _ A ≅ F.cohomology n a) := by
  have := uniquePoint
  obtain ⟨i⟩ := nonempty_iso_constant_of_unique (F.cohomology n (CommAlgCat.of ℂ ℂ))
  refine ⟨(F.cohomology n (CommAlgCat.of ℂ ℂ)).presheaf.obj (op ⊤), fun a => ?_⟩
  let f : op (AsSmall.up.obj a) ⟶ op (AsSmall.up.obj (CommAlgCat.of ℂ ℂ)) :=
    (AsSmall.up.map (CommAlgCat.ofHom (Algebra.ofId ℂ ((ClassicalPrestack.base ℂ).p.obj a)))).op
  exact ⟨((MicrolocalSheaf.pullbackConstantIso _ ((complexPointDiagram _).map f)).app _).symm ≪≫
    (TopCat.Sheaf.pullback _ ((complexPointDiagram _).map f)).mapIso i ≪≫
      @asIso _ _ _ _ _ (F.2 n f)⟩

/-- **A complex of sheaves that is not a Betti sheaf**: nilpotent functions on affine schemes. -/
theorem isEmpty_iso_nilpotentSheaf [HasDerivedCategory.{w} (DiagramSheaf
      (complexPointDiagram (ClassicalPrestack.base ℂ)) (ULift.{1} ℂ))]
    (F : BettiSheaf (ClassicalPrestack.base ℂ) ℂ) :
    IsEmpty (F.1 ≅ (DerivedCategory.singleFunctor _ 0).obj (nilpotentSheaf _)) := ⟨fun i => by
  refine not_isCartesian_nilpotentSheaf
    (X := complexPointDiagram (ClassicalPrestack.base ℂ)) (ULift.up ⟨Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom), (Spec.map_comp _ _).symm⟩) ((F.2 0).of_iso
        ((DerivedCategory.homologyFunctor _ 0).mapIso i ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _))⟩

end Point

section Constant

variable {𝒴 : ClassicalPrestack ℂ} {e : Type} [Field e] (A : ModuleCat.{1} (ULift.{1} e))
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram 𝒴) (ULift.{1} e))]

/-- **Constant sheaves are constructible** exactly if they have finite rank and live on an affine
scheme. -/
theorem constructibleBettiSheaves_constant [Nontrivial A] (b₀ : 𝒴.obj)
    (h₀ : Nonempty (𝒴.p.obj b₀ ≅ .of ℂ ℂ)) :
    constructibleBettiSheaves 𝒴 e (constantBettiSheaf 𝒴 e A) ↔ Module.Finite (ULift.{1} e) A ∧
      ∃ a : 𝒴.obj, ∀ b, Nonempty (𝒴.p.obj b ≅ .of ℂ ℂ) → Nonempty (a ⟶ b) :=
  constructibleBettiSheaves_constant_iff A b₀ h₀

end Constant

end ComplementaryLemmas.BettiSheafSanity
