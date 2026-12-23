/-
The evaluations of the 2-morphisms between two weights at a family of graded modules.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.BlockImage
import Canon.Lemmas.CategoryTheory.PositiveEvaluation
import Canon.Lemmas.KLR.Positivity.FrameDirectSum
import Canon.Lemmas.KacMoody.Canonical.Reflection
import Canon.Lemmas.KacMoody.Canonical.SortEvaluation

/-!
# Evaluations between two weights

Let a family of projective graded modules of a weight `a` be given over algebras with positive
frames, with evaluations that are full and eventually see all 2-morphisms from `a` modulo those
divisible by endomorphisms of positive degree of the identity. Then the endomorphisms of the sums
of the images under the 1-morphisms to a weight `b` are evaluations that are positive up to
shifts, with the reflection as symmetry.

* `Canon.Stendhal.Components.imageEnd`, `Canon.Stendhal.Components.imageEndPiece`: the algebras.
* `Canon.Stendhal.Components.evaluations`: the evaluations.
-/

noncomputable section

open CategoryTheory PresentedBicategory Filter
open scoped ModuleCat.Algebra DirectSum

namespace Canon.Stendhal.Components

open TensorProductAlgebra (degreePiece)
open KacMoody (act Letter U)
open KacMoody.ActionBridge (Kills IsProjectiveOfWeight weightLift evalHom)
open TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w z

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {hQ : KLR.IsParameterPolynomials C Q}
  {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {c : X → I → kˣ}
  [Fact (KacMoody.IsBubbleCompatible α h Q c)]
  {κ : Type z} {ℓ : ℕ} {μ : κ → Fin ℓ → I → ℕ} {Λ : κ → X}
  {hw : ∀ m, IsHighestWeight C (μ m) α h (Λ m)} {a : X}

/-- The endomorphisms, acting on the right, of the sum over the 1-morphisms to a weight `b` of
the images of a graded module of weight `a`. -/
abbrev imageEnd (hroot : LinearIndependent ℤ α)
    (M : ∀ m, (gradedLift (P := hQ.toOther) (hw m)).Modules a) (b : X) (c : X → I → kˣ)
    [Fact (KacMoody.IsBubbleCompatible α h Q c)] (m : κ) :=
  (Module.End (TensorProductAlgebra hQ.toOther (μ m) (contentOf α (Λ m) b))
    (⨁ f : U.obj k α h Q c a ⟶ U.obj k α h Q c b,
      (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier))ᵐᵒᵖ

/-- The endomorphisms of a degree of the sum of the images. -/
abbrev imageEndPiece (hroot : LinearIndependent ℤ α)
    (M : ∀ m, (gradedLift (P := hQ.toOther) (hw m)).Modules a) (b : X) (c : X → I → kˣ)
    [Fact (KacMoody.IsBubbleCompatible α h Q c)] (m : κ) :
    ℤ → Submodule k (imageEnd hroot M b c m) :=
  GradedPieces.homogeneousEnd (GradedPieces.directSumPiece
    fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
      (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).piece)

variable (hroot : LinearIndependent ℤ α)
  (M : ∀ m, (gradedLift (P := hQ.toOther) (hw m)).Modules a)

/-- A map between two images as an endomorphism of their sum. -/
def imageMap (b : X) (c : X → I → kˣ) [Fact (KacMoody.IsBubbleCompatible α h Q c)] (m : κ)
    {f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b} :
    ((wordImage (b := b) (M m) f.1 f.2).module ⟶ (wordImage (b := b) (M m) g.1 g.2).module) →ₗ[k]
      imageEnd hroot M b c m :=
  GradedPieces.componentEnd (k := k)
      (M := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
        (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier) ∘ₗ
    blockHom hroot (N := wordImage (b := b) (M m) f.1 f.2)
      (N' := wordImage (b := b) (M m) g.1 g.2)

variable {b : X} (m : κ) {f g f' : U.obj k α h Q c a ⟶ U.obj k α h Q c b}

/-- Composition becomes the product. -/
theorem imageMap_comp
    (φ : (wordImage (b := b) (M m) f.1 f.2).module ⟶ (wordImage (b := b) (M m) g.1 g.2).module)
    (ψ : (wordImage (b := b) (M m) g.1 g.2).module ⟶ (wordImage (b := b) (M m) f'.1 f'.2).module) :
    imageMap hroot M b c m (φ ≫ ψ) = imageMap hroot M b c m φ * imageMap hroot M b c m ψ :=
  GradedPieces.componentEnd_comp (k := k) (M := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
      (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier)
    (f := f) (g := g) (l := f') (blockHom hroot φ) (blockHom hroot ψ)

/-- No map is lost. -/
theorem imageMap_injective :
    Function.Injective (imageMap hroot M b c m (f := f) (g := g)) := fun _ _ heq =>
  blockHom_injective hroot (N := wordImage (b := b) (M m) f.1 f.2)
    (N' := wordImage (b := b) (M m) g.1 g.2) (GradedPieces.componentEnd_injective (k := k)
      (M := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
      (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier) heq)

/-- An endomorphism of degree `n` cut by two projections is a map of degree `n`. -/
theorem exists_imageMap_eq {n : ℤ} {a' : imageEnd hroot M b c m}
    (ha : a' ∈ imageEndPiece hroot M b c m n)
    (hcut : imageMap hroot M b c m (𝟙 (wordImage (b := b) (M m) f.1 f.2).module) * a' *
      imageMap hroot M b c m (𝟙 (wordImage (b := b) (M m) g.1 g.2).module) = a') :
    ∃ φ : (wordImage (b := b) (M m) f.1 f.2).module ⟶ (wordImage (b := b) (M m) g.1 g.2).module,
      IsHomogeneous (wordImage (b := b) (M m) f.1 f.2).grade
        (wordImage (b := b) (M m) g.1 g.2).grade n φ ∧ imageMap hroot M b c m φ = a' := by
  obtain ⟨ψ, hψ, rfl⟩ := GradedPieces.exists_componentEnd_eq
    (M := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
      (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier) (f := f) (g := g) ha hcut
  obtain ⟨φ, rfl⟩ := exists_blockHom_eq hroot ψ
  exact ⟨φ, hψ, rfl⟩

variable (hkill : ∀ m, Kills (gradedLift (P := hQ.toOther) (hw m)) Q c)
  (hkill' : ∀ m, Kills (weightLift (D := C)
    (isRepresentationOn_action (P := hQ.toOther) (hw m)).isWeighted) Q c)
  (hproj : ∀ m, IsProjectiveOfWeight (InWeight hQ.toOther (μ m) α (Λ m)) (M m).module a)
  (hframe : ∀ m ν, Submodule.HasPositiveFrame (degreePiece hQ.toOther (μ m) ν))
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQd : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
  (l : Filter κ)

/-- The evaluations of the 2-morphisms between the 1-morphisms from `a` to `b` at a family of
projective graded modules, from fullness and faithfulness up to what is divisible by endomorphisms
of positive degree of the identity. -/
def evaluations
    (hfull : ∀ m (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ)
      (φ : (wordImage (b := b) (M m) f.1 f.2).module ⟶ (wordImage (b := b) (M m) g.1 g.2).module),
      IsHomogeneous (wordImage (b := b) (M m) f.1 f.2).grade
          (wordImage (b := b) (M m) g.1 g.2).grade n φ →
        ∃ x ∈ U.degreeSubmodule C hα hQ0 hQd f g n,
          evalHom (hkill m) (M m) f.1 g.1 x = φ)
    (hfaith : letI := U.grading k α h Q c C hα hQ0 hQd
      ∀ (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ), ∀ᶠ m in l,
        ∀ x ∈ U.degreeSubmodule C hα hQ0 hQd f g n,
          evalHom (hkill m) (M m) f.1 g.1 x = 0 →
            x ∈ Bicategory.Grading.divisible f g 1 n) :
    GradedPieces.Evaluations k
      (C := U.obj k α h Q c a ⟶ U.obj k α h Q c b)
      (fun f g => U.degreeSubmodule C hα hQ0 hQd f g) κ l (imageEnd hroot M b c)
      (imageEndPiece hroot M b c) where
  ev m {f g} := imageMap hroot M b c m ∘ₗ evalHom (hkill m) (M m) f.1 g.1
  ev_comp m {f g g'} x y :=
    (congrArg (imageMap hroot M b c m (f := f) (g := g'))
      (KacMoody.ActionBridge.evalHom_comp (hkill m) (M m) (a := f.1) (b := g.1) (d := g'.1)
        x y)).trans (imageMap_comp hroot M m _ _)
  shift _ _ := 0
  ev_mem m {f g n} x hx := by
    rw [add_zero, sub_zero]
    exact GradedPieces.componentEnd_mem
      (M := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
        (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier)
      (KacMoody.ActionBridge.isHomogeneous_evalHom (hkill m) (M m) hx)
  full m {f g} n a' ha' hcut := by
    rw [add_zero, sub_zero] at ha'
    have hid : ∀ f' : U.obj k α h Q c a ⟶ U.obj k α h Q c b,
        imageMap hroot M b c m (evalHom (hkill m) (M m) f'.1 f'.1 (𝟙 f')) =
          imageMap hroot M b c m (𝟙 (wordImage (b := b) (M m) f'.1 f'.2).module) := fun f' =>
      congrArg (imageMap hroot M b c m (f := f') (g := f'))
        (KacMoody.ActionBridge.evalHom_one (hkill m) (M m) f'.1)
    obtain ⟨φ, hφ, rfl⟩ := exists_imageMap_eq hroot M m ha'
      ((congrArg₂ (fun p q => p * a' * q) (hid f) (hid g)).symm.trans hcut)
    obtain ⟨x, hx, rfl⟩ := hfull m f g n φ hφ
    exact ⟨x, hx, rfl⟩
  positive m := by
    have hfp := fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
      finite_and_projective_blockModule hroot (M m) rfl (hkill' m) (hproj m) f.1 f.2
    have : ∀ f : U.obj k α h Q c a ⟶ U.obj k α h Q c b,
        Module.Finite (TensorProductAlgebra hQ.toOther (μ m) (contentOf α (Λ m) b))
          (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier := fun f => (hfp f).1
    have : ∀ f : U.obj k α h Q c a ⟶ U.obj k α h Q c b,
        Module.Projective (TensorProductAlgebra hQ.toOther (μ m) (contentOf α (Λ m) b))
          (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).carrier := fun f => (hfp f).2
    exact (hframe m _).isPositiveUpToShift_homogeneousEnd_directSum
      (isInternal_quotient_degreePiece hQ.toOther (μ m) _)
      (fun f : U.obj k α h Q c a ⟶ U.obj k α h Q c b =>
        (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).piece)
      (fun f => by convert (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).isInternal)
      (fun f _ _ _ _ => (blockModule hroot (wordImage (b := b) (M m) f.1 f.2)).smul_mem)
  faithful f g n := by
    filter_upwards [hfaith f g n] with m hm x hx hx0 e e' _ _ hlow
    let := U.grading k α h Q c C hα hQ0 hQd
    exact Bicategory.Grading.comp_comp_eq_zero_of_mem_divisible
      (hm x hx (imageMap_injective hroot M m (hx0.trans (map_zero _).symm))) e e'
      fun m' hm' y hy => hlow m' hm' y hy
  bounded f g := U.exists_forall_degreeSubmodule_eq_bot C hα hQ0 hQd hQsymm ht f g
  comp_mem := U.comp_mem_degreeSubmodule C hα hQ0 hQd
  dual := U.reflect
  dual_comp x y := U.reflect_comp x y
  dual_dual x := U.reflect_reflect x
  dual_mem _ hx := U.reflect_mem_degreeSubmodule C hα hQ0 hQd hx

end Canon.Stendhal.Components

end
