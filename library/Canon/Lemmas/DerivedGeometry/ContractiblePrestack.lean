import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints

/-!
# A prestack with contractible values and more than one endomorphism

The constant prestack whose value has two isomorphic points has contractible values, like the point,
but exchanging the two points is an endomorphism.

## Main results

* `DerivedGeometry.trivialFibrations_fst_nerve_codiscrete`
* `DerivedGeometry.exists_trivialFibrations_ne_id`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherTheory

namespace DerivedGeometry

/-- The projection from a product with the nerve of an inhabited indiscrete category is a trivial
fibration. -/
theorem trivialFibrations_fst_nerve_codiscrete (S : SSet.{u}) {A : Type u} (a₀ : A) :
    SSet.trivialFibrations (fst S (nerve (Codiscrete A))) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {σ τ} sq => ?_⟩
  classical
  let φ : L _⦋0⦌ → A := fun b =>
    if h : ∃ a, i.app _ a = b then CodiscreteTarget.val ((σ ≫ snd _ _).app _ h.choose) else a₀
  refine ⟨⟨⟨lift τ (toNerveCodiscrete φ), ?_, lift_fst _ _⟩⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CodiscreteTarget.hom_ext fun a => ?_)
  · rw [Category.assoc, lift_fst, sq.w]
  · rw [Category.assoc, lift_snd]
    have h : ∃ a', i.app _ a' = i.app _ a := ⟨a, rfl⟩
    refine (nerveEquiv_toNerveCodiscrete φ (i.app _ a)).trans ((dif_pos h).trans ?_)
    rw [(mono_iff_injective (i.app _)).1 inferInstance h.choose_spec]

/-- Some prestack has contractible values and an endomorphism besides the identity. -/
theorem exists_trivialFibrations_ne_id (k : Type u) [CommRing k] :
    ∃ T : Prestack k, SSet.trivialFibrations T.obj.hom ∧ ∃ f : T ⟶ T, f ≠ 𝟙 T := by
  let N : SSet.{u + 1} := nerve (Codiscrete (ULift.{u + 1} Bool))
  have := HigherCat.kanComplex_nerve_codiscrete (ULift.{u + 1} Bool)
  let T : Prestack k :=
    ⟨Over.mk (fst (animatedAlgebras k) N), IntegralKernel.leftFibrations_fst _ _⟩
  let φ : N _⦋0⦌ → ULift.{u + 1} Bool := fun x => ⟨!(CodiscreteTarget.val x).down⟩
  let x : N _⦋0⦌ := nerveEquiv.symm ⟨⟨true⟩⟩
  refine ⟨T, trivialFibrations_fst_nerve_codiscrete _ ⟨true⟩, ObjectProperty.homMk (Over.homMk
    (animatedAlgebras k ◁ toNerveCodiscrete φ) (whiskerLeft_fst _ _)), fun h => ?_⟩
  have e : CodiscreteTarget.val ((toNerveCodiscrete φ).app _ x) = CodiscreteTarget.val x :=
    congrArg (fun f : T ⟶ T => CodiscreteTarget.val (Prod.snd
      (f.hom.left.app (op ⦋0⦌) (animatedAlgebras.ofAlgebra k, x)))) h
  exact Bool.not_ne_self true
    (congrArg ULift.down ((nerveEquiv_toNerveCodiscrete φ x).symm.trans e))

end DerivedGeometry
