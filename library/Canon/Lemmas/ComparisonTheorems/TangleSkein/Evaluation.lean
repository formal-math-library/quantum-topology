/-
The skein algebra of oriented tangles over a ring, evaluated in linear braided categories.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Basic
import Canon.Lemmas.KazhdanWenzl.TLPlace
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Values of the skein algebra in linear braided categories

A braided functor on framed tangles with values in a linear braided category gives a homomorphism on
the skein algebra of oriented `n`-tangles when it satisfies the three relations.

## Main results

* `ComparisonTheorems.TangleSkein.evaluation`: this homomorphism.
* `ComparisonTheorems.TangleSkein.evaluation_ofBraid`: braids go to braids.
-/

open CategoryTheory MonoidalCategory TangleB BraidRep Functor.LaxMonoidal Functor.OplaxMonoidal
  MixedLemmas.Homfly

universe w v' u

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {R : Type w} [CommRing R] {D : Type u} [Category.{v'} D] [Preadditive D] [Linear R D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear R D] (F : FT ⥤ D)

/-- The value of a tangle on a row of upward points. -/
def tangleValue [F.Monoidal] (n : ℕ) : End (upRow n) →* End (tensorPow (F.obj up) n) :=
  (tensorPowIso F up n).symm.conj.toMonoidHom.comp (F.mapEnd (upRow n))

omit [MonoidalPreadditive D] in
/-- The value of a tangle, in terms of the functor. -/
theorem tangleValue_apply [F.Monoidal] {n : ℕ} (T : End (upRow n)) :
    tangleValue F n T = (tensorPowIso F up n).hom ≫ F.map T ≫ (tensorPowIso F up n).inv :=
  rfl

/-- Placing a morphism beside strands and between two tangles is linear. -/
theorem exists_placed [F.Monoidal] {n : ℕ} {p q X Y : FT} (f : upRow n ⟶ p ⊗ X ⊗ q)
    (g : p ⊗ Y ⊗ q ⟶ upRow n) :
    ∃ L : (F.obj X ⟶ F.obj Y) →ₗ[R] End (tensorPow (F.obj up) n),
      ∀ c : X ⟶ Y, L (F.map c) = tangleValue F n (f ≫ p ◁ c ▷ q ≫ g) := by
  refine ⟨(Linear.leftComp R _ ((tensorPowIso F up n).hom ≫ F.map f ≫ δ F p (X ⊗ q) ≫
      F.obj p ◁ δ F X q)) ∘ₗ
    (Linear.rightComp R _ (F.obj p ◁ μ F Y q ≫ μ F p (Y ⊗ q) ≫ F.map g ≫
      (tensorPowIso F up n).inv)) ∘ₗ
    (tensorLeft (F.obj p)).mapLinearMap R ∘ₗ (tensorRight (F.obj q)).mapLinearMap R, fun c => ?_⟩
  rw [tangleValue_apply, F.map_comp, F.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]
  change ((tensorPowIso F up n).hom ≫ F.map f ≫ δ F p (X ⊗ q) ≫ F.obj p ◁ δ F X q) ≫
    F.obj p ◁ F.map c ▷ F.obj q ≫ F.obj p ◁ μ F Y q ≫ μ F p (Y ⊗ q) ≫ F.map g ≫
      (tensorPowIso F up n).inv = _
  simp only [Category.assoc]

variable [BraidedCategory D] {x v : Rˣ} {z : R}

/-- The homomorphism that a braided functor on framed tangles gives on the skein algebra. -/
def evaluation [F.Monoidal]
    (crossing : (↑x⁻¹ : R) • F.map (β_ up up).hom - (x : R) • F.map (β_ up up).inv =
      z • 𝟙 (F.obj (up ⊗ up)))
    (kink : F.map (FT.twist.hom.app up) = ((x : R) * (↑v⁻¹ : R)) • 𝟙 (F.obj up))
    (circle : z • F.map Homfly.circle = ((↑v⁻¹ : R) - v) • 𝟙 (F.obj (FT.of []))) (n : ℕ) :
    MixedLemmas.Homfly.TangleAlgebra R x v z n →ₐ[R] End (tensorPow (F.obj up) n) :=
  TangleAlgebra.lift (tangleValue F n)
    (fun f g => by
      obtain ⟨L, hL⟩ := exists_placed (R := R) F f g
      have h := congrArg L crossing
      rw [map_sub, map_smul, map_smul, map_smul, hL, hL, ← F.map_id, hL] at h
      simpa using h)
    (fun f g => by
      obtain ⟨L, hL⟩ := exists_placed (R := R) F f g
      have h := congrArg L kink
      rw [map_smul, hL, ← F.map_id, hL] at h
      simpa using h)
    (fun f g => by
      obtain ⟨L, hL⟩ := exists_placed (R := R) F f g
      have h := congrArg L circle
      rw [map_smul, map_smul, hL, ← F.map_id, hL] at h
      simpa using h)

variable [F.Braided]
  (h₁ : (↑x⁻¹ : R) • F.map (β_ up up).hom - (x : R) • F.map (β_ up up).inv =
    z • 𝟙 (F.obj (up ⊗ up)))
  (h₂ : F.map (FT.twist.hom.app up) = ((x : R) * (↑v⁻¹ : R)) • 𝟙 (F.obj up))
  (h₃ : z • F.map Homfly.circle = ((↑v⁻¹ : R) - v) • 𝟙 (F.obj (FT.of []))) {n : ℕ}

/-- The value of the class of a tangle. -/
theorem evaluation_ofTangle (T : End (upRow n)) :
    evaluation F h₁ h₂ h₃ n (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z T) =
      tangleValue F n T :=
  TangleAlgebra.lift_ofTangle _ _ _ _ T

/-- The value of the class of a braid is the action of the braid. -/
theorem evaluation_ofBraid (b : Braid.BraidGroup n) :
    evaluation F h₁ h₂ h₃ n (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z b) =
      End.of (rep (F.obj up) n b).hom :=
  (evaluation_ofTangle F h₁ h₂ h₃ _).trans
    (congrArg (fun e : Aut (tensorPow (F.obj up) n) => End.of e.hom) (mapAutTensorPow_rep F up n b))

end ComparisonTheorems.TangleSkein

end
