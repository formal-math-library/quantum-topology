import Canon.Lemmas.ChainFactorization.ClosedSector.OpenTheory

/-!
# The closed sector at no circles

The value of the derived extension of an open theory at no circles is the ground field if and only
if the value of the theory at the empty boundary type is not acyclic.  Nothing is asked of theories
at this type, so the functor with all values zero is a theory, and it fails this condition.

## Main results

* `ChainFactorization.ClosedSector.value_zero_iso_iff`
* `ChainFactorization.ClosedSector.not_forall_value_zero_iso`
-/

universe u

noncomputable section

namespace ChainFactorization.ClosedSector

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped TensorProduct

section Zero

variable (R : Type u) [CommRing R] (A : Type u) [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]

/-- The functor with all values zero. -/
def zeroModule : LeftModule.{u, u, u, u} R A where
  obj _ := ModuleCat.of R PUnit
  deg _ _ := ⊤
  decomposition _ := (⟨fun _ => default, fun _ => rfl, fun _ => Subsingleton.elim _ _⟩ :
    DirectSum.Decomposition fun _ : ℤ => (⊤ : Submodule R PUnit.{u + 1}))
  d _ := 0
  d_mem _ := trivial
  d_d _ := rfl
  act := 0
  act_mem _ _ := trivial
  d_act _ _ := Subsingleton.elim (α := PUnit) _ _
  act_id _ := Subsingleton.elim (α := PUnit) _ _
  act_comp _ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ _ _ := 0
  μ_mem _ _ := trivial
  d_μ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ_act _ _ _ _ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ_assoc _ _ _ := Subsingleton.elim (α := PUnit) _ _
  μ_braiding _ _ := Subsingleton.elim (α := PUnit) _ _

/-- The functor with all values zero is h-split. -/
theorem isHSplit_zeroModule : IsHSplit (zeroModule R A) := fun a a' => by
  have hs : Subsingleton ((zeroModule R A).obj a) := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton ((zeroModule R A).obj a ⊗[R] (zeroModule R A).obj a') :=
    subsingleton_of_forall_eq 0 fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y => rw [hs.elim x 0, TensorProduct.zero_tmul]
      | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _,
    fun x _ _ => ⟨0, Subsingleton.elim _ _⟩,
    fun z _ => ⟨0, map_zero _, 0, Subsingleton.elim (α := PUnit) _ _⟩⟩

end Zero

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

variable (K d L) in
/-- The functor with all values zero is an open theory, and its value at the empty boundary type is
acyclic. -/
theorem exists_openTCFT_exactAt :
    ∃ Φ : OpenTCFT K d L, (valueComplex Φ.obj (emptyOpen K d L)).ExactAt 0 := by
  refine ⟨⟨zeroModule K _, isHSplit_zeroModule K _⟩,
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 ?_⟩
  obtain ⟨i⟩ := nonempty_valueComplex_homology_iso (E := zeroModule K (Open K d L))
    (emptyOpen K d L) 0
  have : Subsingleton ((zeroModule K (Open K d L)).obj (emptyOpen K d L)) :=
    inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (homology (zeroModule K (Open K d L)).toComplexFamily (emptyOpen K d L) 0) :=
    (Submodule.mkQ_surjective _).subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).of_iso i

/-- **The closed sector at no circles** is the ground field if and only if the value of the theory
at the empty boundary type is not acyclic. -/
theorem value_zero_iso_iff (Φ : OpenTCFT K d L)
    {P : LeftModule.{u, u, u, u} K (Open K d L)} {p : P ⟶ Φ.obj}
    {E : LeftModule.{u, u, u, u} K (OpenClosed K d L)}
    {η : P ⟶ (restrict (openInclusion K d L)).obj E}
    (h : IsDerivedPushforward (openInclusion K d L) p E η) :
    (∀ n : ℤ, Nonempty ((valueComplex E (closedCircles K d L 0)).homology n ≅
      (chainTensorPower (homologyComplex
        ((openTCFTToCalabiYau K d L).obj Φ).hochschildComplex) 0).X n)) ↔
      ¬ (valueComplex Φ.obj (emptyOpen K d L)).ExactAt 0 := by
  refine ⟨fun hE hΦ => ?_, fun hΦ => (value_iso_hochschild_openTheory Φ h 0 fun _ => hΦ).1⟩
  obtain ⟨-, -, hp, hη, -⟩ := (exists_isHomotopyInitial_openInclusion Φ).2 P p E η h
  have hH := ((hasHomology_homology Φ.obj.toComplexFamily (emptyOpen K d L)).comap p.app_mem
    (hp (emptyOpen K d L))).map η.app_mem (hη (emptyOpen K d L))
  obtain ⟨i⟩ := nonempty_valueComplex_homology_iso (E := Φ.obj) (emptyOpen K d L) 0
  obtain ⟨j⟩ := nonempty_valueComplex_homology_iso (E := E) (closedCircles K d L 0) 0
  obtain ⟨k⟩ := hH.nonempty_homology_iso 0
  obtain ⟨l⟩ := hE 0
  have h₀ := (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 hΦ
  have : Subsingleton K := ModuleCat.subsingleton_of_isZero (h₀.of_iso
    ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of K K)).symm ≪≫
      l.symm ≪≫ j ≪≫ k ≪≫ i.symm))
  exact false_of_nontrivial_of_subsingleton K

variable (K d L) in
/-- For no circles the closed sector is not the ground field for every open theory. -/
theorem not_forall_value_zero_iso :
    ¬ ∀ (Φ : OpenTCFT K d L) (P : LeftModule.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosed K d L))
      (η : P ⟶ (restrict (openInclusion K d L)).obj E),
      IsDerivedPushforward (openInclusion K d L) p E η →
        ∀ n : ℤ, Nonempty ((valueComplex E (closedCircles K d L 0)).homology n ≅
          (chainTensorPower (homologyComplex
            ((openTCFTToCalabiYau K d L).obj Φ).hochschildComplex) 0).X n) := fun H => by
  obtain ⟨Φ, hΦ⟩ := exists_openTCFT_exactAt K d L
  obtain ⟨P, p, E, η, h⟩ := (exists_isHomotopyInitial_openInclusion Φ).1
  exact (value_zero_iso_iff Φ h).1 (H Φ P p E η h) hΦ

end ChainFactorization.ClosedSector

end
