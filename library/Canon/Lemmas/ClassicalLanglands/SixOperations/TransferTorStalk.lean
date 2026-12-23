import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTor
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTor
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Vanishing of Tor for stalks of transfer bimodules

Let the stalk of `R` at `f x` carry a differential frame. The stalk of a bimodule induced on the
right has no higher Tor with a module flat over the functions, and one flat over the functions has
none with a module induced on the left. These are the inputs that make compositions of transfer
bimodules agree with the derived ones.

## Main results

* `ClassicalLanglands.RelativeBimodule.isTorAcyclicAt_of_isInducedRight`.
* `ClassicalLanglands.RelativeBimodule.isTorAcyclicAt_of_isInducedLeft`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace CategoryTheory.ProjectiveResolution

variable {A : Type u} [Ring A] {N : ModuleCat.{u} A} (P : ProjectiveResolution N)

/-- The modules of a resolution, the resolved module first. -/
def augmentedX : ℕ → ModuleCat.{u} A
  | 0 => N
  | i + 1 => P.complex.X i

/-- The maps of the augmented resolution. -/
def augmentedD : ∀ i, P.augmentedX (i + 1) →ₗ[A] P.augmentedX i
  | 0 => (P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom).hom
  | i + 1 => (P.complex.d (i + 1) i).hom

theorem augmentedD_zero_surjective : Function.Surjective (P.augmentedD 0) :=
  (ModuleCat.epi_iff_surjective _).1
    (inferInstanceAs (Epi (P.π.f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom)))

theorem exact_augmentedD (i : ℕ) :
    Function.Exact (P.augmentedD (i + 1)) (P.augmentedD i) := by
  match i with
  | 0 =>
    have h := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 P.exact₀
    have hs : Function.Injective
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 N).hom :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    exact h.comp_injective _ hs (map_zero _)
  | i + 1 => exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (P.exact_succ i)

theorem projective_augmentedX (i : ℕ) : Module.Projective A (P.augmentedX (i + 1)) :=
  (IsProjective.iff_projective _).2 (P.projective i)

end CategoryTheory.ProjectiveResolution

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk)

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f S.obj R.obj) {x : X} {A : Type u} [CommRing A] {n : ℕ}
  {Φ : DifferentialFrame A (ringStalk R.obj (f x)) n}

/-- The functor of the stalk is the balanced tensor product. -/
theorem stalkTensor_map_eq {N N' : ModuleCat.{u} (ringStalk R.obj (f x))} (g : N ⟶ N') :
    ((T.stalkTensor x).map g).hom = BalancedTensorProduct.map LinearMap.id g.hom :=
  T.stalkTensor_ext fun _ _ => rfl

/-- Higher Tor vanishes once tensoring keeps augmented projective resolutions exact. -/
theorem isTorAcyclicAt_of_exact (N : ModuleCat.{u} (ringStalk R.obj (f x)))
    (h : ∀ (P : ProjectiveResolution N) (i : ℕ), Function.Exact
      (BalancedTensorProduct.map (M := T.RightStalk x) LinearMap.id (P.augmentedD (i + 1)))
      (BalancedTensorProduct.map (M := T.RightStalk x) LinearMap.id (P.augmentedD i))) :
    T.IsTorAcyclicAt x N := fun m => by
  let P := projectiveResolution N
  refine IsZero.of_iso ?_ (P.isoLeftDerivedObj (T.stalkTensor x) (m + 1))
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_
  rw [HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp only [ChainComplex.prev]; rfl)
    (by simp), ShortComplex.ab_exact_iff_function_exact]
  show Function.Exact ((T.stalkTensor x).map (P.complex.d (m + 2) (m + 1))).hom
    ((T.stalkTensor x).map (P.complex.d (m + 1) m)).hom
  rw [stalkTensor_map_eq, stalkTensor_map_eq]
  exact h P (m + 1)

/-- **Induced right stalk, module flat over the functions.** A stalk `C ⊗ D` of a bimodule has no
higher Tor over `D` with a module flat over the functions. -/
theorem isTorAcyclicAt_of_isInducedRight {C : Type u} [AddCommGroup C] [Module A C]
    {ι : C →+ T.RightStalk x} (hT : Φ.IsInducedRight ι) (N : ModuleCat.{u} (ringStalk R.obj (f x)))
    (hN : Φ.IsFlatLeft N) : T.IsTorAcyclicAt x N :=
  T.isTorAcyclicAt_of_exact N fun P => hT.exact_map (fun i => P.augmentedX i)
    (fun i => match i with
      | 0 => hN
      | i + 1 => have := P.projective_augmentedX i; Φ.isFlatLeft_of_projective)
    P.augmentedD P.augmentedD_zero_surjective P.exact_augmentedD

/-- **Flat right stalk, induced module.** A stalk of a bimodule flat over the functions has no
higher Tor over `D` with a module `D ⊗ Q`. -/
theorem isTorAcyclicAt_of_isInducedLeft {Q : Type u} [AddCommGroup Q] [Module A Q]
    (N : ModuleCat.{u} (ringStalk R.obj (f x))) {j : Q →+ N} (hN : Φ.IsInducedLeft j)
    (hT : Φ.IsFlatRight (T.RightStalk x)) : T.IsTorAcyclicAt x N :=
  T.isTorAcyclicAt_of_exact N fun P => DifferentialFrame.IsGood.exact_map
    (fun i => P.augmentedX i)
    (fun i => match i with
      | 0 => hN.isGood
      | i + 1 => have := P.projective_augmentedX i; DifferentialFrame.isGood_of_projective)
    P.augmentedD P.augmentedD_zero_surjective P.exact_augmentedD hT

end ClassicalLanglands.RelativeBimodule
