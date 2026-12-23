/-
Tests for unitary theories with values in Hilbert spaces.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.HilbertForms
import Canon.Lemmas.Bordism.TQFT
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Tests for `BordismB.TQFT.IsHilbertUnitary`

* Example: the colouring theories with their standard forms, the theory of qubits among them.
* The forms are inner products on finite-dimensional spaces, and a bordism with the opposite
  orientation gives the adjoint for them.
* Reflection positivity: a bordism out of the empty manifold followed by its mirror has as value
  the squared norm of its vector, a real number which is not negative.
* What fails: the forms of the theory of points with the sign of the parity are unitary and
  multiplicative but not positive; twice the forms at odd parity are unitary and positive but not
  multiplicative.
-/

noncomputable section

namespace BordismB.HilbertTQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

open ClosedOrientedManifold TQFT

variable {m : ℕ}

/-- **Real example.**  The colouring theories with their standard forms. -/
theorem isHilbertUnitary_colouring (κ : Type) [Finite κ] :
    IsHilbertUnitary (colouringTQFT ℂ κ m) (Colouring.form ℂ κ m) :=
  { toIsUnitary := Colouring.isUnitary_form κ
    re_pos := Colouring.form_re_pos κ
    map_μ := Colouring.form_map_μ κ
    map_ε := Colouring.form_map_ε κ }

/-- The theory of qubits. -/
theorem isHilbertUnitary_qubit :
    IsHilbertUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.form ℂ (Fin 2) 0) :=
  isHilbertUnitary_colouring (Fin 2)

variable {Z : TQFT m (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}

/-- The squared norms are real and not negative. -/
theorem re_nonneg_and_im_eq_zero (hZ : IsHilbertUnitary Z h) (S : ClosedOrientedManifold m)
    (x : Z.obj S) : 0 ≤ (h S x x).re ∧ (h S x x).im = 0 := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hZ.re_pos S x hx).le
  · have := congrArg Complex.im (hZ.symm S x x)
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith

/-- **The source's notion given back.**  Every space is a finite-dimensional Hilbert space with
`h` as its inner product, and the opposite orientation gives the adjoint. -/
theorem exists_core (hZ : IsHilbertUnitary Z h) :
    (∀ S, Module.Finite ℂ (Z.obj S)) ∧
      ∃ c : ∀ S, InnerProductSpace.Core ℂ (Z.obj S), ∀ {S T : ClosedOrientedManifold m}
        (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
        (c T).inner ((Z.map W).hom x) y =
          (c S).inner x ((Z.map (Hom.reverse W : T ⟶ S)).hom y) :=
  ⟨fun S => Z.finite_obj S, fun S =>
    { inner := fun x y => h S x y
      conj_inner_symm := fun x y => (hZ.symm S y x).symm
      re_inner_nonneg := fun x => (re_nonneg_and_im_eq_zero hZ S x).1
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hne
        have := hZ.re_pos S x hne
        change h S x x = 0 at hx
        rw [hx] at this
        simp at this },
    fun W x y => hZ.map_reverse W x y⟩

/-- **Reflection positivity.** -/
theorem reflection_positive (hZ : IsHilbertUnitary Z h) {S : ClosedOrientedManifold m}
    (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S) :
    ∃ r : ℝ, 0 ≤ r ∧
      (ε Z.toFunctor ≫ Z.map (W ≫ (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        η Z.toFunctor).hom (1 : ℂ) = (r : ℂ) := by
  set u := (ε Z.toFunctor).hom (1 : ℂ) with hu
  set v := (Z.map W).hom u with hv
  refine ⟨(h S v v).re, (re_nonneg_and_im_eq_zero hZ S v).1, ?_⟩
  set z := (Z.map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom v with hz
  obtain ⟨c, hc⟩ : ∃ c : ℂ, z = (ε Z.toFunctor).hom c :=
    ⟨(η Z.toFunctor).hom z,
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.η_ε Z.toFunctor)) z).symm⟩
  have hlhs : (ε Z.toFunctor ≫ Z.map (W ≫ (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
      η Z.toFunctor).hom (1 : ℂ) = c := by
    rw [Z.toFunctor.map_comp]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [← hu, ← hv, ← hz, hc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Functor.Monoidal.ε_η Z.toFunctor)) c
  have hcu : z = c • u := by
    rw [hc, hu, ← map_smul]
    simp
  have h1 : h S v v = c := by
    have := hZ.map_reverse W u v
    rw [← hv, ← hz, hcu, map_smul, hu, hZ.map_ε] at this
    simpa using this
  rw [hlhs]
  apply Complex.ext <;> simp [← h1, (re_nonneg_and_im_eq_zero hZ S v).2]

/-- **What fails.**  The signed forms on the theory of points are not positive. -/
theorem not_isHilbertUnitary_signWeight :
    ¬ IsHilbertUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.parityForm (Fin 2) Colouring.signWeight) := by
  classical
  intro hZ
  let _ : Fintype (LocallyConstant point.carrier (Fin 2)) := Fintype.ofFinite _
  let x : (colouringTQFT ℂ (Fin 2) 0).obj point :=
    (fun _ => (1 : ℂ) : LocallyConstant point.carrier (Fin 2) → ℂ)
  have hx : x ≠ 0 := fun hx => one_ne_zero
    (congrFun (show ((fun _ => (1 : ℂ)) : LocallyConstant point.carrier (Fin 2) → ℂ) = 0 from hx)
      (LocallyConstant.const _ 0))
  have h1 := hZ.re_pos point x hx
  have h2 := Colouring.form_re_pos (Fin 2) point x hx
  rw [Colouring.parityForm_apply, pointParity_point] at h1
  simp [Colouring.signWeight] at h1
  linarith

/-- **What fails.**  The forms doubled at odd parity are not multiplicative, though they are
unitary and positive. -/
theorem not_isHilbertUnitary_doubleWeight :
    IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.parityForm (Fin 2) Colouring.doubleWeight) ∧
      ¬ IsHilbertUnitary (colouringTQFT ℂ (Fin 2) 0)
        (Colouring.parityForm (Fin 2) Colouring.doubleWeight) := by
  refine ⟨Colouring.isUnitary_parityForm (Fin 2) Colouring.doubleWeight
      (fun p => by unfold Colouring.doubleWeight; split_ifs <;> norm_num)
      (by simp [Colouring.doubleWeight]),
    fun hZ => ?_⟩
  let x : (colouringTQFT ℂ (Fin 2) 0).obj point :=
    (fun _ => (1 : ℂ) : LocallyConstant point.carrier (Fin 2) → ℂ)
  have hx : x ≠ 0 := fun hx => one_ne_zero
    (congrFun (show ((fun _ => (1 : ℂ)) : LocallyConstant point.carrier (Fin 2) → ℂ) = 0 from hx)
      (LocallyConstant.const _ 0))
  have hne : Colouring.form ℂ (Fin 2) 0 point x x ≠ 0 := fun h0 => by
    have := Colouring.form_re_pos (Fin 2) point x hx
    rw [h0] at this
    simp at this
  have := hZ.map_μ point point x x x x
  rw [Colouring.parityForm_apply, Colouring.parityForm_apply, Colouring.form_map_μ,
    pointParity_tensorObj, pointParity_point] at this
  simp [Colouring.doubleWeight, show (1 : ZMod 2) + 1 = 0 from rfl] at this
  have h3 : (3 : ℂ) * (Colouring.form ℂ (Fin 2) 0 point x x *
      Colouring.form ℂ (Fin 2) 0 point x x) = 0 := by linear_combination -this
  simp [hne] at h3

end BordismB.HilbertTQFTSanity

end
