import Canon.Geometry.Manifold.Symplectic.PoissonBracketAt
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Widening.FurtherChecks
import Canon.Geometry.Manifold.Symplectic.OverField.Sanity
import Canon.Lemmas.Manifold.CoordinateTwoForm
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Poisson brackets over a field: tests

* The bracket is unique, exists in finite dimension, is antisymmetric, vanishes on equal
  arguments and obeys the product rule; on a finite-dimensional real symplectic manifold it is
  `SymplecticForm.poissonBracket`.  It is the value of the form on the two Hamiltonian vectors.
* `{z, w} = 1` for `dz ∧ dw` on `ℂ²`; the zero form and a nondegenerate form that is not closed have
  no bracket at all, and a function that is not differentiable at the point has none on either side.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Manifold

namespace PoissonBracketAtSanity

open CoordinateForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜} {f g h : M → 𝕜} {x : M} {b b' : 𝕜}

/-- The bracket has at most one value. -/
theorem bracket_unique (hb : IsPoissonBracketAt I σ f h x b)
    (hb' : IsPoissonBracketAt I σ f h x b') : b = b' := by
  obtain ⟨hσ, -, -, X, hX, rfl⟩ := hb
  obtain ⟨-, -, -, X', hX', rfl⟩ := hb'
  rw [sub_eq_zero.1 (hσ.nondegenerate x (X - X') fun Y => ?_)]
  have hs := (σ x).toAlternatingMap.toMultilinearMap.cons_add ![Y] (X - X') X'
  rw [sub_add_cancel] at hs
  exact left_eq_add.1 ((((hX' Y).trans (hX Y).symm).trans hs).trans (add_comm _ _))

/-- In finite dimension two functions differentiable at a point of a symplectic manifold have
exactly one bracket there. -/
theorem existsUnique_bracket [FiniteDimensional 𝕜 E] (hσ : IsSymplecticOver I σ)
    (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x) (hh : MDifferentiableAt I 𝓘(𝕜, 𝕜) h x) :
    ∃! b, IsPoissonBracketAt I σ f h x b := by
  obtain ⟨X, hX, -⟩ := OverFieldSanity.existsUnique_pairing_eq hσ x
    (mfderiv I 𝓘(𝕜, 𝕜) h x).toLinearMap
  exact ⟨_, ⟨hσ, hf, hh, X, hX, rfl⟩, fun b hb => bracket_unique hb ⟨hσ, hf, hh, X, hX, rfl⟩⟩

/-- The formula of the source: for the vectors `X` and `Y` with `df = σ (·, X)` and
`dh = σ (·, Y)` the bracket is `σ (X, Y)`, the derivative of `h` along `X`. -/
theorem bracket_eq_apply (hσ : IsSymplecticOver I σ) (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x)
    (hh : MDifferentiableAt I 𝓘(𝕜, 𝕜) h x) {X Y : TangentSpace I x}
    (hX : ∀ Z, σ x ![Z, X] = mfderiv I 𝓘(𝕜, 𝕜) f x Z)
    (hY : ∀ Z, σ x ![Z, Y] = mfderiv I 𝓘(𝕜, 𝕜) h x Z) :
    IsPoissonBracketAt I σ f h x (σ x ![X, Y]) ∧ σ x ![X, Y] = mfderiv I 𝓘(𝕜, 𝕜) h x X := by
  have hneg (Z : TangentSpace I x) : σ x ![-Y, Z] = σ x ![Z, Y] := by
    have hs := (σ x).toAlternatingMap.toMultilinearMap.cons_smul ![Z] (-1 : 𝕜) Y
    rw [neg_one_smul, neg_one_smul] at hs
    exact hs.trans (OverFieldSanity.swap hσ x Y Z).symm
  exact ⟨⟨hσ, hf, hh, -Y, fun Z => (hneg Z).trans (hY Z), (hX _).symm.trans (hneg X)⟩, hY X⟩

/-- The bracket is antisymmetric. -/
theorem bracket_antisymm (hb : IsPoissonBracketAt I σ f h x b)
    (hb' : IsPoissonBracketAt I σ h f x b') : b' = -b := by
  obtain ⟨hσ, -, -, X, hX, rfl⟩ := hb
  obtain ⟨-, -, -, X', hX', rfl⟩ := hb'
  refine (hX X').symm.trans ((OverFieldSanity.swap hσ x X' X).trans (congrArg Neg.neg ?_))
  exact hX' X

/-- The bracket of a function with itself is `0`. -/
theorem bracket_self (hb : IsPoissonBracketAt I σ f f x b) : b = 0 := by
  obtain ⟨-, -, -, X, hX, rfl⟩ := hb
  exact (hX X).symm.trans ((σ x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))

/-- The product rule: `{f g, h} = f {g, h} + {f, h} g`. -/
theorem bracket_mul (hb : IsPoissonBracketAt I σ f h x b)
    (hb' : IsPoissonBracketAt I σ g h x b') :
    IsPoissonBracketAt I σ (f * g) h x (f x * b' + g x * b) := by
  obtain ⟨hσ, hf, hh, X, hX, rfl⟩ := hb
  obtain ⟨-, hg, -, X', hX', rfl⟩ := hb'
  obtain rfl : X = X' := by
    refine sub_eq_zero.1 (hσ.nondegenerate x (X - X') fun Y => ?_)
    have hs := (σ x).toAlternatingMap.toMultilinearMap.cons_add ![Y] (X - X') X'
    rw [sub_add_cancel] at hs
    exact left_eq_add.1 ((((hX' Y).trans (hX Y).symm).trans hs).trans (add_comm _ _))
  have hd := hf.hasMFDerivAt.mul hg.hasMFDerivAt
  refine ⟨hσ, hd.mdifferentiableAt, hh, X, hX, ?_⟩
  rw [hd.mfderiv]
  rfl

/-- On a finite-dimensional real symplectic manifold it is the bracket of the symplectic form. -/
theorem bracket_iff_poissonBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (σ : SymplecticForm I M) (f h : M → ℝ) (x : M) (b : ℝ)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    IsPoissonBracketAt I σ.toFun f h x b ↔ b = σ.poissonBracket f h x := by
  have he : σ.poissonBracket f h x = mfderiv I 𝓘(ℝ, ℝ) f x (σ.hamiltonianVectorField h x) :=
    σ.toFun_hamiltonianVectorField f x _
  rw [he]
  constructor
  · rintro ⟨-, -, -, X, hX, rfl⟩
    rw [← σ.eq_hamiltonianVectorField_of_toFun_eq h x X hX]
  · rintro rfl
    exact ⟨⟨σ.contDiffWithinAt, σ.closed, σ.nondegenerate⟩, hf, hh, _,
      fun Y => σ.toFun_hamiltonianVectorField h x Y, rfl⟩

/-- `{z, w} = 1` for the holomorphic form `dz ∧ dw`, and it has no other value. -/
theorem bracket_coord (x : Fin 2 → ℂ) (b : ℂ) :
    IsPoissonBracketAt 𝓘(ℂ, Fin 2 → ℂ) (M := Fin 2 → ℂ) (fun _ => coordForm ℂ (0 : Fin 2) 1)
      (fun p => p 0) (fun p => p 1) x b ↔ b = 1 := by
  have hd : ∀ (i : Fin 2) (Y : Fin 2 → ℂ),
      mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, ℂ) (fun p : Fin 2 → ℂ => p i) x Y = Y i := fun i Y => by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_apply (𝕜 := ℂ) i x).fderiv]
    rfl
  constructor
  · rintro ⟨-, -, -, (X : Fin 2 → ℂ), hX, rfl⟩
    have h1 := hX ![0, 1]
    change coordForm ℂ (0 : Fin 2) 1 ![X, ![0, 1]] = _ at h1
    rw [hd, coordForm_apply] at h1
    simp at h1
    exact (hd 0 X).trans h1
  · rintro rfl
    refine ⟨OverFieldSanity.complexArea_symplectic.1, (differentiableAt_apply _ _).mdifferentiableAt,
      (differentiableAt_apply _ _).mdifferentiableAt, (![1, 0] : Fin 2 → ℂ),
      fun (Y : Fin 2 → ℂ) => ?_, ?_⟩
    · refine Eq.trans ?_ (hd 1 Y).symm
      change coordForm ℂ (0 : Fin 2) 1 ![![1, 0], Y] = Y 1
      rw [coordForm_apply]
      simp
    · exact (hd 0 ![1, 0]).trans rfl

/-- With the zero form there is no bracket, even of constant functions. -/
theorem zero_no_bracket (f h : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) (b : ℂ) :
    ¬ IsPoissonBracketAt 𝓘(ℂ, Fin 2 → ℂ) (M := Fin 2 → ℂ)
      (fun _ => (0 : (Fin 2 → ℂ) [⋀^Fin 2]→L[ℂ] ℂ)) f h x b :=
  fun hb => OverFieldSanity.complexArea_symplectic.2 hb.1

/-- A function that is not differentiable at the point has no bracket there, although the
derivative's default value `0` would give one. -/
theorem not_differentiable_no_bracket (h : (Fin 2 → ℂ) → ℂ) (b : ℂ) :
    ¬ IsPoissonBracketAt 𝓘(ℂ, Fin 2 → ℂ) (M := Fin 2 → ℂ) (fun _ => coordForm ℂ (0 : Fin 2) 1)
      (fun p => if p = 0 then 1 else 0) h 0 b := by
  rintro ⟨-, hf, -⟩
  have h2 := hf.differentiableAt.continuousAt.comp_of_eq
    ((continuous_pi fun _ => continuous_id : Continuous fun z : ℂ => fun _ : Fin 2 => z)
      |>.continuousAt (x := 0)) rfl
  have h3 : Filter.Tendsto (fun _ : ℂ => (0 : ℂ)) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 1) := by
    have h4 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rw [Function.comp_apply, show (fun _ : Fin 2 => (0 : ℂ)) = 0 from rfl, if_pos rfl] at h4
    exact h4.congr' (eventually_nhdsWithin_of_forall fun z hz =>
      if_neg fun he : (fun _ : Fin 2 => z) = 0 => hz (congrFun he 0))
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h3)

/-- Nor has it one on the other side: the second function must be differentiable at the point too. -/
theorem not_differentiable_no_bracket_right (f : (Fin 2 → ℂ) → ℂ) (b : ℂ) :
    ¬ IsPoissonBracketAt 𝓘(ℂ, Fin 2 → ℂ) (M := Fin 2 → ℂ) (fun _ => coordForm ℂ (0 : Fin 2) 1)
      f (fun p => if p = 0 then 1 else 0) 0 b := fun ⟨hσ, hf, hh, _⟩ =>
  let ⟨_, hb, _⟩ := existsUnique_bracket hσ hh hf
  not_differentiable_no_bracket f _ hb

/-- With a nondegenerate form that is not closed there is no bracket, even of constant functions. -/
theorem nonclosed_no_bracket (f h : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (b : ℝ) :
    ¬ IsPoissonBracketAt 𝓘(ℝ, Fin 4 → ℝ) (M := Fin 4 → ℝ) weighted f h x b :=
  fun hb => OverFieldSanity.not_isSymplecticOver_nonclosed hb.1

end PoissonBracketAtSanity

end Manifold

end
