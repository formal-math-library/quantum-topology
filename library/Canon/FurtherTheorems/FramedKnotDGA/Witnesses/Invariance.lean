/-
The framed knot DGA under the names of its copies in the tests of the braid action.
-/
import Canon.KnotContact.StableTameIsomorphism.Witnesses.FramedKnot
import Canon.FurtherTheorems.FramedKnotDGA

/-!
# Invariance of the framed knot DGA for all coefficients

The framed knot DGA is, up to the names of its generators, the algebra of
`Checks.FramedKnot.framedKnotGen`, whose invariance is known.

## Main results

* `FurtherTheorems.FramedKnotDGA.braidConvention_ngMatrices_eq`: the matrices `Φ^L` and `Φ^R` are those
  of `FurtherTheory.BraidConvention`.
* `FurtherTheorems.FramedKnotDGA.chainEquiv_framedDifferentialGen`: the comparison of the algebras.
* `FurtherTheorems.FramedKnotDGA.stableEquiv_differentialGen_of_isKnotWord`: the comparison with the
  later form of the algebra.
* `FurtherTheorems.FramedKnotDGA.stableEquiv_and_homologyEquiv_of_isClosure`: the invariance.
-/

noncomputable section

namespace FurtherTheorems.FramedKnotDGA

open FreeAlgebra KnotContact NgDGA Checks.FramedKnot Checks.ModifiedKnotAlgebra
open FurtherTheory
open scoped Manifold

variable {R : Type*} [CommRing R]

/-- The matrices of a braid word in the two copies of their definition. -/
theorem braidConvention_ngMatrices_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    BraidConvention.ngLeftMatrix R n w = ngLeftMatrix R n w ∧
      BraidConvention.ngRightMatrix R n w = ngRightMatrix R n w := by
  have h : ∀ g : Fin (n - 1) × Bool,
      BraidConvention.ngLetterAction R n g = ngLetterAction R n g ∧
        BraidConvention.ngLetterLeft R n g = ngLetterLeft R n g ∧
        BraidConvention.ngLetterRight R n g = ngLetterRight R n g := by
    rintro ⟨k, _ | _⟩ <;> exact ⟨rfl, rfl, rfl⟩
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons g w ih =>
    rw [BraidConvention.ngLeftMatrix, BraidConvention.ngRightMatrix, ngLeftMatrix, ngRightMatrix,
      ih.1, ih.2, (h g).1, (h g).2.1, (h g).2.2]
    exact ⟨rfl, rfl⟩

/-- The generators of the framed knot DGA under their two names. -/
def smallGeneratorEquiv (ι : Type*) : SmallGenerator ι ≃ FramedGenerator ι where
  toFun
    | .a p => .a p
    | .b i j => .b i j
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i => .e i
  invFun
    | .a p => .a p
    | .b i j => .b i j
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i => .e i
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

/-- The differential of the framed knot DGA under the two names of its generators. -/
theorem framedDifferentialGen_smallGeneratorEquiv (n : ℕ) (lam μ : Rˣ)
    (w : List (Fin (n - 1) × Bool)) (g : SmallGenerator (Fin n)) :
    framedDifferentialGen n lam μ w (smallGeneratorEquiv _ g) =
      rename R (smallGeneratorEquiv _) (framedKnotGen n lam μ w g) := by
  set G := rename R (smallGeneratorEquiv (Fin n)) with hG
  have hcord : ∀ x, G (smallCord x) = ofFramedCord x := fun x =>
    AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => by
      simp [hG, smallCord, ofFramedCord, smallGeneratorEquiv]) :
        G.comp smallCord = (ofFramedCord : CordAlgebra R (Fin n) →ₐ[R] _)) x
  have hι : ∀ g, G (ι R g) = ι R (smallGeneratorEquiv (Fin n) g) := fun g => by simp [hG]
  have hA : (triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (SmallGenerator.a p)).map G =
      triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (FramedGenerator.a p) := by
    ext i j
    by_cases h : i = j
    · simp [triangleMatrix, h]
    · simp only [triangleMatrix, h, dif_neg, not_false_eq_true, Matrix.map_apply, map_smul, hι]
      rfl
  have hB : Matrix.map (fun i j => ι R (SmallGenerator.b i j)) G =
      fun i j => ι R (FramedGenerator.b i j) := funext₂ fun i j => hι (.b i j)
  have hC : Matrix.map (fun i j => ι R (SmallGenerator.c i j)) G =
      fun i j => ι R (FramedGenerator.c i j) := funext₂ fun i j => hι (.c i j)
  have hL : ∀ i j : Fin n, G (((if (i : ℕ) = 0 then lam else 1 : Rˣ) : R) •
      smallCord (BraidConvention.ngLeftMatrix R n w i j)) =
      ((Matrix.diagonal fun i : Fin n => algebraMap R (FreeAlgebra R (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then lam else 1 : Rˣ)) * (ngLeftMatrix R n w).map ofFramedCord) i j :=
    fun i j => by
      rw [Matrix.diagonal_mul, Matrix.map_apply, map_smul, hcord,
        (braidConvention_ngMatrices_eq w).1, Algebra.smul_def]
  have hR : ∀ i j : Fin n, G ((((if (j : ℕ) = 0 then lam else 1 : Rˣ)⁻¹ : Rˣ) : R) •
      smallCord (BraidConvention.ngRightMatrix R n w i j)) =
      ((ngRightMatrix R n w).map ofFramedCord * (Matrix.diagonal fun i : Fin n =>
        algebraMap R (FreeAlgebra R (FramedGenerator (Fin n)))
          (if (i : ℕ) = 0 then lam⁻¹ else 1 : Rˣ))) i j :=
    fun i j => by
      rw [Matrix.mul_diagonal, Matrix.map_apply, map_smul, hcord,
        (braidConvention_ngMatrices_eq w).2, ← Algebra.commutes, ← Algebra.smul_def]
      congr 2
      split_ifs <;> simp
  have hmap : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SmallGenerator (Fin n))),
      ((1 - M) * N).map G = (1 - M.map G) * N.map G ∧
        (N * (1 - M)).map G = N.map G * (1 - M.map G) := fun M N => by
    simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), and_self]
  cases g with
  | a p => exact (map_zero G).symm
  | b i j =>
    have h := (hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) (funext₂ hL) hA)
    exact (congrFun₂ h i j).symm
  | c i j =>
    have h := (hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) (funext₂ hR) hA)
    exact (congrFun₂ h i j).symm
  | d i j =>
    have h := congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M - N)
      ((hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) (funext₂ hR) hB))
      ((hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) (funext₂ hL) hC))
    exact ((map_sub G _ _).trans (congrFun₂ h i j)).symm
  | e i =>
    have h := congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M + N) hB
      (Matrix.map_mul.trans (congrArg₂ (fun M N => M * N) (funext₂ hL) hC))
    exact ((map_add G _ _).trans (congrFun₂ h i i)).symm

/-- The framed knot DGA of a braid word under the two names of its generators. -/
theorem chainEquiv_framedDifferentialGen (n : ℕ) (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    ChainEquiv SmallGenerator.degree (framedKnotGen n lam μ w)
      FramedGenerator.degree (framedDifferentialGen n lam μ w) :=
  .of_equiv (smallGeneratorEquiv _) (fun g => by cases g <;> rfl)
    (framedDifferentialGen_smallGeneratorEquiv n lam μ w)

/-- The framed knot DGA of a braid that closes to a knot is stably equivalent to the later form of
the algebra. -/
theorem stableEquiv_differentialGen_of_isKnotWord (lam μ : Rˣ) {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) {f : ℤ}
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f) :
    StableEquiv FramedGenerator.degree (framedDifferentialGen n lam μ w) Generator.degree
      (differentialGen n (lam * μ ^ f) (-μ⁻¹) 1 1 w) :=
  (chainEquiv_framedDifferentialGen n lam μ w).symm.stableEquiv.trans
    (stableEquiv_framedKnotGen lam μ hw hf)

/-- **The framed knot DGAs of two braids that close to one oriented knot** are stably equivalent,
and their homologies are isomorphic, when `λ` is replaced by `λ μ ^ (f' - f)` on one side. -/
theorem stableEquiv_and_homologyEquiv_of_isClosure (lam μ : Rˣ) {n n' : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)} {f f' : ℤ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K)
    (hw' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) K)
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f)
    (hf' : Braid.BraidGroup.exponentSum n' (Braid.BraidGroup.mk n' (FreeGroup.mk w')) =
      Multiplicative.ofAdd f') :
    StableEquiv FramedGenerator.degree (framedDifferentialGen n' lam μ w')
        FramedGenerator.degree (framedDifferentialGen n (lam * μ ^ (f' - f)) μ w) ∧
      HomologyEquiv FramedGenerator.degree (framedDifferentialGen n' lam μ w')
        FramedGenerator.degree (framedDifferentialGen n (lam * μ ^ (f' - f)) μ w) := by
  have h := stableEquiv_framedKnotGen_of_isClosure lam μ hw hw' hf hf'
  have e := chainEquiv_framedDifferentialGen n (lam * μ ^ (f' - f)) μ w
  have e' := chainEquiv_framedDifferentialGen n' lam μ w'
  exact ⟨(e'.symm.stableEquiv.trans h).trans e.stableEquiv,
    (e'.symm.homologyEquiv.trans (homologyEquiv_framedKnotGen h (framedKnotGen_mem_homog n _ _ w)
      fun g hg => by cases g <;> simp_all [SmallGenerator.degree, framedKnotGen])).trans
        e.homologyEquiv⟩

end FurtherTheorems.FramedKnotDGA
