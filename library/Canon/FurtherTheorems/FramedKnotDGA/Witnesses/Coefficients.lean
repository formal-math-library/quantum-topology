/-
The framed knot DGA under a change of coefficients.
-/
import Canon.FurtherTheorems.FramedKnotDGA

/-!
# Change of coefficients in the framed knot DGA

## Main results

* `FurtherTheorems.FramedKnotDGA.extend_framedDifferential`: the differential commutes with the
  extension of the coefficients.
-/

noncomputable section

namespace FurtherTheorems.FramedKnotDGA

open FreeAlgebra KnotContact NgDGA

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The extension of the coefficients of a free algebra. -/
def extend (X : Type*) : FreeAlgebra R X →ₐ[R] FreeAlgebra S X :=
  FreeAlgebra.lift R (ι S)

@[simp]
theorem extend_ι {X : Type*} (x : X) : extend R S X (ι R x) = ι S x :=
  FreeAlgebra.lift_ι_apply _ _

@[simp]
theorem extend_algebraMap {X : Type*} (r : R) :
    extend R S X (algebraMap R _ r) = algebraMap S _ (algebraMap R S r) := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S]

@[simp]
theorem extend_cord {ι : Type*} [DecidableEq ι] (i j : ι) :
    extend R S _ (cord R i j) = cord S i j := by
  by_cases h : i = j <;> simp [cord, h]

variable {n : ℕ}

theorem extend_ngLetterAction (g : Fin (n - 1) × Bool) (x : CordAlgebra R (Fin n)) :
    extend R S _ (ngLetterAction R n g x) = ngLetterAction S n g (extend R S _ x) := by
  have h (k l i j : Fin n) :
      extend R S _ (ngCrossingImage R k l i j) = ngCrossingImage S k l i j := by
    simp only [ngCrossingImage]
    split_ifs <;> simp
  refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => ?_) :
    (extend R S _).comp (ngLetterAction R n g) =
      ((ngLetterAction S n g).restrictScalars R).comp (extend R S _)) x
  obtain ⟨k, _ | _⟩ := g <;> simp [ngLetterAction, h]

theorem extend_ngMatrices (w : List (Fin (n - 1) × Bool)) :
    (ngLeftMatrix R n w).map (extend R S _) = ngLeftMatrix S n w ∧
      (ngRightMatrix R n w).map (extend R S _) = ngRightMatrix S n w := by
  have hb : ∀ (k l : Fin n) (x y z v : CordAlgebra R (Fin n)),
      (blockMatrix k l x y z v).map (extend R S _) = blockMatrix k l (extend R S _ x)
        (extend R S _ y) (extend R S _ z) (extend R S _ v) := fun k l x y z v => by
    ext i j
    simp only [blockMatrix, Matrix.map_apply]
    split_ifs <;> simp
  have hg : ∀ g : Fin (n - 1) × Bool,
      (ngLetterLeft R n g).map (extend R S _) = ngLetterLeft S n g ∧
        (ngLetterRight R n g).map (extend R S _) = ngLetterRight S n g := by
    rintro ⟨k, _ | _⟩ <;> simp [ngLetterLeft, ngLetterRight, hb]
  have hm : ∀ (g : Fin (n - 1) × Bool) (M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n))),
      (M.map (ngLetterAction R n g)).map (extend R S _) =
        (M.map (extend R S _)).map (ngLetterAction S n g) := fun g M => by
    ext i j
    exact extend_ngLetterAction R S g _
  induction w with
  | nil => simp [ngLeftMatrix, ngRightMatrix, Matrix.map_one]
  | cons g w ih =>
    rw [ngLeftMatrix, ngRightMatrix, Matrix.map_mul, Matrix.map_mul, hm, hm, ih.1, ih.2, (hg g).1,
      (hg g).2]
    exact ⟨rfl, rfl⟩

/-- The values of the differential on the generators over the extended coefficients. -/
theorem extend_framedDifferentialGen (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    (g : FramedGenerator (Fin n)) :
    extend R S _ (framedDifferentialGen n lam μ w g) =
      framedDifferentialGen n (Units.map (algebraMap R S) lam) (Units.map (algebraMap R S) μ) w
        g := by
  set G := extend R S (FramedGenerator (Fin n)) with hG
  have hcord : ∀ x, G (ofFramedCord x) = ofFramedCord (extend R S _ x) := fun x =>
    AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun p => by simp [hG, ofFramedCord]) :
      G.comp ofFramedCord = (ofFramedCord.restrictScalars R).comp (extend R S _)) x
  have hcords : ∀ M : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)),
      (M.map ofFramedCord).map G = (M.map (extend R S _)).map ofFramedCord :=
    fun M => funext₂ fun i j => hcord _
  have hA : (triangleMatrix (μ : R) 1 (-1 - μ) fun p => ι R (FramedGenerator.a p)).map G =
      triangleMatrix ((Units.map (algebraMap R S : R →* S) μ : Sˣ) : S) 1
        (-1 - (Units.map (algebraMap R S : R →* S) μ : Sˣ)) fun p => ι S (FramedGenerator.a p) := by
    ext i j
    by_cases h : i = j
    · simp [triangleMatrix, h, hG, IsScalarTower.algebraMap_apply R S (FreeAlgebra S _)]
    · simp only [triangleMatrix, h, dif_neg, not_false_eq_true, Matrix.map_apply, map_smul]
      split_ifs <;> simp [hG, algebra_compatible_smul S]
  have hB : Matrix.map (fun i j => ι R (FramedGenerator.b i j)) G =
      fun i j => ι S (FramedGenerator.b i j) := funext₂ fun i j => extend_ι R S _
  have hC : Matrix.map (fun i j => ι R (FramedGenerator.c i j)) G =
      fun i j => ι S (FramedGenerator.c i j) := funext₂ fun i j => extend_ι R S _
  have hD : ∀ v : Rˣ, (Matrix.diagonal fun i : Fin n =>
      algebraMap R (FreeAlgebra R (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then v else 1 : Rˣ)).map G =
      Matrix.diagonal fun i : Fin n => algebraMap S (FreeAlgebra S (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then Units.map (algebraMap R S : R →* S) v else 1 : Sˣ) := fun v => by
    rw [Matrix.diagonal_map (map_zero G)]
    congr 1
    funext i
    rw [hG, extend_algebraMap]
    split_ifs <;> simp
  have hL : ((Matrix.diagonal fun i : Fin n =>
      algebraMap R (FreeAlgebra R (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then lam else 1 : Rˣ)) * (ngLeftMatrix R n w).map ofFramedCord).map G =
      (Matrix.diagonal fun i : Fin n => algebraMap S (FreeAlgebra S (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then Units.map (algebraMap R S : R →* S) lam else 1 : Sˣ)) *
          (ngLeftMatrix S n w).map ofFramedCord := by
    rw [Matrix.map_mul, hD, hcords, (extend_ngMatrices R S w).1]
  have hR : ((ngRightMatrix R n w).map ofFramedCord * (Matrix.diagonal fun i : Fin n =>
      algebraMap R (FreeAlgebra R (FramedGenerator (Fin n)))
        (if (i : ℕ) = 0 then lam⁻¹ else 1 : Rˣ))).map G =
      (ngRightMatrix S n w).map ofFramedCord * (Matrix.diagonal fun i : Fin n =>
        algebraMap S (FreeAlgebra S (FramedGenerator (Fin n)))
          (if (i : ℕ) = 0 then (Units.map (algebraMap R S : R →* S) lam)⁻¹ else 1 : Sˣ)) := by
    rw [Matrix.map_mul, hD, hcords, (extend_ngMatrices R S w).2, map_inv]
  have hmap : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (FramedGenerator (Fin n))),
      ((1 - M) * N).map G = (1 - M.map G) * N.map G ∧
        (N * (1 - M)).map G = N.map G * (1 - M.map G) := fun M N => by
    simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _),
      Matrix.map_one _ (map_zero _) (map_one _), and_self]
  cases g with
  | a p => exact map_zero G
  | b i j => exact congrFun₂ ((hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) hL hA)) i j
  | c i j => exact congrFun₂ ((hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) hR hA)) i j
  | d i j =>
    exact (map_sub G _ _).trans (congrFun₂ (congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M - N)
      ((hmap _ _).2.trans (congrArg₂ (fun M N => N * (1 - M)) hR hB))
      ((hmap _ _).1.trans (congrArg₂ (fun M N => (1 - M) * N) hL hC))) i j)
  | e i =>
    exact (map_add G _ _).trans (congrFun₂
      (congrArg₂ (fun M N : Matrix (Fin n) (Fin n) _ => M + N) hB
        (Matrix.map_mul.trans (congrArg₂ (fun M N => M * N) hL hC))) i i)

/-- **Change of coefficients**: the differential commutes with the extension of the coefficients. -/
theorem extend_framedDifferential (lam μ : Rˣ) (w : List (Fin (n - 1) × Bool))
    (x : FreeAlgebra R (FramedGenerator (Fin n))) :
    extend R S _ (framedDifferential n lam μ w x) =
      framedDifferential n (Units.map (algebraMap R S) lam) (Units.map (algebraMap R S) μ) w
        (extend R S _ x) := by
  have hp : ∀ y : FreeAlgebra R (FramedGenerator (Fin n)),
      extend R S _ (parity R FramedGenerator.degree y) =
        parity S FramedGenerator.degree (extend R S _ y) := fun y =>
    AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun g => by
      simp [algebra_compatible_smul S]) :
      (extend R S _).comp (parity R FramedGenerator.degree) =
        ((parity S FramedGenerator.degree).restrictScalars R).comp (extend R S _)) y
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [extend_algebraMap, framedDifferential, framedDifferential, signedDer_algebraMap,
      signedDer_algebraMap, map_zero]
  | grade1 g => simp [framedDifferential, extend_framedDifferentialGen]
  | mul a b ha hb =>
    simp only [framedDifferential] at ha hb ⊢
    simp only [signedDer_mul, map_add, map_mul, ha, hb, hp]
  | add a b ha hb => simp only [map_add, ha, hb]

end FurtherTheorems.FramedKnotDGA
