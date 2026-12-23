/-
Tests of Ng's framed knot differential graded algebra.
-/
import Canon.KnotContact.StableTameIsomorphism.Sanity
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.KnotContact.ReducibleAugmentation
import Canon.Lemmas.FurtherTheorems.FramedKnotDGA.BraidMatrices
import Canon.FurtherTheorems.FramedKnotDGA
import Canon.FurtherTheorems.FramedKnotDGA.Witnesses.Augmentation
import Canon.FurtherTheorems.FramedKnotDGA.Witnesses.Coefficients
import Canon.FurtherTheorems.FramedKnotDGA.Witnesses.Invariance
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Tests of the framed knot DGA

The printed values of the braid representation, of its matrices and of the differential, the laws
of the differential, the comparison with the later form of the algebra, and framed knot contact
homology of the unknot and of the left-handed trefoil.
-/

namespace FurtherTheorems.FramedKnotDGA

open FreeAlgebra KnotContact NgDGA FurtherTheory Checks.FramedKnot Checks.ModifiedKnotAlgebra

variable {R : Type*} [CommRing R]

/-- On `n` strands there are `n (n - 1)` generators of degree `0`, `2 n ^ 2` of degree `1`,
`n ^ 2 + n` of degree `2`, and no others. -/
theorem natCard_degree (n : ℕ) :
    Nat.card {g : FramedGenerator (Fin n) // g.degree = 0} = n * (n - 1) ∧
      Nat.card {g : FramedGenerator (Fin n) // g.degree = 1} = 2 * n ^ 2 ∧
      Nat.card {g : FramedGenerator (Fin n) // g.degree = 2} = n ^ 2 + n ∧
      ∀ g : FramedGenerator (Fin n), g.degree ≤ 2 := by
  have h : ∀ {X : Type} (f : X → FramedGenerator (Fin n)) (k : ℕ), Function.Injective f →
      (∀ g : FramedGenerator (Fin n), g.degree = k ↔ g ∈ Set.range f) →
      Nat.card {g : FramedGenerator (Fin n) // g.degree = k} = Nat.card X := fun f k hf hk => by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hk), Nat.card_congr (Equiv.ofInjective f hf)]
  refine ⟨?_, ?_, ?_, fun g => by cases g <;> simp [FramedGenerator.degree]⟩
  · rw [h FramedGenerator.a 0 (fun p q => by simp)
      fun g => by cases g <;> simp [FramedGenerator.degree],
      Nat.card_eq_fintype_card, card_pairs_ne, Fintype.card_fin]
  · rw [h (Sum.elim (fun p : Fin n × Fin n => .b p.1 p.2) fun p : Fin n × Fin n => .c p.1 p.2) 1
      (by rintro (p | p) (q | q) <;> simp [Prod.ext_iff])
      fun g => by cases g <;> simp [FramedGenerator.degree]]
    simp [sq, two_mul]
  · rw [h (Sum.elim (fun p : Fin n × Fin n => .d p.1 p.2) .e) 2
      (by rintro (p | p) (q | q) <;> simp [Prod.ext_iff])
      fun g => by cases g <;> simp [FramedGenerator.degree]]
    simp [sq]

/-- The framed knot DGA contains the algebra of the cords. -/
theorem injective_ofFramedCord {α : Type*} :
    Function.Injective (ofFramedCord : CordAlgebra R α → FreeAlgebra R (FramedGenerator α)) := by
  let f : FreeAlgebra R (FramedGenerator α) →ₐ[R] CordAlgebra R α := lift R fun
    | .a p => ι R p
    | _ => 0
  have h : f.comp ofFramedCord = AlgHom.id R _ := FreeAlgebra.hom_ext (funext fun p => by
    simp [f, ofFramedCord])
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

/-- The braid group acts on the cords by the printed values of the generators. The matrices `Φ^L`
and `Φ^R` of a braid are the coefficients of its action on the cords to and from one more strand. -/
theorem exists_representation (n : ℕ) :
    ∃ φ : Braid.BraidGroup (n + 1) →*
        (CordAlgebra R (Fin (n + 1)) →ₐ[R] CordAlgebra R (Fin (n + 1))),
      (∀ k : Fin n, let f := φ (Braid.BraidGroup.σ (n := n + 1) k)
        let a := cord R (ι := Fin (n + 1))
        let p := k.castSucc
        let q := k.succ
        f (a p q) = a q p ∧ f (a q p) = a p q ∧ ∀ i, i ≠ p → i ≠ q →
          f (a p i) = -a q i - a q p * a p i ∧ f (a i p) = -a i q - a i p * a p q ∧
          f (a q i) = a p i ∧ f (a i q) = a i p ∧ ∀ j, j ≠ p → j ≠ q → f (a i j) = a i j) ∧
      ∀ (w : List (Fin (n - 1) × Bool)) (i : Fin n),
        let f := φ (Braid.BraidGroup.inclSucc n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
        f (cord R i.castSucc (Fin.last n)) =
            ∑ j, cordEmb (ngLeftMatrix R n w i j) * cord R j.castSucc (Fin.last n) ∧
          f (cord R (Fin.last n) i.castSucc) =
            ∑ j, cord R (Fin.last n) j.castSucc * cordEmb (ngRightMatrix R n w j i) := by
  exact ⟨(AlgEquiv.toAlgHomHom R _).comp (framedRepresentation R (n + 1)),
    framedRepresentation_σ (n := n + 1), fun w i => ⟨(ngLeftMatrix_eq_iff w _).1 rfl i,
      (ngRightMatrix_eq_iff w _).1 rfl i⟩⟩

/-- The printed matrices `Φ^L` and `Φ^R` of the braid `σ₁³`. -/
theorem ngMatrices_trefoil :
    let a := cord R (ι := Fin 2)
    let w : List (Fin 1 × Bool) := [(0, true), (0, true), (0, true)]
    ngLeftMatrix R 2 w =
        !![2 * a 1 0 - a 1 0 * a 0 1 * a 1 0, 1 - a 1 0 * a 0 1; -1 + a 0 1 * a 1 0, a 0 1] ∧
      ngRightMatrix R 2 w =
        !![2 * a 0 1 - a 0 1 * a 1 0 * a 0 1, -1 + a 0 1 * a 1 0; 1 - a 1 0 * a 0 1, a 1 0] := by
  intro a w
  have h := braidConvention_ngMatrices_eq (R := R) (n := 2) w
  exact ⟨h.1.symm.trans BraidConvention.ngMatrices_trefoil.1,
    h.2.symm.trans BraidConvention.ngMatrices_trefoil.2⟩

/-- Values of the matrices of `σ₂ σ₁`, the cords `a i j` going to `2` for `i < j` and to `3` for
`i > j`. -/
theorem ngMatrices_int :
    let ε : CordAlgebra ℤ (Fin 3) →ₐ[ℤ] ℤ :=
      FreeAlgebra.lift ℤ fun p => if p.1.1 < p.1.2 then 2 else 3
    let w : List (Fin 2 × Bool) := [(1, true), (0, true)]
    (ngLeftMatrix ℤ 3 w).map ε = !![12, 3, 1; 1, 0, 0; 0, 1, 0] ∧
      (ngRightMatrix ℤ 3 w).map ε = !![6, 1, 0; 2, 0, 1; 1, 0, 0] := by
  intro ε w
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ε, w, ngLeftMatrix, ngRightMatrix, ngLetterLeft, ngLetterRight, ngLetterAction,
      ngCrossingImage, blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_three,
      cord]

/-- The matrices of a letter followed by its inverse. -/
theorem ngMatrices_inverse {n : ℕ} (k : Fin (n - 1)) (b : Bool) :
    ngLeftMatrix R n [(k, b), (k, !b)] = 1 ∧ ngRightMatrix R n [(k, b), (k, !b)] = 1 := by
  have h : Braid.BraidGroup.mk n (FreeGroup.mk [(k, b), (k, !b)]) =
      Braid.BraidGroup.mk n (FreeGroup.mk []) :=
    congrArg _ (Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := [])))
  obtain ⟨-, h₁, h₂⟩ := BraidConvention.ngMatrices_eq_of_mk_eq (R := R) h
  rw [(braidConvention_ngMatrices_eq _).1, (braidConvention_ngMatrices_eq _).1] at h₁
  rw [(braidConvention_ngMatrices_eq _).2, (braidConvention_ngMatrices_eq _).2] at h₂
  exact ⟨h₁, h₂⟩

variable (lam μ : Rˣ) {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The signed Leibniz rule. -/
theorem framedDifferential_leibniz (g : FramedGenerator (Fin n))
    (x : FreeAlgebra R (FramedGenerator (Fin n))) :
    framedDifferential n lam μ w (ι R g * x) =
      framedDifferential n lam μ w (ι R g) * x +
        (-1 : R) ^ g.degree • (ι R g * framedDifferential n lam μ w x) := by
  rw [framedDifferential, signedDer_mul_of_mem (ι_mem_homog _ g), add_comm]

/-- The differential lowers the degree by one; it vanishes in degree zero. -/
theorem framedDifferential_mem_homog (k : ℕ) (x : FreeAlgebra R (FramedGenerator (Fin n)))
    (hx : x ∈ homog R FramedGenerator.degree k) :
    framedDifferential n lam μ w x ∈ homog R FramedGenerator.degree (k - 1) ∧
      (k = 0 → framedDifferential n lam μ w x = 0) := by
  have h0 : ∀ g : FramedGenerator (Fin n), g.degree = 0 → framedDifferentialGen n lam μ w g = 0 :=
    fun g hg => by cases g <;> first | rfl | cases hg
  refine ⟨signedDer_mem_homog (fun g => ?_) h0 hx, fun hk =>
    signedDer_eq_zero_of_mem_homog_zero h0 (hk ▸ hx)⟩
  · obtain ⟨g, rfl⟩ := (smallGeneratorEquiv _).surjective g
    rw [framedDifferentialGen_smallGeneratorEquiv]
    have h := rename_mem_homog (deg' := FramedGenerator.degree) (f := smallGeneratorEquiv (Fin n))
      (fun g => by cases g <;> rfl) (Checks.FramedKnot.framedKnotGen_mem_homog n lam μ w g)
    cases g <;> exact h

/-- The differential squares to zero. -/
theorem framedDifferential_framedDifferential (x : FreeAlgebra R (FramedGenerator (Fin n))) :
    framedDifferential n lam μ w (framedDifferential n lam μ w x) = 0 := by
  let u : Twist R (Fin n) := ⟨BraidConvention.oldAction R n w, BraidConvention.ngLeftMatrix R n w,
    BraidConvention.ngRightMatrix R n w⟩
  have hu : u.IsValid (framedWeight n μ) := by
    have hA : (framedWeight n μ).mA = fun i j => if i = j then algebraMap R _ (-μ - 1) else
        (if i < j then (μ : R) else 1) • cord R i j := by
      ext i j
      by_cases h : i = j
      · simp [Weight.mA, weighted, h, framedWeight, -map_sub, show -(μ : R) - 1 = -1 - μ by ring]
      · simp [Weight.mA, weighted, h, framedWeight, cord]
    have hH : (framedWeight n μ).mH = 0 := by
      ext i j
      by_cases h : i = j <;> simp [Weight.mH, weighted, h, framedWeight]
    exact ⟨by rw [hA]; exact BraidConvention.map_oldAction_eq w (μ : R) 1, by simp [hH]⟩
  have hv := hu.mul (scaleTwist_isValid (framedWeight n μ)
    fun i : Fin n => if (i : ℕ) = 0 then lam else 1)
  set v := u * scaleTwist fun i : Fin n => if (i : ℕ) = 0 then lam else 1 with hv'
  have hL : (framedTwist n lam w).L = v.L := by
    ext i j
    rw [hv', Twist.mul_L, scaleTwist, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul]
    simp only [AlgHom.commutes, ← Algebra.smul_def]
    rfl
  have hR : (framedTwist n lam w).R' = v.R' := by
    ext i j
    rw [hv', Twist.mul_R', scaleTwist, Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal]
    simp only [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
  have hg : framedKnotGen n lam μ w = smallGen (framedWeight n μ) v := by
    rw [framedKnotGen_eq_smallGen]
    funext g
    cases g <;> simp only [smallGen, hL, hR]
  have he := fun y => signedDer_rename (deg := SmallGenerator.degree)
    (deg' := FramedGenerator.degree) (f := smallGeneratorEquiv (Fin n))
    (fun g => by cases g <;> rfl) (framedDifferentialGen_smallGeneratorEquiv n lam μ w) y
  obtain ⟨y, rfl⟩ : ∃ y, rename R (smallGeneratorEquiv (Fin n)) y = x :=
    ⟨rename R (smallGeneratorEquiv (Fin n)).symm x, by simp⟩
  rw [framedDifferential, he, he, signedDer_signedDer (parity_of_lowers
    (framedKnotGen_mem_homog n lam μ w) fun g hg => ?_) (fun g => ?_), map_zero]
  · cases g <;> first | rfl | cases hg
  · rw [hg]
    exact signedDer_smallGen hv g

/-- The differential depends on the braid of the word only. -/
theorem framedDifferential_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    framedDifferential n lam μ w = framedDifferential n lam μ w' := by
  obtain ⟨-, h₁, h₂⟩ := BraidConvention.ngMatrices_eq_of_mk_eq (R := R) h
  rw [(braidConvention_ngMatrices_eq w).1, (braidConvention_ngMatrices_eq w').1] at h₁
  rw [(braidConvention_ngMatrices_eq w).2, (braidConvention_ngMatrices_eq w').2] at h₂
  rw [framedDifferential, framedDifferential, framedDifferentialGen, framedDifferentialGen, h₁, h₂]

/-- The differential of the trivial braid on one strand. -/
theorem framedDifferential_unknot :
    let D := framedDifferential 1 lam μ []
    let b := ι R (FramedGenerator.b (0 : Fin 1) 0)
    let c := ι R (FramedGenerator.c (0 : Fin 1) 0)
    D b = algebraMap R _ ((lam - 1) * (μ + 1)) ∧
      D c = algebraMap R _ ((μ + 1) * ((lam⁻¹ : Rˣ) - 1)) ∧
      D (ι R (.d 0 0)) = (1 - (lam⁻¹ : Rˣ) : R) • b + (lam - 1 : R) • c ∧
      D (ι R (.e 0)) = b + (lam : R) • c := by
  intro D b c
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [D, b, c, framedDifferential, signedDer_ι, framedDifferentialGen]
  · simp [ngLeftMatrix, triangleMatrix, Matrix.mul_apply]
    noncomm_ring
  · simp [ngRightMatrix, triangleMatrix, Matrix.mul_apply]
    noncomm_ring
  · erw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp [ngLeftMatrix, ngRightMatrix, Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul]
    module
  · erw [Matrix.add_apply, Matrix.mul_apply]
    simp [ngLeftMatrix, Algebra.smul_def]

/-- The printed values of the differential on the generators `b` and `c` for `σ₁³`. (The last of
them is printed with one `a₂₁` too many.) -/
theorem framedDifferential_trefoil :
    let D := framedDifferential (R := R) 2 lam μ [(0, true), (0, true), (0, true)]
    let x := ι R (FramedGenerator.a (⟨(0, 1), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    let y := ι R (FramedGenerator.a (⟨(1, 0), by decide⟩ : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}))
    D (ι R (.b 0 0)) = (-1 - μ : R) • 1 + (lam * (1 + 2 * μ) : R) • y -
        (lam * μ : R) • (y * x * y) ∧
      D (ι R (.b 0 1)) = (lam + lam * μ : R) • 1 + (μ : R) • x - (lam * (1 + 3 * μ) : R) • (y * x) +
        (lam * μ : R) • (y * x * y * x) ∧
      D (ι R (.b 1 0)) = (-1 - μ : R) • 1 + y + (μ : R) • (x * y) ∧
      D (ι R (.b 1 1)) = (-1 - μ : R) • 1 + (1 + 2 * μ : R) • x - (μ : R) • (x * y * x) ∧
      D (ι R (.c 0 0)) = ((lam⁻¹ : Rˣ) : R) •
        ((-lam - lam * μ : R) • 1 + (2 + μ : R) • x - x * y * x) ∧
      D (ι R (.c 0 1)) = (-1 - μ : R) • 1 + (μ : R) • x + x * y ∧
      D (ι R (.c 1 0)) = ((lam⁻¹ : Rˣ) : R) •
        ((1 + μ : R) • 1 + (lam : R) • y - (3 + μ : R) • (y * x) + y * x * y * x) ∧
      D (ι R (.c 1 1)) = (-1 - μ : R) • 1 + (2 + μ : R) • y - y * x * y := by
  intro D x y
  have h := ngMatrices_trefoil (R := R)
  have hl : (lam : R) * (lam⁻¹ : Rˣ) = 1 := lam.mul_inv
  simp only at h
  have hx : ofFramedCord (cord R 0 1) = x := by simp [ofFramedCord, cord, x]
  have hy : ofFramedCord (cord R 1 0) = y := by simp [ofFramedCord, cord, y]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [D, framedDifferential, signedDer_ι, framedDifferentialGen, h.1, h.2] <;>
    simp [Matrix.mul_apply, triangleMatrix, hx, hy, Fin.sum_univ_two, two_mul,
      Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc] <;>
    match_scalars <;>
    first | ring1 | linear_combination (1 + (μ : R)) * hl | linear_combination -hl

/-- Values of the differential for `σ₁` at `λ = 3` and `μ = 2`. -/
theorem framedDifferential_rat :
    let D := framedDifferential (R := ℚ) 2 (Units.mk0 3 (by norm_num)) (Units.mk0 2 (by norm_num))
      [(0, true)]
    let ε : FreeAlgebra ℚ (FramedGenerator (Fin 2)) →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun
      | .a p => if p.1.1 = 0 then 3 else 7
      | .b i j => !![1, 3; 2, 9] i j
      | .c i j => !![4, 5; 6, 8] i j
      | _ => 0
    Matrix.of (fun i j => ε (D (ι ℚ (.b i j)))) = !![-45, 123; 10, -9] ∧
      Matrix.of (fun i j => ε (D (ι ℚ (.c i j)))) = !![-4, 9; 13, -10] ∧
      Matrix.of (fun i j => ε (D (ι ℚ (.d i j)))) = !![-103, -132; 5, 4] ∧
      ε (D (ι ℚ (.e 0))) = -101 ∧ ε (D (ι ℚ (.e 1))) = 14 := by
  intro D ε
  have hD : ∀ g, D (ι ℚ g) = framedDifferentialGen 2 _ _ [(0, true)] g := fun g => signedDer_ι _ _ g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hD, framedDifferentialGen, ε, ngLeftMatrix, ngLetterLeft, blockMatrix, letterFst,
        letterSnd, Matrix.mul_apply, Fin.sum_univ_two, cord, triangleMatrix, ofFramedCord] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hD, framedDifferentialGen, ε, ngRightMatrix, ngLetterRight, blockMatrix, letterFst,
        letterSnd, Matrix.mul_apply, Fin.sum_univ_two, cord, triangleMatrix, ofFramedCord] <;>
      norm_num
  · ext i j
    rw [Matrix.of_apply, hD, framedDifferentialGen]
    simp only
    erw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [ε, ngLeftMatrix, ngRightMatrix, ngLetterLeft, ngLetterRight, blockMatrix, letterFst,
        letterSnd, Fin.sum_univ_two, cord, ofFramedCord] <;>
      norm_num
  all_goals
    rw [hD, framedDifferentialGen]
    simp only
    erw [Matrix.add_apply, Matrix.mul_apply]
    simp [ε, ngLeftMatrix, ngLetterLeft, blockMatrix, letterFst, letterSnd, Fin.sum_univ_two, cord,
      ofFramedCord]
    norm_num

/-- Ng's coefficients are `ℤ[λ^±1, μ^±1]`. Over other coefficients the differential is his, extended
by the homomorphism that sends `λ` and `μ` to the given units. -/
theorem exists_ringHom_laurent :
    let A := AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)
    let t : Fin 2 → Aˣ := fun i => Units.map (AddMonoidAlgebra.of ℤ (Fin 2 →₀ ℤ))
      (toUnits (Multiplicative.ofAdd (Finsupp.single i 1)))
    ∃ G : FreeAlgebra A (FramedGenerator (Fin n)) →+* FreeAlgebra R (FramedGenerator (Fin n)),
      (∀ g, G (ι A g) = ι R g) ∧ G (algebraMap A _ (t 0)) = algebraMap R _ lam ∧
        G (algebraMap A _ (t 1)) = algebraMap R _ μ ∧
        ∀ x, G (framedDifferential n (t 0) (t 1) w x) = framedDifferential n lam μ w (G x) := by
  intro A t
  let φ : Multiplicative (Fin 2 →₀ ℤ) →* R :=
    { toFun := fun p => ((lam ^ p.toAdd 0 * μ ^ p.toAdd 1 : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun p q => by simp [zpow_add]; ring }
  let f : A →+* R := (AddMonoidAlgebra.lift ℤ R (Fin 2 →₀ ℤ) φ).toRingHom
  let _ : Algebra A R := f.toAlgebra
  have h : ∀ i, algebraMap A R (t i) = φ (Multiplicative.ofAdd (Finsupp.single i 1)) := fun i => by
    change AddMonoidAlgebra.lift ℤ R (Fin 2 →₀ ℤ) φ (AddMonoidAlgebra.of _ _ _) = _
    rw [AddMonoidAlgebra.lift_of]
    rfl
  have h0 : Units.map (algebraMap A R) (t 0) = lam := Units.ext ((h 0).trans (by simp [φ]))
  have h1 : Units.map (algebraMap A R) (t 1) = μ := Units.ext ((h 1).trans (by simp [φ]))
  refine ⟨(extend A R _).toRingHom, extend_ι A R, ?_, ?_, fun x => ?_⟩
  · exact (extend_algebraMap A R _).trans (congrArg _ (congrArg Units.val h0))
  · exact (extend_algebraMap A R _).trans (congrArg _ (congrArg Units.val h1))
  · have h := extend_framedDifferential A R (t 0) (t 1) w x
    rw [h0, h1] at h
    exact h

/-- For a braid that closes to a knot, with the exponent sum `f`, the framed knot DGA is stable tame
isomorphic to the algebra of `KnotContact.differential` with `λ μ ^ f`, `-μ⁻¹`, `1`, `1` for `λ`,
`μ`, `U`, `V`. -/
theorem isStableTameIsomorphic_differential (h : IsKnotWord n w) {f : ℤ}
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f) :
    IsStableTameIsomorphic FramedGenerator.degree (fun g => framedDifferential n lam μ w (ι R g))
      Generator.degree fun g => differential n (lam * μ ^ f) (-μ⁻¹) 1 1 w (ι R g) := by
  simp only [framedDifferential, differential, signedDer_ι]
  exact (stableEquiv_differentialGen_of_isKnotWord lam μ h hf).isStableTameIsomorphic

/-- The distinguished augmentation: for a braid that closes to a knot, with the exponent sum `f`, an
algebra map vanishes in positive degrees and on all boundaries at `λ = μ ^ (-f)`. -/
theorem exists_augmentation {n : ℕ} {w : List (Fin (n - 1) × Bool)} (h : IsKnotWord n w) {f : ℤ}
    (hf : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Multiplicative.ofAdd f) (μ : ℂˣ) :
    ∃ ε : FreeAlgebra ℂ (FramedGenerator (Fin n)) →ₐ[ℂ] ℂ,
      (∀ g : FramedGenerator (Fin n), g.degree ≠ 0 → ε (ι ℂ g) = 0) ∧
        ∀ x, ε (framedDifferential n (μ ^ (-f)) μ w x) = 0 := by
  obtain ⟨-, lam, m, U, V, hp, ε', -, hε'⟩ := (mem_augmentationSet_iff w _).2
    ⟨h, 1, -μ⁻¹, 1, 1, rfl, isAugmentablePoint_reducible (-μ⁻¹) h⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : 1 = lam ∧ -μ⁻¹ = m ∧ 1 = U ∧ 1 = V := by
    simp only [Matrix.vecCons_inj, Units.val_inj] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hs := stableEquiv_differentialGen_of_isKnotWord (μ ^ (-f)) μ h hf
  rw [← zpow_add, neg_add_cancel, zpow_zero] at hs
  have hd : ∀ g : FramedGenerator (Fin n), framedDifferentialGen n (μ ^ (-f)) μ w g ∈
      homog ℂ FramedGenerator.degree (g.degree - 1) ∧
        (g.degree = 0 → framedDifferentialGen n (μ ^ (-f)) μ w g = 0) := fun g => by
    have := framedDifferential_mem_homog (μ ^ (-f)) μ w _ _ (ι_mem_homog _ g)
    rwa [framedDifferential, signedDer_ι] at this
  obtain ⟨φ, -⟩ := hs.isStableTameIsomorphic.homologyEquiv (fun g => (hd g).1) (fun g => (hd g).2)
    (fun g => by simpa only [differential, signedDer_ι] using differential_lowers 1 _ 1 1 w g)
    (fun g hg => by cases g <;> first | rfl | cases hg)
  exact exists_augmentation_of_homologyEquiv (fun g => (hd g).1) (fun g => (hd g).2) φ hε'

/-- Framed knot contact homology of the unknot in degree `0`: the coefficients modulo
`(λ - 1) (μ + 1)`. -/
theorem homologyDegree_unknot :
    let d := fun g => framedDifferential 1 lam μ [] (ι R g)
    ∃ e : (R ⧸ Ideal.span {((lam : R) - 1) * (μ + 1)}) ≃ₗ[R]
        homologyDegree FramedGenerator.degree d 0,
      ∀ r, (e (Ideal.Quotient.mk _ r) : Homology FramedGenerator.degree d) = algebraMap R _ r := by
  intro d
  have hd : d = framedDifferentialGen 1 lam μ [] := funext fun g => signedDer_ι _ _ g
  rw [hd]
  obtain ⟨e, he⟩ := homologyDegree_framedUnknot lam μ
  obtain ⟨φ, hφ⟩ := (chainEquiv_framedDifferentialGen 1 lam μ []).homologyEquiv
  exact ⟨e.trans ((φ.toLinearEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ (hφ 0))), fun r =>
    (congrArg φ (he r)).trans (φ.commutes r)⟩

open Polynomial in
/-- Framed knot contact homology of the left-handed trefoil in degree `0`, printed as the
polynomials in `x` modulo `(x - 1) (μ² x + μ + 1)` and `λ μ² x - μ³ x - λ μ² + λ`. -/
theorem homologyDegree_trefoil :
    let x : R[X] := Polynomial.X
    let l : R[X] := C (lam : R)
    let m : R[X] := C (μ : R)
    let J := Ideal.span {(x - 1) * (m ^ 2 * x + m + 1), l * m ^ 2 * x - m ^ 3 * x - l * m ^ 2 + l}
    let d := fun g =>
      framedDifferential 2 (lam * μ ^ (-3 : ℤ)) μ [(0, true), (0, true), (0, true)] (ι R g)
    ∃ f : (R[X] ⧸ J) →ₐ[R] Homology FramedGenerator.degree d, Function.Injective f ∧
      LinearMap.range f.toLinearMap = homologyDegree FramedGenerator.degree d 0 := by
  intro x l m J d
  have hd : d = framedDifferentialGen 2 (lam * (μ ^ 3)⁻¹) μ [(0, true), (0, true), (0, true)] :=
    funext fun g => signedDer_ι _ _ g
  rw [hd]
  obtain ⟨f, hf, hr⟩ := homologyDegree_framedTrefoil lam μ
  obtain ⟨φ, hφ⟩ := (chainEquiv_framedDifferentialGen 2 (lam * (μ ^ 3)⁻¹) μ
    [(0, true), (0, true), (0, true)]).homologyEquiv
  refine ⟨φ.toAlgHom.comp f, φ.injective.comp hf, ?_⟩
  rw [← hφ 0, ← hr, ← LinearMap.range_comp]
  rfl

/-- The trivial braid on one strand and `σ₁` both close to the unknot, with different framings. At
`λ = 1` and `μ = 2` their framed knot DGAs are not stable tame isomorphic. -/
theorem not_isStableTameIsomorphic_framing :
    let μ : ℚˣ := Units.mk0 2 (by norm_num)
    ¬ IsStableTameIsomorphic FramedGenerator.degree
      (fun g => framedDifferential 1 1 μ [] (ι ℚ g)) FramedGenerator.degree
      (fun g => framedDifferential 2 1 μ [(0, true)] (ι ℚ g)) := by
  intro μ h
  have hd : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)) (g : FramedGenerator (Fin n)),
      framedDifferential n 1 μ w (ι ℚ g) ∈ homog ℚ FramedGenerator.degree (g.degree - 1) ∧
        (g.degree = 0 → framedDifferential n 1 μ w (ι ℚ g) = 0) := fun w g =>
    framedDifferential_mem_homog 1 μ w _ _ (ι_mem_homog _ g)
  obtain ⟨φ, -⟩ := h.homologyEquiv (fun g => (hd _ g).1) (fun g => (hd _ g).2)
    (fun g => (hd _ g).1) fun g => (hd _ g).2
  obtain ⟨e, he⟩ := homologyDegree_unknot (1 : ℚˣ) μ
  have h1 : (1 : Homology FramedGenerator.degree
      fun g => framedDifferential 2 1 μ [(0, true)] (ι ℚ g)) = 0 := by
    refine (map_one _).symm.trans (homology_mk_eq_zero_of_boundary _ _ 1
      ((1 / 3 : ℚ) • (ι ℚ (.b 0 0) + (2 : ℚ) • ι ℚ (.b 1 0))) ?_)
    simp only [map_smul, map_add, signedDer_ι, framedDifferential, framedDifferentialGen]
    simp [ngLeftMatrix, ngLetterLeft, blockMatrix, letterFst, letterSnd, Matrix.mul_apply,
      Fin.sum_univ_two, cord, triangleMatrix, ofFramedCord, μ, Algebra.algebraMap_eq_smul_one]
    module
  have h2 := congrArg φ.symm h1
  rw [map_one, map_zero] at h2
  have h3 : e (Ideal.Quotient.mk _ 1) = 0 := Subtype.ext ((he 1).trans ((map_one _).trans h2))
  rw [LinearEquiv.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem] at h3
  simp at h3

end FurtherTheorems.FramedKnotDGA
