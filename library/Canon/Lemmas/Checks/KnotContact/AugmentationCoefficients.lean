/-
The augmentation variety by augmentations of the DGA with its variables in the coefficients.
-/
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Abelian
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Chain

/-!
# The augmentation variety over the coefficient ring of the DGA

The DGA of a link with `r` components has the coefficient ring
`ℤ[λ₁^±¹, μ₁^±¹, …, λ_r^±¹, μ_r^±¹, Q^±¹]`, and an augmentation to `ℂ` gives values to the variables
as well. The set `KnotContact.augmentationSet` is defined by the DGA over `ℂ` with values of the
variables; both ways give the same points.

## Main results

* `Checks.AugmentationCoefficients.mem_augmentationSet_iff_exists_ringHom`: the points are the
  values of the variables under the augmentations of the DGA over the coefficient ring.
* `Checks.AugmentationCoefficients.mem_augmentationSet_iff_exists_root`: they are the values for
  which the images under `∂` of the generators of degree one have a common root in the cords.
-/

noncomputable section

namespace Checks.AugmentationCoefficients

open KnotContact FurtherTheory.LinkAugmentation

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}

/-- The map out of `Ã⁰_n` that gives the cords and the meridians values in a further ring. -/
abbrev eval (R : Type*) [CommRing R] [Algebra R T] (μ : Fin n → Tˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → T) : HomologyCordAlgebra R n →ₐ[R] T :=
  homologyLift a μ fun _ _ => mul_comm _ _

variable (R) in
/-- The values of the cords do not depend on the coefficient ring. -/
theorem eval_cord (μ : Fin n → Tˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → T) (i j : Fin n) :
    eval R μ a (homologyCord R i j) = values μ a (homologyCord T i j) := by
  by_cases h : i = j
  · simp [h]
  · rw [homologyLift_cord _ _ _ h, homologyLift_cord _ _ _ h]

variable (R) in
/-- A letter of a braid word changes the values of the cords and meridians in one way over every
coefficient ring. -/
theorem eval_comp_letter (μ : Fin n → Tˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → T)
    (g : Fin (n - 1) × Bool) :
    (eval R μ a).comp (homologyLetterAction R n g) =
      eval R (μ ∘ Equiv.swap (letterFst g.1) (letterSnd g.1)) fun q =>
        values μ a (homologyLetterAction T n g (homologyCord T q.1.1 q.1.2)) := by
  refine homologyHom_ext (fun i j hij => ?_) fun i => ?_
  · rw [homologyLift_cord _ _ _ hij, AlgHom.comp_apply, homologyLetterAction, homologyLetterAction,
      homologyLift_cord _ _ _ hij, homologyLift_cord _ _ _ hij]
    obtain ⟨k, b⟩ := g
    cases b <;>
      simp only [homologyCrossingImage, homologyInverseCrossingImage, apply_ite (eval R μ a),
        apply_ite (values μ a), map_neg, map_sub, map_mul, eval_cord R, homologyLift_meridian,
        homologyLift_meridian_inv, if_true, if_false, Bool.false_eq_true]
  · simp [homologyLetterAction]

variable (R) in
/-- The matrices of a letter do not depend on the coefficient ring. -/
theorem map_letter (μ : Fin n → Tˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → T)
    (g : Fin (n - 1) × Bool) :
    (homologyLetterLeft R n g).map (eval R μ a) = (homologyLetterLeft T n g).map (values μ a) ∧
      (homologyLetterRight R n g).map (eval R μ a) =
        (homologyLetterRight T n g).map (values μ a) := by
  obtain ⟨k, b⟩ := g
  cases b <;> constructor <;>
    simp only [homologyLetterLeft, homologyLetterRight, blockMatrix_map (map_zero _) (map_one _),
      map_neg, map_mul, map_zero, map_one, eval_cord R, homologyLift_meridian,
      homologyLift_meridian_inv]

variable (R) in
/-- The action and the matrices of a braid word do not depend on the coefficient ring. -/
theorem eval_word (w : List (Fin (n - 1) × Bool)) (μ : Fin n → Tˣ)
    (a : {q : Fin n × Fin n // q.1 ≠ q.2} → T) :
    (∀ i j, eval R μ a (homologyBraidAction R n w (homologyCord R i j)) =
        values μ a (homologyBraidAction T n w (homologyCord T i j))) ∧
      (homologyLeftMatrix R n w).map (eval R μ a) = (homologyLeftMatrix T n w).map (values μ a) ∧
      (homologyRightMatrix R n w).map (eval R μ a) =
        (homologyRightMatrix T n w).map (values μ a) := by
  induction w generalizing μ a with
  | nil => exact ⟨fun i j => eval_cord R μ a i j, by simp [homologyLeftMatrix],
      by simp [homologyRightMatrix]⟩
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (μ ∘ Equiv.swap (letterFst g.1) (letterSnd g.1)) fun q =>
      values μ a (homologyLetterAction T n g (homologyCord T q.1.1 q.1.2))
    rw [← eval_comp_letter R, values, ← eval, ← eval_comp_letter T] at h₁ h₂ h₃
    refine ⟨h₁, ?_, ?_⟩
    · rw [homologyLeftMatrix, homologyLeftMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
        Matrix.map_map, (map_letter R μ a g).1]
      exact congrArg (· * _) h₂
    · rw [homologyRightMatrix, homologyRightMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
        Matrix.map_map, (map_letter R μ a g).2]
      exact congrArg (_ * ·) h₃

variable (T) in
/-- The image of a unit of the coefficients. -/
abbrev image : Rˣ →* Tˣ := Units.map (algebraMap R T : R →* T)

/-- The diagonal of `Λ` over a further ring. -/
theorem linkLongitude_image (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ)
    (i : Fin n) :
    linkLongitude w (image T ∘ lam) (image T ∘ μ) (image T Q) i =
      image T (linkLongitude w lam μ Q i) := by
  simp only [linkLongitude, apply_ite (image T), map_mul, map_zpow, map_one, Function.comp_apply]

/-- **The differential over other coefficients.** Two maps to a commutative ring, one from the DGA
over `R` and one from that over `T`, which agree on the generators agree on the values of the
differential on them. -/
theorem map_linkDifferentialGen (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ)
    {ε : FreeAlgebra R (Generator (Fin n)) →ₐ[R] T} {ε' : FreeAlgebra T (Generator (Fin n)) →ₐ[T] T}
    (h : ∀ g, ε (FreeAlgebra.ι R g) = ε' (FreeAlgebra.ι T g)) (g : Generator (Fin n)) :
    ε (linkDifferentialGen n w lam μ Q g) =
      ε' (linkDifferentialGen n w (image T ∘ lam) (image T ∘ μ) (image T Q) g) := by
  set m := μ ∘ firstStrand w with hm
  set a : {q : Fin n × Fin n // q.1 ≠ q.2} → T := fun q => ε' (FreeAlgebra.ι T (.a q)) with ha
  have hχ : ε.comp (ofLinkCord m) = eval R (image T ∘ m) a :=
    homologyHom_ext (fun i j hij => by simp [ofLinkCord, homologyLift_cord _ _ _ hij, h, ha])
      fun i => by simp [ofLinkCord]
  have hχ' := comp_ofLinkCord (image T ∘ m) ε'
  obtain ⟨hφ, hL, hR⟩ := eval_word R w (image T ∘ m) a
  have hlink : ∀ (x : R) (x' : T) (d : Fin n → R) (d' : Fin n → T)
      (v : {p : Fin n × Fin n // p.1 ≠ p.2} → Generator (Fin n)),
      algebraMap R T x = x' → (∀ i, algebraMap R T (d i) = d' i) →
        (linkMatrix x m d fun p => FreeAlgebra.ι R (v p)).map ε =
          (linkMatrix x' (image T ∘ m) d' fun p => FreeAlgebra.ι T (v p)).map ε' := by
    rintro x _ d d' v rfl hd
    ext i j
    by_cases hij : i = j
    · simp [linkMatrix, hij, hd]
    · by_cases hlt : i < j <;> simp [linkMatrix, hij, hlt, h, Algebra.smul_def]
  have hA : (matA m).map ε = (matA (image T ∘ m)).map ε' :=
    hlink _ _ _ _ _ (map_one _) fun i => by simp
  have hA' : (matA' m Q).map ε = (matA' (image T ∘ m) (image T Q)).map ε' :=
    hlink _ _ _ _ _ rfl fun i => by simp
  have hB : (matB m).map ε = (matB (image T ∘ m)).map ε' :=
    hlink _ _ _ _ _ (map_one _) fun i => map_zero _
  have hB' : (matB' m Q).map ε = (matB' (image T ∘ m) (image T Q)).map ε' :=
    hlink _ _ _ _ _ rfl fun i => map_zero _
  have hC : (matC R n).map ε = (matC T n).map ε' := by
    ext i j
    exact h (.c i j)
  have hD : (matD R n).map ε = (matD T n).map ε' := by
    ext i j
    exact h (.d i j)
  have hl := linkLongitude_image (T := T) w lam μ Q
  have hΛ : (matΛ w lam μ Q).map ε =
      (matΛ w (image T ∘ lam) (image T ∘ μ) (image T Q)).map ε' := by
    rw [matΛ, matΛ, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    exact congrArg _ (funext fun i => by simp [hl])
  have hΛ' : (matΛ' w lam μ Q).map ε =
      (matΛ' w (image T ∘ lam) (image T ∘ μ) (image T Q)).map ε' := by
    rw [matΛ', matΛ', Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    exact congrArg _ (funext fun i => by simp [hl])
  have hΦ : ((homologyLeftMatrix R n w).map (ofLinkCord m)).map ε =
      ((homologyLeftMatrix T n w).map (ofLinkCord (image T ∘ m))).map ε' := by
    rw [Matrix.map_map, Matrix.map_map, ← AlgHom.coe_comp, ← AlgHom.coe_comp, hχ, hχ', hL]
  have hΦ' : ((homologyRightMatrix R n w).map (ofLinkCord m)).map ε =
      ((homologyRightMatrix T n w).map (ofLinkCord (image T ∘ m))).map ε' := by
    rw [Matrix.map_map, Matrix.map_map, ← AlgHom.coe_comp, ← AlgHom.coe_comp, hχ, hχ', hR]
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))),
      (M - N).map ε = M.map ε - N.map ε := fun M N => Matrix.map_sub _ (map_sub _) M N
  have hsub' : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra T (Generator (Fin n))),
      (M - N).map ε' = M.map ε' - N.map ε' := fun M N => Matrix.map_sub _ (map_sub _) M N
  have key := linkDifferentialGen_matrix w lam μ Q hm.symm
  have key' := linkDifferentialGen_matrix (m := image T ∘ m) w (image T ∘ lam) (image T ∘ μ)
    (image T Q) rfl
  cases g with
  | a p => simp [linkDifferentialGen]
  | b p =>
    have h₁ := hφ p.1.1 p.1.2
    rw [← hχ, ← hχ'] at h₁
    simp only [AlgHom.comp_apply] at h₁
    have h₂ : (image T ∘ μ) ∘ firstStrand w = image T ∘ m := rfl
    simp [linkDifferentialGen, ← hm, h₂, h, h₁, hl, Algebra.smul_def]
  | c i j =>
    rw [(key i j).1, (key' i j).1]
    refine congrFun (congrFun (?_ : Matrix.map _ ε = Matrix.map _ ε') i) j
    rw [hsub, hsub', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hA', hΛ, hΦ,
      hA]
  | d i j =>
    rw [(key i j).2.1, (key' i j).2.1]
    refine congrFun (congrFun (?_ : Matrix.map _ ε = Matrix.map _ ε') i) j
    rw [hsub, hsub', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hA', hΛ', hΦ',
      hA]
  | e i j =>
    rw [(key i j).2.2.1, (key' i j).2.2.1]
    refine congrFun (congrFun (?_ : Matrix.map _ ε = Matrix.map _ ε') i) j
    rw [hsub, hsub, hsub', hsub', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      hB', hC, hΛ, hΦ, hD]
  | f i j =>
    rw [(key i j).2.2.2, (key' i j).2.2.2]
    refine congrFun (congrFun (?_ : Matrix.map _ ε = Matrix.map _ ε') i) j
    rw [hsub, hsub, hsub', hsub', Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      hB, hC, hΛ', hΦ', hD]

/-- An algebra map to a commutative ring kills the values of a signed derivation if it kills those
on the generators. -/
theorem map_signedDer_eq_zero {X : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
    (ε : FreeAlgebra R X →ₐ[R] T) (h : ∀ g, ε (d g) = 0) (x : FreeAlgebra R X) :
    ε (NgDGA.signedDer deg d x) = 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 g => simpa using h g
  | mul x y hx hy => simp [NgDGA.signedDer_mul, hx, hy]
  | add x y hx hy => simp [hx, hy]

/-- The variables of the coefficient ring of a link: for each component, given by its first strand,
`λ` with the label `true` and `μ` with the label `false`, and further `Q`. -/
abbrev Variable (w : List (Fin (n - 1) × Bool)) : Type :=
  ({i // i ∈ firstStrands n w} × Bool) ⊕ Unit

/-- The coefficient ring of a link: the Laurent polynomials over `ℤ` in its variables. -/
abbrev Coefficient (w : List (Fin (n - 1) × Bool)) : Type :=
  AddMonoidAlgebra ℤ (Variable w →₀ ℤ)

/-- A variable as a unit of the coefficient ring. -/
def unit {w : List (Fin (n - 1) × Bool)} (v : Variable w) : (Coefficient w)ˣ :=
  Units.map (AddMonoidAlgebra.of ℤ (Variable w →₀ ℤ))
    (toUnits (Multiplicative.ofAdd (Finsupp.single v 1)))

/-- The coefficient ring has a homomorphism with given units as the values of the variables. -/
theorem exists_ringHom {w : List (Fin (n - 1) × Bool)} (u : Variable w → Tˣ) :
    ∃ φ : Coefficient w →+* T, ∀ v, φ (unit v) = u v := by
  let f : Multiplicative (Variable w →₀ ℤ) →* T := (Units.coeHom T).comp
    (AddMonoidHom.toMultiplicativeLeft (Finsupp.liftAddHom fun v =>
      zmultiplesHom (Additive Tˣ) (Additive.ofMul (u v))))
  refine ⟨(AddMonoidAlgebra.lift ℤ T (Variable w →₀ ℤ) f).toRingHom, fun v => ?_⟩
  simp [unit, f]

section Variety

variable (w : List (Fin (n - 1) × Bool))

/-- The variable `λ` of the component of the strand `i`. -/
def varLam (i : Fin n) : (Coefficient w)ˣ :=
  unit (.inl (⟨firstStrand w i, firstStrand_mem_firstStrands w i⟩, true))

/-- The variable `μ` of the component of the strand `i`. -/
def varMu (i : Fin n) : (Coefficient w)ˣ :=
  unit (.inl (⟨firstStrand w i, firstStrand_mem_firstStrands w i⟩, false))

/-- The variable `Q`. -/
def varQ : (Coefficient w)ˣ :=
  unit (.inr ())

/-- **The augmentation variety.** Its points are the tuples
`(ε(μ₁), …, ε(μ_r), ε(λ₁), …, ε(λ_r), ε(Q))`, where `ε` is an augmentation to `ℂ` of the DGA of the
link over the Laurent polynomials in `λ_i`, `μ_i` and `Q`. -/
theorem mem_augmentationSet_iff_exists_ringHom {k : ℕ} (hk : k ≠ 4) (p : Fin k → ℂ) :
    p ∈ augmentationSet n w k ↔ ∃ ε : FreeAlgebra (Coefficient w) (Generator (Fin n)) →+* ℂ,
      (∀ g : Generator (Fin n), g.degree ≠ 0 → ε (FreeAlgebra.ι (Coefficient w) g) = 0) ∧
      (∀ x, ε (linkDifferential n w (varLam w) (varMu w) (varQ w) x) = 0) ∧
      List.ofFn p = (firstStrands n w).map (fun i => ε (algebraMap _ _ (varMu w i).1)) ++
        (firstStrands n w).map (fun i => ε (algebraMap _ _ (varLam w i).1)) ++
          [ε (algebraMap _ _ (varQ w).1)] := by
  rw [mem_augmentationSet_iff hk]
  constructor
  · rintro ⟨lam, μ, Q, hc, hp, ε', hdeg, hd⟩
    obtain ⟨φ, hφ⟩ := exists_ringHom (w := w)
      (Sum.elim (fun v => if v.2 then lam v.1 else μ v.1) fun _ => Q)
    let := φ.toAlgebra
    have hlam : image ℂ ∘ varLam w = lam := funext fun i => Units.ext
      ((hφ _).trans (congrArg Units.val (hc _ i (sameComponent_firstStrand w i).symm).1))
    have hμ : image ℂ ∘ varMu w = μ := funext fun i => Units.ext
      ((hφ _).trans (congrArg Units.val (hc _ i (sameComponent_firstStrand w i).symm).2))
    have hQ : image ℂ (varQ w) = Q := Units.ext (hφ _)
    let ε : FreeAlgebra (Coefficient w) (Generator (Fin n)) →ₐ[Coefficient w] ℂ :=
      FreeAlgebra.lift _ fun g => ε' (FreeAlgebra.ι ℂ g)
    have hε : ∀ g, ε (FreeAlgebra.ι _ g) = ε' (FreeAlgebra.ι ℂ g) := fun g =>
      FreeAlgebra.lift_ι_apply _ g
    refine ⟨ε, fun g hg => (hε g).trans (hdeg g hg), map_signedDer_eq_zero ε fun g => ?_, ?_⟩
    · rw [map_linkDifferentialGen w _ _ _ hε, hlam, hμ, hQ]
      simpa [linkDifferential] using hd (FreeAlgebra.ι ℂ g)
    · have h₁ : ∀ i, ε (algebraMap _ _ (varMu w i).1) = μ i := fun i =>
        (ε.commutes _).trans (congrArg Units.val (congrFun hμ i))
      have h₂ : ∀ i, ε (algebraMap _ _ (varLam w i).1) = lam i := fun i =>
        (ε.commutes _).trans (congrArg Units.val (congrFun hlam i))
      have h₃ : ε (algebraMap _ _ (varQ w).1) = Q := (ε.commutes _).trans (congrArg Units.val hQ)
      exact hp.trans (by simp only [← h₁, ← h₂, ← h₃]; rfl)
  · rintro ⟨ε, hdeg, hd, hp⟩
    let := (ε.comp (algebraMap (Coefficient w) _)).toAlgebra
    let ε₁ : FreeAlgebra (Coefficient w) (Generator (Fin n)) →ₐ[Coefficient w] ℂ :=
      { ε with commutes' := fun _ => rfl }
    let ε' : FreeAlgebra ℂ (Generator (Fin n)) →ₐ[ℂ] ℂ :=
      FreeAlgebra.lift ℂ fun g => ε (FreeAlgebra.ι _ g)
    have hε : ∀ g, ε₁ (FreeAlgebra.ι _ g) = ε' (FreeAlgebra.ι ℂ g) := fun g =>
      (FreeAlgebra.lift_ι_apply (R := ℂ) (fun g => ε (FreeAlgebra.ι _ g)) g).symm
    refine ⟨image ℂ ∘ varLam w, image ℂ ∘ varMu w, image ℂ (varQ w), fun i j hij => ?_, hp, ε',
      fun g hg => (hε g).symm.trans (hdeg g hg), map_signedDer_eq_zero ε' fun g => ?_⟩
    · have h := firstStrand_eq hij
      simp only [Function.comp_apply, varLam, varMu, h, and_self]
    · rw [← map_linkDifferentialGen w _ _ _ hε]
      have := hd (FreeAlgebra.ι _ g)
      rwa [linkDifferential, NgDGA.signedDer_ι] at this

/-- The value of a generator when the cords have the values `a`: the generators of positive degree
have the value `0`. -/
def cordValue (a : {q : Fin n × Fin n // q.1 ≠ q.2} → ℂ) : Generator (Fin n) → ℂ
  | .a q => a q
  | _ => 0

/-- **The variety as an elimination.** A point lies on the augmentation variety exactly if its
coordinates are non-zero values of the variables for which the polynomials `∂ g` in the cords, `g` a
generator of degree one, have a common root. -/
theorem mem_augmentationSet_iff_exists_root {k : ℕ} (hk : k ≠ 4) (p : Fin k → ℂ) :
    p ∈ augmentationSet n w k ↔ ∃ (lam μ : Fin n → ℂˣ) (Q : ℂˣ),
      (∀ i j, SameComponent w i j → lam i = lam j ∧ μ i = μ j) ∧
      List.ofFn p = (firstStrands n w).map (fun i => (μ i : ℂ)) ++
        (firstStrands n w).map (fun i => (lam i : ℂ)) ++ [(Q : ℂ)] ∧
      ∃ a : {q : Fin n × Fin n // q.1 ≠ q.2} → ℂ, ∀ g : Generator (Fin n), g.degree = 1 →
        FreeAlgebra.lift ℂ (cordValue a)
          (linkDifferential n w lam μ Q (FreeAlgebra.ι ℂ g)) = 0 := by
  rw [mem_augmentationSet_iff hk]
  refine exists_congr fun lam => exists_congr fun μ => exists_congr fun Q =>
    and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨ε, hdeg, hd⟩
    refine ⟨fun q => ε (FreeAlgebra.ι ℂ (.a q)), fun g _ => ?_⟩
    rw [show FreeAlgebra.lift ℂ (cordValue fun q => ε (FreeAlgebra.ι ℂ (.a q))) = ε from
      FreeAlgebra.hom_ext (funext fun g => ?_)]
    · exact hd _
    · by_cases hg : g.degree = 0
      · cases g <;> simp [cordValue, Generator.degree] at hg ⊢
      · cases g <;> simp_all [cordValue, Generator.degree]
  · rintro ⟨a, h⟩
    have hdeg : ∀ g : Generator (Fin n), g.degree ≠ 0 →
        FreeAlgebra.lift ℂ (cordValue a) (FreeAlgebra.ι ℂ g) = 0 := fun g hg => by
      cases g <;> simp [cordValue, Generator.degree] at hg ⊢
    have hhom : ∀ m ≠ 0, ∀ x ∈ NgDGA.homog ℂ (Generator.degree (ι := Fin n)) m,
        FreeAlgebra.lift ℂ (cordValue a) x = 0 := by
      intro m hm x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, rfl, rfl⟩ := hx
        obtain ⟨g, hg, hg'⟩ : ∃ g ∈ u, g.degree ≠ 0 := by
          by_contra! h'
          exact hm (List.sum_eq_zero (by simpa using h'))
        rw [map_list_prod, List.map_map]
        exact List.prod_eq_zero (List.mem_map.2 ⟨g, hg, hdeg g hg'⟩)
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    refine ⟨_, hdeg, map_signedDer_eq_zero _ fun g => ?_⟩
    have hg := linkDifferentialGen_mem_homog w lam μ Q g
    rcases hd : g.degree with _ | _ | m
    · cases g <;> simp [Generator.degree, linkDifferentialGen] at hd ⊢
    · simpa [linkDifferential] using h g hd
    · exact hhom _ (by omega) _ hg

end Variety

end Checks.AugmentationCoefficients
