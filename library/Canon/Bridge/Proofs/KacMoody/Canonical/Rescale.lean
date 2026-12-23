/-
Rouquier's 2-Kac–Moody algebra along rescalings of dots and crossings.
-/
import Canon.Bridge.Proofs.KacMoody.CoverClasses
import Canon.Bridge.Proofs.KTheory.ShiftClass
import Canon.Lemmas.Bicategory.PresentedRescale
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KLR.BraidCorrection

/-!
# Rouquier's 2-Kac–Moody algebra along rescalings of dots and crossings

Multiply the dot of colour `i` by a unit `e i` and the crossing of the colours `i`, `j` by a unit
`s i j`, with `s i i = (e i)⁻¹`. The relations for `Q` go to multiples of the relations for `Q'`
when `Q i j (e_i u, e_j v) = s_ij s_ji Q' i j (u, v)`. So the classes of shifted words for `Q` and
for `Q'` are the same.

## Main definitions

* `KacMoody.IsScaling`: the condition on the units.
* `KacMoody.scalingClass`: the map of classes.

## Main statements

* `KacMoody.bijective_scalingClass`, `KacMoody.scalingClass_wordClass`: it is bijective and
  sends a word to the same word.
-/

universe u v w

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

open QuantumGroup MvPolynomial

section Variables

variable {k : Type w} [CommRing k]

/-- The substitution of `a u` for `u` and `b v` for `v`. -/
def scaleVars (a b : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![C a * X 0, C b * X 1]

/-- The image of a monomial. -/
theorem scaleVars_monomial (a b : k) (m : Fin 2 →₀ ℕ) (r : k) :
    scaleVars a b (monomial m r) = monomial m (r * a ^ m 0 * b ^ m 1) := by
  rw [monomial_eq, scaleVars, map_mul, aeval_C, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, map_mul, map_pow, aeval_X, algebraMap_eq]
  simp [mul_pow]
  ring

/-- Substitutions compose. -/
theorem scaleVars_scaleVars (a b a' b' : k) (p : MvPolynomial (Fin 2) k) :
    scaleVars a' b' (scaleVars a b p) = scaleVars (a * a') (b * b') p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => simp [scaleVars_monomial, mul_pow]; ring_nf
  | add p q hp hq => simp [hp, hq]

/-- The trivial substitution. -/
theorem scaleVars_one_one (p : MvPolynomial (Fin 2) k) : scaleVars (1 : k) 1 p = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r => simp [scaleVars_monomial]
  | add p q hp hq => simp [hp, hq]

variable {A : Type*} [Ring A] [Algebra k A]

/-- Evaluation at multiples is evaluation of the substituted polynomial. -/
theorem evalTwo_smul_smul (a b : k) (p : MvPolynomial (Fin 2) k) (x y : A) :
    KLRAlgebra.evalTwo p 1 (a • x) (b • y) = KLRAlgebra.evalTwo (scaleVars a b p) 1 x y := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    simp [scaleVars_monomial, KLRAlgebra.evalTwo_monomial, smul_pow, smul_smul]
    congr 1
    ring
  | add p q hp hq => simp [KLRAlgebra.evalTwo_add, hp, hq]

/-- The correction of the braid relation at multiples. -/
theorem smul_divDiff_smul_smul (a b : k) (p : MvPolynomial (Fin 2) k) (x y z : A) :
    a • KLRAlgebra.divDiff p 1 (a • x) (b • y) (a • z) =
      KLRAlgebra.divDiff (scaleVars a b p) 1 x y z := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    simp only [scaleVars_monomial, KLRAlgebra.divDiff_monomial, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : a ^ m 0 = a * (a ^ j * a ^ (m 0 - 1 - j)) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      have := Finset.mem_range.1 hj
      omega
    simp only [one_mul, smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, h]
    congr 1
    ring
  | add p q hp hq => simp [KLRAlgebra.divDiff_add, hp, hq]

/-- Evaluation of a multiple of a polynomial. -/
theorem evalTwo_C_mul (r : k) (p : MvPolynomial (Fin 2) k) (x y : A) :
    KLRAlgebra.evalTwo (C r * p) 1 x y = r • KLRAlgebra.evalTwo p 1 x y := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r' => simp [C_mul_monomial, KLRAlgebra.evalTwo_monomial, smul_smul]
  | add p q hp hq => simp [mul_add, KLRAlgebra.evalTwo_add, hp, hq]

/-- The correction of the braid relation for a multiple of a polynomial. -/
theorem divDiff_C_mul (r : k) (p : MvPolynomial (Fin 2) k) (x y z : A) :
    KLRAlgebra.divDiff (C r * p) 1 x y z = r • KLRAlgebra.divDiff p 1 x y z := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r' => simp [C_mul_monomial, KLRAlgebra.divDiff_monomial, smul_smul]
  | add p q hp hq => simp [mul_add, KLRAlgebra.divDiff_add, hp, hq]

end Variables

section Shifted

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {B' : Type*} [Bicategory B'] [∀ a b : B', Preadditive (a ⟶ b)] [Grading B']
  {a b : B} {a' b' : B'} (F : (a ⟶ b) ⥤ (a' ⟶ b')) [F.Additive]
  (hF : ∀ {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g}, η ∈ Grading.deg f g n →
    F.map η ∈ Grading.deg (F.obj f) (F.obj g) n)

/-- A functor that keeps degrees commutes, on shifted 1-morphisms, with shifts. -/
theorem commutesWithShift_liftDegree :
    SplitGrothendieck.CommutesWithShift (Shifted.liftDegree F hF) :=
  fun _ _ => rfl

end Shifted

variable {I : Type u} {X : Type v} [AddCommGroup X] {C : CartanDatum I} {α : I → X}
  {h : I → X →+ ℤ} {k : Type w} [CommRing k] (e : I → kˣ) (s : I → I → kˣ)
  {Q Q' : I → I → MvPolynomial (Fin 2) k}

/-- The units of the generators: `e i` for a dot, `s i j` for a crossing, and those that keep the
entries of the inverse maps inverse. -/
def scaleGen : Gen I X (InvGen h) → kˣ
  | Sum.inl (i, _) => e i
  | Sum.inr (Sum.inl (i, j, _)) => s i j
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, _))))) => (s j i)⁻¹
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, _), n⟩))))) =>
      ((e i) ^ (n : ℕ))⁻¹
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, _), n⟩))))) =>
      ((e i) ^ (n : ℕ))⁻¹

/-- The inverse units are the units of the inverses. -/
theorem scaleGen_inv (G : Gen I X (InvGen h)) :
    (scaleGen e s G)⁻¹ = scaleGen (fun i => (e i)⁻¹) (fun i j => (s i j)⁻¹) G := by
  rcases G with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
      ⟨⟨i, lam⟩, n⟩ <;>
    simp [scaleGen]

/-- The units `e`, `s` carry the relations for `Q` to those for `Q'`. -/
structure IsScaling (Q Q' : I → I → MvPolynomial (Fin 2) k) : Prop where
  self : ∀ i, s i i = (e i)⁻¹
  poly : ∀ i j, scaleVars (e i : k) (e j : k) (Q i j) =
    MvPolynomial.C ((s i j : k) * (s j i : k)) * Q' i j

variable {e s}

/-- The inverse units carry the relations back. -/
theorem IsScaling.inv (hs : IsScaling e s Q Q') :
    IsScaling (fun i => (e i)⁻¹) (fun i j => (s i j)⁻¹) Q' Q where
  self i := by simp [hs.self]
  poly i j := by
    have h := congrArg (scaleVars ((e i)⁻¹ : kˣ).val ((e j)⁻¹ : kˣ).val) (hs.poly i j)
    rw [scaleVars_scaleVars, Units.mul_inv, Units.mul_inv, scaleVars_one_one, map_mul,
      scaleVars, aeval_C, MvPolynomial.algebraMap_eq] at h
    have hu : ((s i j)⁻¹ : kˣ).val * ((s j i)⁻¹ : kˣ).val * ((s i j : k) * (s j i : k)) = 1 := by
      rw [mul_mul_mul_comm, Units.inv_mul, Units.inv_mul, one_mul]
    rw [h, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
    rfl

variable (α) (h) in
/-- The image of a diagram of one generator. -/
theorem rescale_gen (lam : X) (u : List (Letter I)) (g : X → Gen I X (InvGen h))
    (v : List (Letter I)) :
    rescale (scaleGen e s) (gen k α lam u g v) =
      (scaleGen e s (g (wordAct (act α) v lam)) : k) • gen k α lam u g v := by
  rw [gen, rescale_ι]

/-- The image of a sideways crossing. -/
theorem rescale_sigma (lam : X) (i j : I) :
    rescale (scaleGen (h := h) e s) (sigma k α lam i j) = (s j i : k) • sigma k α lam i j := by
  simp only [sigma, map_mul, rescale_gen, smul_mul_smul_comm]
  simp [scaleGen, Gen.unit, Gen.cross, Gen.counit]

/-- The relations for `Q` go to multiples of the relations for `Q'`. -/
theorem rescaling_rel (hs : IsScaling e s Q Q') :
    Rescaling (scaleGen e s) (rel h α k Q) (rel h α k Q') := by
  intro lam x y ρ hρ
  rcases hρ with
    (⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
      ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩) |
    (⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
      ⟨i, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩ |
      ⟨i, n, rfl, rfl, rfl⟩ | ⟨i, m, n, hmn, rfl, rfl, rfl⟩ | ⟨i, n, rfl, rfl, rfl⟩)
  · refine ⟨s i j * s j i, _, .inl (.inl ⟨i, j, rfl, rfl, rfl⟩), ?_⟩
    simp only [map_sub, map_mul, map_one, KLRAlgebra.map_evalTwo, rescale_gen]
    simp only [scaleGen, Gen.dot, Gen.cross, smul_mul_smul_comm, evalTwo_smul_smul, hs.poly,
      evalTwo_C_mul, smul_sub, Units.val_mul, mul_comm (s j i : k)]
  · refine ⟨e i * s i j, _, .inl (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)), ?_⟩
    simp only [map_sub, map_mul, rescale_gen]
    simp only [scaleGen, Gen.dot, Gen.cross, smul_mul_smul_comm, smul_sub, Units.val_mul,
      mul_comm (s i j : k)]
  · refine ⟨e j * s i j, _, .inl (.inr (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩))), ?_⟩
    simp only [map_sub, map_mul, rescale_gen]
    simp only [scaleGen, Gen.dot, Gen.cross, smul_mul_smul_comm, smul_sub, Units.val_mul,
      mul_comm (s i j : k)]
  · refine ⟨1, _, .inl (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))), ?_⟩
    simp only [map_sub, map_mul, map_one, rescale_gen]
    simp [scaleGen, Gen.dot, Gen.cross, smul_smul, hs.self]
  · refine ⟨1, _, .inl (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))), ?_⟩
    simp only [map_sub, map_add, map_mul, map_one, rescale_gen]
    simp [scaleGen, Gen.dot, Gen.cross, smul_smul, hs.self]
  · refine ⟨s i j * s i l * s j l, _,
      .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, l, hil, rfl, rfl, rfl⟩)))))), ?_⟩
    simp only [map_sub, map_mul, rescale_gen]
    simp only [scaleGen, Gen.cross, smul_mul_smul_comm, smul_sub, Units.val_mul]
    (congr 2; ring)
  · refine ⟨s i j * s i i * s j i, _,
      .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩))))))), ?_⟩
    have hd : ∀ x₁ x₂ x₃ : PreCell k (Letter I) (Gen I X (InvGen h)),
        KLRAlgebra.divDiff (Q i j) 1 ((e i : k) • x₁) ((e j : k) • x₂) ((e i : k) • x₃) =
          ((s i j : k) * s i i * s j i) • KLRAlgebra.divDiff (Q' i j) 1 x₁ x₂ x₃ := by
      intro x₁ x₂ x₃
      rw [← one_smul k (KLRAlgebra.divDiff (Q i j) 1 _ _ _), ← Units.inv_mul (e i), mul_smul,
        smul_divDiff_smul_smul, hs.poly, divDiff_C_mul, smul_smul, hs.self]
      congr 1
      ring
    simp only [map_sub, map_mul, map_one, KLRAlgebra.map_divDiff, rescale_gen]
    simp only [scaleGen, Gen.dot, Gen.cross, smul_mul_smul_comm, hd, smul_sub, Units.val_mul]
    congr 3
    ring
  · refine ⟨1, _, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, rfl, rfl, rfl⟩)))))))), ?_⟩
    simp only [map_sub, map_mul, map_one, rescale_gen]
    simp [scaleGen, Gen.unit, Gen.counit]
  · refine ⟨1, _, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr ⟨i, rfl, rfl, rfl⟩)))))))), ?_⟩
    simp only [map_sub, map_mul, map_one, rescale_gen]
    simp [scaleGen, Gen.unit, Gen.counit]
  · refine ⟨1, _, .inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩), ?_⟩
    simp only [map_sub, map_mul, map_one, rescale_sigma, psi, rescale_ι]
    simp [scaleGen, Gen.extra, smul_smul]
  · refine ⟨1, _, .inr (.inr (.inl ⟨i, j, hij, rfl, rfl, rfl⟩)), ?_⟩
    simp only [map_sub, map_mul, map_one, rescale_sigma, psi, rescale_ι]
    simp [scaleGen, Gen.extra, smul_smul]
  · refine ⟨1, _, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))), ?_⟩
    simp only [map_sub, map_add, map_sum, map_mul, map_pow, map_one, rescale_sigma, psi, phi,
      rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.counit, smul_smul, smul_pow, ← mul_pow]
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)))), ?_⟩
    simp only [map_sub, map_add, map_sum, map_mul, map_pow, map_one, rescale_sigma, psi, chi,
      rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.unit, smul_smul, smul_pow, ← mul_pow]
  · refine ⟨(s i i)⁻¹ * e i ^ (n : ℕ), _,
      .inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩))))), ?_⟩
    simp only [map_mul, map_pow, psi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.counit, smul_smul, smul_pow, mul_comm]
  · refine ⟨(e i ^ (n : ℕ))⁻¹ * s i i, _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩)))))), ?_⟩
    simp only [map_mul, phi, rescale_ι, rescale_sigma]
    simp [scaleGen, Gen.extra, smul_smul, mul_comm]
  · refine ⟨(e i ^ (n : ℕ))⁻¹ * e i ^ (m : ℕ), _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))), ?_⟩
    simp only [map_mul, map_pow, phi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.counit, smul_smul, smul_pow, mul_comm]
  · refine ⟨1, _,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩)))))))), ?_⟩
    simp only [map_sub, map_mul, map_pow, map_one, phi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.counit, smul_smul, smul_pow, ← mul_pow]
  · refine ⟨(e i ^ (n : ℕ))⁻¹ * s i i, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨i, n, rfl, rfl, rfl⟩))))))))), ?_⟩
    simp only [map_mul, chi, rescale_ι, rescale_sigma]
    simp [scaleGen, Gen.extra, smul_smul, mul_comm]
  · refine ⟨(s i i)⁻¹ * e i ^ (n : ℕ), _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inl ⟨i, n, rfl, rfl, rfl⟩)))))))))), ?_⟩
    simp only [map_mul, map_pow, psi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.unit, smul_smul, smul_pow, mul_comm]
  · refine ⟨(e i ^ (n : ℕ))⁻¹ * e i ^ (m : ℕ), _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inr (.inr (.inr (.inl ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))), ?_⟩
    simp only [map_mul, map_pow, chi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.unit, smul_smul, smul_pow, mul_comm]
  · refine ⟨1, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨i, n, rfl, rfl, rfl⟩))))))))))), ?_⟩
    simp only [map_sub, map_mul, map_pow, map_one, chi, rescale_ι, rescale_gen]
    simp [scaleGen, Gen.extra, Gen.dot, Gen.unit, smul_smul, smul_pow, ← mul_pow]

variable (hs : IsScaling e s Q Q') (H : IsGradedDatum C α h k Q) (H' : IsGradedDatum C α h k Q')
  (lam mu : X)

/-- The functor of shifted 1-morphisms of a scaling. -/
def scalingFunctor : ShiftedHom H lam mu ⥤ ShiftedHom H' lam mu :=
  (rescaling_rel hs).shiftedFunctor (Gen.deg C h (invDeg C h)) H.homogeneous H'.homogeneous lam mu

/-- The functor of a scaling is additive. -/
instance scalingFunctor_additive : (scalingFunctor hs H H' lam mu).Additive :=
  letI := H.grading
  letI := H'.grading
  Shifted.liftDegree_additive ((rescaling_rel hs).homFunctor lam mu)
    fun h => (rescaling_rel hs).homMap_mem_degree h

/-- The functor of a scaling commutes with shifts. -/
theorem commutesWithShift_scalingFunctor :
    letI := H.grading
    letI := H'.grading
    SplitGrothendieck.CommutesWithShift (scalingFunctor hs H H' lam mu) :=
  letI := H.grading
  letI := H'.grading
  commutesWithShift_liftDegree ((rescaling_rel hs).homFunctor lam mu)
    fun h => (rescaling_rel hs).homMap_mem_degree h

/-- The functor of a scaling is an equivalence. -/
instance isEquivalence_scalingFunctor : (scalingFunctor hs H H' lam mu).IsEquivalence :=
  (rescaling_rel hs).isEquivalence_shiftedFunctor _ H.homogeneous H'.homogeneous
    (by rw [funext (scaleGen_inv (h := h) e s)]; exact rescaling_rel hs.inv) lam mu

/-- The map of classes of a scaling. -/
def scalingClass : ClassHom H lam mu →ₗ[LaurentPolynomial ℤ] ClassHom H' lam mu :=
  letI := H.grading
  letI := H'.grading
  SplitGrothendieck.classMap (commutesWithShift_scalingFunctor hs H H' lam mu)

/-- The map of classes of a scaling is bijective. -/
theorem bijective_scalingClass : Function.Bijective (scalingClass hs H H' lam mu) :=
  letI := H.grading
  letI := H'.grading
  SplitGrothendieck.classMap_bijective (commutesWithShift_scalingFunctor hs H H' lam mu)

variable {lam mu}

/-- The class of a word goes to the class of the same word. -/
theorem scalingClass_wordClass (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu) :
    scalingClass hs H H' lam mu (wordClass H w lam mu hw) = wordClass H' w lam mu hw :=
  letI := H.grading
  letI := H'.grading
  (SplitGrothendieck.classMap_classOf (commutesWithShift_scalingFunctor hs H H' lam mu) _).trans
    rfl

end KacMoody

end
