import Canon.Lemmas.DerivedGeometry.QuasiSmooth.DegreeOne
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.LinearComplex
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Equations from the linear complex

Let `x` be cycles of degree zero of a semifree algebra whose classes generate `H₀`, so that
`H₀` is a quotient of a polynomial algebra `P` by an ideal `I`, and consider the pairs `(ω, u)`
of a chain `ω` of degree one of the linear complex and a covector `u` on affine space with
`d ω = ∑ uᵢ · dxᵢ`.

* `DerivedGeometry.Presentation.exists_equation`: every pair is that of an equation `f ∈ I`
  bounded by an element with linear part `ω`;
* `DerivedGeometry.Presentation.mem_sq_ker`: an equation whose pair bounds lies in `I ^ 2`;
* `DerivedGeometry.Presentation.ker_le_span_sup_sq`: equations whose pairs span the classes of
  all pairs generate `I` modulo `I ^ 2`.
-/

universe u

open CategoryTheory CommDGAlgCat MvPolynomial

namespace DerivedGeometry.Presentation

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A) {n : ℕ}
  (x : Fin n → A.zeroCycles)

/-- The substitution of the cycles in a polynomial. -/
noncomputable def substitution : MvPolynomial (Fin n) k →ₐ[k] A.obj.carrier :=
  A.zeroCycles.val.comp (aeval x)

theorem substitution_mem (p : MvPolynomial (Fin n) k) : substitution x p ∈ A.obj.deg 0 :=
  (aeval x p).2.1

theorem d_substitution (p : MvPolynomial (Fin n) k) : A.obj.d (substitution x p) = 0 :=
  (aeval x p).2.2

theorem substitution_X (i : Fin n) : substitution x (X i) = (x i).1 := by
  simp [substitution]

/-- The classes of the polynomials in the cycles. -/
noncomputable def classMap : MvPolynomial (Fin n) k →ₐ[k] A.zeroHomology :=
  A.toZeroHomology.comp (aeval x)

theorem classZero_substitution (p : MvPolynomial (Fin n) k) :
    G.classZero (substitution x p) = classMap x p :=
  congrArg A.toZeroHomology
    (Subtype.ext (DirectSum.decompose_of_mem_same _ (substitution_mem x p)))

variable [Algebra ℚ k]

/-- The linear part of a polynomial in the cycles. -/
theorem linearPart_substitution (p : MvPolynomial (Fin n) k) :
    G.linearPart (substitution x p) =
      ∑ i, classMap x (pderiv i p) • G.linearPart (x i).1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      G.linearPart_one, smul_zero]
    simp [algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    classical
    rw [map_mul, G.linearPart_mul, substitution_X, hp, classZero_substitution, Finset.smul_sum]
    have hX : G.classZero (x j).1 = classMap x (X j) := by
      rw [← classZero_substitution G, substitution_X]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, add_smul, Finset.sum_add_distrib, hX,
      smul_smul, Pi.single_apply, apply_ite (classMap x), map_zero, mul_ite, mul_one,
      mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_comm]
    simp only [mul_comm (classMap x (X j))]

/-- If the classes of the cycles generate `H₀`, a polynomial can be chosen multiplicatively for
each element, with the same class. -/
theorem exists_section (hx : Function.Surjective (classMap x)) :
    ∃ ρ : A.obj.carrier →ₐ[k] MvPolynomial (Fin n) k,
      ∀ a, classMap x (ρ a) = G.classZero a := by
  choose r hr using fun i => hx (G.classZero (G.gen i))
  classical
  let S := ofAlgebra k (MvPolynomial (Fin n) k)
  let y : G.Index → S.obj.carrier := fun i => if G.degree i = 0 then r i else 0
  have hy : ∀ i, y i ∈ S.obj.deg (G.degree i : ℤ) := fun i => by
    by_cases h : G.degree i = 0
    · rw [h, Nat.cast_zero]
      exact mem_degreeZeroDeg_zero _
    · simp [y, h]
  refine ⟨AlgHom.ofLinearMap (G.extend y) (G.extend_one y) (G.extend_mul hy), fun a => ?_⟩
  show classMap x (G.extend y a) = _
  induction a using G.induction_on with
  | hone => rw [G.extend_one y, map_one G.classZero]; exact map_one _
  | hzero => rw [map_zero, map_zero G.classZero]; exact map_zero _
  | hadd a b ha hb => rw [map_add, map_add G.classZero, ← ha, ← hb]; exact map_add _ _ _
  | hsmul c a ha => rw [map_smul, map_smul G.classZero, ← ha]; exact map_smul _ _ _
  | hgen i a ha =>
    rw [G.extend_gen_mul hy, map_mul G.classZero, ← ha]
    refine (map_mul (classMap x) _ _).trans (congrArg (· * _) ?_)
    by_cases h : G.degree i = 0
    · simp [y, h, hr]
    · simp [y, h, G.classZero_of_ne (by exact_mod_cast h) (G.gen_mem i)]

section Section

variable {ρ : A.obj.carrier →ₐ[k] MvPolynomial (Fin n) k}
  (hρ : ∀ a, classMap x (ρ a) = G.classZero a)
include hρ

/-- The derivatives of a chosen polynomial only depend on the linear part. -/
theorem classMap_pderiv_section (i : Fin n) (a : A.obj.carrier) :
    classMap x (pderiv i (ρ a)) = Finsupp.linearCombination A.zeroHomology
      (fun g => classMap x (pderiv i (ρ (G.gen g)))) (G.linearPart a) := by
  induction a using G.induction_on with
  | hone => simp [G.linearPart_one]
  | hzero => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul c a ha =>
    rw [map_smul, Derivation.map_smul, map_smul, ha, map_smul,
      ← algebraMap_smul A.zeroHomology c (G.linearPart a), map_smul, algebraMap_smul]
  | hgen g a ha =>
    rw [G.linearPart_mul, map_add, map_smul, map_smul, G.linearPart_gen,
      Finsupp.linearCombination_single, one_smul, map_mul, pderiv_mul, map_add, map_mul, map_mul,
      hρ, hρ, ha, smul_eq_mul, smul_eq_mul]
    ring

/-- Substituting the chosen polynomial changes an element of degree zero by a boundary, whose
linear part depends only on the linear part of the element. -/
theorem exists_homotopy : ∃ θ : G.LinearModule →ₗ[A.zeroHomology] G.LinearModule,
    ∀ a ∈ A.obj.deg 0, ∃ h ∈ A.obj.deg 1,
      A.obj.d h = substitution x (ρ a) - a ∧ G.linearPart h = θ (G.linearPart a) := by
  have hgen : ∀ g, ∃ h ∈ A.obj.deg 1,
      G.degree g = 0 → A.obj.d h = substitution x (ρ (G.gen g)) - G.gen g := fun g => by
    by_cases hg : G.degree g = 0
    · have hm : G.gen g ∈ A.obj.deg 0 := by simpa [hg] using G.gen_mem g
      obtain ⟨h, hh, hd⟩ := (G.classZero_eq_zero_iff (sub_mem (substitution_mem x _) hm)).1
        (by rw [map_sub, classZero_substitution, hρ, sub_self])
      exact ⟨h, hh, fun _ => hd⟩
    · exact ⟨0, zero_mem _, fun e => absurd e hg⟩
  choose e he hde using hgen
  refine ⟨Finsupp.linearCombination _ fun g => G.linearPart (e g), fun a ha => ?_⟩
  let C : A.obj.carrier → Prop := fun r => r ∈ A.obj.deg 0 ∧ ∃ h ∈ A.obj.deg 1,
    A.obj.d h = substitution x (ρ r) - r ∧ G.linearPart h =
      Finsupp.linearCombination A.zeroHomology (fun g => G.linearPart (e g)) (G.linearPart r)
  refine (G.deg_induction (C := C) ?_ ?_ ?_ ?_ ?_ ha).2
  · exact ⟨SetLike.one_mem_graded A.obj.deg, 0, zero_mem _, by simp, by simp [G.linearPart_one]⟩
  · exact ⟨zero_mem _, 0, zero_mem _, by simp, by simp⟩
  · rintro r r' ⟨hr, h, hh, h₁, h₂⟩ ⟨hr', h', hh', h₁', h₂'⟩
    refine ⟨add_mem hr hr', h + h', add_mem hh hh', ?_, ?_⟩
    · rw [map_add, h₁, h₁', map_add, map_add]; abel
    · rw [map_add, h₂, h₂', map_add, map_add]
  · rintro c r ⟨hr, h, hh, h₁, h₂⟩
    refine ⟨Submodule.smul_mem _ c hr, c • h, Submodule.smul_mem _ c hh, ?_, ?_⟩
    · rw [map_smul, h₁, map_smul, map_smul, smul_sub]
    · rw [map_smul, h₂, map_smul, ← algebraMap_smul A.zeroHomology c (G.linearPart r), map_smul,
        algebraMap_smul]
  · intro g hg r ⟨hr, h, hh, h₁, h₂⟩
    have hg0 : G.degree g = 0 := by omega
    have hm : G.gen g ∈ A.obj.deg 0 := by simpa [hg0] using G.gen_mem g
    have hs : substitution x (ρ r) ∈ A.obj.deg 0 := substitution_mem x _
    refine ⟨by simpa using SetLike.mul_mem_graded hm hr,
      e g * substitution x (ρ r) + G.gen g * h,
      add_mem (by simpa using SetLike.mul_mem_graded (he g) hs)
        (by simpa using SetLike.mul_mem_graded hm hh), ?_, ?_⟩
    · rw [map_add, A.obj.d_mul _ (he g), A.obj.d_mul _ hm, hde g hg0, h₁,
        G.eq_zero_of_neg (by omega : (0 : ℤ) - 1 < 0) (A.obj.d_mem hm),
        d_substitution, map_mul, map_mul, mul_zero, smul_zero, zero_mul, add_zero,
        zero_add, Int.negOnePow_zero, Units.val_one, one_smul, sub_mul, mul_sub]
      abel
    · rw [map_add, G.linearPart_mul, G.linearPart_mul, G.classZero_of_ne one_ne_zero (he g),
        G.classZero_of_ne one_ne_zero hh, zero_smul, zero_smul, zero_add, add_zero,
        classZero_substitution, hρ, h₂, G.linearPart_mul, map_add, map_smul, map_smul,
        G.linearPart_gen, Finsupp.linearCombination_single, one_smul, add_comm]

end Section

/-- Every pair `(ω, u)` with `d ω = ∑ uᵢ · dxᵢ` is that of an equation. -/
theorem exists_equation (hx : Function.Surjective (classMap x)) (ω : G.LinearModule)
    (hω : ∀ i, G.degree i ≠ 1 → ω i = 0) (u : Fin n → A.zeroHomology)
    (hu : G.linearD ω = ∑ i, u i • G.linearPart (x i).1) :
    ∃ f : MvPolynomial (Fin n) k, ∃ a ∈ A.obj.deg 1, classMap x f = 0 ∧
      A.obj.d a = substitution x f ∧ G.linearPart a = ω ∧ ∀ i, classMap x (pderiv i f) = u i := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_section G x hx
  obtain ⟨θ, hθ⟩ := exists_homotopy G x hρ
  choose p hp using fun i => hx (u i)
  obtain ⟨a, ha, hla⟩ := G.exists_linearPart_eq le_rfl ω hω
  rw [Nat.cast_one] at ha
  obtain ⟨h, hh, hdh, hlh⟩ := hθ (A.obj.d a) (by simpa using A.obj.d_mem ha)
  choose e he hde hle using fun i => hθ (x i).1 (x i).2.1
  refine ⟨ρ (A.obj.d a) - ∑ j, p j * (ρ (x j).1 - X j), a + h - ∑ j, substitution x (p j) * e j,
    sub_mem (add_mem ha hh) (Submodule.sum_mem _ fun j _ => ?_), ?_, ?_, ?_, fun i => ?_⟩
  · simpa using SetLike.mul_mem_graded (substitution_mem x (p j)) (he j)
  · have hX : ∀ j, classMap x (X j) = G.classZero (x j).1 := fun j => by
      rw [← classZero_substitution G, substitution_X]
    simp [hρ, G.classZero_d, hX]
  · have hd : ∀ j, A.obj.d (substitution x (p j) * e j) =
        substitution x (p j) * (substitution x (ρ (x j).1) - (x j).1) := fun j => by
      rw [A.obj.d_mul _ (substitution_mem x (p j)), hde, d_substitution, zero_mul,
        zero_add, Int.negOnePow_zero, Units.val_one, one_smul]
    simp [hd, hdh, substitution_X, mul_sub]
  · have hle' : ∀ j, G.linearPart (substitution x (p j) * e j) =
        u j • θ (G.linearPart (x j).1) := fun j => by
      rw [G.linearPart_mul, G.classZero_of_ne one_ne_zero (he j), zero_smul, add_zero,
        classZero_substitution, hp, hle]
    simp [hle', hla, hlh, G.linearPart_d, hu]
  · have hzero : ∀ j, classMap x (ρ (x j).1 - X j) = 0 := fun j => by
      rw [map_sub, hρ, ← classZero_substitution G x (X j), substitution_X, sub_self]
    have hterm : ∀ j, classMap x (pderiv i (p j * (ρ (x j).1 - X j))) =
        u j * classMap x (pderiv i (ρ (x j).1)) - if j = i then u j else 0 := fun j => by
      rw [pderiv_mul, map_add, map_mul, map_mul, hzero, mul_zero, zero_add, hp, map_sub, map_sub,
        mul_sub, pderiv_X, Pi.single_apply, apply_ite (classMap x), map_one, map_zero, mul_ite,
        mul_one, mul_zero]
    rw [map_sub, map_sub, classMap_pderiv_section G x hρ, G.linearPart_d, hla, hu]
    simp only [map_sum, map_smul, ← classMap_pderiv_section G x hρ, hterm, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul]
    ring

/-- An equation whose pair bounds lies in the square of the ideal. -/
theorem mem_sq_ker (hx : Function.Surjective (classMap x)) {p : MvPolynomial (Fin n) k}
    {a : A.obj.carrier} (ha : a ∈ A.obj.deg 1) (hda : A.obj.d a = substitution x p)
    {η : G.LinearModule} (hη : ∀ i, G.degree i ≠ 2 → η i = 0)
    (hlin : G.linearPart a = G.linearD η) (hd : ∀ i, classMap x (pderiv i p) = 0) :
    p ∈ RingHom.ker (classMap x) ^ 2 := by
  obtain ⟨ρ, hρ⟩ := exists_section G x hx
  obtain ⟨c, hc, hlc⟩ := G.exists_linearPart_eq (n := 2) (by omega) η hη
  have hmem : a - A.obj.d c ∈ A.obj.deg ((1 : ℕ) : ℤ) := by
    simpa using sub_mem ha (show A.obj.d c ∈ A.obj.deg 1 by simpa using A.obj.d_mem hc)
  have hsq := d_mem_boundarySquare (A := A) (q := a - A.obj.d c) (by
    simpa using (G.mem_indecomposableKernel_iff le_rfl hmem).2
      (by rw [map_sub, G.linearPart_d, hlc, hlin, sub_self]))
  rw [map_sub, A.obj.d_d, sub_zero, hda] at hsq
  have key : ∀ y ∈ boundarySquare A, ρ y ∈ RingHom.ker (classMap x) ^ 2 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c hy
    | mem y hy =>
      obtain ⟨c, _, e, _, rfl⟩ := hy
      rw [map_mul, pow_two]
      exact Ideal.mul_mem_mul (by simp [hρ, G.classZero_d]) (by simp [hρ, G.classZero_d])
  have taylor : ∀ q : MvPolynomial (Fin n) k, ρ (substitution x q) - q -
      ∑ i, pderiv i q * (ρ (x i).1 - X i) ∈ RingHom.ker (classMap x) ^ 2 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C b =>
      simp only [← algebraMap_eq, AlgHom.commutes, sub_self, zero_sub]
      simp [algebraMap_eq]
    | add q r hq hr =>
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      convert add_mem hq hr using 1
      ring
    | mul_X q j hq =>
      classical
      simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_mul, substitution_X, add_mul,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      have h₁ : (ρ (substitution x q) - q) * (ρ (x j).1 - X j) ∈
          RingHom.ker (classMap x) ^ 2 := by
        rw [pow_two]
        refine Ideal.mul_mem_mul ?_ ?_ <;> rw [RingHom.mem_ker, map_sub, hρ] <;>
          simp [classZero_substitution, ← classZero_substitution G x (X j), substitution_X]
      convert add_mem (Ideal.mul_mem_right (X j) _ hq) h₁ using 1
      simp only [sub_mul, Finset.sum_mul, mul_sub, mul_right_comm]
      ring
  have hI : ∀ i, pderiv i p * (ρ (x i).1 - X i) ∈ RingHom.ker (classMap x) ^ 2 := fun i => by
    rw [pow_two]
    refine Ideal.mul_mem_mul (hd i) ?_
    rw [RingHom.mem_ker, map_sub, hρ, ← classZero_substitution G x (X i), substitution_X,
      sub_self]
  convert sub_mem (sub_mem (key _ hsq) (taylor p)) (Ideal.sum_mem _ fun i _ => hI i) using 1
  ring

/-- Equations whose pairs span the classes of all pairs generate the ideal modulo its square. -/
theorem ker_le_span_sup_sq (hx : Function.Surjective (classMap x)) {m : ℕ}
    {f : Fin m → MvPolynomial (Fin n) k} {a : Fin m → A.obj.carrier}
    (ha : ∀ j, a j ∈ A.obj.deg 1) (hda : ∀ j, A.obj.d (a j) = substitution x (f j))
    (hspan : ∀ (ω : G.LinearModule) (u : Fin n → A.zeroHomology),
      (∀ i, G.degree i ≠ 1 → ω i = 0) → G.linearD ω = ∑ i, u i • G.linearPart (x i).1 →
      ∃ (c : Fin m → A.zeroHomology) (η : G.LinearModule), (∀ i, G.degree i ≠ 2 → η i = 0) ∧
        ω = ∑ j, c j • G.linearPart (a j) + G.linearD η ∧
          ∀ i, u i = ∑ j, c j * classMap x (pderiv i (f j))) :
    RingHom.ker (classMap x) ≤ Ideal.span (Set.range f) ⊔ RingHom.ker (classMap x) ^ 2 := by
  intro p hp
  obtain ⟨b, hb, hdb⟩ := (G.classZero_eq_zero_iff (substitution_mem x p)).1
    (by rw [classZero_substitution]; exact hp)
  obtain ⟨c, η, hη, hω, hu⟩ := hspan (G.linearPart b) (fun i => classMap x (pderiv i p))
    (fun i hi => G.linearPart_apply_eq_zero hb (by exact_mod_cast hi))
    (by rw [← G.linearPart_d, hdb, linearPart_substitution])
  choose r hr using fun j => hx (c j)
  have hf : ∀ j, classMap x (f j) = 0 := fun j => by
    rw [← classZero_substitution G, ← hda, G.classZero_d]
  have hsq : p - ∑ j, r j * f j ∈ RingHom.ker (classMap x) ^ 2 := by
    refine mem_sq_ker G x hx (a := b - ∑ j, substitution x (r j) * a j)
      (sub_mem hb (Submodule.sum_mem _ fun j _ => ?_)) ?_ hη ?_ fun i => ?_
    · simpa using SetLike.mul_mem_graded (substitution_mem x (r j)) (ha j)
    · have hd : ∀ j, A.obj.d (substitution x (r j) * a j) = substitution x (r j * f j) :=
        fun j => by
          rw [A.obj.d_mul _ (substitution_mem x (r j)), hda, d_substitution,
            zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul, map_mul]
      simp [hd, hdb]
    · have hl : ∀ j, G.linearPart (substitution x (r j) * a j) = c j • G.linearPart (a j) :=
        fun j => by
          rw [G.linearPart_mul, G.classZero_of_ne one_ne_zero (ha j), zero_smul, add_zero,
            classZero_substitution, hr]
      simp [hl, hω]
    · simp [hu, hr, hf]
  rw [show p = ∑ j, r j * f j + (p - ∑ j, r j * f j) by ring]
  exact Submodule.add_mem_sup
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)) hsq

end DerivedGeometry.Presentation
