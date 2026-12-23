/-
Tests for the Khovanov chain complex over a graded ring.
-/
import Canon.Khovanov.GradedComplex
import Canon.Khovanov.KhovanovComplex.Sanity
import Canon.Khovanov.NormalizedComplex.Sanity
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Topology.Knot.Khovanov.GradedRing

/-!
# Tests for the Khovanov chain complex over a graded ring

The tests compute the complex `KhovanovB.gradedComplex` for the round circle, the two curls with
one crossing and the Hopf link, over every commutative graded ring: the ranks of the modules,
the degrees of the generators and the differential, which for the negative curl is the
comultiplication `Δ 1 = 1 ⊗ X + X ⊗ 1`, `Δ X = X ⊗ X`, for the positive curl the
multiplication, and for the Hopf link carries the signs of the cube.  The normalized complexes
of the two curls sit in the places and degrees of the round circle; the unnormalized ones, the
complex `KhovanovB.gradedComplex.shifted` without a shift, do not.  Over the polynomial ring
`ℤ[c]` with `c` of degree `2` the modules are graded over the ring: `c` raises the degree of a
generator by `2`.  Over a ring in degree zero the complex is, degree by degree, the complex
`KhovanovB.normalizedComplex` over a ring without a grading.
-/

namespace KhovanovB

namespace GradedComplexSanity

open Diagram Diagram.Example BasicSanity Khovanov CategoryTheory

universe u w

/-- Example. In the graded ring `ℤ[c]` of Khovanov the variable `c` is homogeneous of degree
`2`: a ground ring for the complex that does not lie in degree zero. -/
theorem c_mem : GroundRing.c ∈ GroundRing.grading 2 :=
  (MvPolynomial.mem_weightedHomogeneousSubmodule ℤ _ _ _).2
    (MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ())

section General

variable {R : Type u} [CommRing R] {σ : Type w} [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℤ → σ) [GradedRing 𝒜] (D : PD)

/-- The generator of the enhanced state `s` in the module in place `i` of the complex
`C(D)[a]{b}`: the function with the value `1` at `s` and `0` at the other enhanced states of the
height `i + a`. -/
def shiftedGen (a b i : ℤ) (s : EnhancedState D) : (gradedComplex.shifted 𝒜 D a b).X i :=
  fun v => if v.1 = s then 1 else 0

/-- The generator of the enhanced state `s` in the module in place `i` of the Khovanov complex:
the function with the value `1` at `s` and `0` at the other enhanced states of the height of
that place. -/
def gen (o : D.Orientation) (i : ℤ) (s : EnhancedState D) : (gradedComplex 𝒜 D o).X i :=
  fun v => if v.1 = s then 1 else 0

/-- In a graded ring with `1 ≠ 0` the unit has no degree other than zero. -/
theorem eq_zero_of_one_mem [Nontrivial R] {k : ℤ} (h : (1 : R) ∈ 𝒜 k) : k = 0 := by
  by_contra hk
  have h0 := DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))
  rw [DirectSum.decompose_of_mem_ne 𝒜 h hk] at h0
  exact zero_ne_one h0

/-- Property. Over a non-zero ring the module of `C(D)[a]{b}` in place `i` is free, of rank the
number of the enhanced states of height `i + a`. -/
theorem finrank_shifted_X [Nontrivial R] (a b i : ℤ) :
    Module.finrank R ((gradedComplex.shifted 𝒜 D a b).X i) =
      (Finset.univ.filter fun s : EnhancedState D => s.height = i + a).card := by
  rw [← Fintype.card_subtype]
  exact Module.finrank_pi R

/-- Property. A multiple `r` of the generator of an enhanced state `s` of height `i + a` is
homogeneous of degree `n` in the module of `C(D)[a]{b}` in place `i` exactly when `r` is
homogeneous of degree `n - (q - b)`, for the degree `q` of `s`: the generator has the degree
`q - b`. -/
theorem smul_shiftedGen_mem_deg_iff (a b i : ℤ) (s : EnhancedState D) (hs : s.height = i + a)
    (r : R) (n : ℤ) :
    r • shiftedGen 𝒜 D a b i s ∈ ((gradedComplex.shifted 𝒜 D a b).X i).deg n ↔
      r ∈ 𝒜 (n - (s.qDegree - b)) := by
  have key (v : {x : EnhancedState D // x.height = i + a}) :
      (r • shiftedGen 𝒜 D a b i s) v = if v.1 = s then r else 0 := by
    show r * (if v.1 = s then 1 else 0) = _
    split_ifs <;> simp
  constructor
  · intro h
    have h1 := h ⟨s, hs⟩
    rwa [key, if_pos rfl] at h1
  · intro h v
    rw [key]
    split_ifs with hv
    · show r ∈ 𝒜 (n - (v.1.qDegree - b))
      rw [hv]
      exact h
    · exact zero_mem _

/-- Property. The differential of `C(D)[a]{b}` is the matrix of the Khovanov differential
between the enhanced states of the heights `i + a` and `i + 1 + a`: the value of the image of
`f` at `w` is the sum over `v` of `f v` times the coefficient of `w` in the image of `v`. -/
theorem shifted_d_apply (a b i j : ℤ) (h : i + 1 = j)
    (f : (gradedComplex.shifted 𝒜 D a b).X i)
    (w : {y : EnhancedState D // y.height = j + a}) :
    ((gradedComplex.shifted 𝒜 D a b).d i j).1 f w =
      ∑ v : {x : EnhancedState D // x.height = i + a},
        f v * ((differentialCoeff D w.1 v.1 : ℤ) : R) := by
  subst h
  have key : ((gradedComplex.shifted 𝒜 D a b).d i (i + 1)).1 f =
      Matrix.vecMul f
        (Matrix.of fun (x : {x : EnhancedState D // x.height = i + a})
          (y : {y : EnhancedState D // y.height = i + 1 + a}) =>
            ((differentialCoeff D y.1 x.1 : ℤ) : R)) :=
    congrArg (fun φ : (gradedComplex.shifted 𝒜 D a b).X i ⟶
      (gradedComplex.shifted 𝒜 D a b).X (i + 1) => φ.1 f) (CochainComplex.of_d _ _ i)
  rw [key]
  rfl

/-- Property. The differential of `C(D)[a]{b}` sends the generator of an enhanced state `s` of
height `i + a` to the function whose value at `w` is the coefficient of `w` in the image of `s`
under the Khovanov differential. -/
theorem shifted_d_shiftedGen (a b i j : ℤ) (h : i + 1 = j) (s : EnhancedState D)
    (hs : s.height = i + a) (w : {y : EnhancedState D // y.height = j + a}) :
    ((gradedComplex.shifted 𝒜 D a b).d i j).1 (shiftedGen 𝒜 D a b i s) w =
      ((differentialCoeff D w.1 s : ℤ) : R) := by
  rw [shifted_d_apply 𝒜 D a b i j h, Finset.sum_eq_single ⟨s, hs⟩]
  · simp [shiftedGen]
  · intro v _ hv
    have : v.1 ≠ s := fun h => hv (Subtype.ext h)
    simp [shiftedGen, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (o : D.Orientation)

/-- Property. Over a non-zero ring the module of the Khovanov complex of a diagram with `x`
negative crossings in place `i` is free, of rank the number of the enhanced states with the
1-smoothing at `i + x` crossings. -/
theorem finrank_X [Nontrivial R] (x : ℕ)
    (hx : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card = x) (i : ℤ) :
    Module.finrank R ((gradedComplex 𝒜 D o).X i) =
      (Finset.univ.filter fun s : EnhancedState D => s.height = i + x).card := by
  subst hx
  exact finrank_shifted_X 𝒜 D _ _ i

/-- Property (the quantum grading of the source). For a diagram with `x` negative and `y`
positive crossings, a multiple `r` of the generator of an enhanced state `s` with the
1-smoothing at `i + x` crossings is homogeneous of degree `n` in the module in place `i` exactly
when `r` is homogeneous of degree `n - (q - 2x + y)`, where `q` is the degree of `s` in the
unnormalized complex. -/
theorem smul_gen_mem_deg_iff (x y : ℕ)
    (hx : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card = x)
    (hy : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card = y) (i : ℤ)
    (s : EnhancedState D) (hs : s.height = i + x) (r : R) (n : ℤ) :
    r • gen 𝒜 D o i s ∈ ((gradedComplex 𝒜 D o).X i).deg n ↔
      r ∈ 𝒜 (n - (s.qDegree - 2 * x + y)) := by
  subst hx hy
  have h := smul_shiftedGen_mem_deg_iff 𝒜 D _
    (2 * ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ) -
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card : ℤ)) i s hs r n
  have e : s.qDegree - (2 * ((Finset.univ.filter fun k : Fin D.numCrossings =>
        D.sign o k = -1).card : ℤ) -
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card : ℤ)) =
      s.qDegree - 2 * ((Finset.univ.filter fun k : Fin D.numCrossings =>
        D.sign o k = -1).card : ℤ) +
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card : ℤ) := by
    ring
  rw [e] at h
  exact h

/-- Property. Over a non-zero ring the generator of an enhanced state `s` with the 1-smoothing
at `i + x` crossings is homogeneous of the degree `q - 2x + y` and of no other degree. -/
theorem gen_mem_deg_iff [Nontrivial R] (x y : ℕ)
    (hx : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card = x)
    (hy : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card = y) (i : ℤ)
    (s : EnhancedState D) (hs : s.height = i + x) (n : ℤ) :
    gen 𝒜 D o i s ∈ ((gradedComplex 𝒜 D o).X i).deg n ↔
      n = s.qDegree - 2 * x + y := by
  have h := smul_gen_mem_deg_iff 𝒜 D o x y hx hy i s hs 1 n
  rw [one_smul] at h
  rw [h]
  constructor
  · intro h1
    have := eq_zero_of_one_mem 𝒜 h1
    omega
  · intro h1
    rw [h1, sub_self]
    exact SetLike.GradedOne.one_mem

/-- Property. The differential sends the generator of an enhanced state `s` with the
1-smoothing at `i + x` crossings to the function whose value at `w` is the coefficient of `w` in
the image of `s` under the Khovanov differential. -/
theorem d_gen (i j : ℤ) (h : i + 1 = j) (s : EnhancedState D)
    (hs : s.height = i +
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ))
    (w : {y : EnhancedState D // y.height = j +
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ)}) :
    ((gradedComplex 𝒜 D o).d i j).1 (gen 𝒜 D o i s) w =
      ((differentialCoeff D w.1 s : ℤ) : R) :=
  shifted_d_shiftedGen 𝒜 D _ _ i j h s hs w

/-- Property. If the Khovanov differential sends an enhanced state `s` to `ε` times the sum of
two enhanced states `a` and `b`, then the differential of the complex sends the generator of `s`
to `ε` times the sum of the generators of `a` and `b`. -/
theorem d_gen_eq_smul (i j : ℤ) (h : i + 1 = j) (s : EnhancedState D)
    (hs : s.height = i +
      ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ))
    (a b : EnhancedState D) (ε : ℤ) (hab : a ≠ b)
    (h1 : ∀ w, differentialCoeff D w s = if w = a ∨ w = b then ε else 0) :
    ((gradedComplex 𝒜 D o).d i j).1 (gen 𝒜 D o i s) =
      (ε : R) • (gen 𝒜 D o j a + gen 𝒜 D o j b) := by
  funext w
  rw [d_gen 𝒜 D o i j h s hs w, h1 w.1]
  show _ = (ε : R) * ((if w.1 = a then (1 : R) else 0) + (if w.1 = b then (1 : R) else 0))
  by_cases h0 : w.1 = a
  · simp [h0, hab]
  · by_cases h1 : w.1 = b
    · simp [h1, hab.symm]
    · simp [h0, h1]

/-- Property (the sign of the shift is harmless). Khovanov's shift `[s]` also multiplies the
differential by `(-1)^s`, which the source's page does not say and the definition does not do.
Nothing depends on it: the automorphisms `(-1)^(s i)` of the modules in the places `i` carry the
differential multiplied by `(-1)^s` to the differential, so the two complexes are isomorphic. -/
theorem exists_iso_neg_one_pow_smul_d (s : ℕ) :
    ∃ e : ∀ i : ℤ, (gradedComplex 𝒜 D o).X i ≅ (gradedComplex 𝒜 D o).X i,
      ∀ i : ℤ, (e i).hom ≫ ((-1 : ℤ) ^ s • (gradedComplex 𝒜 D o).d i (i + 1)) =
        (gradedComplex 𝒜 D o).d i (i + 1) ≫ (e (i + 1)).hom := by
  have hε (i : ℤ) :
      (((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hstep (i : ℤ) : (((-1 : ℤˣ) ^ ((s : ℤ) * (i + 1)) : ℤˣ) : ℤ) =
      (((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) * (-1) ^ s := by
    rw [mul_add, mul_one, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  refine ⟨fun i =>
    { hom := (((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) • 𝟙 _
      inv := (((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) • 𝟙 _
      hom_inv_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Category.comp_id, smul_smul, hε, one_smul]
      inv_hom_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Category.comp_id, smul_smul, hε, one_smul] }, fun i => ?_⟩
  show ((((-1 : ℤˣ) ^ ((s : ℤ) * i) : ℤˣ) : ℤ) • 𝟙 _) ≫ _ =
    _ ≫ ((((-1 : ℤˣ) ^ ((s : ℤ) * (i + 1)) : ℤˣ) : ℤ) • 𝟙 _)
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id,
    smul_smul, hstep]
  rw [mul_comm]

/-- Link (the formula `C̄(D) = C(D)[x(D)]{2x(D) - y(D)}` of the source). For a diagram with `x`
negative and `y` positive crossings, the generators of the module of the Khovanov complex in
place `i` are those of the unnormalized complex `C(D)`, the complex `shifted` without a shift,
in place `i + x`; a multiple of a generator is homogeneous of degree `n` exactly when it is
homogeneous of degree `n + (2x - y)` in `C(D)`; and the differentials of the two complexes take
the same values, without a sign. -/
theorem gradedComplex_eq_shift (x y : ℕ)
    (hx : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card = x)
    (hy : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card = y) (i : ℤ)
    (s : EnhancedState D) (hs : s.height = i + x) :
    (∀ (r : R) (n : ℤ), r • gen 𝒜 D o i s ∈ ((gradedComplex 𝒜 D o).X i).deg n ↔
        r • shiftedGen 𝒜 D 0 0 (i + x) s ∈
          ((gradedComplex.shifted 𝒜 D 0 0).X (i + x)).deg (n + (2 * x - y))) ∧
      ∀ (w : {t : EnhancedState D // t.height = i + 1 +
          ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ)})
        (w' : {t : EnhancedState D // t.height = i + x + 1 + 0}), w.1 = w'.1 →
        ((gradedComplex 𝒜 D o).d i (i + 1)).1 (gen 𝒜 D o i s) w =
          ((gradedComplex.shifted 𝒜 D 0 0).d (i + x) (i + x + 1)).1
            (shiftedGen 𝒜 D 0 0 (i + x) s) w' := by
  refine ⟨fun r n => ?_, fun w w' hw => ?_⟩
  · rw [smul_gen_mem_deg_iff 𝒜 D o x y hx hy i s hs,
      smul_shiftedGen_mem_deg_iff 𝒜 D 0 0 (i + x) s (by rw [hs, add_zero])]
    have e : n + (2 * (x : ℤ) - y) - (s.qDegree - 0) = n - (s.qDegree - 2 * x + y) := by ring
    rw [e]
  · subst hx
    rw [d_gen 𝒜 D o i (i + 1) rfl s hs w,
      shifted_d_shiftedGen 𝒜 D 0 0 _ _ rfl s (by rw [hs, add_zero]) w', hw]

end General

/-! ### The curls with one crossing -/

/-- The coefficients of the Khovanov differential on the curl with one negative crossing: the
edge of the cube cuts the circle in two. -/
theorem differentialCoeff_kinkNeg :
    (∀ w : EnhancedState kinkNeg, differentialCoeff kinkNeg w (mk kinkNeg (nst false) [] []) =
        if w = mk kinkNeg (nst true) [nd 0] [] ∨ w = mk kinkNeg (nst true) [nd 2] [] then 1
        else 0) ∧
      ∀ w : EnhancedState kinkNeg,
        differentialCoeff kinkNeg w (mk kinkNeg (nst false) [nd 0] []) =
          if w = mk kinkNeg (nst true) [nd 0, nd 2] [] then 1 else 0 := by
  decide

/-- The coefficients of the Khovanov differential on the curl with one positive crossing: the
edge of the cube merges two circles. -/
theorem differentialCoeff_kink :
    (∀ w : EnhancedState kink, differentialCoeff kink w (mk kink (kst false) [] []) =
        if w = mk kink (kst true) [] [] then 1 else 0) ∧
      (∀ w : EnhancedState kink, differentialCoeff kink w (mk kink (kst false) [kd 0] []) =
        if w = mk kink (kst true) [kd 0] [] then 1 else 0) ∧
      (∀ w : EnhancedState kink, differentialCoeff kink w (mk kink (kst false) [kd 2] []) =
        if w = mk kink (kst true) [kd 0] [] then 1 else 0) ∧
      ∀ w : EnhancedState kink,
        differentialCoeff kink w (mk kink (kst false) [kd 0, kd 2] []) = 0 := by
  decide

section Curls

variable {R : Type u} [CommRing R] {σ : Type w} [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- Value. The complex of the curl with one negative crossing, where `x = 1` and `y = 0`, is
`A → A ⊗ A` in the places `-1` and `0`: over a non-zero ring the modules in these places have
the ranks `2` and `4`, and the modules in the places `-2` and `1` are zero. -/
theorem finrank_kinkNeg [Nontrivial R] :
    Module.finrank R ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-1)) = 2 ∧
      Module.finrank R ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 0) = 4 ∧
      Module.finrank R ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-2)) = 0 ∧
      Module.finrank R ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 1) = 0 := by
  obtain ⟨-, -, hn, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) := finrank_X 𝒜 kinkNeg kinkNegOrientation 1 hn i
  exact ⟨(h (-1)).trans (by decide), (h 0).trans (by decide), (h (-2)).trans (by decide),
    (h 1).trans (by decide)⟩

/-- Value. The complex of the curl with one positive crossing, where `x = 0` and `y = 1`, is
`A ⊗ A → A` in the places `0` and `1`: over a non-zero ring the modules in these places have the
ranks `4` and `2`, and the modules in the places `-1` and `2` are zero. -/
theorem finrank_kink [Nontrivial R] :
    Module.finrank R ((gradedComplex 𝒜 kink kinkOrientation).X 0) = 4 ∧
      Module.finrank R ((gradedComplex 𝒜 kink kinkOrientation).X 1) = 2 ∧
      Module.finrank R ((gradedComplex 𝒜 kink kinkOrientation).X (-1)) = 0 ∧
      Module.finrank R ((gradedComplex 𝒜 kink kinkOrientation).X 2) = 0 := by
  obtain ⟨hn, -, -, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) := finrank_X 𝒜 kink kinkOrientation 0 hn i
  exact ⟨(h 0).trans (by decide), (h 1).trans (by decide), (h (-1)).trans (by decide),
    (h 2).trans (by decide)⟩

/-- Value. The degrees of the generators in place `-1` for the curl with one negative crossing,
over a non-zero ring, where every degree of the unnormalized complex is lowered by
`2x - y = 2`: the generators `1`, `X` have the degrees `-1`, `-3`. -/
theorem gen_mem_deg_kinkNeg [Nontrivial R] (n : ℤ) :
    (gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-1)).deg n ↔ n = -1) ∧
      (gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [nd 0] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-1)).deg n ↔ n = -3) := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) (s : EnhancedState kinkNeg) (hs : s.height = i + (1 : ℕ)) :=
    gen_mem_deg_iff 𝒜 kinkNeg kinkNegOrientation 1 0 hn hp i s hs n
  refine ⟨(h (-1) _ (by decide)).trans ?_, (h (-1) _ (by decide)).trans ?_⟩
  · rw [show (mk kinkNeg (nst false) [] []).qDegree = 1 by decide]; norm_num
  · rw [show (mk kinkNeg (nst false) [nd 0] []).qDegree = -1 by decide]; norm_num

/-- Value. The degrees of the generators in place `0` for the curl with one negative crossing,
over a non-zero ring: the generators `1 ⊗ 1`, `X ⊗ 1`, `X ⊗ X` have the degrees `1`, `-1`, `-3`.
So the differential, which sends `1` to `X ⊗ 1 + 1 ⊗ X` and `X` to `X ⊗ X`, keeps the degree. -/
theorem gen_mem_deg_kinkNeg_zero [Nontrivial R] (n : ℤ) :
    (gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 0).deg n ↔ n = 1) ∧
      (gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [nd 0] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 0).deg n ↔ n = -1) ∧
      (gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [nd 0, nd 2] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 0).deg n ↔ n = -3) := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) (s : EnhancedState kinkNeg) (hs : s.height = i + (1 : ℕ)) :=
    gen_mem_deg_iff 𝒜 kinkNeg kinkNegOrientation 1 0 hn hp i s hs n
  refine ⟨(h 0 _ (by decide)).trans ?_, (h 0 _ (by decide)).trans ?_,
    (h 0 _ (by decide)).trans ?_⟩
  · rw [show (mk kinkNeg (nst true) [] []).qDegree = 3 by decide]; norm_num
  · rw [show (mk kinkNeg (nst true) [nd 0] []).qDegree = 1 by decide]; norm_num
  · rw [show (mk kinkNeg (nst true) [nd 0, nd 2] []).qDegree = -1 by decide]; norm_num

/-- Value (Khovanov's comultiplication). For the curl with one negative crossing the
differential from the place `-1` to the place `0` is `Δ`: it sends the generator `1` to
`X ⊗ 1 + 1 ⊗ X`. -/
theorem d_kinkNeg_one :
    ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).d (-1) 0).1
        (gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [] [])) =
      gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [nd 0] []) +
        gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [nd 2] []) := by
  rw [d_gen_eq_smul 𝒜 kinkNeg kinkNegOrientation (-1) 0 (by norm_num) _ (by decide) _ _ 1
    (by decide) differentialCoeff_kinkNeg.1]
  rw [Int.cast_one, one_smul]

/-- Value (Khovanov's comultiplication). For the curl with one negative crossing the
differential from the place `-1` to the place `0` sends the generator `X` to `X ⊗ X`. -/
theorem d_kinkNeg_x :
    ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).d (-1) 0).1
        (gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [nd 0] [])) =
      gen 𝒜 kinkNeg kinkNegOrientation 0 (mk kinkNeg (nst true) [nd 0, nd 2] []) := by
  funext w
  rw [d_gen 𝒜 kinkNeg kinkNegOrientation (-1) 0 (by norm_num) _ (by decide) w,
    differentialCoeff_kinkNeg.2 w.1]
  show _ = (if w.1 = mk kinkNeg (nst true) [nd 0, nd 2] [] then (1 : R) else 0)
  split_ifs <;> simp

/-- The differential of the curl with one positive crossing on a generator whose image under
the Khovanov differential is one enhanced state. -/
theorem d_kink_gen (s : EnhancedState kink) (hs : s.height = 0 +
      ((Finset.univ.filter fun k : Fin kink.numCrossings =>
        kink.sign kinkOrientation k = -1).card : ℤ)) (t : EnhancedState kink)
    (ht : ∀ w : EnhancedState kink, differentialCoeff kink w s = if w = t then 1 else 0) :
    ((gradedComplex 𝒜 kink kinkOrientation).d 0 1).1 (gen 𝒜 kink kinkOrientation 0 s) =
      gen 𝒜 kink kinkOrientation 1 t := by
  funext w
  rw [d_gen 𝒜 kink kinkOrientation 0 1 (by norm_num) s hs w, ht w.1]
  show _ = (if w.1 = t then (1 : R) else 0)
  split_ifs <;> simp

/-- Value (the multiplication). For the curl with one positive crossing the differential from
the place `0` to the place `1` is the multiplication of `A`: it sends `1 ⊗ 1` to `1` and
`X ⊗ X` to zero. -/
theorem d_kink_one :
    ((gradedComplex 𝒜 kink kinkOrientation).d 0 1).1
        (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [] [])) =
      gen 𝒜 kink kinkOrientation 1 (mk kink (kst true) [] []) ∧
      ((gradedComplex 𝒜 kink kinkOrientation).d 0 1).1
          (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [kd 0, kd 2] [])) = 0 := by
  refine ⟨d_kink_gen 𝒜 _ (by decide) _ differentialCoeff_kink.1, ?_⟩
  funext w
  rw [d_gen 𝒜 kink kinkOrientation 0 1 (by norm_num) _ (by decide) w,
    differentialCoeff_kink.2.2.2 w.1, Int.cast_zero]
  rfl

/-- Value (the multiplication). For the curl with one positive crossing the differential from
the place `0` to the place `1` sends `X ⊗ 1` and `1 ⊗ X` to `X`. -/
theorem d_kink_x :
    ((gradedComplex 𝒜 kink kinkOrientation).d 0 1).1
        (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [kd 0] [])) =
      gen 𝒜 kink kinkOrientation 1 (mk kink (kst true) [kd 0] []) ∧
      ((gradedComplex 𝒜 kink kinkOrientation).d 0 1).1
          (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [kd 2] [])) =
        gen 𝒜 kink kinkOrientation 1 (mk kink (kst true) [kd 0] []) :=
  ⟨d_kink_gen 𝒜 _ (by decide) _ differentialCoeff_kink.2.1,
    d_kink_gen 𝒜 _ (by decide) _ differentialCoeff_kink.2.2.1⟩

/-- Value. The degrees of the generators in place `0` for the curl with one positive crossing,
over a non-zero ring, where every degree of the unnormalized complex is raised by `y - 2x = 1`:
the generators `1 ⊗ 1`, `X ⊗ 1`, `X ⊗ X` have the degrees `3`, `1`, `-1`. -/
theorem gen_mem_deg_kink [Nontrivial R] (n : ℤ) :
    (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [] []) ∈
        ((gradedComplex 𝒜 kink kinkOrientation).X 0).deg n ↔ n = 3) ∧
      (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [kd 0] []) ∈
        ((gradedComplex 𝒜 kink kinkOrientation).X 0).deg n ↔ n = 1) ∧
      (gen 𝒜 kink kinkOrientation 0 (mk kink (kst false) [kd 0, kd 2] []) ∈
        ((gradedComplex 𝒜 kink kinkOrientation).X 0).deg n ↔ n = -1) := by
  obtain ⟨hn, hp, -, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) (s : EnhancedState kink) (hs : s.height = i + (0 : ℕ)) :=
    gen_mem_deg_iff 𝒜 kink kinkOrientation 0 1 hn hp i s hs n
  refine ⟨(h 0 _ (by decide)).trans ?_, (h 0 _ (by decide)).trans ?_,
    (h 0 _ (by decide)).trans ?_⟩
  · rw [show (mk kink (kst false) [] []).qDegree = 2 by decide]; norm_num
  · rw [show (mk kink (kst false) [kd 0] []).qDegree = 0 by decide]; norm_num
  · rw [show (mk kink (kst false) [kd 0, kd 2] []).qDegree = -2 by decide]; norm_num

/-- Value. The degrees of the generators in place `1` for the curl with one positive crossing,
over a non-zero ring: the generators `1`, `X` have the degrees `3`, `1`, the degrees of
`1 ⊗ 1` and `X ⊗ 1` in place `0`, which the differential sends to them. -/
theorem gen_mem_deg_kink_one [Nontrivial R] (n : ℤ) :
    (gen 𝒜 kink kinkOrientation 1 (mk kink (kst true) [] []) ∈
        ((gradedComplex 𝒜 kink kinkOrientation).X 1).deg n ↔ n = 3) ∧
      (gen 𝒜 kink kinkOrientation 1 (mk kink (kst true) [kd 0] []) ∈
        ((gradedComplex 𝒜 kink kinkOrientation).X 1).deg n ↔ n = 1) := by
  obtain ⟨hn, hp, -, -⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) (s : EnhancedState kink) (hs : s.height = i + (0 : ℕ)) :=
    gen_mem_deg_iff 𝒜 kink kinkOrientation 0 1 hn hp i s hs n
  refine ⟨(h 1 _ (by decide)).trans ?_, (h 1 _ (by decide)).trans ?_⟩
  · rw [show (mk kink (kst true) [] []).qDegree = 2 by decide]; norm_num
  · rw [show (mk kink (kst true) [kd 0] []).qDegree = 0 by decide]; norm_num

/-- Value (the modules are graded over the graded ring). For the curl with one negative
crossing and an element `r` of degree `2` of the ring, `r` times the generator `X` of the module
in place `-1` is homogeneous of degree `-1`, the degree of the generator `1`; and `r` times the
generator `X ⊗ X` in place `0` is homogeneous of degree `-1`, the degree of `X ⊗ 1`. -/
theorem smul_gen_mem_deg_kinkNeg (r : 𝒜 2) :
    (r : R) • gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [nd 0] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-1)).deg (-1) ∧
      (r : R) • gen 𝒜 kinkNeg kinkNegOrientation 0
          (mk kinkNeg (nst true) [nd 0, nd 2] []) ∈
        ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X 0).deg (-1) := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  have h (i : ℤ) (s : EnhancedState kinkNeg) (hs : s.height = i + (1 : ℕ)) :=
    smul_gen_mem_deg_iff 𝒜 kinkNeg kinkNegOrientation 1 0 hn hp i s hs (r : R) (-1)
  constructor
  · rw [h (-1) _ (by decide),
      show (mk kinkNeg (nst false) [nd 0] []).qDegree = -1 by decide]
    exact r.2
  · rw [h 0 _ (by decide), show (mk kinkNeg (nst true) [nd 0, nd 2] []).qDegree = -1 by decide]
    exact r.2

/-- Non-example. Over a non-zero ring the sum of the generators `1` and `X` in place `-1` of the
complex of the curl with one negative crossing is homogeneous of no degree: the two generators
have different degrees. -/
theorem add_gen_notMem_deg [Nontrivial R] (n : ℤ) :
    gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [] []) +
        gen 𝒜 kinkNeg kinkNegOrientation (-1) (mk kinkNeg (nst false) [nd 0] []) ∉
      ((gradedComplex 𝒜 kinkNeg kinkNegOrientation).X (-1)).deg n := by
  intro h
  have key (s : EnhancedState kinkNeg) (hs : s.height = -1 +
      ((Finset.univ.filter fun k : Fin kinkNeg.numCrossings =>
        kinkNeg.sign kinkNegOrientation k = -1).card : ℤ)) :
      (if s = mk kinkNeg (nst false) [] [] then (1 : R) else 0) +
          (if s = mk kinkNeg (nst false) [nd 0] [] then (1 : R) else 0) ∈
        𝒜 (n - (s.qDegree - (2 * ((Finset.univ.filter fun k : Fin kinkNeg.numCrossings =>
          kinkNeg.sign kinkNegOrientation k = -1).card : ℤ) -
          ((Finset.univ.filter fun k : Fin kinkNeg.numCrossings =>
            kinkNeg.sign kinkNegOrientation k = 1).card : ℤ)))) :=
    h ⟨s, hs⟩
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  rw [hn, hp] at key
  have h1 := key (mk kinkNeg (nst false) [] []) (by decide)
  have h2 := key (mk kinkNeg (nst false) [nd 0] []) (by decide)
  rw [if_pos rfl, if_neg (by decide), add_zero,
    show (mk kinkNeg (nst false) [] []).qDegree = 1 by decide] at h1
  rw [if_neg (by decide), if_pos rfl, zero_add,
    show (mk kinkNeg (nst false) [nd 0] []).qDegree = -1 by decide] at h2
  have e1 := eq_zero_of_one_mem 𝒜 h1
  have e2 := eq_zero_of_one_mem 𝒜 h2
  omega

/-! ### The Hopf link -/

/-- The coefficients of the Khovanov differential on the Hopf link diagram, from the generator
`1` over the vertex `10` of the cube: the edge `1⋆` has the sign `-1`. -/
theorem coeff_hopf_neg :
    ∀ w : EnhancedState hopf, differentialCoeff hopf w (mk hopf (hst true false) [] []) =
      if w = mk hopf (hst true true) [hd 1 0] [] ∨ w = mk hopf (hst true true) [hd 1 2] []
      then -1 else 0 := by
  decide +kernel

/-- The coefficients of the Khovanov differential on the Hopf link diagram, from the generator
`1` over the vertex `01` of the cube: the edge `⋆1` has the sign `1`. -/
theorem coeff_hopf_pos :
    ∀ w : EnhancedState hopf, differentialCoeff hopf w (mk hopf (hst false true) [] []) =
      if w = mk hopf (hst true true) [hd 0 0] [] ∨ w = mk hopf (hst true true) [hd 0 2] []
      then 1 else 0 := by
  decide +kernel

/-- Value (the signs of the skew cube). For the Hopf link diagram with two positive crossings the
differential from the place `1` to the place `2` sends the generator `1` over the vertex `10` of
the cube to `-(X ⊗ 1 + 1 ⊗ X)`: the edge `1⋆` of the cube has the sign `-1`. -/
theorem d_hopf_neg :
    ((gradedComplex 𝒜 hopf hopfOrientation).d 1 2).1
        (gen 𝒜 hopf hopfOrientation 1 (mk hopf (hst true false) [] [])) =
      -(gen 𝒜 hopf hopfOrientation 2 (mk hopf (hst true true) [hd 1 0] []) +
        gen 𝒜 hopf hopfOrientation 2 (mk hopf (hst true true) [hd 1 2] [])) := by
  rw [d_gen_eq_smul 𝒜 hopf hopfOrientation 1 2 (by norm_num) _ (by decide) _ _ (-1)
    (by decide) coeff_hopf_neg]
  rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul]

/-- Value (the signs of the skew cube). For the Hopf link diagram with two positive crossings the
differential from the place `1` to the place `2` sends the generator `1` over the vertex `01` of
the cube to `X ⊗ 1 + 1 ⊗ X`, with the sign `+`: the two ways around the square from `1 ⊗ 1`
over the vertex `00` cancel. -/
theorem d_hopf_pos :
    ((gradedComplex 𝒜 hopf hopfOrientation).d 1 2).1
        (gen 𝒜 hopf hopfOrientation 1 (mk hopf (hst false true) [] [])) =
      gen 𝒜 hopf hopfOrientation 2 (mk hopf (hst true true) [hd 0 0] []) +
        gen 𝒜 hopf hopfOrientation 2 (mk hopf (hst true true) [hd 0 2] []) := by
  rw [d_gen_eq_smul 𝒜 hopf hopfOrientation 1 2 (by norm_num) _ (by decide) _ _ 1
    (by decide) coeff_hopf_pos]
  rw [Int.cast_one, one_smul]

/-! ### The round circle and the unnormalized complex -/

/-- Value (the algebra `A`). The complex of the round circle, with either orientation, is `A` in
place `0`: over a non-zero ring it is free of rank `2`, on the generator `1` of degree `1` and
the generator `X` of degree `-1`, and the modules in the places `-1` and `1` are zero. -/
theorem gradedComplex_unknot [Nontrivial R] (o : unknot.Orientation) (n : ℤ) :
    Module.finrank R ((gradedComplex 𝒜 unknot o).X 0) = 2 ∧
      Module.finrank R ((gradedComplex 𝒜 unknot o).X (-1)) = 0 ∧
      Module.finrank R ((gradedComplex 𝒜 unknot o).X 1) = 0 ∧
      (gen 𝒜 unknot o 0 (mk unknot (st0 1) [] []) ∈
        ((gradedComplex 𝒜 unknot o).X 0).deg n ↔ n = 1) ∧
      (gen 𝒜 unknot o 0 (mk unknot (st0 1) [] [loop]) ∈
        ((gradedComplex 𝒜 unknot o).X 0).deg n ↔ n = -1) := by
  have hn : (Finset.univ.filter fun k : Fin unknot.numCrossings => unknot.sign o k = -1).card =
      0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k => k.elim0)
  have hp : (Finset.univ.filter fun k : Fin unknot.numCrossings => unknot.sign o k = 1).card =
      0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k => k.elim0)
  have h (i : ℤ) := finrank_X 𝒜 unknot o 0 hn i
  have hd (s : EnhancedState unknot) (hs : s.height = 0 + (0 : ℕ)) :=
    gen_mem_deg_iff 𝒜 unknot o 0 0 hn hp 0 s hs n
  refine ⟨(h 0).trans (by decide), (h (-1)).trans (by decide), (h 1).trans (by decide),
    (hd _ (by decide)).trans ?_, (hd _ (by decide)).trans ?_⟩
  · rw [show (mk unknot (st0 1) [] []).qDegree = 1 by decide]; norm_num
  · rw [show (mk unknot (st0 1) [] [loop]).qDegree = -1 by decide]; norm_num

/-- Value (the unnormalized complex). The complex `C(D)`, the complex `shifted` without a shift,
of the curl with one negative crossing is `A → A ⊗ A{1}` in the places `0` and `1`: over a
non-zero ring the ranks are `2` and `4`, the generator `1` in place `0` has the degree `1` and
the generator `X ⊗ X` in place `1` the degree `-1`.  It is not the complex of the round circle
moved to other places: the unnormalized complex is not an invariant of the link. -/
theorem shifted_zero_kinkNeg [Nontrivial R] (n : ℤ) :
    Module.finrank R ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X 0) = 2 ∧
      Module.finrank R ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X 1) = 4 ∧
      Module.finrank R ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X (-1)) = 0 ∧
      (shiftedGen 𝒜 kinkNeg 0 0 0 (mk kinkNeg (nst false) [] []) ∈
        ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X 0).deg n ↔ n = 1) ∧
      (shiftedGen 𝒜 kinkNeg 0 0 1 (mk kinkNeg (nst true) [nd 0, nd 2] []) ∈
        ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X 1).deg n ↔ n = -1) := by
  have h (i : ℤ) := finrank_shifted_X 𝒜 kinkNeg 0 0 i
  have hd (i : ℤ) (s : EnhancedState kinkNeg) (hs : s.height = i + 0) :
      shiftedGen 𝒜 kinkNeg 0 0 i s ∈
          ((gradedComplex.shifted 𝒜 kinkNeg 0 0).X i).deg n ↔ n = s.qDegree := by
    have h1 := smul_shiftedGen_mem_deg_iff 𝒜 kinkNeg 0 0 i s hs 1 n
    rw [one_smul] at h1
    rw [h1]
    constructor
    · intro h2
      have := eq_zero_of_one_mem 𝒜 h2
      omega
    · intro h2
      rw [h2, sub_zero, sub_self]
      exact SetLike.GradedOne.one_mem
  refine ⟨(h 0).trans (by decide), (h 1).trans (by decide), (h (-1)).trans (by decide),
    (hd 0 _ (by decide)).trans ?_, (hd 1 _ (by decide)).trans ?_⟩
  · rw [show (mk kinkNeg (nst false) [] []).qDegree = 1 by decide]
  · rw [show (mk kinkNeg (nst true) [nd 0, nd 2] []).qDegree = -1 by decide]

end Curls

/-! ### A ring that does not lie in degree zero -/

/-- In the graded ring `ℤ[c]` the variable `c` is homogeneous of degree `2` only. -/
theorem c_mem_iff (k : ℤ) : GroundRing.c ∈ GroundRing.grading k ↔ k = 2 := by
  constructor
  · intro h
    exact MvPolynomial.IsWeightedHomogeneous.inj_right (MvPolynomial.X_ne_zero ())
      ((MvPolynomial.mem_weightedHomogeneousSubmodule ℤ _ _ _).1 h)
      (MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ())
  · rintro rfl
    exact c_mem

/-- Value (a ring that does not lie in degree zero). Over the ring `ℤ[c]` with `c` of degree
`2`, for the curl with one negative crossing, `c` times the generator `X` of the module in place
`-1` is homogeneous of degree `n` only for `n = -1`, the degree of the generator `1`: the
modules are graded over the graded ring, and multiplying by `c` raises the degree by `2`. -/
theorem smul_gen_mem_deg_groundRing (n : ℤ) :
    GroundRing.c • gen GroundRing.grading kinkNeg kinkNegOrientation (-1)
        (mk kinkNeg (nst false) [nd 0] []) ∈
      ((gradedComplex GroundRing.grading kinkNeg kinkNegOrientation).X (-1)).deg n ↔ n = -1 := by
  obtain ⟨-, -, hn, hp⟩ := KhovanovComplexSanity.card_sign_kink
  rw [smul_gen_mem_deg_iff GroundRing.grading kinkNeg kinkNegOrientation 1 0 hn hp (-1) _
    (by decide) GroundRing.c n, c_mem_iff,
    show (mk kinkNeg (nst false) [nd 0] []).qDegree = -1 by decide]
  constructor <;> intro h <;> omega


/-! ### Rings in degree zero -/

section DegreeZero

open GradedModule

variable (R : Type) [CommRing R] (D : PD) (o : D.Orientation)

/-- Link. Over a ring `R` that lies in degree zero the part of degree `j` of the
module in place `i` of the Khovanov complex of a diagram with `x` negative and `y` positive
crossings is the module `KhovanovB.bracketPiece R D (i + x) (j + 2x - y)` of the chains of
height `i + x` and degree `j + 2x - y`, a function on the enhanced states of one height being
continued by zero; and the differential is the Khovanov differential `KhovanovB.differential`
over `R`. -/
theorem exists_deg_addEquiv_bracketPiece (x y : ℕ)
    (hx : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card = x)
    (hy : (Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card = y) (j : ℤ) :
    ∃ e : ∀ i, ((gradedComplex (trivialGrading R) D o).X i).deg j ≃+
        ↥(bracketPiece R D (i + x) (j + 2 * x - y)),
      ∀ (i : ℤ) (f : ((gradedComplex (trivialGrading R) D o).X i).deg j),
        ((e (i + 1) ⟨((gradedComplex (trivialGrading R) D o).d i (i + 1)).1 f.1,
            GradedModuleCatB.hom_mem_deg _ f.2⟩ :
            ↥(bracketPiece R D (i + 1 + x) (j + 2 * x - y))) : EnhancedState D → R) =
          differential R D (e i f : ↥(bracketPiece R D (i + x) (j + 2 * x - y))) := by
  subst hx hy
  set a : ℤ := ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = -1).card : ℤ)
    with ha
  set b : ℤ := ((Finset.univ.filter fun k : Fin D.numCrossings => D.sign o k = 1).card : ℤ)
    with hb
  have hmem : ∀ (i : ℤ) (f : (gradedComplex (trivialGrading R) D o).X i),
      f ∈ ((gradedComplex (trivialGrading R) D o).X i).deg j ↔
        ∀ v : {s : EnhancedState D // s.height = i + a}, f v ≠ 0 →
          v.1.qDegree = j + 2 * a - b := by
    intro i f
    constructor
    · intro hf v hv
      by_contra hne
      have hv' : f v ∈ trivialGrading R (j - (v.1.qDegree - (2 * a - b))) := hf v
      exact hv ((mem_trivialGrading_of_ne (by omega)).1 hv')
    · intro hf v
      show f v ∈ trivialGrading R (j - (v.1.qDegree - (2 * a - b)))
      by_cases hv : f v = 0
      · rw [hv]
        exact zero_mem _
      · have e : j - (v.1.qDegree - (2 * a - b)) = 0 := by
          have := hf v hv
          omega
        rw [e]
        exact mem_trivialGrading_zero _
  have hext : ∀ (i : ℤ) (f : ((gradedComplex (trivialGrading R) D o).X i).deg j),
      (fun s : EnhancedState D => if h : s.height = i + a then f.1 ⟨s, h⟩ else 0) ∈
        bracketPiece R D (i + a) (j + 2 * a - b) := by
    intro i f s hs
    by_cases h : s.height = i + a
    · exact ⟨h, (hmem i f.1).1 f.2 ⟨s, h⟩ fun h0 => hs ((dif_pos h).trans h0)⟩
    · exact absurd (dif_neg h) hs
  have hres : ∀ (i : ℤ) (g : ↥(bracketPiece R D (i + a) (j + 2 * a - b))),
      (fun v : {s : EnhancedState D // s.height = i + a} => g.1 v.1) ∈
        ((gradedComplex (trivialGrading R) D o).X i).deg j :=
    fun i g => (hmem i _).2 fun v hv => (g.2 v.1 hv).2
  refine ⟨fun i =>
    { toFun := fun f => ⟨_, hext i f⟩
      invFun := fun g => ⟨_, hres i g⟩
      left_inv := fun f => Subtype.ext (funext fun v => dif_pos v.2)
      right_inv := fun g => Subtype.ext (funext fun s => ?_)
      map_add' := fun f g => Subtype.ext (funext fun s => ?_) }, fun i f => funext fun t => ?_⟩
  · show (if h : s.height = i + a then g.1 s else 0) = g.1 s
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (g.2 s (Ne.symm hne)).1
  · show (if h : s.height = i + a then f.1 ⟨s, h⟩ + g.1 ⟨s, h⟩ else 0) =
      (if h : s.height = i + a then f.1 ⟨s, h⟩ else 0) +
        (if h : s.height = i + a then g.1 ⟨s, h⟩ else 0)
    split_ifs
    · rfl
    · rw [add_zero]
  · show (if h : t.height = i + 1 + a then
        ((gradedComplex (trivialGrading R) D o).d i (i + 1)).1 f.1 ⟨t, h⟩ else 0) =
      differential R D
        (fun s : EnhancedState D => if h : s.height = i + a then f.1 ⟨s, h⟩ else 0) t
    rw [differential_apply]
    have hsum :
        ∑ s, (if h : s.height = i + a then f.1 ⟨s, h⟩ else 0) * (incidence D s t : R) =
        ∑ v : {s : EnhancedState D // s.height = i + a}, f.1 v * (incidence D v.1 t : R) := by
      have h1 : ∀ v : {s : EnhancedState D // s.height = i + a},
          f.1 v * (incidence D v.1 t : R) =
            (if h : v.1.height = i + a then f.1 ⟨v.1, h⟩ else 0) * (incidence D v.1 t : R) :=
        fun v => by rw [dif_pos v.2]
      rw [Finset.sum_congr rfl fun v _ => h1 v,
        ← Finset.sum_subtype (Finset.univ.filter fun s : EnhancedState D => s.height = i + a)
          (by simp)
          (fun s => (if h : s.height = i + a then f.1 ⟨s, h⟩ else 0) * (incidence D s t : R)),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with h
      · rfl
      · rw [zero_mul]
    rw [hsum]
    split_ifs with h
    · refine (shifted_d_apply (trivialGrading R) D a (2 * a - b) i (i + 1) rfl f.1
        ⟨t, h⟩).trans ?_
      rfl
    · symm
      refine Finset.sum_eq_zero fun v _ => ?_
      have h0 : incidence D v.1 t = 0 := by
        by_contra h0
        exact h (by rw [(incidence_ne_zero D.isPlanar h0).1, v.2]; ring)
      rw [h0, Int.cast_zero, mul_zero]

/-- Link. Over a ring `R` that lies in degree zero the part of degree `j` of the Khovanov
complex is the complex `KhovanovB.normalizedComplex R D o j`, the part of degree `j` of the
normalized complex over a ring without a grading: the modules are identified in every place,
and the differentials correspond. -/
theorem exists_deg_addEquiv_normalizedComplex (j : ℤ) :
    ∃ e : ∀ i, ((gradedComplex (trivialGrading R) D o).X i).deg j ≃+
        (normalizedComplex R D o j).X i,
      ∀ (i : ℤ) (f : ((gradedComplex (trivialGrading R) D o).X i).deg j),
        e (i + 1) ⟨((gradedComplex (trivialGrading R) D o).d i (i + 1)).1 f.1,
            GradedModuleCatB.hom_mem_deg _ f.2⟩ =
          ((normalizedComplex R D o j).d i (i + 1)).hom (e i f) := by
  obtain ⟨e₁, h₁, -⟩ :=
    NormalizedComplexSanity.exists_normalizedComplex_equiv R D o _ _ rfl rfl j
  obtain ⟨e₂, h₂⟩ := exists_deg_addEquiv_bracketPiece R D o _ _ rfl rfl j
  refine ⟨fun i => (e₂ i).trans (e₁ i).symm.toAddEquiv, fun i f => ?_⟩
  apply (e₁ (i + 1)).injective
  apply Subtype.ext
  rw [h₁ i]
  have k (r : ℤ) (z : ((gradedComplex (trivialGrading R) D o).X r).deg j) :
      e₁ r (((e₂ r).trans (e₁ r).symm.toAddEquiv) z) = e₂ r z :=
    (e₁ r).apply_symm_apply _
  rw [k, k]
  exact h₂ i f

/-- Link. Over the integers in degree zero the part of degree `j` of the Khovanov complex is
`KhovanovB.khovanovComplex D o j`, the part of quantum degree `j` of the Khovanov complex of the
oriented diagram over the integers. -/
theorem exists_deg_addEquiv_khovanovComplex (D : PD) (o : D.Orientation) (j : ℤ) :
    ∃ e : ∀ i, ((gradedComplex (trivialGrading ℤ) D o).X i).deg j ≃+
        (khovanovComplex D o j).X i,
      ∀ (i : ℤ) (f : ((gradedComplex (trivialGrading ℤ) D o).X i).deg j),
        e (i + 1) ⟨((gradedComplex (trivialGrading ℤ) D o).d i (i + 1)).1 f.1,
            GradedModuleCatB.hom_mem_deg _ f.2⟩ =
          ((khovanovComplex D o j).d i (i + 1)).hom (e i f) :=
  exists_deg_addEquiv_normalizedComplex ℤ D o j

end DegreeZero

end GradedComplexSanity

end KhovanovB
