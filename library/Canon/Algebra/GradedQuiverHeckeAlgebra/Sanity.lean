import Canon.Algebra.GradedQuiverHeckeAlgebra
import Canon.Algebra.QuiverHeckeAlgebra.Sanity
import Canon.LinearAlgebra.Matrix.CartanMatrix
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Tests for the graded quiver Hecke algebra `H_n^•(C)`

* The graded algebra `gradedAlgebra C d n` of a Cartan matrix `C` symmetrized by `d`: the
  generators have the degrees `0`, `2 d_{ν_a}` and `-b_{ν_i,ν_{i+1}}`, the parts multiply as in a
  graded algebra
  (`gradedMul_part`), they generate the algebra and are independent, and it is the only
  grading in which the generators have these degrees (`Grading.eq_gradedAlgebra_snd`), also in the
  source's setting of a Cartan matrix with a symmetriser
  (`Grading.eq_gradedAlgebra_snd_of_isCartanMatrix`).
* The ring `k^•`: the parameters `t_ij` are invertible (`smul_part_unitParameter`), the
  parameters `t_{i,j,r,s}` of the wrong weight are zero and kill every part of `H_n^•(C)`
  (`smul_part_eq_bot`), and those of the right weight are not zero and do not kill the part of
  degree `0` of `H_1^•(C)` (`smul_part_ne_bot`).
* Examples: type `A_1` with one strand (the parts of odd or negative degree are zero, a dot is
  not zero and is in no part of another degree than `2`, and `1_ν + x_{1,ν}` is not
  homogeneous) and with two strands (the crossing is not zero and has degree `-2`); the entry
  `Q_{0,1} = t_{0,1} u + t_{1,0} v` for type `A_2`; for type `B_2` with `d = (1, 2)`, the
  degrees, the entry `Q_{0,1} = t_{0,1} u ^ 2 + t_{1,0} v`, whose terms have degree `4`
  (`gradedMatrix_B_two_homogeneous`), and the product of two crossings
  (`cross_mul_cross_B_two`); for the affine matrix `!![2, -2; -2, 2]`, the parameter
  `t_{0,1,1,1}` that is left in `k^•` and the parameter `t_{0,1,1,0}` that is not; for the
  matrix `!![2, 0; 0, 2]`, the constant entry `Q_{0,1} = t_{0,1}`.
* The extension of scalars from `k_C` to `k^•`: the canonical map from `H_n(C)`, which sends
  the generators into the parts of their degrees and whose image spans `H_n^•(C)` over `k^•`
  (`exists_hom_parameterMatrix`), and its universal property (`satisfies_gradedMatrix_iff`).
-/

noncomputable section

namespace QuiverHeckeAlgebra

section Grading

variable {I : Type*} (C : Matrix I I ℤ) (d : I → ℤ) {n : ℕ}

/-- Each generator lies in the span of the products of generators of its degree. -/
theorem gen_mem_degreePart (g : Generator I n) :
    gen (gradedMatrix C d) g ∈ degreePart C d n (generatorDegree C d g) :=
  gen_mem_wordSpan (gradedMatrix C d) (generatorDegree C d) g

variable {C d}

/-- Degrees add in products of the spans. -/
theorem mul_mem_degreePart {m m' : ℤ} {x y : QuiverHeckeAlgebra (gradedMatrix C d) n}
    (hx : x ∈ degreePart C d n m) (hy : y ∈ degreePart C d n m') :
    x * y ∈ degreePart C d n (m + m') :=
  mul_mem_wordSpan hx hy

variable (C d n)

/-- The spans of the products of generators of all degrees generate `H_n^•(C)`. -/
theorem iSup_degreePart : ⨆ m, degreePart C d n m = ⊤ :=
  iSup_wordSpan (gradedMatrix C d) (generatorDegree C d)

variable {C d n}

/-- A grading of `H_n^•(C)` in which the generators have the degrees `generatorDegree C d` has
the spans of the products of generators of each degree as its parts: each part contains the
span, the spans generate the algebra, and the parts are independent. -/
theorem Grading.part_eq (G : Grading C d n) (m : ℤ) : G.1 m = degreePart C d n m := by
  let : AddCommGroup (QuiverHeckeAlgebra (gradedMatrix C d) n) :=
    Module.addCommMonoidToAddCommGroup (GradedBase C d)
  have key : ∀ w : List (Generator I n), w ≠ [] →
      ∃ y : QuiverHeckeAlgebra (gradedMatrix C d) n,
        (y : Envelope (gradedMatrix C d) n) = (w.map (Envelope.gen (gradedMatrix C d))).prod ∧
          y ∈ G.1 (w.map (generatorDegree C d)).sum := by
    intro w hw
    induction w with
    | nil => exact absurd rfl hw
    | cons g w ih =>
      by_cases hw' : w = []
      · subst hw'
        refine ⟨gen (gradedMatrix C d) g, ?_, ?_⟩
        · rw [List.map_singleton, List.prod_singleton]
          rfl
        · rw [List.map_singleton, List.sum_singleton]
          exact G.2.2.2 g
      · obtain ⟨y, hy, hy'⟩ := ih hw'
        refine ⟨gen (gradedMatrix C d) g * y, ?_, ?_⟩
        · rw [List.map_cons, List.prod_cons, ← hy]
          rfl
        · rw [List.map_cons, List.sum_cons]
          exact G.2.2.1 _ _ _ _ (G.2.2.2 g) hy'
  have hle' : ∀ m, degreePart C d n m ≤ G.1 m := by
    intro m
    refine Submodule.span_le.2 ?_
    rintro x ⟨w, hw, hm, hx⟩
    obtain ⟨y, hy, hy'⟩ := key w hw
    rw [← hm, show x = y from Subtype.ext (hx.trans hy.symm)]
    exact hy'
  refine le_antisymm (fun x hx => ?_) (hle' m)
  have hx0 : x ∈ degreePart C d n m ⊔ ⨆ (m') (_ : m' ≠ m), degreePart C d n m' := by
    rw [← iSup_split_single, iSup_degreePart]
    exact Submodule.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx0
  have hc' : c ∈ ⨆ (m') (_ : m' ≠ m), G.1 m' := (iSup₂_mono fun m' _ => hle' m') hc
  have hcm : c ∈ G.1 m := (Submodule.add_mem_iff_right _ (hle' m ha)).1 hx
  have hc0 : c = 0 :=
    Submodule.disjoint_def.1 (G.2.1.submodule_iSupIndep m) c hcm hc'
  rw [hc0, add_zero]
  exact ha

variable (h2 : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
  (hsym : ∀ i j, d i * C i j = d j * C j i)

/-- For a Cartan matrix `C` symmetrized by `d`, the grading of `gradedAlgebra C d n` is the only
grading of `H_n^•(C)` in which `1_ν` has degree `0`, the dot `x_{a,ν}` degree `2 d_{ν_a}` and
the crossing `τ_{i,ν}` degree `-b_{ν_i,ν_{i+1}}`. -/
theorem Grading.eq_gradedAlgebra_snd (G : Grading C d n) :
    G = (gradedAlgebra C d n h2 hle hsym).2 :=
  Subtype.ext (funext fun m => Grading.part_eq G m)

/-- The source's setting: for a Cartan matrix `C` with a symmetriser `d`, positive integers
`d i` that make `b i j = d i * C i j` symmetric, a grading of `H_n^•(C)` in which the
generators have the source's degrees is `gradedAlgebra C d n`. -/
theorem Grading.eq_gradedAlgebra_snd_of_isCartanMatrix {C : Matrix I I ℤ}
    (hC : C.IsCartanMatrix) (d : C.Symmetriser) (G : Grading C (fun i => (d i : ℤ)) n) :
    G = (gradedAlgebra C (fun i => (d i : ℤ)) n hC.diag hC.nonpos d.symm).2 :=
  G.eq_gradedAlgebra_snd hC.diag hC.nonpos d.symm

/-- In the graded algebra `gradedAlgebra C d n`, the idempotent `1_ν` has degree `0`. -/
theorem idem_mem_part (ν : Fin n → I) :
    idem (gradedMatrix C d) ν ∈ (gradedAlgebra C d n h2 hle hsym).2.1 0 :=
  gen_mem_degreePart C d (.idem ν)

/-- In the graded algebra `gradedAlgebra C d n`, the dot `x_{a,ν}` has degree `2 d_{ν_a}`. -/
theorem dot_mem_part (a : Fin n) (ν : Fin n → I) :
    dot (gradedMatrix C d) a ν ∈ (gradedAlgebra C d n h2 hle hsym).2.1 (2 * d (ν a)) :=
  gen_mem_degreePart C d (.dot a ν)

/-- In the graded algebra `gradedAlgebra C d n`, the crossing `τ_{i,ν}` has degree
`-b_{ν_i,ν_{i+1}}`. -/
theorem cross_mem_part (i : Fin (n - 1)) (ν : Fin n → I) :
    cross (gradedMatrix C d) i ν ∈
      (gradedAlgebra C d n h2 hle hsym).2.1 (-(d (ν (fst i)) * C (ν (fst i)) (ν (snd i)))) :=
  gen_mem_degreePart C d (.cross i ν)

/-- The parts of the graded algebra `gradedAlgebra C d n` multiply as in a graded algebra, in the
sense of Mathlib: the product of the parts of degrees `m` and `m'` lies in the part of degree
`m + m'`. -/
theorem gradedMul_part : SetLike.GradedMul (gradedAlgebra C d n h2 hle hsym).2.1 :=
  ⟨fun _ _ _ _ hx hy => (gradedAlgebra C d n h2 hle hsym).2.2.2.1 _ _ _ _ hx hy⟩

/-- The parts of the graded algebra `gradedAlgebra C d n` generate `H_n^•(C)`. -/
theorem iSup_part : ⨆ m, (gradedAlgebra C d n h2 hle hsym).2.1 m = ⊤ :=
  iSup_degreePart C d n

/-- The parts of the graded algebra `gradedAlgebra C d n` are independent. -/
theorem iSupIndep_part : iSupIndep (gradedAlgebra C d n h2 hle hsym).2.1 :=
  iSupIndep_wordSpan fun _ _ => exists_isHomogeneousOfDegree_of_relation C d h2 hle hsym

/-- In the graded algebra `gradedAlgebra C d n`, an element of two parts of different degrees is
zero. -/
theorem eq_zero_of_mem_part_of_mem {m m' : ℤ} (hm : m ≠ m')
    {x : QuiverHeckeAlgebra (gradedMatrix C d) n} (hx : x ∈ (gradedAlgebra C d n h2 hle hsym).2.1 m)
    (hx' : x ∈ (gradedAlgebra C d n h2 hle hsym).2.1 m') : x = 0 :=
  eq_zero_of_mem_wordSpan_of_mem
    (fun _ _ => exists_isHomogeneousOfDegree_of_relation C d h2 hle hsym) hm hx hx'

/-- For a Cartan matrix `C` symmetrized by `d`, the rule `g ↦ g T ^ deg g` gives a homomorphism
from the algebra with a unit that contains `H_n^•(C)` to its Laurent polynomials, and an element
of the part of degree `m` of `gradedAlgebra C d n` is multiplied by `T ^ m`. -/
theorem coaction_of_mem_part {m : ℤ} {x : QuiverHeckeAlgebra (gradedMatrix C d) n}
    (hx : x ∈ (gradedAlgebra C d n h2 hle hsym).2.1 m) :
    coaction (gradedMatrix C d) (generatorDegree C d)
        (fun _ _ => exists_isHomogeneousOfDegree_of_relation C d h2 hle hsym)
        (x : Envelope (gradedMatrix C d) n) =
      AddMonoidAlgebra.single m (x : Envelope (gradedMatrix C d) n) :=
  coaction_of_mem_wordSpan _ hx

end Grading

section Base

variable {I : Type*} (C : Matrix I I ℤ) (d : I → ℤ)

/-- The homomorphism from the ring of parameters `k_C` to `ℤ` with `t_ij ↦ 1` and with given
values of the parameters `t_{i,j,r,s}`. -/
def specialization (f : QuiverHecke.DefVar C → ℤ) : QuiverHecke.UnivBase C →+* ℤ :=
  MvPolynomial.eval₂Hom
    ((AddMonoidAlgebra.lift ℤ ℤ (QuiverHecke.UnitVar C →₀ ℤ) 1 :
      AddMonoidAlgebra ℤ (QuiverHecke.UnitVar C →₀ ℤ) →ₐ[ℤ] ℤ) :
      AddMonoidAlgebra ℤ (QuiverHecke.UnitVar C →₀ ℤ) →+* ℤ) f

/-- The ring `k^•` is as large as the polynomials in the parameters of the right weight: values
in `ℤ` of the parameters `t_{i,j,r,s}`, zero on those of the wrong weight, extend to a
homomorphism `k^• → ℤ` with `t_ij ↦ 1`. -/
theorem exists_ringHom_int (f : QuiverHecke.DefVar C → ℤ)
    (hf : ∀ (w : QuiverHecke.DefVar C) (i j : I) (p q : ℕ), w.1 = s((i, p), (j, q)) →
      d i * p + d j * q ≠ -(d i * C i j) → f w = 0) :
    ∃ φ : GradedBase C d →+* ℤ, (∀ i j h, φ (toGradedBase C d (unitParameter C i j h)) = 1) ∧
      ∀ i j h r s, φ (toGradedBase C d (mixedParameter C i j h r s)) =
        f ⟨s((i, r.1), (j, s.1)), i, j, r, s, h, r.2, s.2, rfl⟩ := by
  have hker : ∀ a ∈ weightIdeal C d, specialization C f a = 0 := by
    intro a ha
    have hle : weightIdeal C d ≤ RingHom.ker (specialization C f) := by
      refine Ideal.span_le.2 ?_
      rintro x ⟨i, j, h, r, s, hne, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, specialization, mixedParameter,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact hf _ i j r s rfl hne
    exact hle ha
  refine ⟨Ideal.Quotient.lift _ (specialization C f) hker, fun i j h => ?_, fun i j h r s => ?_⟩
  · change Ideal.Quotient.lift _ (specialization C f) hker (Ideal.Quotient.mk _ _) = 1
    rw [Ideal.Quotient.lift_mk, specialization, unitParameter, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
    change AddMonoidAlgebra.lift ℤ ℤ _ 1 (AddMonoidAlgebra.single _ 1) = 1
    rw [AddMonoidAlgebra.lift_single]
    simp
  · change Ideal.Quotient.lift _ (specialization C f) hker (Ideal.Quotient.mk _ _) = _
    rw [Ideal.Quotient.lift_mk, specialization, mixedParameter, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X]

/-- The ring `k^•` is not zero. -/
theorem nontrivial_gradedBase : Nontrivial (GradedBase C d) := by
  obtain ⟨φ, -, -⟩ := exists_ringHom_int C d (fun _ => 0) fun _ _ _ _ _ _ _ => rfl
  exact φ.domain_nontrivial

/-- The parameters `t_ij` are invertible in `k^•`. -/
theorem isUnit_unitParameter (i j : I) (h : i ≠ j) :
    IsUnit (toGradedBase C d (unitParameter C i j h)) := by
  have h1 : IsUnit (AddMonoidAlgebra.single
      (Finsupp.single (Quot.mk _ ⟨(i, j), h⟩ : QuiverHecke.UnitVar C) (1 : ℤ)) (1 : ℤ)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single
      (Finsupp.single (Quot.mk _ ⟨(i, j), h⟩ : QuiverHecke.UnitVar C) (-1 : ℤ)) (1 : ℤ)) ?_
    rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, mul_one, AddMonoidAlgebra.one_def]
  exact (h1.map MvPolynomial.C).map (toGradedBase C d)

/-- The parameters `t_ij` and `t_ji` are equal if `a_ij = 0`. -/
theorem unitParameter_comm {i j : I} (h : i ≠ j) (h0 : C i j = 0) :
    unitParameter C i j h = unitParameter C j i h.symm := by
  have e : (Quot.mk _ ⟨(i, j), h⟩ : QuiverHecke.UnitVar C) = Quot.mk _ ⟨(j, i), h.symm⟩ :=
    Quot.sound ⟨h0, rfl⟩
  rw [unitParameter, unitParameter, e]

/-- The parameters `t_{j,i,s,r}` and `t_{i,j,r,s}` are equal. -/
theorem mixedParameter_symm {i j : I} (h : i ≠ j) (r : Fin (-C i j).toNat)
    (s : Fin (-C j i).toNat) :
    mixedParameter C j i h.symm s r = mixedParameter C i j h r s := by
  have e : (⟨s((j, s.1), (i, r.1)), j, i, s, r, h.symm, s.2, r.2, rfl⟩ : QuiverHecke.DefVar C) =
      ⟨s((i, r.1), (j, s.1)), i, j, r, s, h, r.2, s.2, rfl⟩ :=
    Subtype.ext Sym2.eq_swap
  rw [mixedParameter, mixedParameter, e]

/-- For a Cartan matrix `C` symmetrized by `d`, a parameter `t_{i,j,r,s}` whose weight
`d i * r + d j * s` is `-b i j` is not zero in `k^•`. -/
theorem mixedParameter_ne_zero (hsym : ∀ i j, d i * C i j = d j * C j i) {i j : I} (h : i ≠ j)
    (r : Fin (-C i j).toNat) (s : Fin (-C j i).toNat)
    (hw : d i * (r : ℕ) + d j * (s : ℕ) = -(d i * C i j)) :
    toGradedBase C d (mixedParameter C i j h r s) ≠ 0 := by
  classical
  obtain ⟨φ, -, hφ⟩ := exists_ringHom_int C d
    (fun w => if w.1 = s((i, r.1), (j, s.1)) then 1 else 0) (by
      intro w i' j' p q hw' hne
      refine if_neg fun heq => hne ?_
      rw [hw'] at heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact hw
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [hsym i' j', add_comm]
        exact hw)
  intro h0
  have h1 := hφ i j h r s
  rw [h0, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

end Base

section OneStrand

variable {I : Type*} (C : Matrix I I ℤ) (d : I → ℤ)

/-- On one strand the dots of `H_1^•(C)` are not zero. -/
theorem dot_gradedMatrix_ne_zero (ν : Fin 1 → I) : dot (gradedMatrix C d) 0 ν ≠ 0 := by
  classical
  have := nontrivial_gradedBase C d
  obtain ⟨ρ, -, hρ, -⟩ := exists_hom_polynomial (gradedMatrix C d) ν
  intro h
  rw [h, map_zero] at hρ
  exact Polynomial.X_ne_zero hρ.symm

/-- On one strand the idempotents `1_ν` of `H_1^•(C)` are not zero. -/
theorem idem_gradedMatrix_ne_zero (ν : Fin 1 → I) : idem (gradedMatrix C d) ν ≠ 0 := by
  classical
  have := nontrivial_gradedBase C d
  obtain ⟨ρ, hρ, -, -⟩ := exists_hom_polynomial (gradedMatrix C d) ν
  intro h
  rw [h, map_zero] at hρ
  exact one_ne_zero hρ.symm

variable {C d} (h2 : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
  (hsym : ∀ i j, d i * C i j = d j * C j i)

/-- For a Cartan matrix `C` symmetrized by `d` and one strand, a dot is in no part of a degree
other than `2 d_{ν_1}`. -/
theorem dot_notMem_part (ν : Fin 1 → I) {m : ℤ} (hm : m ≠ 2 * d (ν 0)) :
    dot (gradedMatrix C d) 0 ν ∉ (gradedAlgebra C d 1 h2 hle hsym).2.1 m := fun h =>
  dot_gradedMatrix_ne_zero C d ν
    (eq_zero_of_mem_part_of_mem h2 hle hsym hm h (dot_mem_part h2 hle hsym 0 ν))

/-- For a Cartan matrix `C` symmetrized by `d` and one strand, `1_ν` is in no part of a degree
other than `0`. -/
theorem idem_notMem_part (ν : Fin 1 → I) {m : ℤ} (hm : m ≠ 0) :
    idem (gradedMatrix C d) ν ∉ (gradedAlgebra C d 1 h2 hle hsym).2.1 m := fun h =>
  idem_gradedMatrix_ne_zero C d ν
    (eq_zero_of_mem_part_of_mem h2 hle hsym hm h (idem_mem_part h2 hle hsym ν))

/-- For a Cartan matrix `C` symmetrized by `d` and one strand, the sum `1_ν + x_{1,ν}` is not
homogeneous, if `d_{ν_1}` is not zero: it lies in no part. -/
theorem idem_add_dot_notMem_part (ν : Fin 1 → I) (hd : d (ν 0) ≠ 0) (m : ℤ) :
    idem (gradedMatrix C d) ν + dot (gradedMatrix C d) 0 ν ∉
      (gradedAlgebra C d 1 h2 hle hsym).2.1 m := by
  intro h
  have h1 := coaction_of_mem_part h2 hle hsym h
  rw [AddMemClass.coe_add, map_add,
    coaction_of_mem_part h2 hle hsym (idem_mem_part h2 hle hsym ν),
    coaction_of_mem_part h2 hle hsym (dot_mem_part h2 hle hsym 0 ν)] at h1
  have hd' : (2 * d (ν 0) : ℤ) ≠ 0 := by omega
  by_cases hm : m = 0
  · have h3 := congrArg (fun f => f.coeff (2 * d (ν 0))) h1
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd', hm, zero_add] at h3
    exact dot_gradedMatrix_ne_zero C d ν (Subtype.ext h3)
  · have h3 := congrArg (fun f => f.coeff 0) h1
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd'.symm,
      Finsupp.single_eq_of_ne (Ne.symm hm), add_zero] at h3
    exact idem_gradedMatrix_ne_zero C d ν (Subtype.ext h3)

end OneStrand

section Weights

open scoped Pointwise

variable {I : Type*} {C : Matrix I I ℤ} {d : I → ℤ} (h2 : ∀ i, C i i = 2)
  (hle : ∀ i j, i ≠ j → C i j ≤ 0) (hsym : ∀ i j, d i * C i j = d j * C j i)

/-- A parameter `t_{i,j,r,s}` whose weight `d i * r + d j * s` is not `-b i j` is zero in `k^•`:
it kills every part of `H_n^•(C)`. -/
theorem smul_part_eq_bot {i j : I} (h : i ≠ j) (r : Fin (-C i j).toNat)
    (s : Fin (-C j i).toNat) (hne : d i * (r : ℕ) + d j * (s : ℕ) ≠ -(d i * C i j)) (n : ℕ)
    (m : ℤ) :
    toGradedBase C d (mixedParameter C i j h r s) • (gradedAlgebra C d n h2 hle hsym).2.1 m =
      ⊥ := by
  rw [mixedParameter_eq_zero C d h r s hne, zero_smul, Submodule.zero_eq_bot]

/-- A parameter `t_{i,j,r,s}` whose weight `d i * r + d j * s` is `-b i j` is not zero in `k^•`:
it does not kill the part of degree `0` of `H_1^•(C)`, which contains the idempotents `1_ν`. -/
theorem smul_part_ne_bot {i j : I} (h : i ≠ j) (r : Fin (-C i j).toNat)
    (s : Fin (-C j i).toNat) (hw : d i * (r : ℕ) + d j * (s : ℕ) = -(d i * C i j)) :
    toGradedBase C d (mixedParameter C i j h r s) • (gradedAlgebra C d 1 h2 hle hsym).2.1 0 ≠
      ⊥ := by
  classical
  intro h0
  have hmem : toGradedBase C d (mixedParameter C i j h r s) •
      idem (gradedMatrix C d) (fun _ : Fin 1 => i) ∈
        toGradedBase C d (mixedParameter C i j h r s) • (gradedAlgebra C d 1 h2 hle hsym).2.1 0 :=
    Submodule.smul_mem_pointwise_smul _ _ _ (idem_mem_part h2 hle hsym _)
  rw [h0, Submodule.mem_bot] at hmem
  obtain ⟨ρ, hρ, -, -⟩ := exists_hom_polynomial (gradedMatrix C d) fun _ : Fin 1 => i
  have h1 := congrArg ρ hmem
  rw [map_smul, hρ, map_zero, Algebra.smul_def, mul_one, Polynomial.algebraMap_eq,
    Polynomial.C_eq_zero] at h1
  exact mixedParameter_ne_zero C d hsym h r s hw h1

/-- The parameters `t_ij` are invertible in `k^•`: multiplication by `t_ij` carries each part of
`H_n^•(C)` onto itself. -/
theorem smul_part_unitParameter (i j : I) (h : i ≠ j) (n : ℕ) (m : ℤ) :
    toGradedBase C d (unitParameter C i j h) • (gradedAlgebra C d n h2 hle hsym).2.1 m =
      (gradedAlgebra C d n h2 hle hsym).2.1 m := by
  obtain ⟨u, hu⟩ := isUnit_unitParameter C d i j h
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    exact Submodule.smul_mem _ _ hy
  · have hx' : x = toGradedBase C d (unitParameter C i j h) • ((↑u⁻¹ : GradedBase C d) • x) := by
      rw [← hu, smul_smul, Units.mul_inv, one_smul]
    rw [hx']
    exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hx)

end Weights

section Affine

open scoped Pointwise

variable {C : Matrix (Fin 2) (Fin 2) ℤ} (h2 : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
  (hsym : ∀ i j, (1 : Fin 2 → ℤ) i * C i j = (1 : Fin 2 → ℤ) j * C j i)

/-- For the Cartan matrix `!![2, -2; -2, 2]` of affine type with `d = 1`, the parameter
`t_{0,1,1,1}`, of weight `2 = -b_{0,1}`, is not zero in `k^•`, so that `Q_{0,1}` has a term in
`u v` over `k^•`: it does not kill the part of degree `0` of `H_1^•(C)`. -/
theorem smul_part_affine_ne_bot (hC : C = !![2, -2; -2, 2]) (h : (0 : Fin 2) ≠ 1)
    (r : Fin (-C 0 1).toNat) (s : Fin (-C 1 0).toNat) (hr : (r : ℕ) = 1) (hs : (s : ℕ) = 1) :
    toGradedBase C 1 (mixedParameter C 0 1 h r s) • (gradedAlgebra C 1 1 h2 hle hsym).2.1 0 ≠
      ⊥ := by
  refine smul_part_ne_bot h2 hle hsym h r s ?_
  subst hC
  rw [hr, hs]
  decide

/-- For the Cartan matrix `!![2, -2; -2, 2]` of affine type with `d = 1`, the parameter
`t_{0,1,1,0}`, of weight `1`, not `-b_{0,1} = 2`, is zero in `k^•`, so that `Q_{0,1}` has no
term in `u` over `k^•`: it kills every part of `H_n^•(C)`. -/
theorem smul_part_affine_eq_bot (hC : C = !![2, -2; -2, 2]) (h : (0 : Fin 2) ≠ 1)
    (r : Fin (-C 0 1).toNat) (s : Fin (-C 1 0).toNat) (hr : (r : ℕ) = 1) (hs : (s : ℕ) = 0)
    (n : ℕ) (m : ℤ) :
    toGradedBase C 1 (mixedParameter C 0 1 h r s) • (gradedAlgebra C 1 n h2 hle hsym).2.1 m =
      ⊥ := by
  refine smul_part_eq_bot h2 hle hsym h r s ?_ n m
  subst hC
  rw [hr, hs]
  decide

end Affine

section Orthogonal

variable {C : Matrix (Fin 2) (Fin 2) ℤ} (h2 : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
  (hsym : ∀ i j, (1 : Fin 2 → ℤ) i * C i j = (1 : Fin 2 → ℤ) j * C j i)

/-- For the Cartan matrix `!![2, 0; 0, 2]` of type `A_1 × A_1` with `d = 1`, the entry `Q_{0,1}`
is the constant `t_{0,1}`, and the product of the two crossings of strands of the colours `0`
and `1` lies in the part of degree `0`: each of the crossings has degree `-b_{0,1} = 0`. -/
theorem gradedMatrix_orthogonal (hC : C = !![2, 0; 0, 2]) (h : (0 : Fin 2) ≠ 1) :
    gradedMatrix C 1 0 1 = MvPolynomial.C (toGradedBase C 1 (unitParameter C 0 1 h)) ∧
      cross (gradedMatrix C 1) (0 : Fin 1) ![1, 0] * cross (gradedMatrix C 1) (0 : Fin 1) ![0, 1] ∈
        (gradedAlgebra C 1 2 h2 hle hsym).2.1 0 := by
  classical
  subst hC
  refine ⟨?_, ?_⟩
  · rw [gradedMatrix_apply_of_ne _ 1 h, if_pos (by decide)]
    rfl
  · have h1 := mul_mem_degreePart
      (gen_mem_degreePart !![2, 0; 0, 2] 1 (.cross (0 : Fin 1) ![1, 0] : Generator (Fin 2) 2))
      (gen_mem_degreePart !![2, 0; 0, 2] 1 (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2))
    have e : generatorDegree !![2, 0; 0, 2] 1 (.cross (0 : Fin 1) ![1, 0] : Generator (Fin 2) 2) +
        generatorDegree !![2, 0; 0, 2] 1 (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2) =
          0 := by
      decide
    rw [e] at h1
    exact h1

end Orthogonal

section TypeA

open CartanMatrix

/-- The diagonal of the Cartan matrix of type `A` is `2`. -/
theorem A_apply_self (l : ℕ) (i : Fin l) : A l i i = 2 :=
  congrFun (A_diag l) i

/-- The Cartan matrix of type `A` is symmetrized by `d = 1`. -/
theorem one_mul_A_apply (l : ℕ) (i j : Fin l) :
    (1 : Fin l → ℤ) i * A l i j = (1 : Fin l → ℤ) j * A l j i := by
  rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul, (A_isSymm l).apply i j]

/-- The graded quiver Hecke algebra `H_n^•(C)` of the Cartan matrix `C` of type `A_l`, which
`d = 1` symmetrizes. -/
def gradingA (l n : ℕ) : Grading (A l) 1 n :=
  (gradedAlgebra (A l) 1 n (A_apply_self l) (A_apply_le_zero_of_ne (n := l))
    (one_mul_A_apply l)).2

/-- For `C` of type `A_1` and one strand, the sum of the degrees of a list of generators is even
and at least `0`: there are no crossings, and the dots have degree `2`. -/
theorem even_and_nonneg_sum_generatorDegree (w : List (Generator (Fin 1) 1)) :
    Even (w.map (generatorDegree (A 1) 1)).sum ∧ 0 ≤ (w.map (generatorDegree (A 1) 1)).sum := by
  induction w with
  | nil => exact ⟨⟨0, rfl⟩, le_rfl⟩
  | cons g w ih =>
    rw [List.map_cons, List.sum_cons]
    rcases g with ν | ⟨a, ν⟩ | ⟨i, ν⟩
    · exact ⟨(show Even (0 : ℤ) from ⟨0, rfl⟩).add ih.1, add_nonneg le_rfl ih.2⟩
    · exact ⟨(show Even (2 * 1 : ℤ) from ⟨1, rfl⟩).add ih.1,
        add_nonneg (show (0 : ℤ) ≤ 2 * 1 by norm_num) ih.2⟩
    · exact i.elim0

/-- For `C` of type `A_1` and one strand, the parts of odd degree and those of negative degree
are zero. -/
theorem part_gradingA_one_eq_bot {m : ℤ} (hm : m < 0 ∨ Odd m) : (gradingA 1 1).1 m = ⊥ := by
  refine (Submodule.span_eq_bot).2 fun x hx => ?_
  obtain ⟨w, -, hw, -⟩ := hx
  obtain ⟨he, h0⟩ := even_and_nonneg_sum_generatorDegree w
  rw [hw] at he h0
  rcases hm with hm | hm
  · omega
  · exact absurd he (Int.not_even_iff_odd.2 hm)

/-- For `C` of type `A_1` and one strand, the dot has degree `2`. -/
theorem dot_mem_part_gradingA_one (ν : Fin 1 → Fin 1) :
    dot (gradedMatrix (A 1) 1) 0 ν ∈ (gradingA 1 1).1 2 :=
  gen_mem_degreePart (A 1) 1 (.dot 0 ν)

/-- For `C` of type `A_1` and one strand, the part of degree `2` is not zero. -/
theorem part_gradingA_one_two_ne_bot : (gradingA 1 1).1 2 ≠ ⊥ := fun h =>
  dot_gradedMatrix_ne_zero (A 1) 1 0
    ((Submodule.mem_bot _).1 (h ▸ dot_mem_part_gradingA_one 0))

/-- Matrices for the generators of `H_2(Q)` with one colour and `Q = 0`, the nil Hecke algebra
of two strands: on a module of rank `2` with a basis `e₀, e₁`, the idempotent is the identity,
`x_1 : e₀ ↦ e₁`, `x_2 = -x_1` and `τ_1 : e₁ ↦ -e₀`. -/
def nilHecke (k : Type*) [CommRing k] : Generator (Fin 1) 2 → Matrix (Fin 2) (Fin 2) k
  | .idem _ => 1
  | .dot a _ => if a = 0 then !![0, 0; 1, 0] else !![0, 0; -1, 0]
  | .cross _ _ => !![0, -1; 0, 0]

/-- The matrices `nilHecke k` satisfy the relations of `H_2(Q)` when `Q = 0`. -/
theorem satisfies_nilHecke {k : Type*} [CommRing k]
    (Q : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) k)) (hQ : ∀ i, Q i i = 0) :
    Satisfies Q (nilHecke k) := by
  intro p q h
  rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
    ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩
  · simp [nilHecke, Subsingleton.elim ν ν']
  · simp [nilHecke]
  · simp [nilHecke]
  · fin_cases a <;> fin_cases b <;> simp [nilHecke]
  · have h0 : Q (ν (fst i)) (ν (snd i)) = 0 := by
      rw [Subsingleton.elim (ν (snd i)) (ν (fst i))]
      exact hQ _
    simp [nilHecke, h0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · exfalso
    have := i.2
    have := j.2
    omega
  · exfalso
    have := i.2
    have := j.2
    omega
  · have hi : i = (0 : Fin 1) := Fin.ext (by have := i.2; omega)
    subst hi
    have hν' : ν 0 = ν 1 := Subsingleton.elim _ _
    fin_cases a
    · simp [nilHecke, fst, snd, swap, hν']
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    · simp [nilHecke, fst, snd, swap, hν']
      ext a b
      fin_cases a <;> fin_cases b <;> simp

/-- For `C` of type `A_1` and two strands, the crossing is not zero. -/
theorem cross_A_one_ne_zero (ν : Fin 2 → Fin 1) :
    cross (gradedMatrix (A 1) 1) (0 : Fin 1) ν ≠ 0 := by
  have := nontrivial_gradedBase (A 1) 1
  intro h
  have h1 := lift_gen (nilHecke (GradedBase (A 1) 1))
    (satisfies_nilHecke _ (gradedMatrix_apply_self (A 1) 1)) (.cross (0 : Fin 1) ν)
  change lift _ _ (cross (gradedMatrix (A 1) 1) (0 : Fin 1) ν) = !![0, -1; 0, 0] at h1
  rw [h, map_zero] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp at h2

/-- For `C` of type `A_1` and two strands, the crossing has degree `-2`. -/
theorem cross_mem_part_gradingA_one (ν : Fin 2 → Fin 1) :
    cross (gradedMatrix (A 1) 1) (0 : Fin 1) ν ∈ (gradingA 1 2).1 (-2) := by
  have h := gen_mem_degreePart (A 1) 1 (.cross (0 : Fin 1) ν)
  have e : generatorDegree (A 1) 1 (.cross (0 : Fin 1) ν) = -2 := by
    change -((1 : Fin 1 → ℤ) (ν (fst (0 : Fin 1))) *
      A 1 (ν (fst (0 : Fin 1))) (ν (snd (0 : Fin 1)))) = -2
    rw [Subsingleton.elim (ν (snd (0 : Fin 1))) (ν (fst (0 : Fin 1))), A_apply_self, Pi.one_apply,
      one_mul]
  rw [e] at h
  exact h

/-- For `C` of type `A_1` and two strands, the part of degree `-2` is not zero: the grading is
not by natural numbers. -/
theorem part_gradingA_one_neg_two_ne_bot : (gradingA 1 2).1 (-2) ≠ ⊥ := fun h =>
  cross_A_one_ne_zero 0 ((Submodule.mem_bot _).1 (h ▸ cross_mem_part_gradingA_one 0))

/-- For `C` of type `A_2` with `d = 1`, the polynomial `Q_{0,1}` over `k^•` is
`t_{0,1} u + t_{1,0} v`: the parameter `t_{0,1,0,0}` of the constant term has the weight `0`,
not `-b_{0,1} = 1`, and is zero in `k^•`. -/
theorem gradedMatrix_A_two :
    gradedMatrix (A 2) 1 0 1 =
      MvPolynomial.monomial (Finsupp.single 0 1)
          (toGradedBase (A 2) 1 (unitParameter (A 2) 0 1 (by decide))) +
        MvPolynomial.monomial (Finsupp.single 1 1)
          (toGradedBase (A 2) 1 (unitParameter (A 2) 1 0 (by decide))) := by
  classical
  rw [gradedMatrix_apply_of_ne (A 2) 1 (by decide : (0 : Fin 2) ≠ 1), if_neg (by decide)]
  have e1 : (-A 2 0 1).toNat = 1 := by decide
  have e2 : (-A 2 1 0).toNat = 1 := by decide
  refine (add_eq_left.2 (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_)).trans ?_
  · rw [mixedParameter_eq_zero, map_zero]
    have hr : (r : ℕ) < (-A 2 0 1).toNat := r.2
    have hs : (s : ℕ) < (-A 2 1 0).toNat := s.2
    have e : -((1 : Fin 2 → ℤ) 0 * A 2 0 1) = 1 := by decide
    rw [e, Pi.one_apply, Pi.one_apply]
    omega
  · rw [e1, e2]

/-- For `C` of type `A_2` with `d = 1` and two strands of the colours `0` and `1`, the entry
`Q_{0,1}` is `t_{0,1} u + t_{1,0} v` over `k^•`, and the two dots and the product of the two
crossings lie in the part of degree `2`: the relation for this product is homogeneous. -/
theorem gradedMatrix_A_two_homogeneous :
    gradedMatrix (A 2) 1 0 1 =
        MvPolynomial.monomial (Finsupp.single 0 1)
            (toGradedBase (A 2) 1 (unitParameter (A 2) 0 1 (by decide))) +
          MvPolynomial.monomial (Finsupp.single 1 1)
            (toGradedBase (A 2) 1 (unitParameter (A 2) 1 0 (by decide))) ∧
      dot (gradedMatrix (A 2) 1) 0 ![0, 1] ∈ (gradingA 2 2).1 2 ∧
      dot (gradedMatrix (A 2) 1) 1 ![0, 1] ∈ (gradingA 2 2).1 2 ∧
      cross (gradedMatrix (A 2) 1) (0 : Fin 1) ![1, 0] *
        cross (gradedMatrix (A 2) 1) (0 : Fin 1) ![0, 1] ∈ (gradingA 2 2).1 2 := by
  refine ⟨gradedMatrix_A_two, ?_, ?_, ?_⟩
  · exact gen_mem_degreePart (A 2) 1 (.dot 0 ![0, 1] : Generator (Fin 2) 2)
  · exact gen_mem_degreePart (A 2) 1 (.dot 1 ![0, 1] : Generator (Fin 2) 2)
  · have h1 := mul_mem_degreePart
      (gen_mem_degreePart (A 2) 1 (.cross (0 : Fin 1) ![1, 0] : Generator (Fin 2) 2))
      (gen_mem_degreePart (A 2) 1 (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2))
    exact h1

end TypeA

section TypeB

open CartanMatrix

/-- The Cartan matrix of type `B_2` is symmetrized by `d = (1, 2)`. -/
theorem mul_B_two_apply (i j : Fin 2) :
    (![1, 2] : Fin 2 → ℤ) i * B 2 i j = (![1, 2] : Fin 2 → ℤ) j * B 2 j i := by
  fin_cases i <;> fin_cases j <;> decide

/-- The graded quiver Hecke algebra `H_n^•(C)` of the Cartan matrix `C` of type `B_2`, which
`d = (1, 2)` symmetrizes. -/
def gradingB (n : ℕ) : Grading (B 2) ![1, 2] n :=
  (gradedAlgebra (B 2) ![1, 2] n (B_diag 2) (B_off_diag_nonpos 2) mul_B_two_apply).2

/-- For `C` of type `B_2` with `d = (1, 2)`, the dot on a strand of the colour `1` has degree
`4`. -/
theorem generatorDegree_dot_B_two :
    generatorDegree (B 2) ![1, 2] (.dot 0 ![1, 0] : Generator (Fin 2) 2) = 4 := by
  decide

/-- For `C` of type `B_2` with `d = (1, 2)`, the dot on a strand of the colour `0` has degree
`2`. -/
theorem generatorDegree_dot_B_two' :
    generatorDegree (B 2) ![1, 2] (.dot 1 ![1, 0] : Generator (Fin 2) 2) = 2 := by
  decide

/-- For `C` of type `B_2` with `d = (1, 2)`, the crossing of strands of the colours `0` and `1`
has degree `2 = -b_{0,1}`, where `b_{0,1} = d_0 a_{0,1} = -2`. -/
theorem generatorDegree_cross_B_two :
    generatorDegree (B 2) ![1, 2] (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2) = 2 := by
  decide

/-- For `C` of type `B_2` with `d = (1, 2)`, the crossing of strands of the colours `1` and `0`
has degree `2 = -b_{1,0}`, where `b_{1,0} = d_1 a_{1,0} = -2`. -/
theorem generatorDegree_cross_B_two' :
    generatorDegree (B 2) ![1, 2] (.cross (0 : Fin 1) ![1, 0] : Generator (Fin 2) 2) = 2 := by
  decide

/-- For `C` of type `B_2` with `d = (1, 2)`, the crossing of two strands of the colour `1` has
degree `-4`. -/
theorem generatorDegree_cross_B_two'' :
    generatorDegree (B 2) ![1, 2] (.cross (0 : Fin 1) ![1, 1] : Generator (Fin 2) 2) = -4 := by
  decide

/-- For `C` of type `B_2` with `d = (1, 2)`: the dot on a strand of the colour `1` lies in the
part of degree `4 = 2 d_1`, the dot on a strand of the colour `0` in the part of degree
`2 = 2 d_0`, the crossing of strands of the colours `0` and `1` in the part of degree
`2 = -b_{0,1}`, where `b_{0,1} = d_0 a_{0,1} = -2`, and the crossing of two strands of the
colour `1` in the part of degree `-4 = -b_{1,1}`. -/
theorem mem_part_gradingB :
    dot (gradedMatrix (B 2) ![1, 2]) 0 ![1, 0] ∈ (gradingB 2).1 4 ∧
      dot (gradedMatrix (B 2) ![1, 2]) 1 ![1, 0] ∈ (gradingB 2).1 2 ∧
      cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![0, 1] ∈ (gradingB 2).1 2 ∧
      cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![1, 1] ∈ (gradingB 2).1 (-4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := gen_mem_degreePart (B 2) ![1, 2] (.dot 0 ![1, 0] : Generator (Fin 2) 2)
    rwa [generatorDegree_dot_B_two] at h
  · have h := gen_mem_degreePart (B 2) ![1, 2] (.dot 1 ![1, 0] : Generator (Fin 2) 2)
    rwa [generatorDegree_dot_B_two'] at h
  · have h := gen_mem_degreePart (B 2) ![1, 2] (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2)
    rwa [generatorDegree_cross_B_two] at h
  · have h := gen_mem_degreePart (B 2) ![1, 2] (.cross (0 : Fin 1) ![1, 1] : Generator (Fin 2) 2)
    rwa [generatorDegree_cross_B_two''] at h

/-- For `C` of type `B_2` with `d = (1, 2)`, the polynomial `Q_{0,1}` over `k^•` is
`t_{0,1} u ^ 2 + t_{1,0} v`: the parameters `t_{0,1,0,0}` and `t_{0,1,1,0}`, of the weights `0`
and `1`, not `-b_{0,1} = 2`, are zero in `k^•`. -/
theorem gradedMatrix_B_two (h : (0 : Fin 2) ≠ 1) :
    gradedMatrix (B 2) ![1, 2] 0 1 =
      MvPolynomial.monomial (Finsupp.single 0 2)
          (toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 0 1 h)) +
        MvPolynomial.monomial (Finsupp.single 1 1)
          (toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 1 0 h.symm)) := by
  classical
  rw [gradedMatrix_apply_of_ne (B 2) ![1, 2] h, if_neg (by decide)]
  have e1 : (-B 2 0 1).toNat = 2 := by decide
  have e2 : (-B 2 1 0).toNat = 1 := by decide
  refine (add_eq_left.2 (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_)).trans ?_
  · rw [mixedParameter_eq_zero, map_zero]
    have hr : (r : ℕ) < (-B 2 0 1).toNat := r.2
    have hs : (s : ℕ) < (-B 2 1 0).toNat := s.2
    have e : -((![1, 2] : Fin 2 → ℤ) 0 * B 2 0 1) = 2 := by decide
    have e0 : (![1, 2] : Fin 2 → ℤ) 0 = 1 := rfl
    have e1' : (![1, 2] : Fin 2 → ℤ) 1 = 2 := rfl
    rw [e, e0, e1']
    omega
  · rw [e1, e2]

/-- For `C` of type `B_2` with `d = (1, 2)` and two strands of the colours `0` and `1`, the
entry `Q_{0,1}` is `t_{0,1} u ^ 2 + t_{1,0} v` over `k^•`, and the two terms `x_1 ^ 2` and `x_2`
of its value at the dots lie in the part of degree `4`, twice the degree `2` of a crossing:
the relation for the product of the two crossings is homogeneous. -/
theorem gradedMatrix_B_two_homogeneous (h : (0 : Fin 2) ≠ 1) :
    gradedMatrix (B 2) ![1, 2] 0 1 =
        MvPolynomial.monomial (Finsupp.single 0 2)
            (toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 0 1 h)) +
          MvPolynomial.monomial (Finsupp.single 1 1)
            (toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 1 0 h.symm)) ∧
      dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] * dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] ∈
        (gradingB 2).1 4 ∧
      dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] ∈ (gradingB 2).1 4 := by
  refine ⟨gradedMatrix_B_two h, ?_, ?_⟩
  · have h1 := mul_mem_degreePart
      (gen_mem_degreePart (B 2) ![1, 2] (.dot 0 ![0, 1] : Generator (Fin 2) 2))
      (gen_mem_degreePart (B 2) ![1, 2] (.dot 0 ![0, 1] : Generator (Fin 2) 2))
    exact h1
  · exact gen_mem_degreePart (B 2) ![1, 2] (.dot 1 ![0, 1] : Generator (Fin 2) 2)

/-- For `C` of type `B_2` with `d = (1, 2)` and two strands of the colours `0` and `1`, the
product of the two crossings is `t_{0,1} x_1 ^ 2 + t_{1,0} x_2`, and it lies in the part of
degree `4`. -/
theorem cross_mul_cross_B_two (h : (0 : Fin 2) ≠ 1) :
    cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![1, 0] *
          cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![0, 1] =
        toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 0 1 h) •
            (dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] *
              dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1]) +
          toGradedBase (B 2) ![1, 2] (unitParameter (B 2) 1 0 h.symm) •
            dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] ∧
      cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![1, 0] *
        cross (gradedMatrix (B 2) ![1, 2]) (0 : Fin 1) ![0, 1] ∈ (gradingB 2).1 4 := by
  refine ⟨?_, ?_⟩
  · have hc := cross_mul_cross (gradedMatrix (B 2) ![1, 2]) (n := 2) (0 : Fin 1) ![0, 1]
    have h₁ : (![0, 1] : Fin 2 → Fin 2) ∘ swap (n := 2) (0 : Fin 1) = ![1, 0] := by decide
    have h₂ : fst (n := 2) (0 : Fin 1) = 0 := rfl
    have h₃ : snd (n := 2) (0 : Fin 1) = 1 := rfl
    have h₄ : (![0, 1] : Fin 2 → Fin 2) 0 = 0 := rfl
    have h₅ : (![0, 1] : Fin 2 → Fin 2) 1 = 1 := rfl
    rw [h₁, h₂, h₃, h₄, h₅, gradedMatrix_B_two h, map_add, evalAt_monomial, evalAt_monomial] at hc
    have h₆ := dot_eq (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1]
    have h₇ := dot_eq (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1]
    have h₈ := idem_mul_self (gradedMatrix (B 2) ![1, 2]) (![0, 1] : Fin 2 → Fin 2)
    have e₁ : dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] *
        idem (gradedMatrix (B 2) ![1, 2]) ![0, 1] = dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] := by
      nth_rewrite 1 [h₆]
      rw [mul_assoc, h₈, ← h₆]
    have e₂ : dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] *
        idem (gradedMatrix (B 2) ![1, 2]) ![0, 1] = dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] := by
      nth_rewrite 1 [h₇]
      rw [mul_assoc, h₈, ← h₇]
    have f₁ : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 0 = 2 := by simp
    have f₂ : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) 1 = 0 := by simp
    have f₃ : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = 0 := by simp
    have f₄ : (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = 1 := by simp
    have e₁' :
        (dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] : Envelope (gradedMatrix (B 2) ![1, 2]) 2) *
          (idem (gradedMatrix (B 2) ![1, 2]) ![0, 1] : Envelope (gradedMatrix (B 2) ![1, 2]) 2) =
            dot (gradedMatrix (B 2) ![1, 2]) 0 ![0, 1] :=
      congrArg Subtype.val e₁
    have e₂' :
        (dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] : Envelope (gradedMatrix (B 2) ![1, 2]) 2) *
          (idem (gradedMatrix (B 2) ![1, 2]) ![0, 1] : Envelope (gradedMatrix (B 2) ![1, 2]) 2) =
            dot (gradedMatrix (B 2) ![1, 2]) 1 ![0, 1] :=
      congrArg Subtype.val e₂
    rw [f₁, f₂, f₃, f₄, pow_zero, mul_one, pow_zero, one_mul, pow_one, pow_two, mul_assoc, e₁',
      e₂'] at hc
    exact Subtype.ext hc
  · have h1 := mul_mem_degreePart
      (gen_mem_degreePart (B 2) ![1, 2] (.cross (0 : Fin 1) ![1, 0] : Generator (Fin 2) 2))
      (gen_mem_degreePart (B 2) ![1, 2] (.cross (0 : Fin 1) ![0, 1] : Generator (Fin 2) 2))
    exact h1

end TypeB

section Twin

variable {I : Type*} (C : Matrix I I ℤ) (d : I → ℤ) (n : ℕ)

/-- The matrix `Q` over `k_C` is the matrix `QuiverHecke.univQ C` of the library on 2-Kac–Moody
algebras. -/
theorem parameterMatrix_eq_univQ : parameterMatrix C = QuiverHecke.univQ C := by
  classical
  funext i j
  rw [parameterMatrix, QuiverHecke.univQ]
  by_cases h : i = j
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    by_cases h0 : C i j = 0
    · rw [if_pos h0, if_pos h0]
      rfl
    · rw [if_neg h0, if_neg h0, add_right_comm, mul_comm (MvPolynomial.C (unitParameter C j i _))]
      rfl

end Twin

section BaseChange

variable {I : Type*} (C : Matrix I I ℤ) (d : I → ℤ) {n : ℕ} {B : Type*} [Ring B]
  [Algebra (QuiverHecke.UnivBase C) B] [Algebra (GradedBase C d) B]

/-- In a `k^•`-algebra, seen as a `k_C`-algebra by the quotient map, the values of a polynomial
over `k_C` and of its image over `k^•` are equal. -/
theorem evalAt_map (hB : ∀ (c : QuiverHecke.UnivBase C) (b : B), c • b = toGradedBase C d c • b)
    (x y e : B) (P : MvPolynomial (Fin 2) (QuiverHecke.UnivBase C)) :
    evalAt x y e (MvPolynomial.map (toGradedBase C d) P) = evalAt x y e P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => rw [MvPolynomial.map_monomial, evalAt_monomial, evalAt_monomial, hB]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- In a `k^•`-algebra, seen as a `k_C`-algebra by the quotient map, the divided differences of
a polynomial over `k_C` and of its image over `k^•` are equal. -/
theorem divDiffAt_map (hB : ∀ (c : QuiverHecke.UnivBase C) (b : B), c • b = toGradedBase C d c • b)
    (x y z e : B) (P : MvPolynomial (Fin 2) (QuiverHecke.UnivBase C)) :
    divDiffAt x y z e (MvPolynomial.map (toGradedBase C d) P) = divDiffAt x y z e P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m c => rw [MvPolynomial.map_monomial, divDiffAt_monomial, divDiffAt_monomial, hB]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- The algebra `H_n^•(C)` is `H_n(C)` with its scalars extended from `k_C` to `k^•`, as the
universal property of the algebras with a unit says: in a `k^•`-algebra, seen as a
`k_C`-algebra by the quotient map, a family of elements satisfies the relations of `H_n^•(C)`
if and only if it satisfies those of `H_n(C)`. -/
theorem satisfies_gradedMatrix_iff
    (hB : ∀ (c : QuiverHecke.UnivBase C) (b : B), c • b = toGradedBase C d c • b)
    (f : Generator I n → B) :
    Satisfies (gradedMatrix C d) f ↔ Satisfies (parameterMatrix C) f := by
  have hQ : ∀ i j, gradedMatrix C d i j =
      MvPolynomial.map (toGradedBase C d) (parameterMatrix C i j) := fun _ _ => rfl
  constructor
  · intro hf p q h
    rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
      ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩
    · have := hf (Relation.idem_mul_idem ν ν')
      simpa [apply_ite (FreeAlgebra.lift _ f)] using this
    · have := hf (Relation.cross_eq i ν)
      simpa using this
    · have := hf (Relation.dot_eq a ν)
      simpa using this
    · have := hf (Relation.dot_comm a b ν)
      simpa using this
    · have := hf (Relation.cross_mul_cross i ν)
      simpa [map_evalAt, hQ, evalAt_map C d hB] using this
    · have := hf (Relation.cross_comm i j ν hij)
      simpa using this
    · have := hf (Relation.braid i j ν hij)
      simpa [apply_ite (FreeAlgebra.lift _ f), map_divDiffAt, hQ, divDiffAt_map C d hB] using this
    · have := hf (Relation.cross_mul_dot i a ν)
      simpa [apply_ite (FreeAlgebra.lift _ f)] using this
  · intro hf p q h
    rcases h with ⟨ν, ν', rfl, rfl⟩ | ⟨i, ν, rfl, rfl⟩ | ⟨a, ν, rfl, rfl⟩ | ⟨a, b, ν, rfl, rfl⟩ |
      ⟨i, ν, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, j, ν, hij, rfl, rfl⟩ | ⟨i, a, ν, rfl, rfl⟩
    · have := hf (Relation.idem_mul_idem ν ν')
      simpa [apply_ite (FreeAlgebra.lift _ f)] using this
    · have := hf (Relation.cross_eq i ν)
      simpa using this
    · have := hf (Relation.dot_eq a ν)
      simpa using this
    · have := hf (Relation.dot_comm a b ν)
      simpa using this
    · have := hf (Relation.cross_mul_cross i ν)
      simpa [map_evalAt, hQ, evalAt_map C d hB] using this
    · have := hf (Relation.cross_comm i j ν hij)
      simpa using this
    · have := hf (Relation.braid i j ν hij)
      simpa [apply_ite (FreeAlgebra.lift _ f), map_divDiffAt, hQ, divDiffAt_map C d hB] using this
    · have := hf (Relation.cross_mul_dot i a ν)
      simpa [apply_ite (FreeAlgebra.lift _ f)] using this

/-- The canonical map from `H_n(C)` over `k_C` to `H_n^•(C)` over `k^•`: a homomorphism of rings
that is linear along the quotient map `k_C → k^•` and sends each generator `1_ν`, `x_{a,ν}`,
`τ_{i,ν}` to the generator of the same name, which lies in the part of its degree of
`gradedAlgebra C d n`; its image spans `H_n^•(C)` over `k^•`. By `satisfies_gradedMatrix_iff`,
the algebra `H_n^•(C)` has the universal property of `H_n(C)` with its scalars extended along
this map. -/
theorem exists_hom_parameterMatrix (h2 : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym : ∀ i j, d i * C i j = d j * C j i) :
    ∃ φ : QuiverHeckeAlgebra (parameterMatrix C) n →ₙ+* QuiverHeckeAlgebra (gradedMatrix C d) n,
      (∀ (c : QuiverHecke.UnivBase C) (x : QuiverHeckeAlgebra (parameterMatrix C) n),
        φ (c • x) = toGradedBase C d c • φ x) ∧
      (∀ g : Generator I n, φ (gen (parameterMatrix C) g) = gen (gradedMatrix C d) g ∧
        φ (gen (parameterMatrix C) g) ∈
          (gradedAlgebra C d n h2 hle hsym).2.1 (generatorDegree C d g)) ∧
      Submodule.span (GradedBase C d) (Set.range φ) = ⊤ := by
  let : Algebra (QuiverHecke.UnivBase C) (Envelope (gradedMatrix C d) n) :=
    Algebra.compHom _ (toGradedBase C d)
  have hB : ∀ (c : QuiverHecke.UnivBase C) (b : Envelope (gradedMatrix C d) n),
      c • b = toGradedBase C d c • b := fun _ _ => rfl
  have hsat : Satisfies (parameterMatrix C)
      fun g => ((gen (gradedMatrix C d) g : QuiverHeckeAlgebra (gradedMatrix C d) n) :
        Envelope (gradedMatrix C d) n) :=
    (satisfies_gradedMatrix_iff C d hB _).1 satisfies_gen
  have hψ : ∀ x, lift _ hsat x ∈ QuiverHeckeAlgebra (gradedMatrix C d) n := by
    intro x
    induction x using induction (parameterMatrix C) with
    | gen g =>
      rw [lift_gen]
      exact (gen (gradedMatrix C d) g).2
    | add x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | zero =>
      rw [map_zero]
      exact zero_mem _
    | mul x y hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
    | smul c x hx =>
      rw [map_smul, hB]
      exact SMulMemClass.smul_mem _ hx
  have hgen : ∀ g : Generator I n,
      NonUnitalRingHom.codRestrict (lift _ hsat) (QuiverHeckeAlgebra (gradedMatrix C d) n) hψ
        (gen (parameterMatrix C) g) = gen (gradedMatrix C d) g :=
    fun g => Subtype.ext (lift_gen _ hsat g)
  have hspan : ∀ y : QuiverHeckeAlgebra (gradedMatrix C d) n, y ∈ Submodule.span
      (GradedBase C d) (Set.range (NonUnitalRingHom.codRestrict (lift _ hsat)
        (QuiverHeckeAlgebra (gradedMatrix C d) n) hψ)) := by
    intro y
    induction y using induction (gradedMatrix C d) with
    | gen g => exact Submodule.subset_span ⟨gen (parameterMatrix C) g, hgen g⟩
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | zero => exact Submodule.zero_mem _
    | mul x y hx hy =>
      refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ Submodule.span
        (GradedBase C d) (Set.range (NonUnitalRingHom.codRestrict (lift _ hsat)
          (QuiverHeckeAlgebra (gradedMatrix C d) n) hψ))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact Submodule.subset_span ⟨a * b, map_mul _ a b⟩
      · intro b _
        rw [zero_mul]
        exact Submodule.zero_mem _
      · intro a _
        rw [mul_zero]
        exact Submodule.zero_mem _
      · intro a a' b _ _ _ h1 h2
        rw [add_mul]
        exact Submodule.add_mem _ h1 h2
      · intro a b b' _ _ _ h1 h2
        rw [mul_add]
        exact Submodule.add_mem _ h1 h2
      · intro c a b _ _ h1
        rw [smul_mul_assoc]
        exact Submodule.smul_mem _ c h1
      · intro c a b _ _ h1
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c h1
    | smul c x hx => exact Submodule.smul_mem _ c hx
  refine ⟨NonUnitalRingHom.codRestrict (lift _ hsat) (QuiverHeckeAlgebra (gradedMatrix C d) n) hψ,
    fun c x => Subtype.ext ((map_smul (lift _ hsat) c x).trans (hB c _)),
    fun g => ⟨hgen g, ?_⟩, eq_top_iff.2 fun y _ => hspan y⟩
  rw [hgen g]
  exact gen_mem_degreePart C d g

end BaseChange

end QuiverHeckeAlgebra

end
