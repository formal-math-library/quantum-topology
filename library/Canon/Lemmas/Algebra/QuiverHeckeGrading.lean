import Canon.Algebra.QuiverHeckeAlgebra
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Gradings of a quiver Hecke algebra by degrees of its generators

Let `deg` give an integer to each generator of the quiver Hecke algebra `H_n(Q)`. The products
of generators whose degrees add up to `m` span a submodule `wordSpan Q deg m` of `H_n(Q)`. These
submodules multiply as the parts of a graded algebra, and their sum is `H_n(Q)`. If the two sides
of each defining relation are homogeneous of the same degree in the free algebra, then `H_n(Q)`
is their direct sum: the rule `g ↦ g T ^ deg g` then gives a homomorphism from the presented
algebra to its Laurent polynomials, which tells the degrees apart.

## Main definitions

* `QuiverHeckeAlgebra.IsHomogeneousOfDegree deg m p`: the element `p` of a free algebra is
  homogeneous of degree `m`, for the degrees `deg` of the generators.
* `QuiverHeckeAlgebra.wordSpan Q deg m`: the span of the products of generators of `H_n(Q)`
  whose degrees add up to `m`.
* `QuiverHeckeAlgebra.coaction Q deg hrel`: the homomorphism `g ↦ g T ^ deg g`.

## Main statements

* `QuiverHeckeAlgebra.mul_mem_wordSpan`, `QuiverHeckeAlgebra.iSup_wordSpan`: degrees add in
  products, and the spans generate `H_n(Q)`.
* `QuiverHeckeAlgebra.isInternal_wordSpan`: if the relations are homogeneous, `H_n(Q)` is the
  direct sum of the spans.
-/

noncomputable section

namespace QuiverHeckeAlgebra

section Homogeneous

variable {k : Type*} [CommRing k] {X : Type*} (deg : X → ℤ)

/-- The homomorphism from the free algebra to its Laurent polynomials that multiplies a
generator `g` by `T ^ deg g`. -/
def freeCoaction : FreeAlgebra k X →ₐ[k] AddMonoidAlgebra (FreeAlgebra k X) ℤ :=
  FreeAlgebra.lift k fun g => AddMonoidAlgebra.single (deg g) (FreeAlgebra.ι k g)

/-- An element of the free algebra is homogeneous of degree `m` for the degrees `deg` of the
generators: it is multiplied by `T ^ m`. -/
def IsHomogeneousOfDegree (m : ℤ) (p : FreeAlgebra k X) : Prop :=
  freeCoaction deg p = AddMonoidAlgebra.single m p

variable {deg}

/-- A generator `g` is homogeneous of degree `deg g`. -/
theorem isHomogeneousOfDegree_ι (g : X) :
    IsHomogeneousOfDegree deg (deg g) (FreeAlgebra.ι k g) := by
  simp [IsHomogeneousOfDegree, freeCoaction]

/-- Degrees add in products. -/
theorem IsHomogeneousOfDegree.mul {m m' : ℤ} {p q : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) (hq : IsHomogeneousOfDegree deg m' q) :
    IsHomogeneousOfDegree deg (m + m') (p * q) := by
  unfold IsHomogeneousOfDegree at *
  rw [map_mul, hp, hq, AddMonoidAlgebra.single_mul_single]

/-- Zero is homogeneous of every degree. -/
theorem isHomogeneousOfDegree_zero (m : ℤ) :
    IsHomogeneousOfDegree deg m (0 : FreeAlgebra k X) := by
  simp [IsHomogeneousOfDegree]

/-- A sum of two homogeneous elements of degree `m` is homogeneous of degree `m`. -/
theorem IsHomogeneousOfDegree.add {m : ℤ} {p q : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) (hq : IsHomogeneousOfDegree deg m q) :
    IsHomogeneousOfDegree deg m (p + q) := by
  unfold IsHomogeneousOfDegree at *
  rw [map_add, hp, hq, AddMonoidAlgebra.single_add]

/-- A multiple of a homogeneous element of degree `m` is homogeneous of degree `m`. -/
theorem IsHomogeneousOfDegree.smul {m : ℤ} {p : FreeAlgebra k X} (c : k)
    (hp : IsHomogeneousOfDegree deg m p) : IsHomogeneousOfDegree deg m (c • p) := by
  unfold IsHomogeneousOfDegree at *
  rw [map_smul, hp, AddMonoidAlgebra.smul_single]

/-- The negative of a homogeneous element of degree `m` is homogeneous of degree `m`. -/
theorem IsHomogeneousOfDegree.neg {m : ℤ} {p : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) : IsHomogeneousOfDegree deg m (-p) := by
  unfold IsHomogeneousOfDegree at *
  rw [map_neg, hp, AddMonoidAlgebra.single_neg]

/-- A difference of two homogeneous elements of degree `m` is homogeneous of degree `m`. -/
theorem IsHomogeneousOfDegree.sub {m : ℤ} {p q : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) (hq : IsHomogeneousOfDegree deg m q) :
    IsHomogeneousOfDegree deg m (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- A finite sum of homogeneous elements of degree `m` is homogeneous of degree `m`. -/
theorem IsHomogeneousOfDegree.sum {ι : Type*} (s : Finset ι) {m : ℤ} {p : ι → FreeAlgebra k X}
    (hp : ∀ i ∈ s, IsHomogeneousOfDegree deg m (p i)) :
    IsHomogeneousOfDegree deg m (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousOfDegree_zero m
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

/-- The unit is homogeneous of degree `0`. -/
theorem isHomogeneousOfDegree_one : IsHomogeneousOfDegree deg 0 (1 : FreeAlgebra k X) := by
  unfold IsHomogeneousOfDegree
  rw [map_one, AddMonoidAlgebra.one_def]

/-- The `j`-th power of a homogeneous element of degree `m` is homogeneous of degree `j * m`. -/
theorem IsHomogeneousOfDegree.pow {m : ℤ} {p : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) (j : ℕ) : IsHomogeneousOfDegree deg (j * m) (p ^ j) := by
  induction j with
  | zero => simpa using isHomogeneousOfDegree_one
  | succ j ih =>
    rw [pow_succ]
    have := ih.mul hp
    rwa [show (j : ℤ) * m + m = ((j + 1 : ℕ) : ℤ) * m by push_cast; ring] at this

/-- Homogeneity of degree `m` is homogeneity of any degree equal to `m`. -/
theorem IsHomogeneousOfDegree.congr {m m' : ℤ} {p : FreeAlgebra k X}
    (hp : IsHomogeneousOfDegree deg m p) (h : m = m') : IsHomogeneousOfDegree deg m' p :=
  h ▸ hp

/-- The value of a monomial `c u ^ r v ^ s` at homogeneous elements `x`, `y` of the degrees
`dx`, `dy`, with a homogeneous element `e` of degree `de` in the place of `1`, is homogeneous of
degree `r dx + s dy + de`. -/
theorem isHomogeneousOfDegree_evalAt_monomial {dx dy de D : ℤ} {x y e : FreeAlgebra k X}
    (hx : IsHomogeneousOfDegree deg dx x) (hy : IsHomogeneousOfDegree deg dy y)
    (he : IsHomogeneousOfDegree deg de e) (m : Fin 2 →₀ ℕ) (c : k)
    (h : c ≠ 0 → (m 0 : ℤ) * dx + (m 1 : ℤ) * dy + de = D) :
    IsHomogeneousOfDegree deg D (evalAt x y e (MvPolynomial.monomial m c)) := by
  have hm : MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials (Fin 2) k m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [evalAt, hm, map_smul, Module.Basis.constr_basis]
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact isHomogeneousOfDegree_zero D
  · exact ((((hx.pow (m 0)).mul (hy.pow (m 1))).mul he).smul c).congr (h hc)

/-- The divided difference in the first variable of a monomial `c u ^ r v ^ s` with `r ≠ 0`,
at homogeneous elements `x`, `z` of degree `dx` and `y` of degree `dy`, with a homogeneous
element `e` of degree `de` in the place of `1`, is homogeneous of degree
`(r - 1) dx + s dy + de`. -/
theorem isHomogeneousOfDegree_divDiffAt_monomial {dx dy de D : ℤ} {x y z e : FreeAlgebra k X}
    (hx : IsHomogeneousOfDegree deg dx x) (hy : IsHomogeneousOfDegree deg dy y)
    (hz : IsHomogeneousOfDegree deg dx z) (he : IsHomogeneousOfDegree deg de e)
    (m : Fin 2 →₀ ℕ) (c : k)
    (h : c ≠ 0 → m 0 ≠ 0 → ((m 0 : ℤ) - 1) * dx + (m 1 : ℤ) * dy + de = D) :
    IsHomogeneousOfDegree deg D (divDiffAt x y z e (MvPolynomial.monomial m c)) := by
  have hm : MvPolynomial.monomial m c = c • MvPolynomial.basisMonomials (Fin 2) k m := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [divDiffAt, hm, map_smul, Module.Basis.constr_basis]
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact isHomogeneousOfDegree_zero D
  by_cases hm0 : m 0 = 0
  · rw [hm0, Finset.range_zero, Finset.sum_empty, zero_mul, zero_mul, smul_zero]
    exact isHomogeneousOfDegree_zero D
  · refine ((((IsHomogeneousOfDegree.sum _ (m := ((m 0 : ℤ) - 1) * dx) fun p hp => ?_).mul
      (hy.pow (m 1))).mul he).smul c).congr (h hc hm0)
    have hp' := Finset.mem_range.1 hp
    have hcast : ((m 0 - 1 - p : ℕ) : ℤ) = (m 0 : ℤ) - 1 - p := by omega
    exact ((hx.pow p).mul (hz.pow (m 0 - 1 - p))).congr (by rw [hcast]; ring)

end Homogeneous

section Words

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ} (Q : Matrix I I (MvPolynomial (Fin 2) k))
  (deg : Generator I n → ℤ)

/-- The submodule of `H_n(Q)` spanned by the products of generators whose degrees, given by
`deg`, add up to `m`. A product of generators is the product, in the algebra with a unit that
contains `H_n(Q)`, of a list of generators that is not empty. -/
def wordSpan (m : ℤ) : Submodule k (QuiverHeckeAlgebra Q n) :=
  Submodule.span k {x | ∃ w : List (Generator I n), w ≠ [] ∧ (w.map deg).sum = m ∧
    (x : Envelope Q n) = (w.map (Envelope.gen Q)).prod}

/-- Each generator `g` lies in the span of degree `deg g`. -/
theorem gen_mem_wordSpan (g : Generator I n) : gen Q g ∈ wordSpan Q deg (deg g) :=
  Submodule.subset_span ⟨[g], List.cons_ne_nil g [], by
    rw [List.map_singleton, List.sum_singleton], by
    rw [List.map_singleton, List.prod_singleton]
    rfl⟩

variable {Q deg}

/-- Degrees add in products: the product of the spans of degrees `m` and `m'` lies in the span
of degree `m + m'`. -/
theorem mul_mem_wordSpan {m m' : ℤ} {x y : QuiverHeckeAlgebra Q n} (hx : x ∈ wordSpan Q deg m)
    (hy : y ∈ wordSpan Q deg m') : x * y ∈ wordSpan Q deg (m + m') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, hm, hx⟩ := hx
      obtain ⟨w', -, hm', hy⟩ := hy
      refine Submodule.subset_span ⟨w ++ w', fun h => hw (List.append_eq_nil_iff.1 h).1, ?_, ?_⟩
      · rw [List.map_append, List.sum_append, hm, hm']
      · rw [List.map_append, List.prod_append, ← hx, ← hy]
        rfl
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => rw [mul_add]; exact Submodule.add_mem _ ihy ihz
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ ihx ihz => rw [add_mul]; exact Submodule.add_mem _ ihx ihz
  | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

variable (Q deg)

/-- The spans of all degrees generate `H_n(Q)`. -/
theorem iSup_wordSpan : ⨆ m, wordSpan Q deg m = ⊤ := by
  have key : ∀ h : QuiverHeckeAlgebra Q n, h ∈ ⨆ m, wordSpan Q deg m := by
    rintro ⟨x, hx⟩
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem _ (gen_mem_wordSpan Q deg g)
    | add x y hx hy px py => exact Submodule.add_mem _ px py
    | zero => exact Submodule.zero_mem _
    | mul x y hx hy px py =>
      refine Submodule.iSup_induction _
        (motive := fun x => x * (⟨y, hy⟩ : QuiverHeckeAlgebra Q n) ∈ ⨆ m, wordSpan Q deg m) px
        (fun m x hx => ?_) ?_ fun x z ihx ihz => ?_
      · refine Submodule.iSup_induction _
          (motive := fun y => x * y ∈ ⨆ m, wordSpan Q deg m) py (fun m' y hy => ?_) ?_
          fun y z ihy ihz => ?_
        · exact Submodule.mem_iSup_of_mem _ (mul_mem_wordSpan hx hy)
        · rw [mul_zero]; exact Submodule.zero_mem _
        · rw [mul_add]; exact Submodule.add_mem _ ihy ihz
      · rw [zero_mul]; exact Submodule.zero_mem _
      · rw [add_mul]; exact Submodule.add_mem _ ihx ihz
    | smul c x hx px => exact Submodule.smul_mem _ c px
  exact eq_top_iff.2 fun h _ => key h

variable (hrel : ∀ ⦃p q : FreeAlgebra k (Generator I n)⦄, Relation Q p q →
  ∃ D, IsHomogeneousOfDegree deg D p ∧ IsHomogeneousOfDegree deg D q)

/-- If the two sides of each defining relation of `H_n(Q)` are homogeneous of the same degree,
there is a homomorphism from the algebra with a unit that contains `H_n(Q)` to its Laurent
polynomials that multiplies each generator `g` by `T ^ deg g`. -/
def coaction : Envelope Q n →ₐ[k] AddMonoidAlgebra (Envelope Q n) ℤ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g =>
    AddMonoidAlgebra.single (deg g) (Envelope.gen Q g), fun p q h => by
    have key : FreeAlgebra.lift k (fun g : Generator I n =>
        (AddMonoidAlgebra.single (deg g) (Envelope.gen Q g) :
          AddMonoidAlgebra (Envelope Q n) ℤ)) =
        (AddMonoidAlgebra.mapAlgHom ℤ (RingQuot.mkAlgHom k (Relation Q (n := n)))).comp
          (freeCoaction deg) := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      change FreeAlgebra.lift _ _ (FreeAlgebra.ι _ g) =
        AddMonoidAlgebra.mapAlgHom ℤ _ (freeCoaction _ (FreeAlgebra.ι _ g))
      rw [FreeAlgebra.lift_ι_apply, freeCoaction, FreeAlgebra.lift_ι_apply,
        AddMonoidAlgebra.mapAlgHom_single]
      rfl
    obtain ⟨D, hp, hq⟩ := hrel h
    rw [key, AlgHom.comp_apply, AlgHom.comp_apply, hp, hq, AddMonoidAlgebra.mapAlgHom_single,
      AddMonoidAlgebra.mapAlgHom_single, RingQuot.mkAlgHom_rel k h]⟩

variable {Q deg}

/-- A generator `g` is multiplied by `T ^ deg g`. -/
theorem coaction_gen (g : Generator I n) :
    coaction Q deg hrel (Envelope.gen Q g) =
      AddMonoidAlgebra.single (deg g) (Envelope.gen Q g) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ (FreeAlgebra.ι _ g)).trans
    (FreeAlgebra.lift_ι_apply _ g)

/-- The product of a list of generators is multiplied by `T` to the sum of their degrees. -/
theorem coaction_prod (w : List (Generator I n)) :
    coaction Q deg hrel (w.map (Envelope.gen Q)).prod =
      AddMonoidAlgebra.single (w.map deg).sum (w.map (Envelope.gen Q)).prod := by
  induction w with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, map_one,
      AddMonoidAlgebra.one_def]
  | cons g w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, coaction_gen, ih,
      AddMonoidAlgebra.single_mul_single, List.map_cons, List.sum_cons]

/-- An element of the span of degree `m` is multiplied by `T ^ m`. -/
theorem coaction_of_mem_wordSpan {m : ℤ} {x : QuiverHeckeAlgebra Q n}
    (hx : x ∈ wordSpan Q deg m) :
    coaction Q deg hrel (x : Envelope Q n) = AddMonoidAlgebra.single m (x : Envelope Q n) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, -, hw, hx⟩ := hx
    rw [hx, coaction_prod, hw]
  | zero => rw [ZeroMemClass.coe_zero, map_zero, AddMonoidAlgebra.single_zero]
  | add x y _ _ ihx ihy =>
    rw [AddMemClass.coe_add, map_add, ihx, ihy, ← AddMonoidAlgebra.single_add]
  | smul c x _ ih =>
    rw [SetLike.val_smul, map_smul, ih, AddMonoidAlgebra.smul_single]

include hrel in
/-- If the relations are homogeneous, an element of two spans of different degrees is zero. -/
theorem eq_zero_of_mem_wordSpan_of_mem {m m' : ℤ} (hm : m ≠ m')
    {x : QuiverHeckeAlgebra Q n} (hx : x ∈ wordSpan Q deg m) (hx' : x ∈ wordSpan Q deg m') :
    x = 0 := by
  have h := (coaction_of_mem_wordSpan hrel hx).symm.trans (coaction_of_mem_wordSpan hrel hx')
  have h' := congrArg (fun f => f.coeff m) h
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hm] at h'
  exact Subtype.ext h'

include hrel in
/-- If the relations are homogeneous, the spans of the different degrees are independent. -/
theorem iSupIndep_wordSpan : iSupIndep (wordSpan Q deg) := by
  refine iSupIndep_def.2 fun m => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have h0 : (coaction Q deg hrel (x : Envelope Q n)).coeff m = 0 := by
    refine Submodule.iSup_induction _ (motive := fun x : QuiverHeckeAlgebra Q n =>
      (coaction Q deg hrel (x : Envelope Q n)).coeff m = 0) hx'
      (fun m' y hy => ?_) ?_ fun y z ihy ihz => ?_
    · by_cases hm : m' = m
      · simp only [hm, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hy
        rw [hy, ZeroMemClass.coe_zero, map_zero]
        rfl
      · simp only [hm, ne_eq, not_false_eq_true, iSup_pos] at hy
        rw [coaction_of_mem_wordSpan hrel hy, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hm)]
    · rw [ZeroMemClass.coe_zero, map_zero]; rfl
    · rw [AddMemClass.coe_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihy, ihz,
        add_zero]
  rw [coaction_of_mem_wordSpan hrel hx, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact Subtype.ext h0

include hrel in
/-- If the two sides of each defining relation of `H_n(Q)` are homogeneous of the same degree,
then `H_n(Q)` is the direct sum of the spans of the products of generators of each degree. -/
theorem isInternal_wordSpan : DirectSum.IsInternal (wordSpan Q deg) := by
  let : AddCommGroup (QuiverHeckeAlgebra Q n) := Module.addCommMonoidToAddCommGroup k
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_wordSpan hrel) (iSup_wordSpan Q deg)

end Words

end QuiverHeckeAlgebra
