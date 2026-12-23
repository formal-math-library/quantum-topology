import Canon.FockGoncharov.CanonicalX
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Atlases
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.Linarith

/-!
# The hole grading of functions on the `A`-space

An element of `Γ.Hole → ℤ` rescales the decoration at each hole by a power of two. A function is
homogeneous of degree `D` when these automorphisms act on it by the character `D`; it is graded
when moreover an involution of holes multiplies it by the horocycle lengths to the powers `D`.
Coordinates of all charts and horocycle lengths are graded.

## Main definitions

* `ConjectureProofs.FGDuality.scale`, `IsHomogeneous`, `IsGraded`.
* `edgeDegree`, `monomialDegree`: the degrees of a coordinate and of a monomial.

## Main statements

* `IsHomogeneous.finsupp_eq`: homogeneous components are unique.
* `isGraded_aAtlas`, `isGraded_horocycleLength`.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

section Ends

/-- The hole on the right of the end that follows `y` at its vertex is the hole on the left of
`y`. -/
theorem hole_otherEnd_rot (y : E × Bool) : Γ.hole (otherEnd (Γ.rot y)) = Γ.hole y := by
  have h : Γ.left (otherEnd (Γ.rot y)) = y := by
    simp [TrivalentRibbonGraph.left, otherEnd_otherEnd_eq]
  rw [← hole_left_eq Γ (otherEnd (Γ.rot y)), h]

variable [Fintype E] [DecidableEq E] {Γ' : TrivalentRibbonGraph E} (φ : Γ.Hole ≃ Γ'.Hole)

/-- The degree of an edge end of `Γ'`: one at the hole of `Γ` that matches the hole on its
left. -/
def endDegree (d : E × Bool) : Γ.Hole → ℤ := fun p => if Γ'.hole d = φ p then 1 else 0

/-- The degree of an end of `Γ` itself. -/
theorem endDegree_refl (d : E × Bool) (p : Γ.Hole) :
    endDegree Γ (Equiv.refl Γ.Hole) d p = if Γ.hole d = p then 1 else 0 :=
  rfl

/-- The degree of the coordinate of an edge: one for the hole on each of its two sides. -/
def edgeDegree (e : E) : Γ.Hole → ℤ := endDegree Γ φ (e, false) + endDegree Γ φ (e, true)

/-- The degree of a coordinate may be read from either end of the edge. -/
theorem edgeDegree_fst (d : E × Bool) :
    edgeDegree Γ φ d.1 = endDegree Γ φ d + endDegree Γ φ (otherEnd d) := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact add_comm _ _

/-- Ends with the same hole have the same degree. -/
theorem endDegree_congr {d d' : E × Bool} (h : Γ'.hole d = Γ'.hole d') :
    endDegree Γ φ d = endDegree Γ φ d' := by
  funext p
  simp only [endDegree, h]

/-- The degree of the monomial with exponents `n`: at a hole, the sum of the exponents over its
face path. -/
def monomialDegree (n : E → ℤ) : Γ.Hole → ℤ :=
  fun p => ∑ d : E × Bool, if Γ.hole d = p then n d.1 else 0

/-- The monomial degree is the combination of the degrees of the coordinates. -/
theorem monomialDegree_eq_sum (n : E → ℤ) :
    monomialDegree Γ n = ∑ e, n e • edgeDegree Γ (Equiv.refl Γ.Hole) e := by
  funext p
  rw [Finset.sum_apply]
  simp only [monomialDegree, Fintype.sum_prod_type, Fintype.sum_bool, Pi.smul_apply, edgeDegree,
    Pi.add_apply, endDegree_refl, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

end Ends

variable [Fintype E] [DecidableEq E]

section Scale

/-- The exponent of two by which the rescaling `v` of the decorations multiplies an edge
coordinate. -/
def holeExp (v : Γ.Hole → ℤ) (e : E) : ℤ := v (Γ.hole (e, false)) + v (Γ.hole (e, true))

omit [Fintype E] [DecidableEq E] in
/-- An integer power of two is a positive rational function. -/
theorem isPositiveIn_two_zpow {K : Type*} [Field K] (x : E → K) (z : ℤ) :
    IsPositiveIn x ((2 : K) ^ z) := by
  have h2 : IsPositiveIn x (2 : K) := by
    rw [← one_add_one_eq_two]
    exact IsPositiveIn.one.add .one
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact h2.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (h2.pow _).inv

omit [Fintype E] [DecidableEq E] in
/-- Two is not zero in the field of rational functions. -/
theorem two_ne_zero_ratFun : (2 : FractionRing (MvPolynomial E ℤ)) ≠ 0 := by
  simp

omit [DecidableEq E] in
/-- The variables rescaled by powers of two are algebraically independent. -/
theorem algebraicIndependent_scaled (v : Γ.Hole → ℤ) :
    AlgebraicIndependent ℤ fun e =>
      (2 : FractionRing (MvPolynomial E ℤ)) ^ holeExp Γ v e * coord e := by
  refine algebraicIndependent_of_isPositiveIn fun e => ?_
  have h := (isPositiveIn_two_zpow (fun e =>
      (2 : FractionRing (MvPolynomial E ℤ)) ^ holeExp Γ v e * coord e) (-holeExp Γ v e)).mul
    (.coord e)
  rwa [← mul_assoc, ← zpow_add₀ (two_ne_zero_ratFun (E := E)), neg_add_cancel, zpow_zero,
    one_mul] at h

/-- The rescaling of the decoration at every hole `p` by `2 ^ v p`, on rational functions. -/
noncomputable def scale (v : Γ.Hole → ℤ) :
    FractionRing (MvPolynomial E ℤ) →+* FractionRing (MvPolynomial E ℤ) :=
  IsFractionRing.lift (A := MvPolynomial E ℤ)
    (g := (MvPolynomial.aeval fun e =>
      (2 : FractionRing (MvPolynomial E ℤ)) ^ holeExp Γ v e * coord e).toRingHom)
    (algebraicIndependent_scaled Γ v)

omit [DecidableEq E] in
/-- The rescaling multiplies a variable by its power of two. -/
theorem scale_coord (v : Γ.Hole → ℤ) (e : E) :
    scale Γ v (coord e) = (2 : FractionRing (MvPolynomial E ℤ)) ^ holeExp Γ v e * coord e := by
  simp [scale, coord, IsFractionRing.lift_algebraMap]

/-- A function of hole degree `D`: each rescaling multiplies it by the character `D`. -/
def IsHomogeneous (D : Γ.Hole → ℤ) (f : FractionRing (MvPolynomial E ℤ)) : Prop :=
  ∀ v, scale Γ v f = 2 ^ (∑ p, D p * v p) * f

variable {Γ} {D D' : Γ.Hole → ℤ} {f g : FractionRing (MvPolynomial E ℤ)}

/-- Zero has every degree. -/
theorem IsHomogeneous.zero : IsHomogeneous Γ D 0 := fun v => by simp

/-- The constant one has degree zero. -/
theorem IsHomogeneous.one : IsHomogeneous Γ 0 1 := fun v => by simp

/-- A sum of functions of one degree has that degree. -/
theorem IsHomogeneous.add (hf : IsHomogeneous Γ D f) (hg : IsHomogeneous Γ D g) :
    IsHomogeneous Γ D (f + g) := fun v => by rw [map_add, hf v, hg v, mul_add]

/-- The opposite of a function has its degree. -/
theorem IsHomogeneous.neg (hf : IsHomogeneous Γ D f) : IsHomogeneous Γ D (-f) := fun v => by
  rw [map_neg, hf v, mul_neg]

/-- Degrees add in a product. -/
theorem IsHomogeneous.mul (hf : IsHomogeneous Γ D f) (hg : IsHomogeneous Γ D' g) :
    IsHomogeneous Γ (D + D') (f * g) := fun v => by
  simp only [map_mul, hf v, hg v, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    zpow_add₀ (two_ne_zero_ratFun (E := E))]
  ring

/-- The inverse has the opposite degree. -/
theorem IsHomogeneous.inv (hf : IsHomogeneous Γ D f) : IsHomogeneous Γ (-D) f⁻¹ := fun v => by
  simp only [map_inv₀, hf v, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, zpow_neg, mul_inv]

variable (Γ)

/-- Functions of pairwise different degrees that add up to zero vanish. -/
theorem IsHomogeneous.finset_eq_zero {ι : Type*} (s : Finset ι) (deg : ι → Γ.Hole → ℤ)
    (hdeg : Set.InjOn deg s) (F : ι → FractionRing (MvPolynomial E ℤ))
    (hF : ∀ i ∈ s, IsHomogeneous Γ (deg i) (F i)) (h : ∑ i ∈ s, F i = 0) :
    ∀ i ∈ s, F i = 0 := by
  let χ : s → (Multiplicative (Γ.Hole → ℤ) →* FractionRing (MvPolynomial E ℤ)) := fun i =>
    { toFun := fun v => 2 ^ (∑ p, deg i p * v.toAdd p)
      map_one' := by simp
      map_mul' := fun v w => by
        simp [mul_add, Finset.sum_add_distrib, zpow_add₀ (two_ne_zero_ratFun (E := E))] }
  have hχ : Function.Injective χ := fun i j hij => by
    refine Subtype.ext (hdeg i.2 j.2 (funext fun p => ?_))
    have h' := DFunLike.congr_fun hij (Multiplicative.ofAdd (Pi.single p 1))
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
    have : CharZero (FractionRing (MvPolynomial E ℤ)) :=
      charZero_of_injective_ringHom (IsFractionRing.injective (MvPolynomial E ℤ)
        (FractionRing (MvPolynomial E ℤ)))
    have hq : ((2 : ℚ) ^ deg i p : ℚ) = 2 ^ deg j p := by
      have h2 : (algebraMap ℚ (FractionRing (MvPolynomial E ℤ))) ((2 : ℚ) ^ deg i p) =
          algebraMap ℚ _ ((2 : ℚ) ^ deg j p) := by
        simpa [map_zpow₀] using h'
      exact (algebraMap ℚ _).injective h2
    exact zpow_right_injective₀ (by norm_num) (by norm_num) hq
  have hli := (linearIndependent_monoidHom (Multiplicative (Γ.Hole → ℤ))
    (FractionRing (MvPolynomial E ℤ))).comp χ hχ
  rw [Fintype.linearIndependent_iff] at hli
  intro i hi
  refine hli (fun j => F j) (funext fun v => ?_) ⟨i, hi⟩
  have h' : scale Γ v.toAdd (∑ i ∈ s, F i) = 0 := by rw [h, map_zero]
  rw [map_sum, ← Finset.sum_coe_sort] at h'
  rw [Finset.sum_apply, Pi.zero_apply, ← h']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hF j j.2 v.toAdd, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- A function is a sum of homogeneous functions of different degrees in at most one way. -/
theorem IsHomogeneous.finsupp_eq (c c' : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ))
    (hc : ∀ D, IsHomogeneous Γ D (c D)) (hc' : ∀ D, IsHomogeneous Γ D (c' D))
    (h : c.sum (fun _ x => x) = c'.sum fun _ x => x) : c = c' := by
  classical
  refine Finsupp.ext fun D => sub_eq_zero.1 ?_
  by_cases hD : D ∈ c.support ∪ c'.support
  · refine IsHomogeneous.finset_eq_zero Γ (c.support ∪ c'.support) id Function.injective_id.injOn
      (fun D => c D - c' D) (fun D _ => ?_) ?_ D hD
    · rw [sub_eq_add_neg]
      exact (hc D).add (hc' D).neg
    · rw [Finsupp.sum_of_support_subset c Finset.subset_union_left _ (fun _ _ => rfl),
        Finsupp.sum_of_support_subset c' Finset.subset_union_right _ (fun _ _ => rfl)] at h
      rw [Finset.sum_sub_distrib, h, sub_self]
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hD
    rw [hD.1, hD.2, sub_zero]

end Scale

section Graded

/-- A graded function of degree `D`: homogeneous of degree `D`, and multiplied by the horocycle
lengths to the powers `D` at the holes of an involution. -/
structure IsGraded (D : Γ.Hole → ℤ) (f : FractionRing (MvPolynomial E ℤ)) : Prop where
  /-- The rescalings act by the character `D`. -/
  homogeneous : IsHomogeneous Γ D f
  /-- The involutions act by powers of the horocycle lengths. -/
  involution : ∀ σ : Finset Γ.Hole,
    decorationInvolution Γ σ f = (∏ p ∈ σ, horocycleLength Γ coord p ^ D p) * f

variable {Γ} {D D' : Γ.Hole → ℤ} {f g : FractionRing (MvPolynomial E ℤ)}

/-- Zero is graded of every degree. -/
theorem IsGraded.zero : IsGraded Γ D 0 := ⟨.zero, fun σ => by simp⟩

/-- The constant one is graded of degree zero. -/
theorem IsGraded.one : IsGraded Γ 0 1 := ⟨.one, fun σ => by simp⟩

/-- Graded functions of one degree are closed under sums. -/
theorem IsGraded.add (hf : IsGraded Γ D f) (hg : IsGraded Γ D g) : IsGraded Γ D (f + g) :=
  ⟨hf.1.add hg.1, fun σ => by rw [map_add, hf.2, hg.2, mul_add]⟩

/-- Degrees add in a product. -/
theorem IsGraded.mul (hf : IsGraded Γ D f) (hg : IsGraded Γ D' g) :
    IsGraded Γ (D + D') (f * g) :=
  ⟨hf.1.mul hg.1, fun σ => by
    simp only [map_mul, hf.2, hg.2, Pi.add_apply,
      zpow_add₀ (horocycleLength_coord_ne Γ _), Finset.prod_mul_distrib]
    ring⟩

/-- The inverse is graded of the opposite degree. -/
theorem IsGraded.inv (hf : IsGraded Γ D f) : IsGraded Γ (-D) f⁻¹ :=
  ⟨hf.1.inv, fun σ => by
    simp only [map_inv₀, hf.2, Pi.neg_apply, zpow_neg, mul_inv, Finset.prod_inv_distrib]⟩

/-- A quotient of graded functions. -/
theorem IsGraded.div (hf : IsGraded Γ D f) (hg : IsGraded Γ D' g) :
    IsGraded Γ (D - D') (f / g) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv

/-- A finite sum of graded functions of one degree. -/
theorem IsGraded.sum {ι : Type*} (s : Finset ι) {F : ι → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ i ∈ s, IsGraded Γ D (F i)) : IsGraded Γ D (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => IsGraded.add) .zero h

/-- A finite product of graded functions. -/
theorem IsGraded.prod {ι : Type*} (s : Finset ι) {F : ι → FractionRing (MvPolynomial E ℤ)}
    {deg : ι → Γ.Hole → ℤ} (h : ∀ i ∈ s, IsGraded Γ (deg i) (F i)) :
    IsGraded Γ (∑ i ∈ s, deg i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsGraded.one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An integer power of a graded function. -/
theorem IsGraded.zpow (hf : IsGraded Γ D f) (z : ℤ) : IsGraded Γ (z • D) (f ^ z) := by
  have hn : ∀ n : ℕ, IsGraded Γ (n • D) (f ^ n) := fun n => by
    induction n with
    | zero => simpa using IsGraded.one
    | succ n ih =>
      rw [succ_nsmul, pow_succ]
      exact ih.mul hf
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast]
    exact hn n
  | negSucc n =>
    rw [negSucc_zsmul, zpow_negSucc]
    exact (hn _).inv

/-- A variable is graded of the degree of its edge. -/
theorem isGraded_coord (e : E) : IsGraded Γ (edgeDegree Γ (Equiv.refl Γ.Hole) e) (coord e) := by
  refine ⟨fun v => ?_, fun σ => ?_⟩
  · rw [scale_coord]
    congr 2
    simp [holeExp, edgeDegree, endDegree_refl, add_mul, Finset.sum_add_distrib]
  · rw [decorationInvolution_apply_coord]
    simp only [twist, edgeDegree, Pi.add_apply,
      zpow_add₀ (horocycleLength_coord_ne Γ _), Finset.prod_mul_distrib]
    have key : ∀ h : Γ.Hole, ∏ p ∈ σ,
        horocycleLength Γ (coord : E → FractionRing (MvPolynomial E ℤ)) p ^
          (if h = p then (1 : ℤ) else 0) = if h ∈ σ then horocycleLength Γ coord h else 1 := by
      intro h
      rw [← Finset.prod_ite_eq σ h (horocycleLength Γ coord)]
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> simp
    simp only [endDegree_refl]
    rw [key, key]
    ring

variable (Γ)

/-- A horocycle length is graded of degree minus two at its hole. -/
theorem isGraded_horocycleLength (q : Γ.Hole) :
    IsGraded Γ (fun p => if q = p then -2 else 0) (horocycleLength Γ coord q) := by
  rw [horocycleLength]
  refine IsGraded.sum _ fun d _ => ?_
  split_ifs with hd
  · set c := Equiv.refl Γ.Hole
    have h := (isGraded_coord (Γ := Γ) (Γ.right d).1).div
      ((isGraded_coord d.1).mul (isGraded_coord (Γ.left d).1))
    convert h using 1
    rw [edgeDegree_fst Γ c (Γ.right d), edgeDegree_fst Γ c d, edgeDegree_fst Γ c (Γ.left d),
      endDegree_congr Γ c (hole_otherEnd_right Γ d), endDegree_congr Γ c (hole_otherEnd_left Γ d),
      endDegree_congr Γ c (hole_left_eq Γ d)]
    funext p
    simp only [c, endDegree_refl, Pi.add_apply, Pi.sub_apply, hd]
    split_ifs <;> ring
  · exact .zero

variable {Γ' : TrivalentRibbonGraph E} (φ : Γ.Hole ≃ Γ'.Hole)

/-- A flip keeps coordinates graded, with the degrees of the edges of the flipped graph. -/
theorem isGraded_aFlip {a : E → FractionRing (MvPolynomial E ℤ)}
    (ha : ∀ e, IsGraded Γ (edgeDegree Γ φ e) (a e)) (k : E) (e : E) :
    IsGraded Γ (edgeDegree Γ (φ.trans (flipHole Γ' k)) e) (aFlip Γ' k a e) := by
  have hend : ∀ d : E × Bool, d.1 ≠ k ∨ Γ'.IsLoop k →
      endDegree Γ (φ.trans (flipHole Γ' k)) d = endDegree Γ φ d := by
    intro d hd
    have e : flipHole Γ' k (Γ'.hole d) = (Γ'.flip k).hole d := by
      rcases hd with hd | hd
      · exact flipHole_hole Γ' k d hd
      · exact flipHole_hole_of_isLoop Γ' k hd d
    funext p
    simp only [endDegree, Equiv.trans_apply, ← e, Equiv.apply_eq_iff_eq]
  by_cases hl : Γ'.IsLoop k
  · rw [aFlip, if_pos hl, show edgeDegree Γ (φ.trans (flipHole Γ' k)) e = edgeDegree Γ φ e by
      simp only [edgeDegree, hend _ (Or.inr hl)]]
    exact ha e
  by_cases he : e = k
  · subst he
    obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ' e hl
    obtain ⟨la, lb⟩ := left_ends Γ' e
    obtain ⟨la', lb'⟩ := flip_left_ends Γ' e hl
    rw [aFlip, if_neg hl, Function.update_self]
    have hnew : edgeDegree Γ (φ.trans (flipHole Γ' e)) e =
        endDegree Γ φ (Γ'.rot (e, false)) + endDegree Γ φ (Γ'.rot (e, true)) := by
      rw [edgeDegree, endDegree_congr Γ (φ.trans (flipHole Γ' e))
          ((hole_left_eq (Γ'.flip e) (e, false)).symm.trans (congrArg _ la')),
        endDegree_congr Γ (φ.trans (flipHole Γ' e))
          ((hole_left_eq (Γ'.flip e) (e, true)).symm.trans (congrArg _ lb')),
        hend _ (Or.inl hp), hend _ (Or.inl hr)]
    have hA : endDegree Γ φ (Γ'.rot (Γ'.rot (e, true))) = endDegree Γ φ (e, false) :=
      endDegree_congr Γ φ (la ▸ hole_left_eq Γ' (e, false))
    have hB : endDegree Γ φ (Γ'.rot (Γ'.rot (e, false))) = endDegree Γ φ (e, true) :=
      endDegree_congr Γ φ (lb ▸ hole_left_eq Γ' (e, true))
    have hR : ∀ y, endDegree Γ φ (otherEnd (Γ'.rot y)) = endDegree Γ φ y := fun y =>
      endDegree_congr Γ φ (hole_otherEnd_rot Γ' y)
    have d1 : edgeDegree Γ φ (Γ'.rot (e, false)).1 + edgeDegree Γ φ (Γ'.rot (e, true)).1 =
        edgeDegree Γ φ (Γ'.rot (Γ'.rot (e, false))).1 +
          edgeDegree Γ φ (Γ'.rot (Γ'.rot (e, true))).1 := by
      simp only [edgeDegree_fst Γ φ, hR, hA, hB]
      abel
    have hnum : IsGraded Γ
        (edgeDegree Γ φ (Γ'.rot (e, false)).1 + edgeDegree Γ φ (Γ'.rot (e, true)).1)
        (a (Γ'.rot (e, false)).1 * a (Γ'.rot (e, true)).1 +
          a (Γ'.rot (Γ'.rot (e, false))).1 * a (Γ'.rot (Γ'.rot (e, true))).1) :=
      ((ha _).mul (ha _)).add (d1 ▸ (ha _).mul (ha _))
    convert hnum.div (ha e) using 1
    rw [hnew]
    simp only [edgeDegree_fst Γ φ, hR]
    rw [edgeDegree]
    abel
  · rw [aFlip, if_neg hl, Function.update_of_ne he, show
      edgeDegree Γ (φ.trans (flipHole Γ' k)) e = edgeDegree Γ φ e by
        simp only [edgeDegree, hend (e, false) (Or.inl he), hend (e, true) (Or.inl he)]]
    exact ha e

/-- Graded coordinates stay graded along a sequence of flips. -/
theorem isGraded_aChart {a : E → FractionRing (MvPolynomial E ℤ)}
    (ha : ∀ e, IsGraded Γ (edgeDegree Γ φ e) (a e)) (w : List E) (e : E) :
    IsGraded Γ (edgeDegree Γ (φ.trans (flipsHole Γ' w)) e) (aChart Γ' a w e) := by
  induction w generalizing Γ' a with
  | nil => exact ha e
  | cons k w ih => exact ih (φ.trans (flipHole Γ' k)) fun e => isGraded_aFlip Γ φ ha k e

/-- The coordinates of every chart of the ribbon graphs are graded. -/
theorem isGraded_aAtlas (w : List E) (e : E) :
    IsGraded Γ (edgeDegree Γ (flipsHole Γ w) e) (aAtlas Γ w e) :=
  isGraded_aChart Γ (Equiv.refl Γ.Hole) (fun e => isGraded_coord e) w e

end Graded

end ConjectureProofs.FGDuality
