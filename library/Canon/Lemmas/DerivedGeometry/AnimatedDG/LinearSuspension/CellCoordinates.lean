import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.Forms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc

/-!
# Coefficients of the powers of an adjoined cell

Let `i : R → R'` adjoin a generator `e` of degree `n` whose differential comes from `R`: every
element is uniquely `∑ eʳ i(bᵣ)`, only `r ≤ 1` if `n` is odd. Then the forms with coefficients in
`R'` have coefficients with respect to the powers of `e`, natural in the simplex; the differential
does not raise the number of factors `e`, and acts on the top coefficient by that of `R` up to a
sign, so cycles of negative degree with few factors bound elements with few factors.

* `DerivedGeometry.CellCoordinates i n`, with `coeffForms` and `HasFewFactors`.
* `DerivedGeometry.CellCoordinates.exists_primitive_hasFewFactors`.
-/

universe u

open CategoryTheory Simplicial Opposite DirectSum CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- A generator of degree `n` freely adjoined to `R`, by its powers as coordinates. -/
structure CellCoordinates (i : R ⟶ R') (n : ℕ) where
  /-- The generator. -/
  gen : R'.obj.carrier
  gen_mem : gen ∈ R'.obj.deg (n : ℤ)
  exists_d_gen : ∃ z, i.hom.toAlgHom z = R'.obj.d gen
  /-- The coefficient of a power. -/
  coeff : ℕ → R'.obj.carrier →ₗ[k] R.obj.carrier
  coeff_mem : ∀ {N : ℤ} {x : R'.obj.carrier}, x ∈ R'.obj.deg N →
    ∀ r : ℕ, coeff r x ∈ R.obj.deg (N - n * r)
  coeff_gen_pow_mul : ∀ (r s : ℕ) (b : R.obj.carrier),
    coeff r (gen ^ s * i.hom.toAlgHom b) = if r = s ∧ (Odd n → r ≤ 1) then b else 0
  exists_expansion : ∀ x : R'.obj.carrier, ∃ N : ℕ, (∀ r, N ≤ r → coeff r x = 0) ∧
    x = ∑ r ∈ Finset.range N, gen ^ r * i.hom.toAlgHom (coeff r x)

/-- A sum of terms that vanish from `N` on, over a longer range. -/
theorem sum_range_eq_of_le {M : Type u} [AddCommGroup M] {f : ℕ → M} {N N' : ℕ} (h : N ≤ N')
    (hf : ∀ r, N ≤ r → f r = 0) : ∑ r ∈ Finset.range N, f r = ∑ r ∈ Finset.range N', f r :=
  Finset.sum_subset (fun _ hr => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hr) h))
    fun r _ hr => hf r (not_lt.1 fun hlt => hr (Finset.mem_range.2 hlt))

/-- Graded commutation in a commutative dg algebra. -/
theorem mul_eq_negOnePow_smul {A : CommDGAlgCat.{u} k} {p q : ℤ} {x y : A.obj.carrier}
    (hx : x ∈ A.obj.deg p) (hy : y ∈ A.obj.deg q) :
    x * y = ((p * q).negOnePow : ℤ) • (y * x) :=
  A.property hx hy

/-- The differential of a product with a cycle on the right. -/
theorem d_mul_cycle {A : CommDGAlgCat.{u} k} {p : ℤ} {x y : A.obj.carrier}
    (hx : x ∈ A.obj.deg p) (hy : A.obj.d y = 0) : A.obj.d (x * y) = A.obj.d x * y := by
  rw [A.obj.d_mul y hx, hy, mul_zero, smul_zero, add_zero]

namespace CellCoordinates

variable {i : R ⟶ R'} {n : ℕ} (c : CellCoordinates i n) {d : SimplexCategoryᵒᵖ}

/-- The forms with coefficients in a dg algebra. -/
abbrev Level (S : CommDGAlgCat.{u} k) (d : SimplexCategoryᵒᵖ) : CommDGAlgCat.{u} k :=
  (tensorForms S).obj d

/-- The map of forms given by `i`. -/
abbrev mapForms (i : R ⟶ R') (d : SimplexCategoryᵒᵖ) :
    (Level R d).obj.carrier →ₐ[k] (Level R' d).obj.carrier :=
  ((tensorFormsHom i).app d).hom.toAlgHom

/-- Induction over the tensors, at the type of the forms. -/
theorem level_induction {S : CommDGAlgCat.{u} k} {C : (Level S d).obj.carrier → Prop} (h0 : C 0)
    (hadd : ∀ x y : (Level S d).obj.carrier, C x → C y → C (x + y))
    (h : ∀ (p q : ℤ) (a : S.obj.carrier) (w : ((polynomialForms k).obj d).obj.carrier),
      a ∈ S.obj.deg p → w ∈ ((polynomialForms k).obj d).obj.deg q → C (tm a w))
    (x : (Level S d).obj.carrier) : C x :=
  tensor_induction (C := C) h0 hadd h x

theorem constants_eq_tm {S : CommDGAlgCat.{u} k} (a : S.obj.carrier) :
    (constants S d).hom.toAlgHom a = (tm a 1 : TensorCarrier S ((polynomialForms k).obj d)) :=
  rfl

theorem tm_one_mul_tm {S : CommDGAlgCat.{u} k} {a b : S.obj.carrier} {j : ℤ}
    (hb : b ∈ S.obj.deg j) (w : ((polynomialForms k).obj d).obj.carrier) :
    (tm a 1 : TensorCarrier S ((polynomialForms k).obj d)) * tm b w = tm (a * b) w := by
  rw [tm_mul _ w (SetLike.one_mem_graded ((polynomialForms k).obj d).obj.deg) hb,
    zero_mul, Int.negOnePow_zero, Units.val_one, one_smul, one_mul]

/-- The generator, as a constant form. -/
def genForms (d : SimplexCategoryᵒᵖ) : (Level R' d).obj.carrier :=
  (constants R' d).hom.toAlgHom c.gen

theorem genForms_mem (d : SimplexCategoryᵒᵖ) :
    c.genForms d ∈ (Level R' d).obj.deg (n : ℤ) :=
  (constants R' d).hom.map_mem c.gen_mem

theorem genForms_pow_mem (d : SimplexCategoryᵒᵖ) (s : ℕ) :
    c.genForms d ^ s ∈ (Level R' d).obj.deg ((n : ℤ) * s) := by
  have h := SetLike.pow_mem_graded s (c.genForms_mem d)
  rwa [nsmul_eq_mul, mul_comm] at h

/-- The coefficient of a power in the forms. -/
def coeffForms (r : ℕ) (d : SimplexCategoryᵒᵖ) :
    (Level R' d).obj.carrier →ₗ[k] (Level R d).obj.carrier :=
  (GradedTensorProduct.of k R.obj.deg ((polynomialForms k).obj d).obj.deg).toLinearMap ∘ₗ
    LinearMap.rTensor ((polynomialForms k).obj d).obj.carrier (c.coeff r) ∘ₗ
    (GradedTensorProduct.of k R'.obj.deg ((polynomialForms k).obj d).obj.deg).symm.toLinearMap

theorem coeffForms_tm (r : ℕ) (a : R'.obj.carrier) (w : ((polynomialForms k).obj d).obj.carrier) :
    c.coeffForms r d (tm a w) = tm (c.coeff r a) w :=
  rfl

theorem mapForms_tm (b : R.obj.carrier) (w : ((polynomialForms k).obj d).obj.carrier) :
    mapForms i d (tm b w) = tm (i.hom.toAlgHom b) w :=
  rfl

theorem genForms_pow_mul_mapForms_tm (s : ℕ) (b : R.obj.carrier) {j : ℤ}
    (hb : b ∈ R.obj.deg j) (w : ((polynomialForms k).obj d).obj.carrier) :
    c.genForms d ^ s * mapForms i d (tm b w) = tm (c.gen ^ s * i.hom.toAlgHom b) w := by
  rw [genForms, ← map_pow, constants_eq_tm, mapForms_tm]
  exact tm_one_mul_tm (i.hom.map_mem hb) w

theorem coeffForms_genForms_pow_mul (r s : ℕ) (x : (Level R d).obj.carrier) :
    c.coeffForms r d (c.genForms d ^ s * mapForms i d x) =
      if r = s ∧ (Odd n → r ≤ 1) then x else 0 := by
  induction x using level_induction with
  | h0 => rw [map_zero, mul_zero, map_zero, ite_self]
  | hadd x y hx hy =>
    rw [map_add, mul_add, map_add, hx, hy]
    split_ifs
    exacts [rfl, add_zero 0]
  | h p q b w hb hw =>
    rw [c.genForms_pow_mul_mapForms_tm s b hb, coeffForms_tm, c.coeff_gen_pow_mul]
    split_ifs with h
    · exact (if_pos h).symm
    · exact (zero_tm w).trans (if_neg h).symm

theorem coeffForms_mem {N : ℤ} {x : (Level R' d).obj.carrier} (hx : x ∈ (Level R' d).obj.deg N)
    (r : ℕ) : c.coeffForms r d x ∈ (Level R d).obj.deg (N - n * r) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨p, q, a, w, rfl, ha, hw, rfl⟩ := hx
    rw [coeffForms_tm, show p + q - (n : ℤ) * r = p - n * r + q by ring]
    exact tm_mem (c.coeff_mem ha r) hw

theorem map_coeffForms (r : ℕ) {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (x : (Level R' d).obj.carrier) :
    ((tensorForms R).map g).hom.toAlgHom (c.coeffForms r d x) =
      c.coeffForms r d' (((tensorForms R').map g).hom.toAlgHom x) := by
  induction x using level_induction with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | h p q a w ha hw => rfl

theorem exists_expansion_forms (x : (Level R' d).obj.carrier) :
    ∃ N : ℕ, (∀ r, N ≤ r → c.coeffForms r d x = 0) ∧
      x = ∑ r ∈ Finset.range N, c.genForms d ^ r * mapForms i d (c.coeffForms r d x) := by
  induction x using level_induction with
  | h0 => exact ⟨0, fun r _ => map_zero _, Finset.sum_range_zero _ |>.symm⟩
  | hadd x y hx hy =>
    obtain ⟨N, hN, hx⟩ := hx
    obtain ⟨M, hM, hy⟩ := hy
    refine ⟨max N M, fun r hr => ?_, ?_⟩
    · rw [map_add, hN r (le_of_max_le_left hr), hM r (le_of_max_le_right hr), add_zero]
    · rw [sum_range_eq_of_le (le_max_left N M) fun r hr => by rw [hN r hr, map_zero, mul_zero]] at hx
      rw [sum_range_eq_of_le (le_max_right N M) fun r hr => by rw [hM r hr, map_zero, mul_zero]] at hy
      rw [Finset.sum_congr rfl fun r _ => by rw [map_add, map_add, mul_add], Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hx hy
  | h p q a w ha hw =>
    obtain ⟨N, hN, hx⟩ := c.exists_expansion a
    refine ⟨N, fun r hr => ?_, ?_⟩
    · exact (congrArg (fun b => tm b w) (hN r hr)).trans (zero_tm w)
    refine ((congrArg (fun a => tm a w) hx).trans (map_sum (G := _ →+ (Level R' d).obj.carrier)
      (AddMonoidHom.mk' (fun a : R'.obj.carrier => tm a w) fun a b => add_tm a b w) _ _)).trans ?_
    exact Finset.sum_congr rfl fun r _ =>
      ((congrArg (fun y => c.genForms d ^ r * mapForms i d y) (c.coeffForms_tm r a w)).trans
        (c.genForms_pow_mul_mapForms_tm r _ (c.coeff_mem ha r) w)).symm

/-- At most `w - 1` factors `e`: the coefficients from `eʷ` on vanish. -/
def HasFewFactors (w : ℕ) (x : (Level R' d).obj.carrier) : Prop :=
  ∀ r, w ≤ r → c.coeffForms r d x = 0

variable {c}

theorem HasFewFactors.zero (w : ℕ) : c.HasFewFactors w (0 : (Level R' d).obj.carrier) :=
  fun _ _ => map_zero _

theorem HasFewFactors.mono {v w : ℕ} {x : (Level R' d).obj.carrier} (h : c.HasFewFactors v x)
    (hvw : v ≤ w) : c.HasFewFactors w x := fun r hr => h r (hvw.trans hr)

theorem HasFewFactors.add {w : ℕ} {x y : (Level R' d).obj.carrier} (hx : c.HasFewFactors w x)
    (hy : c.HasFewFactors w y) : c.HasFewFactors w (x + y) := fun r hr => by
  rw [map_add, hx r hr, hy r hr, add_zero]

theorem HasFewFactors.sub {w : ℕ} {x y : (Level R' d).obj.carrier} (hx : c.HasFewFactors w x)
    (hy : c.HasFewFactors w y) : c.HasFewFactors w (x - y) := fun r hr => by
  rw [map_sub, hx r hr, hy r hr, sub_zero]

theorem HasFewFactors.map {w : ℕ} {d' : SimplexCategoryᵒᵖ} {x : (Level R' d).obj.carrier}
    (hx : c.HasFewFactors w x) (g : d ⟶ d') :
    c.HasFewFactors w (((tensorForms R').map g).hom.toAlgHom x) := fun r hr => by
  rw [← c.map_coeffForms r g, hx r hr, map_zero]

theorem hasFewFactors_zero_iff {x : (Level R' d).obj.carrier} :
    c.HasFewFactors 0 x ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ HasFewFactors.zero 0⟩
  obtain ⟨N, -, hx⟩ := c.exists_expansion_forms x
  rw [hx]
  exact Finset.sum_eq_zero fun r _ => by rw [h r (Nat.zero_le r), map_zero, mul_zero]

theorem HasFewFactors.eq_sum {w : ℕ} {x : (Level R' d).obj.carrier} (hx : c.HasFewFactors w x) :
    x = ∑ r ∈ Finset.range w, c.genForms d ^ r * mapForms i d (c.coeffForms r d x) := by
  obtain ⟨N, hN, h⟩ := c.exists_expansion_forms x
  rw [sum_range_eq_of_le (le_max_left N w) fun r hr => by rw [hN r hr, map_zero, mul_zero],
    ← sum_range_eq_of_le (le_max_right N w) fun r hr => by rw [hx r hr, map_zero, mul_zero]] at h
  exact h

theorem hasFewFactors_genForms_pow_mul (s : ℕ) (x : (Level R d).obj.carrier) :
    c.HasFewFactors (s + 1) (c.genForms d ^ s * mapForms i d x) := fun r hr => by
  rw [c.coeffForms_genForms_pow_mul, if_neg (by omega)]

variable (c)

theorem hasFewFactors_of_eventually (x : (Level R' d).obj.carrier) :
    ∃ w, ∀ v, w ≤ v → c.HasFewFactors v x :=
  let ⟨N, hN, _⟩ := c.exists_expansion_forms x
  ⟨N, fun _ hv r hr => hN r (hv.trans hr)⟩

theorem d_genForms : ∃ u, mapForms i d u = (Level R' d).obj.d (c.genForms d) := by
  obtain ⟨z, hz⟩ := c.exists_d_gen
  refine ⟨tm z 1, ?_⟩
  rw [genForms, ← (constants R' d).hom.map_d, ← hz, constants_eq_tm]
  rfl

theorem exists_d_genForms_pow (d : SimplexCategoryᵒᵖ) (s : ℕ) :
    ∃ u : (Level R d).obj.carrier,
      (Level R' d).obj.d (c.genForms d ^ (s + 1)) = c.genForms d ^ s * mapForms i d u := by
  induction s with
  | zero =>
    obtain ⟨u, hu⟩ := c.d_genForms (d := d)
    exact ⟨u, by simp [hu]⟩
  | succ s ih =>
    obtain ⟨z, hz⟩ := c.d_genForms (d := d)
    obtain ⟨u, hu⟩ := ih
    have hzm : mapForms i d z ∈ (Level R' d).obj.deg ((n : ℤ) - 1) :=
      hz ▸ (Level R' d).obj.d_mem (c.genForms_mem d)
    refine ⟨((((n : ℤ) - 1) * ((n : ℤ) * ↑(s + 1))).negOnePow : ℤ) • z +
      ((n : ℤ).negOnePow : ℤ) • u, ?_⟩
    rw [pow_succ' _ (s + 1), (Level R' d).obj.d_mul _ (c.genForms_mem d), ← hz, hu, ← mul_assoc,
      ← pow_succ', mul_eq_negOnePow_smul hzm (c.genForms_pow_mem d (s + 1)), map_add, map_zsmul,
      map_zsmul, mul_add, mul_smul_comm, mul_smul_comm]

/-- The differential does not add factors `e` and acts on the top coefficient by that of `R`. -/
theorem coeffForms_d {w r : ℕ} {x : (Level R' d).obj.carrier} (hx : c.HasFewFactors (w + 1) x)
    (hr : w ≤ r) :
    c.coeffForms r d ((Level R' d).obj.d x) =
      if r = w then (((n : ℤ) * w).negOnePow : ℤ) • (Level R d).obj.d (c.coeffForms w d x)
      else 0 := by
  have term : ∀ (s : ℕ) (u : (Level R d).obj.carrier), s ≤ w →
      c.coeffForms r d ((Level R' d).obj.d (c.genForms d ^ s * mapForms i d u)) =
        (((n : ℤ) * s).negOnePow : ℤ) •
          (if r = s ∧ (Odd n → r ≤ 1) then (Level R d).obj.d u else 0) := fun s u hs => by
    rw [(Level R' d).obj.d_mul _ (c.genForms_pow_mem d s), map_add, map_zsmul,
      ← ((tensorFormsHom i).app d).hom.map_d, c.coeffForms_genForms_pow_mul]
    refine add_eq_right.2 ?_
    cases s with
    | zero => rw [pow_zero, DGAlgCat.d_unit, zero_mul, map_zero]
    | succ t =>
      obtain ⟨v, hv⟩ := c.exists_d_genForms_pow d t
      rw [hv, mul_assoc, ← map_mul, c.coeffForms_genForms_pow_mul, if_neg (by omega)]
  have e := hx.eq_sum
  by_cases hrw : r = w
  · subst hrw
    rw [if_pos rfl]
    conv_lhs => rw [e, map_sum, map_sum]
    rw [Finset.sum_eq_single_of_mem r (Finset.self_mem_range_succ r)]
    · rw [term r _ le_rfl]
      by_cases ha : Odd n → r ≤ 1
      · rw [if_pos ⟨rfl, ha⟩]
      · rw [if_neg fun h => ha h.2]
        have h0 : c.coeffForms r d x = 0 := by
          rw [e, map_sum]
          exact Finset.sum_eq_zero fun s _ => by
            rw [c.coeffForms_genForms_pow_mul, if_neg fun h => ha h.2]
        rw [h0, map_zero]
    · intro s hs hsr
      rw [term s _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)), if_neg fun h => hsr h.1.symm,
        smul_zero]
  · rw [if_neg hrw]
    conv_lhs => rw [e, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' : s ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [term s _ hs', if_neg fun h => hrw (by omega), smul_zero]

variable [Algebra ℚ k]

/-- Cycles of negative degree in the forms are boundaries, if the coefficients have no homology
in negative degrees. -/
theorem exists_primitive_of_neg
    (hS : ∀ p : ℤ, p < 0 → ∀ a ∈ R.obj.deg p, R.obj.d a = 0 →
      ∃ b ∈ R.obj.deg (p + 1), R.obj.d b = a)
    {N : ℤ} (hN : N < 0) {x : (Level R d).obj.carrier} (hx : x ∈ (Level R d).obj.deg N)
    (hdx : (Level R d).obj.d x = 0) :
    ∃ y ∈ (Level R d).obj.deg (N + 1), (Level R d).obj.d y = x := by
  obtain ⟨a, y, ha, e⟩ := PolynomialForm.exists_cycle_add_boundary (k := k) (m := d.unop.len)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d R.obj.d_d
    (x := formsCoefficients R d.unop.len x)
    ((formsCoefficients_d R x).symm.trans ((congrArg _ hdx).trans (map_zero _)))
  let ι := constants R d
  obtain ⟨y, rfl⟩ := (formsCoefficients R d.unop.len).surjective y
  have e' : x = ι.hom.toAlgHom a + (Level R d).obj.d y :=
    (formsCoefficients R d.unop.len).injective
      (e.trans (((map_add _ _ _).trans (congrArg₂ (· + ·) rfl (formsCoefficients_d R y))).symm))
  let a' : R.obj.carrier := (decompose R.obj.deg a N).1
  let y' : (Level R d).obj.carrier := (decompose (Level R d).obj.deg y (N + 1)).1
  have hxa : x = ι.hom.toAlgHom a' + (Level R d).obj.d y' := by
    conv_lhs => rw [← decompose_of_mem_same (Level R d).obj.deg hx, e', decompose_add,
      DirectSum.add_apply, Submodule.coe_add]
    refine congrArg₂ (· + ·) (CommDGAlgCat.map_decompose ι a N).symm ?_
    refine ((CommDGAlgCat.d_decompose (A := Level R d) y (N + 1)).trans ?_).symm
    rw [add_sub_cancel_right]
  have ha' : R.obj.d a' = 0 := by
    refine (CommDGAlgCat.d_decompose a N).trans ?_
    rw [ha, decompose_zero]
    rfl
  obtain ⟨b, hb, hba⟩ := hS N hN a' (decompose R.obj.deg a N).2 ha'
  refine ⟨ι.hom.toAlgHom b + y', add_mem (ι.hom.map_mem hb)
    (decompose (Level R d).obj.deg y (N + 1)).2, ?_⟩
  rw [map_add, ← ι.hom.map_d, hba, hxa]

/-- A cycle of negative degree with few factors bounds an element with few factors. -/
theorem exists_primitive_hasFewFactors
    (hS : ∀ p : ℤ, p < 0 → ∀ a ∈ R.obj.deg p, R.obj.d a = 0 →
      ∃ b ∈ R.obj.deg (p + 1), R.obj.d b = a)
    {N : ℤ} (hN : N < 0) (w : ℕ) {x : (Level R' d).obj.carrier}
    (hx : x ∈ (Level R' d).obj.deg N) (hdx : (Level R' d).obj.d x = 0)
    (hw : c.HasFewFactors w x) :
    ∃ y ∈ (Level R' d).obj.deg (N + 1), c.HasFewFactors w y ∧ (Level R' d).obj.d y = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl := hasFewFactors_zero_iff.1 hw
    exact ⟨0, zero_mem _, HasFewFactors.zero 0, map_zero _⟩
  | succ w ih =>
    let ε : ℤ := (((n : ℤ) * w).negOnePow : ℤ)
    have hε : ε * ε = 1 := by
      simp only [ε, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hcyc : (Level R d).obj.d (c.coeffForms w d x) = 0 := by
      have h := c.coeffForms_d hw (le_refl w)
      rw [hdx, map_zero, if_pos rfl] at h
      have h' := congrArg (ε • ·) h.symm
      simpa only [smul_smul, ε, hε, one_smul, smul_zero, ← Units.val_mul, Int.units_mul_self,
        Units.val_one] using h'
    obtain ⟨v, hv, hvx⟩ := exists_primitive_of_neg hS
      (show N - (n : ℤ) * w < 0 by nlinarith [Int.natCast_nonneg n, Int.natCast_nonneg w])
      (c.coeffForms_mem hx w) hcyc
    let y₀ := c.genForms d ^ w * mapForms i d (ε • v)
    have hy₀ : y₀ ∈ (Level R' d).obj.deg (N + 1) := by
      have h := SetLike.mul_mem_graded (c.genForms_pow_mem d w)
        (((tensorFormsHom i).app d).hom.map_mem (zsmul_mem hv ε))
      rwa [show (n : ℤ) * w + (N - n * w + 1) = N + 1 by ring] at h
    have hfew : c.HasFewFactors (w + 1) y₀ := hasFewFactors_genForms_pow_mul w _
    have hd : (Level R' d).obj.d y₀ ∈ (Level R' d).obj.deg N := by
      simpa using (Level R' d).obj.d_mem hy₀
    obtain ⟨y, hy, hyw, hyx⟩ := ih (x := x - (Level R' d).obj.d y₀) (sub_mem hx hd)
      (by rw [map_sub, hdx, DGAlgCat.d_d, sub_zero]) fun r hr => by
        rw [map_sub, c.coeffForms_d hfew hr]
        by_cases hrw : r = w
        · subst hrw
          rw [if_pos rfl, c.coeffForms_genForms_pow_mul]
          by_cases ha : Odd n → r ≤ 1
          · rw [if_pos ⟨rfl, ha⟩, map_zsmul, smul_smul, hε, one_smul, hvx, sub_self]
          · rw [if_neg fun h => ha h.2, map_zero, smul_zero, sub_zero, hw.eq_sum, map_sum]
            exact Finset.sum_eq_zero fun s _ => by
              rw [c.coeffForms_genForms_pow_mul, if_neg fun h => ha h.2]
        · rw [if_neg hrw, hw r (by omega), sub_zero]
    exact ⟨y₀ + y, add_mem hy₀ hy, hfew.add (hyw.mono (Nat.le_succ w)),
      by rw [map_add, hyx, add_sub_cancel]⟩

end CellCoordinates

end DerivedGeometry

end
