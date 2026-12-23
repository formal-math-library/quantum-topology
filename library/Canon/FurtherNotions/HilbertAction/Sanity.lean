/-
Tests of the geometric action of the elliptic Hall algebra.
-/
import Canon.EllipticHall.HilbertInvariant.Witnesses.HorizontalLine
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointSymmetry
import Canon.Lemmas.FurtherNotions.HilbertAction.Correspondence
import Canon.Lemmas.FurtherNotions.HilbertAction.Laws
import Canon.Lemmas.FurtherNotions.HilbertAction.SmallCovers
import Canon.Lemmas.FurtherNotions.HilbertAction.TorusFixedPoints
import Canon.FurtherNotions.HilbertAction
import Canon.FurtherNotions.HilbertAction.KTheory.Sanity
import Canon.FurtherNotions.HilbertAction.Witnesses.Rows
import Canon.FurtherNotions.HilbertAction.Witnesses.Symmetries
import Canon.SymmetricFunction.Macdonald.Sanity

/-!
# Tests of the action on the K-theory of the Hilbert schemes

* the ideals of the diagrams are the fixed points of the torus, and the Hilbert scheme of `d` points
  has dimension `2 d` there, with the arms and legs as the characters;
* the tangent spaces of the Hilbert schemes of at most two points, and the functions on that of two;
* the product of a sheaf with the dual of the tautological bundle, and the correspondence of the
  nested Hilbert schemes, which is exactly one operator;
* for independent characters there is exactly one geometric action, and none for dependent ones; it
  is the matrix of exactly one action on the K-theory itself;
* its values on the fixed points of at most two points, and the coefficients of all rows in the
  images of the empty subscheme, whose image under `P_(2,1)` is the class of `e₂`;
* two isomorphic actions that are other ones: the classes of the fixed points are rescaled, or
  multiplied with the line bundle `O(1)`;
* over a point `I` of the Hilbert scheme the functions on the pairs `I ⊃ J` are those of the plane,
  and the sections of the line bundle with the fibres `I / J` are the elements of `I`;
* the action is isomorphic to the polynomial representation, and the classes of the fixed points are
  the modified Macdonald functions; no such action has eigenvalues with a constant term.
-/

noncomputable section

namespace FurtherNotions.HilbertActionTests

open CategoryTheory EllipticHall EllipticHall.HallAlgebra FurtherTheory Finset HilbertAction
  Supplements Supplements.HilbertKTheory SymmetricFunction SymmetricFunction.MacdonaldSanity

variable {K : Type*} [Field K] {q t : K}

/-! ### The fixed points -/

/-- **The fixed points of the torus**: the ideals of the diagrams are the ideals of `ℂ[x, y]` with a
quotient of finite dimension that all rescalings of `x` and `y` keep. -/
theorem exists_fixedIdeal_iff (I : Ideal (MvPolynomial (Fin 2) ℂ)) :
    (∃ μ, I = fixedIdeal μ) ↔ Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) ∧
      ∀ a b : ℂˣ, ∀ f ∈ I, MvPolynomial.aeval (![(a : ℂ) • MvPolynomial.X 0,
        (b : ℂ) • MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℂ) f ∈ I :=
  exists_eq_fixedIdeal_iff

/-- The fixed point of a diagram with `d` boxes is a point of the Hilbert scheme of `d` points. -/
theorem finrank_quotient (μ : YoungDiagram) :
    Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ) = μ.card := by
  obtain ⟨e⟩ := nonempty_quotient_equiv μ
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The total dimension of a space with given degrees. -/
theorem finsum_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] {T : ℤ × ℤ → Submodule ℂ V}
    {D : Multiset (ℤ × ℤ)} (h : ∀ w, Module.finrank ℂ (T w) = D.count w) :
    ∑ᶠ w, Module.finrank ℂ (T w) = D.card := by
  rw [← Multiset.toFinset_sum_count_eq, finsum_eq_sum_of_support_subset (s := D.toFinset)]
  · exact sum_congr rfl fun w _ => h w
  · intro w hw
    rw [mem_coe, Multiset.mem_toFinset, ← Multiset.one_le_count_iff_mem, ← h]
    exact Nat.one_le_iff_ne_zero.2 hw

/-- The Hilbert scheme of `d` points has dimension `2 d`, and the nested one `2 d + 2`. -/
theorem dimension_tangentSpaces {ν μ : YoungDiagram} (h : ν ⋖ μ) :
    ∑ᶠ w, Module.finrank ℂ (homPart (fixedIdeal ν) (fixedIdeal ν) w) = 2 * ν.card ∧
      ∑ᶠ w, Module.finrank ℂ (nestedPart (fixedIdeal ν) (fixedIdeal μ) w) = 2 * ν.card + 2 := by
  have hD : ∀ κ, (homDegrees ν κ).card = 2 * ν.card := fun κ => by
    rw [homDegrees, Multiset.card_add, Multiset.card_map, Multiset.card_map, two_mul]
    rfl
  rw [finsum_finrank fun w => finrank_homPart le_rfl fun a b _ j =>
    (ν.rowLen_anti _ _ (Nat.le_add_right j b)).trans (Nat.le_add_right _ _),
    finsum_finrank (finrank_nestedPart h), Multiset.card_add, hD, hD]
  exact ⟨rfl, add_comm _ _⟩

/-- **The characters of the tangent space** of the Hilbert scheme at a fixed point are the arms and
legs of the boxes. -/
theorem exteriorClass_tangentSpace (μ : YoungDiagram) :
    exteriorClass q t (homPart (fixedIdeal μ) (fixedIdeal μ)) = ∏ b ∈ μ.cells,
      (1 - q ^ (μ.rowLen b.1 - b.2 - 1) * t⁻¹ ^ (μ.colLen b.2 - b.1)) *
        (1 - q⁻¹ ^ (μ.rowLen b.1 - b.2) * t ^ (μ.colLen b.2 - b.1 - 1)) :=
  exteriorClass_homPart μ

/-! ### The tangent spaces -/

theorem cells_values : (⊥ : YoungDiagram).cells = ∅ ∧ box.cells = {(0, 0)} ∧
    row.cells = {(0, 0), (0, 1)} ∧ column.cells = {(0, 0), (1, 0)} ∧ row.colLen 1 = 1 := by
  refine ⟨rfl, by decide, by decide, by decide, SmallDiagrams.colLen_eq fun i => ?_⟩
  rcases i with _ | i <;> simp [YoungDiagram.mem_ofRowLens]

/-- Values: the classes of the tangent spaces of the Hilbert schemes of at most two points. -/
theorem tangentClass_values :
    tangentClass q t ⊥ = 1 ∧ tangentClass q t box = (1 - t⁻¹) * (1 - q⁻¹) ∧
      tangentClass q t row = (1 - q * t⁻¹) * (1 - q⁻¹ ^ 2) * ((1 - t⁻¹) * (1 - q⁻¹)) ∧
      tangentClass q t column = (1 - t⁻¹ ^ 2) * (1 - q⁻¹ * t) * ((1 - t⁻¹) * (1 - q⁻¹)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cells_values
  obtain ⟨a, b, c, d, e, f, g⟩ := row_lens
  simp [tangentClass, h0, h1, h2, h3, h4, a, b, c, d, e, f, g]

/-- Values: the classes of the nested Hilbert schemes of at most two points. -/
theorem nestedTangentClass_values :
    nestedTangentClass q t ⊥ box = (1 - q⁻¹) * (1 - t⁻¹) ∧
      nestedTangentClass q t box row =
        (1 - q⁻¹) * (1 - t⁻¹) * ((1 - q * t⁻¹) * (1 - q⁻¹)) ∧
      nestedTangentClass q t box column =
        (1 - q⁻¹) * (1 - t⁻¹) * ((1 - t⁻¹) * (1 - q⁻¹ * t)) := by
  obtain ⟨h0, h1, -⟩ := cells_values
  obtain ⟨a, b, c, d, e, f, -⟩ := row_lens
  simp [nestedTangentClass, cotangentFactor, h0, h1, a, b, c, d, e, f]

variable [CharZero K]

/-- The functions on the Hilbert scheme of two points are the symmetric functions of two points of
the plane. -/
theorem sum_inv_tangentClass_two (hqt : AlgebraicIndependent ℚ ![q, t]) :
    (tangentClass q t row)⁻¹ + (tangentClass q t column)⁻¹ =
      (((1 - q⁻¹) * (1 - t⁻¹))⁻¹ ^ 2 + ((1 - q⁻¹ ^ 2) * (1 - t⁻¹ ^ 2))⁻¹) / 2 := by
  have hq0 : q ≠ 0 := hqt.ne_zero 0
  have ht0 : t ≠ 0 := hqt.ne_zero 1
  have hr := cotangentFactor_ne_zero hqt row row
  have hc := cotangentFactor_ne_zero hqt column column
  obtain ⟨-, -, h2, h3⟩ := tangentClass_values (q := q) (t := t)
  rw [← tangentClass_eq, h2] at hr
  rw [← tangentClass_eq, h3] at hc
  rw [h2, h3]
  simp only [mul_ne_zero_iff] at hr hc
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hr
  obtain ⟨⟨b1, b2⟩, -⟩ := hc
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q⁻¹ := ⟨q⁻¹, (inv_inv q).symm⟩
  obtain ⟨T, rfl⟩ : ∃ T, t = T⁻¹ := ⟨t⁻¹, (inv_inv t).symm⟩
  rw [inv_inv] at *
  rw [inv_inv] at *
  have hQ : Q ≠ 0 := fun e => hq0 (by rw [e, inv_zero])
  have hT : T ≠ 0 := fun e => ht0 (by rw [e, inv_zero])
  have c1 : Q - T ≠ 0 := fun e => a1 (by rw [← sub_eq_zero.1 e, inv_mul_cancel₀ hQ, sub_self])
  have c2 : 1 - Q ^ 2 ≠ 0 := a2
  rw [show 1 - Q⁻¹ * T = (Q - T) / Q by field_simp,
    show 1 - Q * T⁻¹ = -(Q - T) / T by field_simp; ring]
  field_simp
  ring

/-! ### The operators on the K-theory -/

/-- **The product with the tautological bundle** takes the class of a coherent sheaf to that of its
product with the dual of the tautological bundle. -/
theorem isTautologicalProduct_apply (hqt : AlgebraicIndependent ℚ ![q, t])
    {T : Module.End K (HilbertKTheory q t)} (h : IsTautologicalProduct q t 1 T) {d : ℕ}
    {G : Site {d} ⥤ ModuleCat.{0} ℂ} (hG : IsCoherent G) :
    T (.of _ d (sheafClass q t G)) = .of _ d (sheafClass q t (forms d G)) := by
  have := Fintype.ofFinite (FixedFlag {d})
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {d}
  have key : ∀ G, IsCoherent G → DirectSum.of (fun d => KTheory q t {d}) d (sheafClass q t G) =
      ∑ ν : YoungDiagram.ofCard d, χ (diagramFlag ν) G • fixedPointClass q t ν := fun G hG => by
    rw [← DirectSum.lof_eq_of K, (isAdditive_sheafClass {d}).eq_sum_skyscraper hqt
      (fun c => (hχ c).1) (fun c => (hχ c).2.2) hG, map_sum,
      ← (Equiv.ofBijective _ bijective_diagramFlag).sum_comp]
    exact Finset.sum_congr rfl fun ν _ => by
      rw [Equiv.ofBijective_apply, map_smul, lof_skyscraper]
  rw [key G hG, key _ (hG.forms (Finset.mem_singleton_self d)), map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e := (hχ (diagramFlag ν)).1.eq_iterate_forms (hχ _).2.1 hG (Finset.mem_singleton_self d)
    ⟨_, mem_frames (Finset.mem_singleton_self ν.1)⟩ (YoungDiagram.mem_ofCard.1 ν.2) 1
  rw [sum_degree, pow_one] at e
  rw [map_smul, isTautologicalProduct_iff.1 h, smul_smul]
  refine congrArg (· • _) (Eq.trans ?_ e.symm)
  simp [mul_comm]

/-- **The correspondence of the nested Hilbert schemes** is exactly one operator. -/
theorem existsUnique_isNestedCorrespondence (hqt : AlgebraicIndependent ℚ ![q, t]) (m : ℤ) :
    ∃! P : Module.End K (HilbertKTheory q t), IsNestedCorrespondence q t m P := by
  obtain ⟨b, hb⟩ := HilbertKTheoryTests.exists_basis hqt
  have e : Finsupp.linearCombination K (fixedPointClass q t) = b.repr.symm.toLinearMap := by
    rw [← funext hb, b.coe_repr_symm]
  simp only [isNestedCorrespondence_iff hqt, e]
  refine ⟨b.repr.symm.toLinearMap ∘ₗ nestedOperator q t (-m) ∘ₗ b.repr.toLinearMap,
    LinearMap.ext fun v => by simp, fun P hP => LinearMap.ext fun x => ?_⟩
  simpa using LinearMap.congr_fun hP (b.repr x)

/-- **The correspondence on sheaves**: it takes the class of a tensor power of the dual of the
tautological bundle to that of the direct images of the product `F` of its pull-back with a power of
the line bundle. -/
theorem isNestedCorrespondence_apply (hqt : AlgebraicIndependent ℚ ![q, t]) {d k n n' : ℕ}
    {P : Module.End K (HilbertKTheory q t)} (h : IsNestedCorrespondence q t (n' - n) P)
    {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F)
    (i : (lineForms d)^[n'] F ≅ (lineForms d)^[n] ((forms d)^[k] (structureSheaf {d, d + 1}))) :
    P (.of _ d (sheafClass q t ((forms d)^[k] (structureSheaf {d})))) =
      .of _ (d + 1) (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) := by
  obtain ⟨e, e'⟩ := Prod.ext_iff.1 (pair_sheafClass_eq_sum hqt hF i)
  have hP := (isNestedCorrespondence_iff hqt _ P).1 h
  rw [neg_sub] at hP
  refine (congrArg P e).trans (Eq.trans ?_ e'.symm)
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_sum, map_smul]
  exact sum_congr rfl fun ν _ => congrArg _ (LinearMap.congr_fun hP _)

/-! ### The action -/

/-- For independent characters there is exactly one geometric action. -/
theorem existsUnique_action (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃! A, IsGeometricAction q t A :=
  existsUnique_isGeometricAction hqt

/-- **The action on the K-theory**: a geometric action is the matrix of exactly one action on the
K-theory itself.  There `u_(0,1)` takes the class of a coherent sheaf to that of its product with
the dual of the tautological bundle, and `q u_(1,m)` is the correspondence of the nested Hilbert
schemes with the `m`-th power of the dual of their line bundle. -/
theorem existsUnique_operators {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) :
    ∃ ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (HilbertKTheory q t),
      (∀ ρ' : nonnegative q⁻¹ t →ₐ[K] Module.End K (HilbertKTheory q t), ρ' = ρ ↔
        ∀ a v, ρ' a (Finsupp.linearCombination K (fixedPointClass q t) v) =
          Finsupp.linearCombination K (fixedPointClass q t) (A a v)) ∧
      ∀ (m : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
        ((x : ℤ × ℤ) = (0, 1) → ∀ (d : ℕ) (G : Site {d} ⥤ ModuleCat.{0} ℂ), IsCoherent G →
          ρ (nonnegativeU q⁻¹ t x hx) (.of _ d (sheafClass q t G)) =
            .of _ d (sheafClass q t (forms d G))) ∧
        ((x : ℤ × ℤ) = (1, m) →
          IsNestedCorrespondence q t (-m) (q • ρ (nonnegativeU q⁻¹ t x hx))) := by
  obtain ⟨b, hb, hu⟩ := h.exists_basis
  refine ⟨(b.repr.symm.conjAlgEquiv K).toAlgHom.comp A, fun ρ' => ?_, fun m x hx =>
    ⟨fun h1 d G hG => ?_, fun h1 => ?_⟩⟩
  · rw [← hb, ← b.coe_repr_symm]
    refine ⟨fun e a v => by simp [e], fun e => AlgHom.ext fun a => LinearMap.ext fun x => ?_⟩
    simpa using e a (b.repr x)
  · have e := (hu x hx).1 (congrArg Prod.fst h1)
    rw [h1, Int.sign_one, one_smul] at e
    exact isTautologicalProduct_apply h.independent e hG
  · have e := (hu x hx).2 (congrArg Prod.fst h1)
    rw [h1] at e
    exact e

/-- Values: adding a point to the empty subscheme and to the fixed point of degree one. -/
theorem exists_action_values (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ A, IsGeometricAction q t A ∧ ∀ (m : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1),
      (x : ℤ × ℤ) = (1, m) →
        A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ⊥ 1) =
            Finsupp.single box (q⁻¹ / ((1 - q⁻¹) * (1 - t⁻¹))) ∧
          A (nonnegativeU q⁻¹ t x hx) (Finsupp.single box 1) =
            Finsupp.single row (q⁻¹ * q ^ m / ((1 - q⁻¹) * (1 - q * t⁻¹))) +
              Finsupp.single column (q⁻¹ * t ^ m / ((1 - t⁻¹) * (1 - q⁻¹ * t))) := by
  classical
  obtain ⟨A, hA, -⟩ := existsUnique_action hqt
  obtain ⟨h1, h2⟩ := one_sub_inv_ne_zero hqt
  obtain ⟨t0, t1, -⟩ := tangentClass_values (q := q) (t := t)
  obtain ⟨n0, n1, n2⟩ := nestedTangentClass_values (q := q) (t := t)
  obtain ⟨-, c1, c2, c3, -⟩ := cells_values
  have hsd : row.cells \ box.cells = {(0, 1)} ∧ column.cells \ box.cells = {(1, 0)} := by decide
  refine ⟨A, hA, fun m x hx hxm => ⟨Finsupp.ext fun μ => ?_, Finsupp.ext fun μ => ?_⟩⟩
  · obtain ⟨a, b⟩ := hA.correspondence m x hx hxm ⊥ μ
    by_cases h : μ = box
    · subst h
      rw [a (HilbertAction.bot_covBy_iff.2 c1), Finsupp.single_eq_same, t0, n0]
      simp [c1, div_eq_mul_inv]
    · rw [b fun h' => h (YoungDiagram.ext ((HilbertAction.bot_covBy_iff.1 h').trans c1.symm)),
        Finsupp.single_eq_of_ne h]
  · obtain ⟨a, b⟩ := hA.correspondence m x hx hxm box μ
    rw [Finsupp.add_apply]
    by_cases h : μ = row
    · subst h
      rw [a ((box_covBy_iff c1).2 (Or.inl c2)), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne row_ne_column, add_zero, t1, n1, hsd.1, Finset.prod_singleton]
      generalize 1 - q⁻¹ = r at *
      generalize 1 - t⁻¹ = s at *
      simp only [pow_one, pow_zero, mul_one]
      field
    by_cases h' : μ = column
    · subst h'
      rw [a ((box_covBy_iff c1).2 (Or.inr c3)), Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne row_ne_column.symm, zero_add, t1, n2, hsd.2, Finset.prod_singleton]
      generalize 1 - q⁻¹ = r at *
      generalize 1 - t⁻¹ = s at *
      simp only [pow_one, pow_zero, one_mul]
      field
    · rw [b fun hc => ((box_covBy_iff c1).1 hc).elim
        (fun e => h (YoungDiagram.ext (e.trans c2.symm)))
        fun e => h' (YoungDiagram.ext (e.trans c3.symm)), Finsupp.single_eq_of_ne h,
        Finsupp.single_eq_of_ne h', add_zero]

/-- Values: the correspondence on the classes of the empty subscheme and of the fixed point of one
point.  The line bundle with the fibres `I / J` has the weights `q⁻¹` and `t⁻¹` at the two pairs
that lie over the latter. -/
theorem isNestedCorrespondence_values {m : ℤ} {P : Module.End K (HilbertKTheory q t)}
    (hqt : AlgebraicIndependent ℚ ![q, t]) (h : IsNestedCorrespondence q t m P) :
    P (fixedPointClass q t ⊥) = ((1 - q⁻¹) * (1 - t⁻¹))⁻¹ • fixedPointClass q t box ∧
      P (fixedPointClass q t box) =
        (q⁻¹ ^ m / ((1 - q⁻¹) * (1 - q * t⁻¹))) • fixedPointClass q t row +
          (t⁻¹ ^ m / ((1 - t⁻¹) * (1 - q⁻¹ * t))) • fixedPointClass q t column := by
  obtain ⟨A, hA, hv⟩ := exists_action_values hqt
  have h0 : ((1, -m) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  obtain ⟨h1, h2⟩ := hv (-m) ⟨(1, -m), h0⟩ zero_le_one rfl
  obtain ⟨b, hb, hu⟩ := hA.exists_basis
  have hP := (hu ⟨(1, -m), h0⟩ zero_le_one).2 rfl
  rw [neg_neg] at hP
  obtain rfl := (existsUnique_isNestedCorrespondence hqt m).unique h hP
  have hq (x : K) : q * (q⁻¹ * x) = x := mul_inv_cancel_left₀ (hqt.ne_zero 0) x
  simp only [← hb, LinearMap.smul_apply, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
    b.repr_self, h1, h2, map_add, b.repr_symm_single, smul_add, smul_smul, div_eq_mul_inv,
    mul_assoc, hq, inv_zpow', and_self]

/-- Values: the generators `u_(0,k)` and `u_(0,-k)` on the fixed points of two points. -/
theorem exists_vertical_values (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ A, IsGeometricAction q t A ∧ ∀ (k : ℕ) (x y : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
      (hy : 0 ≤ (y : ℤ × ℤ).1), 0 < k → (x : ℤ × ℤ) = (0, (k : ℤ)) → (y : ℤ × ℤ) = (0, -(k : ℤ)) →
        A (nonnegativeU q⁻¹ t x hx) (Finsupp.single row 1) = Finsupp.single row (1 + q ^ k) ∧
          A (nonnegativeU q⁻¹ t x hx) (Finsupp.single column 1) =
            Finsupp.single column (1 + t ^ k) ∧
          A (nonnegativeU q⁻¹ t y hy) (Finsupp.single row 1) =
            Finsupp.single row (-1 - q⁻¹ ^ k) := by
  obtain ⟨A, hA, -⟩ := existsUnique_action hqt
  obtain ⟨-, -, c2, c3, -⟩ := cells_values
  refine ⟨A, hA, fun k x y hx hy hk hxk hyk => ⟨?_, ?_, ?_⟩⟩
  · rw [hA.tautological k x hx hxk, c2]
    simp [Int.sign_natCast_of_ne_zero hk.ne']
  · rw [hA.tautological k x hx hxk, c3]
    simp [Int.sign_natCast_of_ne_zero hk.ne']
  · rw [hA.tautological (-k) y hy hyk, c2]
    simp [Int.sign_natCast_of_ne_zero hk.ne', sub_eq_add_neg, add_comm]

/-- Failing examples: there is no geometric action for dependent characters. -/
theorem not_isGeometricAction_of_dependent :
    (∀ (q : K) A, ¬ IsGeometricAction q q A) ∧ ∀ A, ¬ IsGeometricAction (2 : ℚ) 3 A :=
  ⟨fun q A h => absurd (h.independent.injective (a₁ := 0) (a₂ := 1) rfl) (by decide),
    fun A h => h.independent.transcendental 0 (isAlgebraic_algebraMap (2 : ℚ))⟩

/-- Values on the empty subscheme: the coefficient of the fixed point of the row of `N` boxes in its
image under `u_(N,M)`. -/
theorem exists_row_values (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ A, IsGeometricAction q t A ∧ ∀ (N : ℕ) (M : ℤ) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1)
      (μ : YoungDiagram), 0 < N → (x : ℤ × ℤ) = ((N : ℤ), M) →
        (∀ b : ℕ × ℕ, b ∈ μ ↔ b.1 = 0 ∧ b.2 < N) →
          A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ⊥ 1) μ =
            q ^ (∑ i ∈ range N, i * M / N) /
              ((q ^ Int.gcd N M - 1) * ∏ a ∈ range N, (1 - q ^ a * t⁻¹)) := by
  obtain ⟨A, hA, -⟩ := existsUnique_action hqt
  refine ⟨A, hA, fun N M x hx μ hN hxN hμ => ?_⟩
  rw [hA.apply_nonnegativeU hN M x hx hxN, flagCoefficient_row hqt hN hμ]

/-- The coefficient of the row of two boxes. -/
theorem flagCoefficient_two (hqt : AlgebraicIndependent ℚ ![q, t]) (k : ℤ) :
    flagCoefficient q t 2 (2 * k + 1 - 2) ⊥ row = q ^ k / (q - t) := by
  have ht : t ≠ 0 := hqt.ne_zero 1
  have h1 : 1 - q ≠ 0 := by simpa using one_sub_ne_zero hqt (a := 1) (b := 0) (by decide)
  have h2 : 1 - t ≠ 0 := by simpa using one_sub_ne_zero hqt (a := 0) (b := 1) (by decide)
  have h3 : 1 - q * t⁻¹ ≠ 0 := by
    simpa using one_sub_ne_zero hqt (a := 1) (b := -1) (by decide)
  have h4 : q - t ≠ 0 := fun e => h3 (by rw [sub_eq_zero.1 e, mul_inv_cancel₀ ht, sub_self])
  have e := flagCoefficient_row hqt Nat.two_pos (μ := row) (fun b => by
    rcases b with ⟨_ | i, j⟩ <;> simp [YoungDiagram.mem_ofRowLens]) (2 * k + 1)
  have hs : ∑ i ∈ range 2, i * (2 * k + 1) / ((2 : ℕ) : ℤ) = k := by
    rw [sum_range_succ, sum_range_one]
    push_cast
    omega
  rw [hs, Nat.cast_ofNat, show Int.gcd 2 (2 * k + 1) = 1 by simp, pow_one, prod_range_succ,
    prod_range_one, pow_zero, pow_one, one_mul, show 1 - t⁻¹ = -(1 - t) / t by field_simp; ring,
    show 1 - q * t⁻¹ = -(q - t) / t by field_simp; ring, show q - 1 = -(1 - q) by ring] at e
  rw [eq_div_iff h4]
  field_simp at e
  exact neg_inj.1 e

/-- Values: `P_(2,2k+1)` takes the class of the empty subscheme to
`(q^k [I_row] - t^k [I_column]) / (q - t)`, for `k = 0` the class of `e₂`. -/
theorem apply_bot_two {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) (k : ℤ) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxk : (x : ℤ × ℤ) = (2, 2 * k + 1)) :
    A (slopeGenerator q t x hx) (Finsupp.single ⊥ 1) =
      Finsupp.single row (q ^ k / (q - t)) - Finsupp.single column (t ^ k / (q - t)) := by
  have ht : row.transpose = column := YoungDiagram.ext (by decide)
  have hcol : flagCoefficient q t 2 (2 * k + 1 - 2) ⊥ column = t ^ k / (t - q) := by
    rw [← flagCoefficient_two (algebraicIndependent_swap h.independent), ← ht]
    exact flagCoefficient_transpose (q := t) (t := q) 2 _ ⊥ row
  ext μ
  rw [h.coefficient, matrixCoefficient, hxk, if_neg two_ne_zero]
  change flagCoefficient q t 2 (2 * k + 1 - 2) ⊥ μ = _
  by_cases hμ : μ.cells.card = 2
  · obtain rfl | rfl := eq_row_or_column hμ
    · simp [flagCoefficient_two h.independent, row_ne_column]
    · simp [hcol, row_ne_column, ← div_neg]
  · have : IsEmpty (SkewTableau ⊥ μ 2) := ⟨fun e => hμ (by simpa using e.card_sdiff)⟩
    have h1 : μ ≠ row := fun e => hμ (by rw [e]; decide)
    have h2 : μ ≠ column := fun e => hμ (by rw [e]; decide)
    simp [flagCoefficient, h1, h2]

omit [CharZero K] in
/-- An automorphism with given non-zero factors at the fixed points. -/
theorem exists_rescaling (w : YoungDiagram → Kˣ) :
    ∃ D : (YoungDiagram →₀ K) ≃ₗ[K] YoungDiagram →₀ K,
      ∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (w μ : K) := by
  refine ⟨Finsupp.basisSingleOne.equiv (Finsupp.basisSingleOne.unitsSMul w) (Equiv.refl _),
    fun μ => ?_⟩
  have := Finsupp.basisSingleOne.equiv_apply μ
    ((Finsupp.basisSingleOne (R := K) (ι := YoungDiagram)).unitsSMul w) (Equiv.refl _)
  rw [Finsupp.coe_basisSingleOne] at this
  rw [this, Equiv.refl_apply, Module.Basis.unitsSMul_apply, Finsupp.coe_basisSingleOne,
    Units.smul_def, Finsupp.smul_single_one]

/-- Failing example: if the classes of the fixed points are multiplied by `2 ^ |μ|`, the action is
not the geometric one. -/
theorem exists_rescaled_action (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
      (D : (YoungDiagram →₀ K) ≃ₗ[K] YoungDiagram →₀ K), IsGeometricAction q t A ∧
        (∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (2 ^ μ.card)) ∧
        ¬ IsGeometricAction q t ((D.conjAlgEquiv K).toAlgHom.comp A) := by
  obtain ⟨A, hA, hv⟩ := exists_action_values hqt
  obtain ⟨D, hD⟩ := exists_rescaling fun μ => Units.mk0 (2 : K) two_ne_zero ^ μ.card
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hD
  refine ⟨A, D, hA, hD, fun h' => ?_⟩
  have h0 : ((1, 0) : ℤ × ℤ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hD0 : D.symm (Finsupp.single ⊥ 1) = Finsupp.single ⊥ 1 := by
    rw [LinearEquiv.symm_apply_eq, hD, YoungDiagram.card_bot, pow_zero]
  have e : D (A (nonnegativeU q⁻¹ t ⟨(1, 0), h0⟩ zero_le_one) (D.symm (Finsupp.single ⊥ 1))) =
      A (nonnegativeU q⁻¹ t ⟨(1, 0), h0⟩ zero_le_one) (Finsupp.single ⊥ 1) :=
    LinearMap.congr_fun (AlgHom.congr_fun (h'.unique hA) _) _
  have hc : box.card = 1 := by decide
  rw [hD0, (hv 0 ⟨(1, 0), h0⟩ zero_le_one rfl).1, ← Finsupp.smul_single_one, map_smul, hD, hc,
    pow_one] at e
  have e' := DFunLike.congr_fun e box
  rw [Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at e'
  obtain ⟨h1, h2⟩ := one_sub_inv_ne_zero hqt
  have := smul_right_injective K
    (div_ne_zero (inv_ne_zero (hqt.ne_zero 0)) (mul_ne_zero h1 h2)) e'
  norm_num at this

omit [CharZero K] in
/-- The coefficients of the image under a diagonal operator. -/
theorem diagonal_apply {D : Module.End K (YoungDiagram →₀ K)} {w : YoungDiagram → K}
    (hD : ∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (w μ)) (f : YoungDiagram →₀ K)
    (μ : YoungDiagram) : D f μ = w μ * f μ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single ν c =>
    rw [← Finsupp.smul_single_one, map_smul, hD, Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases h : μ = ν
    · subst h
      simp [mul_comm]
    · simp [Finsupp.single_eq_of_ne h]

/-- Conjugation with the line bundle `O(1)`, whose fibre at a fixed point has the weight of all
boxes, takes `u_(N,M)` to `u_(N,M+N)`. -/
theorem apply_mul_lineBundle {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) {D : Module.End K (YoungDiagram →₀ K)}
    (hD : ∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1))
    {N : ℕ} {M : ℤ} {x y : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hy : 0 ≤ (y : ℤ × ℤ).1)
    (hxM : (x : ℤ × ℤ) = ((N : ℤ), M)) (hyM : (y : ℤ × ℤ) = ((N : ℤ), M + N)) :
    A (nonnegativeU q⁻¹ t y hy) * D = D * A (nonnegativeU q⁻¹ t x hx) := by
  refine Finsupp.lhom_ext' fun ν => LinearMap.ext_ring (Finsupp.ext fun μ => ?_)
  change A (nonnegativeU q⁻¹ t y hy) (D (Finsupp.single ν 1)) μ =
    D (A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1)) μ
  rw [diagonal_apply hD, hD, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  obtain rfl | hN := N.eq_zero_or_pos
  · rw [h.tautological _ x hx hxM, h.tautological _ y hy hyM, Nat.cast_zero, add_zero]
    by_cases e : ν = μ
    · rw [e]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e), mul_zero, mul_zero]
  · rw [h.apply_nonnegativeU hN _ x hx hxM, h.apply_nonnegativeU hN _ y hy hyM, mul_left_comm,
      mul_left_comm (∏ b ∈ μ.cells, _), add_sub_right_comm]
    exact congrArg _ (prod_mul_flagCoefficient (h.independent.ne_zero 0) (h.independent.ne_zero 1)
      hN _ ν μ)

/-- Failing example: if the classes of the fixed points are multiplied with the line bundle `O(1)`,
the action is not the geometric one. -/
theorem exists_twisted_action (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
      (D : (YoungDiagram →₀ K) ≃ₗ[K] YoungDiagram →₀ K), IsGeometricAction q t A ∧
        (∀ μ, D (Finsupp.single μ 1) = Finsupp.single μ (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1)) ∧
        ¬ IsGeometricAction q t ((D.conjAlgEquiv K).toAlgHom.comp A) := by
  obtain ⟨A, hA, hv⟩ := exists_action_values hqt
  have hq : q ≠ 0 := hqt.ne_zero 0
  have ht : t ≠ 0 := hqt.ne_zero 1
  obtain ⟨D, hD⟩ := exists_rescaling fun μ => Units.mk0 (∏ b ∈ μ.cells, q ^ b.2 * t ^ b.1)
    (prod_ne_zero_iff.2 fun b _ => mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht))
  simp only [Units.val_mk0] at hD
  refine ⟨A, D, hA, hD, fun h' => ?_⟩
  have hn : ∀ m : ℤ, ((1, m) : ℤ × ℤ) ≠ 0 := fun m h => one_ne_zero (congrArg Prod.fst h)
  have e1 := apply_mul_lineBundle hA (D := D.toLinearMap) hD (N := 1) (M := 0)
    (x := ⟨(1, 0), hn 0⟩) (y := ⟨(1, 1), hn 1⟩) zero_le_one zero_le_one rfl rfl
  have e2 : D (A (nonnegativeU q⁻¹ t ⟨(1, 0), hn 0⟩ zero_le_one)
      (D.symm (D (Finsupp.single box 1)))) =
      A (nonnegativeU q⁻¹ t ⟨(1, 0), hn 0⟩ zero_le_one) (D (Finsupp.single box 1)) :=
    LinearMap.congr_fun (AlgHom.congr_fun (h'.unique hA) _) _
  have hb : D (Finsupp.single box 1) = Finsupp.single box 1 := by
    rw [hD, cells_values.2.1, prod_singleton, pow_zero, pow_zero, one_mul]
  have e3 := (LinearMap.congr_fun e1 (Finsupp.single box 1)).trans
    ((congrArg (fun v => D (A _ v)) (D.symm_apply_apply _).symm).trans e2)
  change A _ (D (Finsupp.single box 1)) = A _ (D (Finsupp.single box 1)) at e3
  rw [hb, (hv 1 _ _ rfl).2, (hv 0 _ _ rfl).2] at e3
  have e4 := DFunLike.congr_fun e3 row
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne row_ne_column, Finsupp.single_eq_of_ne row_ne_column] at e4
  have h1 : 1 - q⁻¹ ≠ 0 := (one_sub_inv_ne_zero hqt).1
  have h2 : 1 - q * t⁻¹ ≠ 0 := by
    simpa using one_sub_ne_zero hqt (a := 1) (b := -1) (by decide)
  rw [add_left_inj, div_left_inj' (mul_ne_zero h1 h2), mul_right_inj' (inv_ne_zero hq), zpow_one,
    zpow_zero] at e4
  exact h1 (by rw [e4, inv_one, sub_self])

/-! ### Laws -/

/-- The coefficients of a class with one point more. -/
theorem sum_apply {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) {m : ℤ} {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hxm : (x : ℤ × ℤ) = (1, m)) (ν : YoungDiagram) :
    (A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1)).sum (fun _ a => a) =
      q⁻¹ * ∑ μ ∈ ν.upperCovers, (∏ b ∈ μ.cells \ ν.cells, (q ^ b.2 * t ^ b.1) ^ m) *
        (tangentClass q t ν / nestedTangentClass q t ν μ) := by
  have hs : (A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1)).support ⊆ ν.upperCovers :=
    fun μ hμ => by
      by_contra hc
      exact Finsupp.mem_support_iff.1 hμ ((h.correspondence m x hx hxm ν μ).2 fun h' =>
        hc (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 h')))
  rw [Finsupp.sum_of_support_subset _ hs _ fun _ _ => rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [(h.correspondence m x hx hxm ν μ).1
    (YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 hμ)), mul_assoc]

/-- The functions on the pairs `I ⊃ J` with a given `I` are those of the plane: the coefficients of
`u_(1,0) [I_ν]` have the sum `q⁻¹ / ((1 - q⁻¹) (1 - t⁻¹))` for every `ν`. -/
theorem sum_apply_horizontal {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hx0 : (x : ℤ × ℤ) = (1, 0))
    (ν : YoungDiagram) :
    (A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1)).sum (fun _ a => a) =
      q⁻¹ * ((1 - q⁻¹) * (1 - t⁻¹))⁻¹ := by
  rw [sum_apply h hx hx0, ← sum_tangentClass_div h.independent ν]
  simp

/-- The sections of the line bundle with the fibres `I / J` on the pairs `I ⊃ J` with a given `I`
are the elements of `I`: the coefficients of `u_(1,-1) [I_ν]` have the character of the ideal, that
of the functions of the plane without the monomials of the boxes of `ν`, as their sum, up to `q⁻¹`.
-/
theorem sum_apply_section {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (hx1 : (x : ℤ × ℤ) = (1, -1))
    (ν : YoungDiagram) :
    (A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ν 1)).sum (fun _ a => a) =
      q⁻¹ * (((1 - q⁻¹) * (1 - t⁻¹))⁻¹ - ∑ b ∈ ν.cells, (q ^ b.2 * t ^ b.1)⁻¹) := by
  rw [sum_apply h hx hx1, ← sum_inv_weight_mul_tangentClass_div h.independent ν]
  simp

/-- **The schemes of flags of ideals**: the matrix coefficients of all elements `P_x` are the sums
over the standard Young tableaux that localisation gives for longer flags of ideals. -/
theorem apply_slopeGenerator {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    (h : IsGeometricAction q t A) (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1) (ν μ : YoungDiagram) :
    A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ =
      matrixCoefficient q t ((x : ℤ × ℤ).1, (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1) ν μ :=
  h.coefficient x hx ν μ

/-- The two axes of the plane are alike: if they are exchanged, the diagrams are transposed. -/
theorem apply_transpose {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    {A' : nonnegative t⁻¹ q →ₐ[K] Module.End K (YoungDiagram →₀ K)} (h : IsGeometricAction q t A)
    (h' : IsGeometricAction t q A') {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1) (ν μ : YoungDiagram) :
    A' (slopeGenerator t q x hx) (Finsupp.single ν.transpose 1) μ.transpose =
      A (slopeGenerator q t x hx) (Finsupp.single ν 1) μ := by
  rw [h.coefficient, h'.coefficient, matrixCoefficient_transpose]

/-- The geometric action is isomorphic to the polynomial representation, and up to the plethysm
`p_k ↦ p_k / (1 - t^(-k))` the classes of the fixed points are the modified Macdonald functions. -/
theorem exists_isomorphism (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃ (A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K))
      (ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K))
      (Ψ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K),
      IsGeometricAction q t A ∧ IsMacdonaldRepresentation q⁻¹ t ρ ∧
        (∀ a c, Ψ (A a c) = ρ a (Ψ c)) ∧ ∀ μ, IsModifiedMacdonald q t μ
          (powerSumScaling (fun k => (1 - t⁻¹ ^ k)⁻¹) (Ψ (Finsupp.single μ 1))) := by
  obtain ⟨B, hB⟩ := FurtherTheory.exists_modifiedBasis hqt
  obtain ⟨A, ρ, Ψ, hA, hρ, hΨ, e⟩ := exists_intertwiner hqt hB
  exact ⟨A, ρ, Ψ, hA, hρ, hΨ, fun μ => (hB μ _).2 ((e _).trans (B.repr_symm_single_one μ))⟩

/-- The eigenvalues of the `u_(0,k)` have no constant term: no action that is isomorphic to the
polynomial representation has the constant `q t / ((q - 1) (t - 1))` of p. 14 as the eigenvalue of
`u_(0,1)` at the class of the empty subscheme. -/
theorem apply_empty_ne_constant (hqt : AlgebraicIndependent ℚ ![q, t])
    {A : nonnegative q⁻¹ t →ₐ[K] Module.End K (YoungDiagram →₀ K)}
    {ρ : nonnegative q⁻¹ t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation q⁻¹ t ρ) (Ψ : (YoungDiagram →₀ K) ≃ₗ[K] MvPolynomial ℕ K)
    (hΨ : ∀ a c, Ψ (A a c) = ρ a (Ψ c)) {x : Index} (hx : 0 ≤ (x : ℤ × ℤ).1)
    (hx1 : (x : ℤ × ℤ) = (0, 1)) :
    A (nonnegativeU q⁻¹ t x hx) (Finsupp.single ⊥ 1) ≠
      Finsupp.single ⊥ (q * t / ((q - 1) * (t - 1))) := fun h => by
  obtain ⟨A', ρ', Ψ', hA', hρ', hΨ', -⟩ := exists_isomorphism hqt
  obtain rfl : ρ = ρ' := (FurtherTheory.existsUnique_isMacdonaldRepresentation
    (FurtherTheory.algebraicIndependent_inv_left hqt)).unique hρ hρ'
  set c := Ψ'.symm (Ψ (Finsupp.single ⊥ 1)) with hc
  have hc0 : c ≠ 0 := by simp [hc]
  have e : A' (nonnegativeU q⁻¹ t x hx) c = (q * t / ((q - 1) * (t - 1))) • c := by
    apply Ψ'.injective
    rw [hΨ', hc, Ψ'.apply_symm_apply, ← hΨ, h, ← Finsupp.smul_single_one, map_smul, map_smul,
      Ψ'.apply_symm_apply]
  have hdiag : ∀ μ, A' (nonnegativeU q⁻¹ t x hx) c μ =
      (∑ b ∈ μ.cells, q ^ b.2 * t ^ b.1) * c μ := fun μ => by
    refine LinearMap.congr_fun (f := Finsupp.lapply μ ∘ₗ A' (nonnegativeU q⁻¹ t x hx))
      (g := (∑ b ∈ μ.cells, q ^ b.2 * t ^ b.1) • Finsupp.lapply μ)
      (Finsupp.lhom_ext' fun ν => LinearMap.ext_ring ?_) c
    by_cases hν : ν = μ
    · simp [hA'.tautological 1 x hx hx1, hν]
    · simp [hA'.tautological 1 x hx hx1, Finsupp.single_eq_of_ne' hν]
  obtain ⟨μ, hμ⟩ := Finsupp.ne_iff.1 hc0
  have e1 : ∑ b ∈ μ.cells, q ^ b.2 * t ^ b.1 = q * t / ((q - 1) * (t - 1)) :=
    mul_right_cancel₀ hμ ((hdiag μ).symm.trans (DFunLike.congr_fun e μ))
  obtain ⟨h1, h2⟩ := one_sub_inv_ne_zero hqt
  have h3 : (q - 1) * (t - 1) ≠ 0 := mul_ne_zero (fun e => h1 (by simp [sub_eq_zero.1 e]))
    fun e => h2 (by simp [sub_eq_zero.1 e])
  have := eval_eq_zero_of_aeval_eq_zero hqt (p := (MvPolynomial.X 0 - 1) * (MvPolynomial.X 1 - 1) *
    ∑ b ∈ μ.cells, MvPolynomial.X 0 ^ b.2 * MvPolynomial.X 1 ^ b.1 -
      MvPolynomial.X 0 * MvPolynomial.X 1) (by simp [e1, mul_div_cancel₀ _ h3]) 1
  simp at this

end FurtherNotions.HilbertActionTests

end