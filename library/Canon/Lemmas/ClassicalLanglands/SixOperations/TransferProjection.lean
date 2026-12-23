import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorProduct
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections

/-!
# The transfer bimodule of a projection in coordinates

Let `U` and `V` be affine opens with `U ⊆ f⁻¹V` and coordinates on `U` some of which are the
pullbacks of those on `V`. The other ones are the fibre coordinates. On `U` the transfer bimodule
is generated over `D_X` by the pullback of functions and the relations are the left ideal of the
lifts of the fibre derivations, near every point: it is `D_X ⧸ ∑ D_X ∂ⱼ`.

## Main results

* `ClassicalLanglands.transferLeftAction_op_pullbackOperator`: the derivations kill the generator.
* `ClassicalLanglands.exists_transferLeftAction_pullbackOperator_eq`: generation.
* `ClassicalLanglands.exists_restrictOperators_mem_span_op`: the relations.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry MvPolynomial

namespace DerivedGeometry.CoordinateSystem

variable {k B ι κ : Type*} [Field k] [CommRing B] [Algebra k B]

/-- A normal form which vanishes with the fibre variables set to zero is a combination of them. -/
theorem exists_eq_sum_mul_X_inr [Fintype κ] (q : MvPolynomial (ι ⊕ κ) B)
    (h : aeval (Sum.elim X fun _ => (0 : MvPolynomial ι B)) q = 0) :
    ∃ p : κ → MvPolynomial (ι ⊕ κ) B, q = ∑ j, p j * MvPolynomial.X (.inr j) := by
  classical
  let φ : MvPolynomial (ι ⊕ κ) B →ₐ[B] MvPolynomial ι B :=
    aeval (Sum.elim X fun _ => (0 : MvPolynomial ι B))
  suffices H : ∀ q, ∃ p : κ → MvPolynomial (ι ⊕ κ) B,
      q = rename Sum.inl (φ q) + ∑ j, p j * MvPolynomial.X (.inr j) by
    obtain ⟨p, hp⟩ := H q
    rw [show φ q = 0 from h, map_zero, zero_add] at hp
    exact ⟨p, hp⟩
  intro q
  induction q using MvPolynomial.induction_on with
  | C b => exact ⟨0, by simp [φ]⟩
  | add q r hq hr =>
    obtain ⟨p, hp⟩ := hq
    obtain ⟨s, hs⟩ := hr
    refine ⟨p + s, ?_⟩
    conv_lhs => rw [hp, hs]
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X q i hq =>
    obtain ⟨p, hp⟩ := hq
    rcases i with i | j
    · refine ⟨fun l => p l * MvPolynomial.X (.inl i), ?_⟩
      conv_lhs => rw [hp]
      simp [φ, add_mul, Finset.sum_mul, mul_right_comm]
    · exact ⟨Pi.single j q, by simp [φ, Pi.single_apply]⟩

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra A B] [IsScalarTower k A B]
  (c : CoordinateSystem k A ι) (d : CoordinateSystem k B (ι ⊕ κ))

/-- An operator which kills the functions pulled back along a projection is a combination of
operators followed on the right by the fibre derivations. -/
theorem exists_operator_eq_sum_of_comp_eq_zero [CharZero k] [Fintype κ]
    (hd : ∀ i, d.coord (.inl i) = algebraMap A B (c.coord i)) {q : MvPolynomial (ι ⊕ κ) B}
    (h : d.operator q ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap = 0) :
    ∃ p : κ → MvPolynomial (ι ⊕ κ) B,
      d.operator q = ∑ j, d.operator (p j) * (d.deriv (.inr j) : B →ₗ[k] B) := by
  obtain ⟨p, rfl⟩ := exists_eq_sum_mul_X_inr q ((c.operator_comp_eq_zero_iff B d hd q).1 h)
  exact ⟨p, by simp only [map_sum, operator_mul_X]⟩

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {U : X.left.Opens} {V : Y.left.Opens}

omit [CharZero k] in
/-- The value on the functions of `V` of an operator applied to the pullback of functions. -/
theorem transferLeftAction_pullbackOperator_apply (hUV : U ≤ f.left ⁻¹ᵁ V)
    (r : differentialOperatorsOn X U) (a : Γ(Y.left, V)) :
    (transferLeftAction f U r (pullbackOperator f U)).1 ⟨(V, U), le_rfl, hUV⟩ a =
      r.1 ⟨U, le_rfl⟩ (pullbackSections f hUV a) :=
  rfl

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ≤ f.left ⁻¹ᵁ V) {m n r : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin m)) (d : CoordinateSystem k Γ(X.left, U) (Fin n))
  (e : Fin m ⊕ Fin r ≃ Fin n) (hd : ∀ i, d.coord (e (.inl i)) = pullbackSections f hUV (c.coord i))

include hV hd in
/-- **The lifts of the fibre derivations kill the pullback of functions.** -/
theorem transferLeftAction_op_pullbackOperator (l : Fin r) :
    transferLeftAction f U ((differentialFrameOn X hU d).op (e (.inr l)))
      (pullbackOperator f U) = 0 := by
  let := pullAlgebra f hUV
  have := pullAlgebra_isScalarTower f hUV
  refine functionSetting_eq_zero_of_affine f hV hUV _
    (LinearMap.ext fun (a : Γ(Y.left, V)) => ?_)
  refine (transferLeftAction_pullbackOperator_apply f hUV _ a).trans
    ((differentialFrameOn_op_apply X hU d (e (.inr l)) _).trans ?_)
  refine Eq.trans ?_ (LinearMap.congr_fun (c.deriv_inr_comp_algebraMap Γ(X.left, U)
    (d.reindex e.symm) (fun i => (CoordinateSystem.reindex_coord _ _ _).trans (hd i)) l) a)
  rw [LinearMap.comp_apply]
  exact (Derivation.congr_fun (d.deriv_reindex e.symm (.inr l)) _).symm

include hU hV hd in
/-- On an affine chart every section of the transfer bimodule is an operator applied to the
pullback of functions. -/
theorem exists_transferLeftAction_pullbackOperator_eq_of_chart
    (φ : (functionSetting f).operators U) :
    ∃ R, transferLeftAction f U R (pullbackOperator f U) = φ := by
  let := pullAlgebra f hUV
  have := pullAlgebra_isScalarTower f hUV
  obtain ⟨N, hN⟩ := exists_isOrderLE_value f hU.isCompact hUV φ
  obtain ⟨q, hq⟩ := c.exists_operator_comp_eq Γ(X.left, U) (d.reindex e.symm)
    (fun i => (CoordinateSystem.reindex_coord _ _ _).trans (hd i)) (n := N)
    (P := φ.1 ⟨(V, U), le_rfl, hUV⟩)
    (isOrderLE_lmul_iff.1 (IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) hN))
  obtain ⟨R, hR⟩ := exists_evalOperators_eq_operator X hU (d.reindex e.symm) q
  rw [evalOperators_apply] at hR
  refine ⟨R, functionSetting_ext_affine f hV hUV (LinearMap.ext fun (a : Γ(Y.left, V)) => ?_)⟩
  refine (transferLeftAction_pullbackOperator_apply f hUV R a).trans ?_
  rw [hR]
  exact LinearMap.congr_fun hq a

include hd in
/-- On an affine chart the operators killing the pullback of functions form the left ideal of the
lifts of the fibre derivations. -/
theorem mem_span_op_of_transferLeftAction_pullbackOperator_eq_zero
    (R : differentialOperatorsOn X U)
    (hR : transferLeftAction f U R (pullbackOperator f U) = 0) :
    R ∈ Submodule.span (differentialOperatorsOn X U)
      (Set.range fun l => (differentialFrameOn X hU d).op (e (.inr l))) := by
  let := pullAlgebra f hUV
  have := pullAlgebra_isScalarTower f hUV
  obtain ⟨q, hq⟩ :=
    (d.reindex e.symm).mem_differentialOperators_iff.1 (evalOperators X hU.isCompact R).2
  have hzero : (d.reindex e.symm).operator q ∘ₗ
      (IsScalarTower.toAlgHom k Γ(Y.left, V) Γ(X.left, U)).toLinearMap = 0 := by
    rw [hq]
    refine LinearMap.ext fun a => ?_
    exact (transferLeftAction_pullbackOperator_apply f hUV R a).symm.trans
      (congrArg (fun φ : (functionSetting f).operators U => φ.1 ⟨(V, U), le_rfl, hUV⟩ a) hR)
  obtain ⟨p, hp⟩ := c.exists_operator_eq_sum_of_comp_eq_zero (d.reindex e.symm)
    (fun i => (CoordinateSystem.reindex_coord _ _ _).trans (hd i)) hzero
  choose s hs using fun l => exists_evalOperators_eq_operator X hU (d.reindex e.symm) (p l)
  have he : R = ∑ l, s l * (differentialFrameOn X hU d).op (e (.inr l)) :=
    evalOperators_injective X hU <| Subtype.ext <| by
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, ← hq, hp]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, MulMemClass.coe_mul, hs, evalOperators_apply]
      refine congrArg (_ * ·) (LinearMap.ext fun b => ?_)
      rw [differentialFrameOn_op_apply]
      exact Derivation.congr_fun (d.deriv_reindex e.symm (.inr l)) b
  rw [he]
  exact Submodule.sum_mem _ fun l _ =>
    Submodule.smul_mem _ (s l) (Submodule.subset_span ⟨l, rfl⟩)

include hd in
omit [CharZero k] in
/-- The coordinates on a basic open extend those of the target. -/
theorem basicOpenCoordinates_coord (g : Γ(X.left, U)) (i : Fin m) :
    (basicOpenCoordinates X hU g d).coord (e (.inl i)) =
      pullbackSections f ((X.left.basicOpen_le g).trans hUV) (c.coord i) :=
  (congrArg (restrictSections X (X.left.basicOpen_le g)) (hd i)).trans
    (restrict_pullbackSections f hUV (X.left.basicOpen_le g) (c.coord i))

include hU hV hd in
/-- **The pullback of functions generates the transfer bimodule near every point of the chart.** -/
theorem exists_transferLeftAction_pullbackOperator_eq {W : X.left.Opens} (hW : W ≤ U)
    (φ : (functionSetting f).operators W) {x : X.left} (hx : x ∈ W) :
    ∃ (W' : X.left.Opens) (h : W' ≤ W) (R : differentialOperatorsOn X W'), x ∈ W' ∧
      transferLeftAction f W' R (pullbackOperator f W') = (functionSetting f).restrict h φ := by
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
  obtain ⟨R, hR⟩ := exists_transferLeftAction_pullbackOperator_eq_of_chart f (hU.basicOpen g) hV
    ((X.left.basicOpen_le g).trans hUV) c (basicOpenCoordinates X hU g d) e
    (basicOpenCoordinates_coord f hU hUV c d e hd g) ((functionSetting f).restrict hg φ)
  exact ⟨_, hg, R, hxg, hR⟩

include hd in
/-- **The relations are the left ideal of the lifts of the fibre derivations, near every point.** -/
theorem exists_restrictOperators_mem_span_op {W : X.left.Opens} (hW : W ≤ U)
    (R : differentialOperatorsOn X W)
    (hR : transferLeftAction f W R (pullbackOperator f W) = 0) {x : X.left} (hx : x ∈ W) :
    ∃ (W' : X.left.Opens) (h : W' ≤ W), x ∈ W' ∧
      restrictOperators X h R ∈ Submodule.span (differentialOperatorsOn X W')
        (Set.range fun l => restrictOperators X (h.trans hW)
          ((differentialFrameOn X hU d).op (e (.inr l)))) := by
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hW hx)
  refine ⟨_, hg, hxg, ?_⟩
  rw [show (fun l => restrictOperators X (hg.trans hW)
      ((differentialFrameOn X hU d).op (e (.inr l)))) =
      fun l => (differentialFrameBasicOpen X hU g d).op (e (.inr l)) from
    funext fun l => restrictOperators_op X hU g d (e (.inr l))]
  exact mem_span_op_of_transferLeftAction_pullbackOperator_eq_zero f (hU.basicOpen g)
    ((X.left.basicOpen_le g).trans hUV) c (basicOpenCoordinates X hU g d) e
    (basicOpenCoordinates_coord f hU hUV c d e hd g) _
    (congrArg ((functionSetting f).restrict hg) hR)

end ClassicalLanglands
