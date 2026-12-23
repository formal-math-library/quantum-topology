import Canon.FieldTheory.BVBFV.GluedState
import Canon.FieldTheory.BVBFV.BoundaryGluing.Sanity
import Canon.Models.BVBFV.IntervalGluing
import Canon.Lemmas.FieldTheory.BVBFV.Glued.GluedKernels
import Canon.Lemmas.FieldTheory.BVBFV.Glued.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Lemmas.FurtherNotions.BVBFV.ArcState
import Canon.Lemmas.FurtherNotions.BVBFV.OuterFunctions
import Canon.Lemmas.FurtherNotions.BVBFV.OuterParts
import Canon.Lemmas.FurtherNotions.BVBFV.SeamPoint
import Canon.Lemmas.FurtherNotions.BVBFV.WickRule
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests for the pairing of states along a seam

* The glued fields are pairs of fields on the pieces: on `∂₁M = ∂₁M₁ ∪ (∂₁M₂ ∖ Σ)` and
  `∂₂M = (∂₂M₁ ∖ Σ) ∪ ∂₂M₂`, and residual fields of the pieces.
* The contraction has one value, whatever representation is used.  At one seam point it is the
  Berezin integral over the pair `𝔹`, `𝔸`, at two seam points Wick's rule with two contractions.
* The pairing is unique, multiplies functions of outer fields, and takes the exponentials of the
  actions of the pieces to that of the glued action; two arcs glue to an arc.
* The glued state is unique; half-densities multiply in product bases; the glued state of abelian
  BF theory is a state and solves the modified quantum master equation.
-/

noncomputable section

namespace BVBFV.GluedStateSanity

open scoped Manifold ContDiff
open Module Set Manifold IntervalModel PolarisedManifoldSanity BoundaryGluingSanity
open IntervalPropagator (mixedGauge)

set_option maxSynthPendingDepth 3

local instance (s : Set Ends) : DiscreteTopology (interval s).N :=
  inferInstanceAs (DiscreteTopology Ends)

/-- Two intervals polarised on the left. -/
abbrev leftGluing : BoundaryGluing (interval leftEnd) (interval leftEnd)
    (interval (gluedPart leftEnd leftEnd)) :=
  halves leftEnd leftEnd inr_not_mem_leftEnd rfl

theorem inr_notMem_leftEnd (z : EuclideanSpace ℝ (Fin 0)) : (Sum.inr z : Ends) ∉ leftEnd :=
  fun h => nomatch h

theorem inl_mem_leftEnd (z : EuclideanSpace ℝ (Fin 0)) : (Sum.inl z : Ends) ∈ leftEnd := by
  rw [Subsingleton.elim z 0]
  rfl

/-- Two intervals polarised on the left glue to one that is polarised on the left. -/
theorem gluedPart_leftEnd : gluedPart leftEnd leftEnd = leftEnd := by
  ext (z | z)
  · exact ⟨fun _ => inl_mem_leftEnd z, fun _ => Or.inl ⟨Sum.inl z, inl_mem_leftEnd z, rfl⟩⟩
  · refine ⟨?_, fun h => absurd h (inr_notMem_leftEnd z)⟩
    rintro (⟨y, -, h⟩ | ⟨y, hy, h⟩)
    · exact absurd h Sum.inl_ne_inr
    · exact absurd (Sum.inr.inj h ▸ hy) (inr_notMem_leftEnd z)

/-- An interval polarised on the left has no residual fields. -/
theorem subsingleton_residual (g : ℤ) : Subsingleton (ResidualFields (interval leftEnd) g) :=
  interval_mixed_residualFields (s := leftEnd) ⟨Sum.inl 0, inl_mem_leftEnd 0⟩
    (fun h => inr_notMem_leftEnd 0 (eq_univ_iff_forall.1 h _)) g

local instance : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))

/-- The boundary fields of the glued segment have the degrees of those of the pieces. -/
theorem degree_gluedFields (q : ℕ) (g : ℤ) :
    (gluedFields leftGluing).degree (Sum.inl ⟨g⟩) = g ∧
      (gluedFields leftGluing).degree (Sum.inr (Sum.inl q)) = 1 - q ∧
      (gluedFields leftGluing).degree (Sum.inr (Sum.inr q)) = ((0 : ℕ) : ℤ) - 1 - q :=
  ⟨rfl, rfl, rfl⟩

theorem contractionSign_one (q : Fin 1 → Fin (0 + 1)) : contractionSign 0 q 0 = -1 := by
  simp [contractionSign, Finset.filter_singleton]

/-- Two contractions at points anticommute: their common sign is `-1`, not the square of the sign
of one. -/
theorem contractionSign_two (q : Fin 2 → Fin (0 + 1)) : contractionSign 0 q 0 = -1 := by
  have hq : q = fun _ => 0 := funext fun i => Subsingleton.elim (α := Fin 1) _ _
  subst hq
  have h0 : Finset.univ.filter (fun j : Fin 2 => 0 < j) = {1} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 => 1 < j) = ∅ := by decide
  norm_num [contractionSign, Fin.sum_univ_two, h0, h1]

/-- One contraction on a surface or in dimension three: its sign depends on the degree of the
seam field and, when the two fields are odd, on the parity of the outer fields. -/
theorem contractionSign_values :
    contractionSign 1 ![(1 : Fin 2)] 0 = 1 ∧ contractionSign 1 ![(1 : Fin 2)] 1 = -1 ∧
      contractionSign 1 ![(0 : Fin 2)] 1 = 1 ∧ contractionSign 2 ![(0 : Fin 3)] 0 = -1 := by
  norm_num [contractionSign, Finset.filter_singleton, Int.negOnePow_def]

/-- The two-point value is `-iħ` on segments and `iħ` on surfaces. -/
theorem seamValue_values (ħ : ℝ) :
    seamValue 0 ħ = -(Complex.I * ħ) ∧ seamValue 1 ħ = Complex.I * ħ := by
  simp [seamValue]

theorem seamIntegral_zero_left {m : ℕ} {P₁ P₂ P : PolarisedManifold m}
    (G : BoundaryGluing P₁ P₂ P) {p q : ℕ} (J : formsOn P₂ (range G.seam₂) q) :
    seamIntegral G (0 : formsOn P₁ (range G.seam₁) p) J = 0 := by
  have h : wedgeForms (pullback (𝓡 m) (𝓡 m) G.seam₁ (0 : formsOn P₁ (range G.seam₁) p).1)
      (pullback (𝓡 m) (𝓡 m) G.seam₂ J.1) = 0 := by
    rw [ZeroMemClass.coe_zero, pullback_zero]
    funext x
    show wedgeAt (0 : EuclideanSpace ℝ (Fin m) [⋀^Fin p]→L[ℝ] ℝ)
      (show EuclideanSpace ℝ (Fin m) [⋀^Fin q]→L[ℝ] ℝ from _) = 0
    rw [← zero_smul ℝ (0 : EuclideanSpace ℝ (Fin m) [⋀^Fin p]→L[ℝ] ℝ),
      WedgeAlgebra.wedgeAt_smul_left, zero_smul]
  rw [seamIntegral, h, Manifold.integral]
  split_ifs
  · exact finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => smul_zero _)
  · rfl

/-- The function with the value `1` on single fields. -/
def singles {W : GradedSpace.{0}} : List W.Point → ℂ := fun l => if l.length = 1 then 1 else 0

/-- **A function that is not linear in a seam field has no contraction**, whatever the gluing. -/
theorem not_isSeamContraction_singles : ∀ {m : ℕ} {P₁ P₂ P : PolarisedManifold m}
    (G : BoundaryGluing P₁ P₂ P) (ħ : ℝ) (z : ℂ),
    ¬ IsSeamContraction G ħ singles singles [] [] z := by
  rintro m P₁ P₂ P G ħ z ⟨K, T, coeff, J, hK, hrep, -⟩
  rcases Nat.eq_zero_or_pos K with rfl | h
  · exact one_ne_zero ((if_pos rfl).symm.trans (hK 1 Nat.one_pos (fun _ => 0) fun _ => 0))
  · have h0 := hrep 1 h (fun _ => 0) fun _ => 0
    refine one_ne_zero ((if_pos ?_).symm.trans (h0.trans (Finset.sum_eq_zero fun t _ => ?_)))
    · simp
    · rw [Fin.prod_univ_one]
      exact mul_eq_zero_of_right _ ((congrArg Complex.ofReal
        (seamIntegral_zero_left G _)).trans Complex.ofReal_zero)

/-! ### Constants -/

/-- Constants do not contract. -/
theorem isSeamContraction_one (ħ : ℝ) (a : List (stateFields (interval leftEnd)).Point)
    (c : List (stateFields (interval leftEnd)).Point) :
    IsSeamContraction leftGluing ħ one one a c ((one : _ → ℂ) a * (one : _ → ℂ) c) := by
  refine ⟨0, fun _ _ => 1, fun _ _ _ => (one : _ → ℂ) a, fun k q t i => 0, fun k hk q β => ?_,
    fun k hk q β => ?_, ?_⟩
  · simp [one, hk.ne']
  · obtain rfl : k = 0 := Nat.le_zero.1 hk
    simp
  · rw [Finset.sum_range_one, Fintype.sum_unique]
    simp [contractionSign]

/-- The contraction of constants is determined. -/
theorem isSeamContraction_one_unique {ħ : ℝ} {z : ℂ}
    (h : IsSeamContraction leftGluing ħ one one [] [] z) : z = 1 := by
  obtain ⟨K, T, coeff, J, hK, hrep, rfl⟩ := h
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) fun k _ hk =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_right _ (by simp [one, hk])))]
  have h0 := hrep 0 (Nat.zero_le K) default fun i => i.elim0
  rw [Fintype.sum_unique (ι := Fin 0 → Fin (0 + 1))]
  simp [one] at h0
  have hd : ∑ t, coeff 0 default t = 1 := by
    have h1 := hrep 0 (Nat.zero_le K) default fun i => i.elim0
    simpa [one] using h1.symm
  simp [one, contractionSign]
  convert hd

theorem isSmoothForm_points {q : ℕ}
    (η : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) : IsSmoothForm (𝓡 0) η :=
  fun x₀ => (contDiffOn_const (c := formInChartB (𝓡 0) x₀ η 0)).congr fun y _ =>
    congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) y 0)

/-- A form on the ends, kept on one of them. -/
def keepLeft {q : ℕ} (η : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ
  | Sum.inl z => η (Sum.inl z)
  | Sum.inr _ => 0

/-- A form on the ends, kept on the right one. -/
def keepRight {q : ℕ} (η : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ
  | Sum.inl _ => 0
  | Sum.inr z => η (Sum.inr z)

/-- A field on the outer ends restricts to the pieces. -/
theorem exists_restriction (x : (gluedFields leftGluing).Point) :
    ∃ x₁ x₂, IsFieldRestriction leftGluing x x₁ x₂ := by
  obtain ⟨⟨g⟩ | q | q, v⟩ := x
  · exact ⟨_, _, rfl, rfl⟩
  · have hv : ∀ z : EuclideanSpace ℝ (Fin 0), v.1 (Sum.inr z : Ends) = 0 := fun z =>
      v.2.2 _ fun h => inr_notMem_leftEnd z (gluedPart_leftEnd ▸ h : (Sum.inr z : Ends) ∈ leftEnd)
    refine ⟨_, _, ⟨keepLeft v.1, isSmoothForm_points _, ?_⟩, ⟨0, isSmoothForm_zero, fun _ _ => rfl⟩,
      rfl, rfl, fun s => ⟨rfl, rfl⟩, ?_⟩
    · rintro (z | z) hy
      · exact absurd (inl_mem_leftEnd z) hy
      · rfl
    · funext y
      rcases y with z | z <;> apply DFunLike.ext <;> intro w
      · refine Eq.trans ?_ (pullback_apply ..).symm
        exact congrArg (v.1 (Sum.inl z : Ends))
          (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
      · refine Eq.trans ?_ (pullback_apply ..).symm
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => a w) (hv z)
  · have hv : ∀ z : EuclideanSpace ℝ (Fin 0), v.1 (Sum.inl z : Ends) = 0 := fun z =>
      v.2.2 _ fun h => h (gluedPart_leftEnd.symm ▸ inl_mem_leftEnd z)
    refine ⟨_, _, ⟨0, isSmoothForm_zero, fun _ _ => rfl⟩,
      ⟨keepRight v.1, isSmoothForm_points _, ?_⟩, rfl, rfl, fun s => ⟨rfl, rfl⟩, ?_⟩
    · rintro (z | z) hy
      · rfl
      · exact absurd (inr_notMem_leftEnd z) hy
    · funext y
      rcases y with z | z <;> apply DFunLike.ext <;> intro w
      · refine Eq.trans ?_ (pullback_apply ..).symm
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ => a w) (hv z)
      · refine Eq.trans ?_ (pullback_apply ..).symm
        exact congrArg (v.1 (Sum.inr z : Ends))
          (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

theorem one_mem {W : GradedSpace.{0}} : (one : List W.Point → ℂ) ∈ formalFunctions W ℂ :=
  ⟨fun _ _ _ _ _ => by simp [one], fun _ _ _ _ _ => by simp [one], fun _ _ _ _ => by simp [one]⟩

/-- **The constant functions one pair to one.** -/
theorem isSeamPairing_one (ħ : ℝ) : IsSeamPairing leftGluing ħ one one one := by
  choose r₁ r₂ hr using exists_restriction
  refine ⟨one_mem, r₁, r₂, hr, fun l => ⟨fun a c => one a * one c, fun s _ => ?_,
    (congrFun (one_mul' one) l).symm⟩⟩
  simpa only [one, List.length_map] using isSeamContraction_one ħ (s.1.map r₁) (s.2.1.map r₂)

/-- The zero function is not the pairing of the constants. -/
theorem not_isSeamPairing_zero (ħ : ℝ) : ¬ IsSeamPairing leftGluing ħ one one 0 := by
  rintro ⟨-, r₁, r₂, -, h⟩
  obtain ⟨z, hz, hsum⟩ := h []
  have h1 := isSeamContraction_one_unique (hz ([], [], 1) (by simp [splits]))
  simp [splits] at hsum
  simp [h1] at hsum

theorem subsingleton_pair (g : ℤ) :
    Subsingleton (PairResidual (interval leftEnd) (interval leftEnd) g) :=
  have := subsingleton_residual g
  have := subsingleton_residual g
  inferInstance

theorem berezinian_eq_one {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (h : ∀ g, Subsingleton (V g)) (e e' : GradedBasis V) : berezinian e e' = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun g => ?_
  have := h g
  have : IsEmpty (Fin (finrank ℝ (V g))) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  rw [Basis.det_apply, Matrix.det_isEmpty, one_zpow]

/-- **The glued state of constant states is constant.** -/
theorem isGluedState_one (ħ : ℝ) :
    IsGluedState leftGluing ħ (fun _ => one) (fun _ => one) fun _ => one :=
  ⟨fun e e' => by rw [berezinian_eq_one subsingleton_pair]; simp,
    fun _ _ _ _ => isSeamPairing_one ħ⟩

/-- The zero half-density is not the glued state of constant states. -/
theorem not_isGluedState_zero (ħ : ℝ) :
    ¬ IsGluedState leftGluing ħ (fun _ => one) (fun _ => one) fun _ => 0 := by
  intro h
  have b : ∀ {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)],
      (∀ g, Subsingleton (V g)) → GradedBasis V := fun {V} _ _ hV g =>
    have := hV g
    (Basis.empty (V g) (ι := Fin 0)).reindex (finCongr Module.finrank_zero_of_subsingleton.symm)
  refine not_isSeamPairing_zero ħ (h.2 (b subsingleton_residual) (b subsingleton_residual)
    (b subsingleton_pair) fun g => ?_)
  have := subsingleton_residual g
  have := subsingleton_residual g
  have : IsEmpty (Fin (finrank ℝ (ResidualFields (interval leftEnd) g))) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  have : IsEmpty (Fin (finrank ℝ (ResidualFields (interval leftEnd) g))) := by
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  have : IsEmpty (Fin (finrank ℝ
      (PairResidual (interval leftEnd) (interval leftEnd) g))) := by
    have := subsingleton_pair g
    rw [Module.finrank_zero_of_subsingleton]; infer_instance
  simp [Set.range_eq_empty]

/-! ### The glued fields -/

section Fields

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)

/-- The `𝔸`-fields of form degree `q` among the glued fields. -/
def indexA (q : ℕ) : (gluedFields G).Index := Sum.inr (Sum.inl q)

/-- The `𝔹`-fields of form degree `q` among the glued fields. -/
def indexB (q : ℕ) : (gluedFields G).Index := Sum.inr (Sum.inr q)

/-- An `𝔸`-field given on a part of `∂₁M`. -/
def fieldA {s : Set P.N} {q : ℕ} (h : s ⊆ P.aPart) (α : formsOn P s q) : (stateFields P).Point :=
  ⟨Sum.inr (Sum.inl q), α.1, α.2.1, fun y hy => α.2.2 y fun h' => hy (h h')⟩

/-- A `𝔹`-field given on a part of `∂₂M`. -/
def fieldB {s : Set P.N} {q : ℕ} (h : s ⊆ P.bPart) (β : formsOn P s q) : (stateFields P).Point :=
  ⟨Sum.inr (Sum.inr q), β.1, β.2.1, fun y hy => β.2.2 y fun h' => hy (h h')⟩

/-- **The `𝔸`-fields live on `∂₁M = ∂₁M₁ ∪ (∂₁M₂ ∖ Σ)`**: an `𝔸`-field of the glued manifold is a
pair of fields on these two parts, its restrictions. -/
theorem gluedFields_partA (q : ℕ) :
    G.outer '' P.aPart = Sum.inl '' P₁.aPart ∪ Sum.inr '' (P₂.aPart \ range G.seam₂) ∧
      ∃ e : (gluedFields G).space (indexA G q) ≃ₗ[ℝ]
          formsOn P₁ P₁.aPart q × formsOn P₂ (P₂.aPart \ range G.seam₂) q,
        ∀ α, IsFieldRestriction G ⟨indexA G q, α⟩
          (fieldA subset_rfl (e α).1) (fieldA sdiff_subset (e α).2) := by
  refine ⟨FurtherNotions.GluedState.image_outer_aPart G, ?_⟩
  obtain ⟨e, he⟩ := FurtherNotions.GluedState.exists_outerEquiv G
    (FurtherNotions.GluedState.image_outer_aPart G) q
  exact ⟨e, fun α => ⟨_, _, rfl, rfl, fun s =>
    ⟨(e α).1.2.2 _ fun h => G.seam₁_spec.2.2.2.2 ⟨s, rfl⟩ h, (e α).2.2.2 _ fun h => h.2 ⟨s, rfl⟩⟩,
    he α⟩⟩

/-- **The `𝔹`-fields live on `∂₂M = (∂₂M₁ ∖ Σ) ∪ ∂₂M₂`.** -/
theorem gluedFields_partB (q : ℕ) :
    G.outer '' P.bPart = Sum.inl '' (P₁.bPart \ range G.seam₁) ∪ Sum.inr '' P₂.bPart ∧
      ∃ e : (gluedFields G).space (indexB G q) ≃ₗ[ℝ]
          formsOn P₁ (P₁.bPart \ range G.seam₁) q × formsOn P₂ P₂.bPart q,
        ∀ β, IsFieldRestriction G ⟨indexB G q, β⟩
          (fieldB sdiff_subset (e β).1) (fieldB subset_rfl (e β).2) := by
  refine ⟨FurtherNotions.GluedState.image_outer_bPart G, ?_⟩
  obtain ⟨e, he⟩ := FurtherNotions.GluedState.exists_outerEquiv G
    (FurtherNotions.GluedState.image_outer_bPart G) q
  exact ⟨e, fun β => ⟨_, _, rfl, rfl, fun s => ⟨(e β).1.2.2 _ fun h => h.2 ⟨s, rfl⟩,
    (e β).2.2.2 _ fun h => h (G.seam₂_spec.2.2.2.2 ⟨s, rfl⟩)⟩, he β⟩⟩

/-- **Every glued field has exactly one pair of restrictions** to the pieces. -/
theorem existsUnique_isFieldRestriction (x : (gluedFields G).Point) :
    ∃! y : (stateFields P₁).Point × (stateFields P₂).Point, IsFieldRestriction G x y.1 y.2 :=
  ⟨(G.leftRestriction x, G.rightRestriction x), G.isFieldRestriction_left_right x,
    fun _ h => Prod.ext (G.isFieldRestriction_unique x _ _ h).1
      (G.isFieldRestriction_unique x _ _ h).2⟩

/-- The restrictions of a glued field have its degree. -/
theorem degree_of_isFieldRestriction {x : (gluedFields G).Point} {x₁ : (stateFields P₁).Point}
    {x₂ : (stateFields P₂).Point} (h : IsFieldRestriction G x x₁ x₂) :
    (stateFields P₁).degree x₁.1 = (gluedFields G).degree x.1 ∧
      (stateFields P₂).degree x₂.1 = (gluedFields G).degree x.1 := by
  obtain ⟨rfl, rfl⟩ := G.isFieldRestriction_unique x x₁ x₂ h
  exact ⟨G.degree_leftRestriction x, G.degree_rightRestriction x⟩

end Fields

/-- An interval with `𝔹` at both ends glued to one with `𝔸` at both ends. -/
abbrev mixedGluing : BoundaryGluing (interval ∅) (interval univ) (interval (gluedPart ∅ univ)) :=
  halves ∅ univ (fun h => h) trivial

/-- **The residual fields are those of the pieces**, not of the glued manifold: here the pieces have
a residual field in each of the degrees `1`, `-2`, `0` and `-1`, and the glued interval, with `𝔹` at
one end and `𝔸` at the other, has none. -/
theorem residual_gluedFields :
    (∀ g ∈ ({1, -2, 0, -1} : Set ℤ), Nontrivial ((gluedFields mixedGluing).space (Sum.inl ⟨g⟩))) ∧
      ∀ g, Subsingleton (ResidualFields (interval (gluedPart ∅ univ)) g) := by
  have h : ∀ {V : Type} [AddCommGroup V] [Module ℝ V], finrank ℝ V = 1 → Nontrivial V :=
    fun hV => Module.nontrivial_of_finrank_pos (R := ℝ) (hV ▸ Nat.one_pos)
  have hl : ∀ g, Nontrivial (ResidualFields (interval ∅) g) →
      Nontrivial (PairResidual (interval ∅) (interval univ) g) := fun _ _ => inferInstance
  have hr : ∀ g, Nontrivial (ResidualFields (interval univ) g) →
      Nontrivial (PairResidual (interval ∅) (interval univ) g) := fun _ _ => inferInstance
  constructor
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [hl _ (h interval_B_residualFields.1), hl _ (h interval_B_residualFields.2),
      hr _ (h interval_A_residualFields.1), hr _ (h interval_A_residualFields.2.1)]
  · refine interval_mixed_residualFields ⟨Sum.inr 0, Or.inr ⟨Sum.inr 0, trivial, rfl⟩⟩ fun h => ?_
    rcases h.ge (mem_univ (Sum.inl 0 : Ends)) with ⟨y, hy, -⟩ | ⟨y, -, hy⟩
    exacts [hy, Sum.inr_ne_inl hy]

/-! ### The contraction -/

/-- **The contraction of formal functions does not depend on the representation** by which it is
computed. -/
theorem isSeamContraction_unique {n : ℕ} {P₁ P₂ P : PolarisedManifold n}
    {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ} {f₁ : List (stateFields P₁).Point → ℂ}
    {f₂ : List (stateFields P₂).Point → ℂ} (h₂ : f₂ ∈ formalFunctions (stateFields P₂) ℂ)
    {a : List (stateFields P₁).Point} {c : List (stateFields P₂).Point} {z z' : ℂ}
    (h : IsSeamContraction G ħ f₁ f₂ a c z) (h' : IsSeamContraction G ħ f₁ f₂ a c z') : z = z' :=
  FurtherNotions.GluedState.isSeamContraction_unique h₂ h h'

/-- Without contractions the sign is one; for one contraction at a point it is minus the sign of
passing the outer fields. -/
theorem contractionSign_zero_one (e : ℤ) :
    (∀ q : Fin 0 → Fin (0 + 1), contractionSign 0 q e = 1) ∧
      ∀ q : Fin 1 → Fin (0 + 1), contractionSign 0 q e = -koszulSign ℂ 1 e :=
  FurtherNotions.GluedState.contractionSign_zero_one e

/-- The integral over the seam of two intervals is the product of the two values there. -/
theorem seamIntegral_halves {s₁ s₂ : Set Ends} (h₁ : Sum.inr 0 ∉ s₁) (h₂ : Sum.inl 0 ∈ s₂)
    (β : formsOn _ (range (halves s₁ s₂ h₁ h₂).seam₁) 0)
    (α : formsOn _ (range (halves s₁ s₂ h₁ h₂).seam₂) 0) :
    seamIntegral (halves s₁ s₂ h₁ h₂) β α =
      β.1 (Sum.inr 0 : Ends) ![] * α.1 (Sum.inl 0 : Ends) ![] :=
  FurtherNotions.GluedState.integral_joined
    (fun z => by rwa [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) z 0])
    (fun z => by rwa [Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) z 0]) β.1 α.1

/-- **At one seam point the contraction is the Berezin integral over a pair of odd variables**, the
values of `𝔹` and `𝔸` there: it is `f₁ f₂` without them plus, with the sign of passing the outer
fields `a`, `iħ` times the coefficients of `𝔹` in `f₁` and of `𝔸` in `f₂`. -/
theorem isSeamContraction_halves {s₁ s₂ : Set Ends} {h₁ : Sum.inr 0 ∉ s₁} {h₂ : Sum.inl 0 ∈ s₂}
    {ħ : ℝ} {f₁ : List (stateFields (interval s₁)).Point → ℂ}
    {f₂ : List (stateFields (interval s₂)).Point → ℂ} (hf₁ : f₁ ∈ formalFunctions _ ℂ)
    (hf₂ : f₂ ∈ formalFunctions _ ℂ) {β : formsOn _ (range (halves s₁ s₂ h₁ h₂).seam₁) 0}
    (hβ : β.1 (Sum.inr 0 : Ends) ![] = 1) {α : formsOn _ (range (halves s₁ s₂ h₁ h₂).seam₂) 0}
    (hα : α.1 (Sum.inl 0 : Ends) ![] = 1) (a : List (stateFields (interval s₁)).Point)
    (c : List (stateFields (interval s₂)).Point) (z : ℂ) :
    IsSeamContraction (halves s₁ s₂ h₁ h₂) ħ f₁ f₂ a c z ↔
      z = f₁ a * f₂ c + Complex.I * ħ * koszulSign ℂ 1 ((stateFields (interval s₁)).listDegree a) *
        (f₁ (seamFieldB _ β :: a) * f₂ (seamFieldA _ α :: c)) :=
  FurtherNotions.GluedState.isSeamContraction_iff_of_point
    (fun x => congrArg Sum.inr (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) x 0))
    (seamIntegral_halves h₁ h₂) hf₁ hf₂ hβ hα a c z

section Values

variable {P : PolarisedManifold 0} (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The value `𝔸 (y)` at a boundary point, as a function of the fields. -/
def valueA (y : P.N) : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inl 0), α⟩] => (α.1 y ![] : ℝ)
  | _ => 0

/-- The value `𝔹 (y)` at a boundary point, as a function of the fields. -/
def valueB (y : P.N) : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [⟨Sum.inr (Sum.inr 0), β⟩] => (β.1 y ![] : ℝ)
  | _ => 0

theorem valueA_eq (y : P.N) : valueA V y = FurtherNotions.GluedState.valueA V y := by
  funext l
  rcases l with _ | ⟨⟨i | (_ | i) | i, a⟩, _ | ⟨x, l⟩⟩ <;> rfl

theorem valueB_eq (y : P.N) : valueB V y = FurtherNotions.GluedState.valueB V y := by
  funext l
  rcases l with _ | ⟨⟨i | i | (_ | i), a⟩, _ | ⟨x, l⟩⟩ <;> rfl

theorem valueA_mem (y : P.N) : valueA V y ∈ formalFunctions _ ℂ :=
  valueA_eq V y ▸ FurtherNotions.GluedState.valueA_mem y

theorem valueB_mem (y : P.N) : valueB V y ∈ formalFunctions _ ℂ :=
  valueB_eq V y ▸ FurtherNotions.GluedState.valueB_mem y

end Values

/-- The unit interval with the field `𝔸` at the left and the field `𝔹` at the right end. -/
abbrev arc : PolarisedManifold 0 :=
  interval IntervalPropagator.leftEnd

/-- Two of them glued to one. -/
abbrev arcs : BoundaryGluing arc arc
    (interval (gluedPart IntervalPropagator.leftEnd IntervalPropagator.leftEnd)) :=
  halves _ _ (fun ⟨_, h⟩ => Sum.inl_ne_inr h) ⟨0, rfl⟩

/-- Two copies of this gluing side by side, with two points in the seam. -/
abbrev twoArcs := FurtherNotions.GluedState.gluingUnion arcs arcs

/-- **At two seam points**, with two contractions: `𝔹 (x) 𝔹 (y)` and `𝔸 (x) 𝔸 (y)` contract to
`- (iħ) ^ 2 = ħ ^ 2`, the odd fields `𝔹 (y)` and `𝔸 (x)` changing places. -/
theorem isSeamContraction_twoArcs (ħ : ℝ) (z : ℂ) :
    IsSeamContraction twoArcs ħ
        (mul (valueB _ (Sum.inl (Sum.inr 0 : Ends))) (valueB _ (Sum.inr (Sum.inr 0 : Ends))))
        (mul (valueA _ (Sum.inl (Sum.inl 0 : Ends))) (valueA _ (Sum.inr (Sum.inl 0 : Ends))))
        [] [] z ↔ z = ħ ^ 2 := by
  refine (iff_of_eq (congrArg₂ (fun f₁ f₂ => IsSeamContraction twoArcs ħ f₁ f₂ [] [] z)
    (congrArg₂ mul (valueB_eq _ _) (valueB_eq _ _))
    (congrArg₂ mul (valueA_eq _ _) (valueA_eq _ _)))).trans ?_
  have key : IsSeamContraction FurtherNotions.GluedState.twoArcs ħ
      (mul (FurtherNotions.GluedState.valueB _ FurtherNotions.GluedState.pointOne₁)
        (FurtherNotions.GluedState.valueB _ FurtherNotions.GluedState.pointOne₂))
      (mul (FurtherNotions.GluedState.valueA _ FurtherNotions.GluedState.pointZero₁)
        (FurtherNotions.GluedState.valueA _ FurtherNotions.GluedState.pointZero₂)) [] [] (ħ ^ 2) := by
    refine ⟨2, fun _ _ => 2, fun k _ => FurtherNotions.GluedState.wickCoefficient k,
      fun k q => FurtherNotions.GluedState.wickForm q, fun k hk q β => ?_,
      fun k _ q β => FurtherNotions.GluedState.mul_valueB_eq_sum q β, ?_⟩
    · exact FurtherNotions.GluedState.mul_valueB_of_length _ _ (by simpa using hk.ne')
    · refine Eq.symm ((Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun q _ =>
        congrArg _ (FurtherNotions.GluedState.sum_mul_valueA q))).trans ?_)
      rw [Finset.sum_eq_single_of_mem 2 (by simp) fun k _ hk => by simp [hk], Fintype.sum_unique,
        show GradedSpace.listDegree _ [] = 0 from rfl, contractionSign_two, seamValue]
      norm_num [Nat.factorial, mul_pow]
  exact ⟨fun h => isSeamContraction_unique (mul_mem (FurtherNotions.GluedState.valueA_mem _)
    (FurtherNotions.GluedState.valueA_mem _)) h key, fun h => h ▸ key⟩

/-! ### The pairing -/

section Pairing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ}
  {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}

/-- **Two formal functions have at most one pairing.** -/
theorem isSeamPairing_unique (h₂ : f₂ ∈ formalFunctions (stateFields P₂) ℂ)
    {f f' : List (gluedFields G).Point → ℂ} (h : IsSeamPairing G ħ f₁ f₂ f)
    (h' : IsSeamPairing G ħ f₁ f₂ f') : f = f' :=
  FurtherNotions.GluedState.isSeamPairing_unique h₂ h h'

/-- **Functions of outer fields are multiplied**: if `f₁` does not depend on the fields on the seam,
the pairing is the product of `f₁` and `f₂` as functions of the restrictions. -/
theorem isSeamPairing_outer (h₁ : f₁ ∈ formalFunctions (stateFields P₁) ℂ)
    (h₂ : f₂ ∈ formalFunctions (stateFields P₂) ℂ)
    (h : ∀ q (β : formsOn P₁ (range G.seam₁) q) l, f₁ (seamFieldB G β :: l) = 0)
    {r₁ : (gluedFields G).Point → (stateFields P₁).Point}
    {r₂ : (gluedFields G).Point → (stateFields P₂).Point}
    (hr : ∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) (f : List (gluedFields G).Point → ℂ) :
    IsSeamPairing G ħ f₁ f₂ f ↔
      f = mul (fun l => f₁ (l.map r₁)) fun l => f₂ (l.map r₂) := by
  obtain rfl : r₁ = G.leftRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).1
  obtain rfl : r₂ = G.rightRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).2
  have key := FurtherNotions.GluedState.isSeamPairing_of_outer (G := G) (ħ := ħ) h₁ h₂ h
  exact ⟨fun hf => isSeamPairing_unique h₂ hf key, fun hf => hf ▸ key⟩

open Classical in
/-- The function with the value `1` on single `𝔸`-fields of form degree `0`: it is not linear. -/
def singleA (l : List (stateFields P₁).Point) : ℂ :=
  if l.map Sigma.fst = [Sum.inr (Sum.inl 0)] then 1 else 0

/-- **Only formal functions are pairings**: a function that does not depend on the fields on the
seam, but is not linear in the other ones, has no pairing with the constant function one. -/
theorem not_isSeamPairing_singleA (f : List (gluedFields G).Point → ℂ) :
    ¬ IsSeamPairing G ħ singleA one f := by
  rintro ⟨hf, r₁, r₂, hr, h⟩
  obtain ⟨α, -, hα, -⟩ := hr ⟨indexA G 0, 0⟩
  obtain ⟨z, hz, hx⟩ := h [⟨indexA G 0, 0⟩]
  have hu : ∀ a c, IsSeamContraction G ħ singleA one (a.map r₁) (c.map r₂) (z a c) →
      z a c = singleA (a.map r₁) * one (c.map r₂) := fun a c hw =>
    isSeamContraction_unique one_mem hw
      (FurtherNotions.GluedState.isSeamContraction_of_outer
        (fun _ _ _ => if_neg fun h => Sum.inr_ne_inl (Sum.inr.inj (List.cons.inj h).1)) _ _)
  have h0 := hf.2.1 [] [] (indexA G 0) 0 0
  rw [zero_smul, zero_smul, List.nil_append, hx] at h0
  simp only [splits, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz h0
  rw [List.map_cons, List.map_cons, hu _ _ hz.1, hu _ _ hz.2] at h0
  simp [singleA, one, hα] at h0
  exact h0 rfl

end Pairing

/-- **The values `𝔹` and `𝔸` at a seam point pair to the constant `iħ`.** -/
theorem isSeamPairing_seamValues {s₁ s₂ : Set Ends} {h₁ : Sum.inr 0 ∉ s₁} {h₂ : Sum.inl 0 ∈ s₂}
    (ħ : ℝ) (f : List (gluedFields (halves s₁ s₂ h₁ h₂)).Point → ℂ) :
    IsSeamPairing (halves s₁ s₂ h₁ h₂) ħ (valueB _ (Sum.inr 0 : Ends))
      (valueA _ (Sum.inl 0 : Ends)) f ↔ f = (Complex.I * ħ) • one :=
  (iff_of_eq (congrArg₂ (fun f₁ f₂ => IsSeamPairing (halves s₁ s₂ h₁ h₂) ħ f₁ f₂ f)
    (valueB_eq _ _) (valueA_eq _ _))).trans (FurtherNotions.GluedState.isSeamPairing_iff_of_point
      (G := halves s₁ s₂ h₁ h₂) (0 : EuclideanSpace ℝ (Fin 0)) (fun x => Subsingleton.elim
        (α := EuclideanSpace ℝ (Fin 0)) x 0) (seamIntegral_halves h₁ h₂) f)

section Action

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  (J : ∀ q : Fin (n + 1), (stateFields P₁).Point → formsOn P₂ (range G.seam₂) (n - (q : ℕ)))
  (r₁ : (gluedFields G).Point → (stateFields P₁).Point)
  (r₂ : (gluedFields G).Point → (stateFields P₂).Point)

/-- The second piece acts on the fields `J` that the first makes on the seam. -/
def joiningAction (x : (stateFields P₁).Point) (y : (stateFields P₂).Point) : ℝ :=
  ∑ q : Fin (n + 1), (-1) ^ (n + n * (q : ℕ)) * effectiveAction G₂ [seamFieldA G (J q x), y]

/-- The actions of the pieces on the restrictions of the fields, and the joining term. -/
def gluedAction : List (gluedFields G).Point → ℝ
  | [x, y] => effectiveAction G₁ [r₁ x, r₁ y] + effectiveAction G₂ [r₂ x, r₂ y] +
      joiningAction G₂ J (r₁ x) (r₂ y) +
      koszulSign ℝ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) *
        joiningAction G₂ J (r₁ y) (r₂ x)
  | _ => 0

/-- The field `x` of the first piece acts on the fields `𝔹` on the seam by the integral with `j`. -/
def IsSeamField (q : Fin (n + 1)) (x : (stateFields P₁).Point)
    (j : formsOn P₂ (range G.seam₂) (n - (q : ℕ))) : Prop :=
  ∀ β : formsOn P₁ (range G.seam₁) (q : ℕ),
    effectiveAction G₁ [seamFieldB G β, x] = seamIntegral G β j

/-- **Each field of the first piece makes exactly one field on the seam.** -/
theorem existsUnique_isSeamField (q : Fin (n + 1)) (x : (stateFields P₁).Point) :
    ∃! j : formsOn P₂ (range G.seam₂) (n - (q : ℕ)), IsSeamField G₁ q x j :=
  ⟨_, FurtherNotions.GluedState.effectiveAction_eq_seamIntegral G G₁ q x,
    fun _ => FurtherNotions.GluedState.eq_seamPartner G G₁⟩

variable {G₁ G₂ J r₁ r₂} {ħ : ℝ}

theorem gluedAction_eq (hJ : ∀ q x, IsSeamField G₁ q x (J q x))
    (hr : ∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) :
    gluedAction G₁ G₂ J r₁ r₂ = FurtherNotions.GluedState.gluedAction G G₁ G₂ := by
  obtain rfl : r₁ = G.leftRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).1
  obtain rfl : r₂ = G.rightRestriction :=
    funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).2
  obtain rfl : J = FurtherNotions.GluedState.seamPartner G G₁ :=
    funext fun q => funext fun x => FurtherNotions.GluedState.eq_seamPartner G G₁ (hJ q x)
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rfl

/-- **The Gaussian integral along the seam**: the exponentials of the effective actions of the
pieces pair to the exponential of the glued action, which is the sum of the two on the restrictions
of the fields and of the term through the seam. -/
theorem isSeamPairing_actionExponential (hJ : ∀ q x, IsSeamField G₁ q x (J q x))
    (hr : ∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) (hħ : ħ ≠ 0)
    (f : List (gluedFields G).Point → ℂ) :
    IsSeamPairing G ħ (actionExponential G₁ ħ) (actionExponential G₂ ħ) f ↔
      f = exponential (fun l => Complex.I / ħ * (gluedAction G₁ G₂ J r₁ r₂ l : ℂ))
        (by simp [gluedAction]) := by
  rw [exponential_eq_exp, gluedAction_eq hJ hr]
  simpa using FurtherNotions.GluedState.isSeamPairing_exp_iff G (G₁ := G₁) (G₂ := G₂) hħ 1 1 f

/-- **On residual fields the glued action is the term through the seam**, in every dimension and
degree. -/
theorem gluedAction_residual (hJ : ∀ q x, IsSeamField G₁ q x (J q x))
    (hr : ∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    gluedAction G₁ G₂ J r₁ r₂ [⟨Sum.inl ⟨g⟩, v⟩, ⟨Sum.inl ⟨h⟩, w⟩] = seamForm G G₁ G₂ g h v w := by
  rw [gluedAction_eq hJ hr]
  exact FurtherNotions.GluedState.gluedAction_residual G v w

end Action

/-- **Two arcs glue to an arc**: the state of an arc is `1 + (i/ħ) 𝔹 (1) 𝔸 (0)`, and so is that of
two arcs paired along the seam. -/
theorem isSeamPairing_arcs {ħ : ℝ} (hħ : ħ ≠ 0) (f : List (gluedFields arcs).Point → ℂ) :
    actionExponential mixedGauge ħ = one + (Complex.I / ħ) • mul
        (valueB (P := arc) (ResidualFields arc) (Sum.inr 0 : Ends)) (valueA _ (Sum.inl 0 : Ends)) ∧
      (IsSeamPairing arcs ħ (actionExponential mixedGauge ħ) (actionExponential mixedGauge ħ) f ↔
        f = one + (Complex.I / ħ) • mul (valueB (PairResidual arc arc) (Sum.inr 0 : Ends))
          (valueA _ (Sum.inl 0 : Ends))) := by
  refine ⟨(FurtherNotions.GluedState.actionExponential_arc ħ).trans
    (congrArg (one + (Complex.I / ħ) • ·) (congrArg₂ mul (valueB_eq _ _) (valueA_eq _ _)).symm), ?_⟩
  have h := FurtherNotions.GluedState.isSeamPairing_exp_iff arcs (G₁ := mixedGauge) (G₂ := mixedGauge)
    hħ 1 1 f
  rw [one_smul, mul_one, one_smul] at h
  exact h.trans (iff_of_eq (congrArg (f = ·) ((FurtherNotions.GluedState.exp_gluedAction_arcs hħ).trans
    (congrArg (one + (Complex.I / ħ) • ·) (congrArg₂ mul (valueB_eq _ _) (valueA_eq _ _)).symm))))

/-! ### The glued state -/

section State

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ}

/-- **Two half-densities have at most one glued state.** -/
theorem isGluedState_unique {Ψ₁ : GradedBasis (ResidualFields P₁) → List (stateFields P₁).Point → ℂ}
    {Ψ₂ : GradedBasis (ResidualFields P₂) → List (stateFields P₂).Point → ℂ}
    (h₂ : ∀ e, Ψ₂ e ∈ formalFunctions (stateFields P₂) ℂ)
    {Ψ Ψ' : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (h : IsGluedState G ħ Ψ₁ Ψ₂ Ψ) (h' : IsGluedState G ħ Ψ₁ Ψ₂ Ψ') : Ψ = Ψ' :=
  FurtherNotions.GluedState.isGluedState_unique h₂ h h'

/-- The basis `e` of the residual fields of both pieces consists of the bases `e₁` and `e₂`. -/
def IsProductBasis (e₁ : GradedBasis (ResidualFields P₁)) (e₂ : GradedBasis (ResidualFields P₂))
    (e : GradedBasis (PairResidual P₁ P₂)) : Prop :=
  ∀ g, range (e g) = range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
    range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))

/-- **Half-densities multiply**: if `f` is the pairing of `f₁` and `f₂`, the glued state of `T₁ f₁`
and `T₂ f₂` is `T f`, where the half-density `T` is `T₁ T₂` in product bases. -/
theorem isGluedState_smul {f₁ : List (stateFields P₁).Point → ℂ}
    {f₂ : List (stateFields P₂).Point → ℂ} {f : List (gluedFields G).Point → ℂ}
    (h₂ : f₂ ∈ formalFunctions (stateFields P₂) ℂ) (h : IsSeamPairing G ħ f₁ f₂ f)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    (hT₁ : IsHalfDensity T₁) (hT₂ : IsHalfDensity T₂) :
    ∃ T : GradedBasis (PairResidual P₁ P₂) → ℂ, IsHalfDensity T ∧
      (∀ e₁ e₂ e, IsProductBasis e₁ e₂ e → T e = T₁ e₁ * T₂ e₂) ∧
      ∀ Ψ, IsGluedState G ħ (fun e => T₁ e • f₁) (fun e => T₂ e • f₂) Ψ ↔ Ψ = fun e => T e • f :=
  FurtherNotions.GluedState.exists_isGluedState_iff h₂ h hT₁ hT₂

/-- **The glued state of abelian BF theory**: `T₁ exp (i S₁ / ħ)` and `T₂ exp (i S₂ / ħ)` glue to
`T exp (i S / ħ)` with `T = T₁ T₂` in product bases and the glued action `S`. -/
theorem isGluedState_perturbativeState {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂}
    {J : ∀ q : Fin (n + 1), (stateFields P₁).Point → formsOn P₂ (range G.seam₂) (n - (q : ℕ))}
    (hJ : ∀ q x, IsSeamField G₁ q x (J q x))
    {r₁ : (gluedFields G).Point → (stateFields P₁).Point}
    {r₂ : (gluedFields G).Point → (stateFields P₂).Point}
    (hr : ∀ x, IsFieldRestriction G x (r₁ x) (r₂ x)) (hħ : ħ ≠ 0)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    (hT₁ : IsHalfDensity T₁) (hT₂ : IsHalfDensity T₂) :
    ∃ T : GradedBasis (PairResidual P₁ P₂) → ℂ, IsHalfDensity T ∧
      (∀ e₁ e₂ e, IsProductBasis e₁ e₂ e → T e = T₁ e₁ * T₂ e₂) ∧
      ∀ Ψ, IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ ↔
        Ψ = fun e => T e • exponential
          (fun l => Complex.I / ħ * (gluedAction G₁ G₂ J r₁ r₂ l : ℂ)) (by simp [gluedAction]) :=
  isGluedState_smul (FurtherNotions.GluedState.actionExponential_mem ħ)
    ((isSeamPairing_actionExponential hJ hr hħ _).2 rfl) hT₁ hT₂

/-- **The glued state of abelian BF theory is a state**, and it solves the modified quantum master
equation for the pairing of both pieces. -/
theorem isState_gluedState {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂} (hħ : ħ ≠ 0)
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (h : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ) :
    IsState Ψ ∧ SolvesMasterEquation (pairForm b₁ b₂) ħ Ψ :=
  ⟨G.isState_of_isGluedState G₁ G₂ hħ h, G.solvesMasterEquation_gluedState G₁ G₂ hħ hb₁ hb₂ h⟩

end State

end BVBFV.GluedStateSanity

end
