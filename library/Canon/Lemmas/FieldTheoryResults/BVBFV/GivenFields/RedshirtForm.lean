/-
The exponent of the pairing of two states on redshirt fields.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Both
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Form
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.ComponentFrame
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Division

/-!
# The exponent of the pairing on the redshirt fields

The states of two pieces on any residual fields are paired along a seam.  If the exponent of the
pairing is nondegenerate on all residual fields that are integrated out, and the free actions are on
those of the pieces, then it is nondegenerate on the redshirt fields.  For an `A`-field among them
that is coupled to no redshirt field there is an `A`-field of the second piece that is coupled in
the same way to the `B`-fields of this piece.  The difference of the two is coupled to nothing, so
both are zero.

## Main definitions

* `FieldTheoryResults.BVBFV.kindPart`: the part of a vector in one kind of fields.

## Main results

* `FieldTheoryResults.BVBFV.eq_zero_of_seamForm_eq_zero`: **the exponent on the redshirt fields.**

This file contains lemmas and an auxiliary definition only.
-/

open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section Blocks

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- Where a form is nondegenerate, it represents every linear function. -/
theorem exists_forall_form_eq {m : ℕ} {x : Fin m → V}
    (hdet : (Matrix.of fun r s => B (x r) (x s)).det ≠ 0) (φ : V →ₗ[ℝ] ℝ) :
    ∃ v ∈ Submodule.span ℝ (Set.range x), ∀ w ∈ Submodule.span ℝ (Set.range x), B w v = φ w := by
  set c := (Matrix.of fun r s => B (x r) (x s))⁻¹ *ᵥ fun r => φ (x r) with hc
  refine ⟨∑ s, c s • x s, Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨s, rfl⟩), fun w hw => sub_eq_zero.1 ?_⟩
  refine Submodule.span_le (p := LinearMap.ker (B.flip (∑ s, c s • x s) - φ)).2 ?_ hw
  rintro _ ⟨r, rfl⟩
  refine sub_eq_zero.2 ((form_mulVec B x c r).symm.trans ?_)
  rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mulVec]

/-- **A form on a sum of three subspaces** that couples only vectors of different kinds.  If it is
nondegenerate on the sum and on `K`, a vector of one kind that is coupled to nothing in the other
two is in `K`. -/
theorem mem_of_form_eq_zero {p q : V → V} (hpq : ∀ v, p v + q v = v)
    (hp : ∀ v w, B (p v) (p w) = 0) (hq : ∀ v w, B (q v) (q w) = 0) {K K' S : Submodule ℝ V}
    (hK : ∀ φ : V →ₗ[ℝ] ℝ, ∃ k ∈ K, ∀ w ∈ K, B w k = φ w) (hKp : ∀ k ∈ K, p k ∈ K)
    (hK' : ∀ w ∈ K', ∀ k ∈ K, B w (p k) = 0) (hS : ∀ w ∈ S, ∀ k ∈ K, B w (p k) = 0)
    (hL : ∀ v ∈ K ⊔ K' ⊔ S, (∀ w ∈ K ⊔ K' ⊔ S, B w v = 0) → v = 0) {u : V} (hu : p u ∈ S)
    (h' : ∀ w ∈ K', B w (p u) = 0) (h : ∀ w ∈ S, B w (p u) = 0) : p u ∈ K := by
  obtain ⟨k, hk, hk'⟩ := hK (B.flip (p u))
  have hq' : ∀ w v, B w (p v) = B (q w) (p v) := fun w v => by
    nth_rw 1 [← hpq w]
    rw [map_add, LinearMap.add_apply, hp, zero_add]
  have hK₀ : ∀ w ∈ K, B w (p u) = B w (p k) := fun w hw => by
    have hqw : q w ∈ K := by
      rw [← add_sub_cancel_left (p w) (q w), hpq]
      exact K.sub_mem hw (hKp w hw)
    have h1 : B (q w) k = B (q w) (p k) := by
      nth_rw 1 [← hpq k]
      rw [map_add, hq, add_zero]
    exact (hq' w u).trans ((hk' _ hqw).symm.trans (h1.trans (hq' w k).symm))
  have h0 := hL (p u - p k) (Submodule.sub_mem _ (Submodule.mem_sup_right hu)
    (Submodule.mem_sup_left (Submodule.mem_sup_left (hKp k hk)))) fun v hv => by
      obtain ⟨v, hv', s, hs, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 hv'
      simp only [map_sub, map_add, LinearMap.add_apply, hK₀ w hw, h' w' hw', hK' w' hw' k hk,
        h s hs, hS s hs k hk, sub_self]
  rw [sub_eq_zero.1 h0]
  exact hKp k hk

end Blocks

section Action

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {R : Bool → W'.Res → W.Res → ℝ}
  {ι : Type} [Fintype ι] [hι : DecidableEq ι]

/-- **Fields of a smaller space without differential are closed:** the free action does not couple
them to any other fields. -/
theorem actionValue_vecMul_eq_zero (hR : IsResidualReduction W W' R)
    (h0 : ∀ r s, W'.differential r s = 0) (v : Bool × ι × W'.Res → ℝ) (w : Bool × ι × W.Res → ℝ) :
    actionValue W (v ᵥ* Matrix.of (componentMatrix ι R)) w = 0 ∧
      actionValue W w (v ᵥ* Matrix.of (componentMatrix ι R)) = 0 := by
  obtain rfl : hι = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  classical
  have hA' : actionMatrix W' ι = 0 := by
    ext ⟨a, i, r⟩ ⟨b, j, s⟩
    cases a <;> cases b <;> simp [actionMatrix, ResidualSpace.actionCoefficient, h0]
  have h1 : Matrix.of (componentMatrix ι R) * actionMatrix W ι = 0 := by
    have h := reductionMatrix_mul_action (ι := ι) hR
    rw [hA', Matrix.zero_mul, Matrix.zero_mul] at h
    rw [← Matrix.mul_one (actionMatrix W ι), ← pairingMatrix_mul_self n W.deg, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (actionMatrix W ι), h, Matrix.zero_mul]
  have h2 : actionMatrix W ι * (Matrix.of (componentMatrix ι R))ᵀ = 0 := by
    have h := congrArg (fun M => parityMatrix W ι * Mᵀ) h1
    simpa only [Matrix.transpose_mul, actionMatrix_transpose, ← Matrix.mul_assoc,
      parityMatrix_mul_self, Matrix.one_mul, Matrix.transpose_zero, Matrix.mul_zero] using h
  have h : ∀ v w, actionValue W v w = v ⬝ᵥ (actionMatrix W ι *ᵥ w) := fun v w => by
    simp only [actionValue, dotProduct, Matrix.mulVec, Finset.mul_sum, actionMatrix,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  constructor
  · rw [h, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec,
      dotProduct_zero]
  · rw [h, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec, dotProduct_zero]

end Action

section Kinds

variable {ι ρ ρ' : Type}

/-- The part of a vector in one kind of fields. -/
def kindPart (b : Bool) (v : Bool × ι × ρ → ℝ) (y : Bool × ι × ρ) : ℝ :=
  if y.1 = b then v y else 0

theorem kindPart_add (b : Bool) (v : Bool × ι × ρ → ℝ) : kindPart b v + kindPart (!b) v = v := by
  funext y
  by_cases h : y.1 = b <;> cases hy : y.1 <;> cases b <;> simp_all [kindPart]

theorem fst_eq_of_kindPart_ne_zero {b : Bool} {v : Bool × ι × ρ → ℝ} {y : Bool × ι × ρ}
    (h : kindPart b v y ≠ 0) : y.1 = b :=
  of_not_not fun h' => h (if_neg h')

theorem kindPart_mem {K : Bool → Submodule ℝ (ρ → ℝ)} {v : Bool × ι × ρ → ℝ}
    (hv : v ∈ componentSubspace ι K) (b : Bool) : kindPart b v ∈ componentSubspace ι K := by
  rw [StatementNotions.BVBFV.mem_componentSubspace] at hv ⊢
  intro b' i
  by_cases h : b' = b
  · simpa [kindPart, h] using hv b' i
  · rw [show (fun r => kindPart b v (b', i, r)) = 0 from funext fun r => if_neg h]
    exact Submodule.zero_mem _

theorem kindPart_extendVector {τ ρ₀ : Type} (κ : ρ₀ ⊕ τ ≃ ρ) (b : Bool) (v : Bool × ι × ρ₀ → ℝ) :
    kindPart b (extendVector κ v) = extendVector κ (kindPart b v) := by
  funext y
  obtain ⟨y | y, rfl⟩ := (splitCoordinates κ ι).surjective y
  · simp only [kindPart, extendVector_inl]
    rfl
  · simp only [kindPart, extendVector_inr, ite_self]

end Kinds

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type}
  [Fintype ι] [DecidableEq ι] {W₂ W₂' : ResidualSpace M₂} {W₁ W₁' : ResidualSpace M₁}
  {R₂ : Bool → W₂'.Res → W₂.Res → ℝ} {R₁ : Bool → W₁'.Res → W₁.Res → ℝ}

/-- Fields of one kind are not coupled. -/
theorem seamForm_kindPart (b : Bool) (v w : Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) :
    seamForm G ι W₂ W₁ (kindPart b v) (kindPart b w) = 0 := by
  refine seamForm_eq_zero fun x y hx hy => ?_
  have h := (fst_eq_of_kindPart_ne_zero hx).trans (fst_eq_of_kindPart_ne_zero hy).symm
  obtain ⟨_ | _, i, r | r⟩ := x <;> obtain ⟨_ | _, j, s | s⟩ := y <;>
    first | rfl | exact mul_zero _ | cases h

omit [DecidableEq ι] in
/-- The kinds of a redshirt field: the `A`-field is one of the first piece, and the `B`-field one of
the second. -/
theorem kindPart_vecMul_pairMatrix {v : Bool × ι × (W₂'.Res ⊕ W₁'.Res) → ℝ}
    (hv : (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0) :
    kindPart true (v ᵥ* Matrix.of (pairMatrix ι R₂ R₁)) = extendVector (.refl _)
        ((fun y => v (y.1, y.2.1, Sum.inl y.2.2)) ᵥ* Matrix.of (componentMatrix ι R₂)) ∧
      kindPart false (v ᵥ* Matrix.of (pairMatrix ι R₂ R₁)) = extendVector (.sumComm _ _)
        ((fun y => v (y.1, y.2.1, Sum.inr y.2.2)) ᵥ* Matrix.of (componentMatrix ι R₁)) := by
  have h : ∀ b i y, (v ᵥ* Matrix.of (pairMatrix ι R₂ R₁)) (b, i, y) =
      Sum.elim ((fun x => v (b, i, Sum.inl x)) ᵥ* Matrix.of (R₂ b))
        ((fun x => v (b, i, Sum.inr x)) ᵥ* Matrix.of (R₁ b)) y := fun b i y =>
    (vecMul_componentMatrix_apply ..).trans (congrFun ((Matrix.vecMul_fromBlocks ..).trans (by
      rw [Matrix.vecMul_zero, Matrix.vecMul_zero, add_zero, zero_add]; rfl)) y)
  have h₂ : ∀ w : Bool × ι × W₂.Res → ℝ,
      (∀ b i r, extendVector (.refl (W₂.Res ⊕ W₁.Res)) w (b, i, Sum.inl r) = w (b, i, r)) ∧
        ∀ b i s, extendVector (.refl (W₂.Res ⊕ W₁.Res)) w (b, i, Sum.inr s) = 0 :=
    fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have h₁ : ∀ w : Bool × ι × W₁.Res → ℝ,
      (∀ b i r, extendVector (.sumComm W₁.Res W₂.Res) w (b, i, Sum.inr r) = w (b, i, r)) ∧
        ∀ b i s, extendVector (.sumComm W₁.Res W₂.Res) w (b, i, Sum.inl s) = 0 :=
    fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have h0 : ∀ {ρ ρ' : Type} [Fintype ρ'] (A : Matrix ρ' ρ ℝ) r, ((fun _ => (0 : ℝ)) ᵥ* A) r = 0 :=
    fun A r => congrFun (Matrix.zero_vecMul A) r
  constructor <;> funext y <;> obtain ⟨_ | _, i, r | r⟩ := y <;>
    simp [kindPart, h, h₂, h₁, hv, h0, vecMul_componentMatrix_apply]

/-- Only `A`-fields of the first piece are coupled to fields of the second, and these are
`B`-fields. -/
theorem seamForm_cross (v : Bool × ι × W₂.Res → ℝ) (w : Bool × ι × W₁.Res → ℝ) :
    seamForm G ι W₂ W₁ (extendVector (.refl _) v)
        (kindPart true (extendVector (.sumComm _ _) w)) = 0 ∧
      seamForm G ι W₂ W₁ (extendVector (.sumComm _ _) w)
        (kindPart false (extendVector (.refl _) v)) = 0 := by
  constructor <;> refine seamForm_eq_zero ?_ <;> rintro ⟨a, i, r | r⟩ ⟨b, j, s | s⟩ hx hy
  · exact absurd (ite_self _) hy
  · obtain rfl : b = true := fst_eq_of_kindPart_ne_zero hy
    cases a <;> rfl
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact absurd rfl hx
  · exact absurd rfl hx
  · obtain rfl : b = false := fst_eq_of_kindPart_ne_zero hy
    cases a <;> exact mul_zero _
  · exact absurd (ite_self _) hy

omit [Fintype ι] [DecidableEq ι] in
/-- A field of the first piece that is one of the second is zero. -/
theorem extendVector_eq_zero_of_eq {ρ₁ ρ₂ : Type} {v : Bool × ι × ρ₂ → ℝ} {w : Bool × ι × ρ₁ → ℝ}
    (h : extendVector (.refl (ρ₂ ⊕ ρ₁)) v = extendVector (.sumComm ρ₁ ρ₂) w) :
    extendVector (.refl (ρ₂ ⊕ ρ₁)) v = 0 := by
  funext ⟨b, i, r⟩
  rcases r with r | r
  · rw [h]; rfl
  · rfl

/-- **The exponent is nondegenerate on the redshirt fields** if it is nondegenerate on all fields
that are integrated out, and the free actions are on those of the pieces. -/
theorem eq_zero_of_seamForm_eq_zero (hR₂ : IsResidualReduction W₂ W₂' R₂)
    (hR₁ : IsResidualReduction W₁ W₁' R₁) (h0₂ : ∀ r s, W₂'.differential r s = 0)
    (h0₁ : ∀ r s, W₁'.differential r s = 0) {K₂ : Bool → Submodule ℝ (W₂.Res → ℝ)}
    {K₁ : Bool → Submodule ℝ (W₁.Res → ℝ)} {U : Bool → Submodule ℝ (W₂'.Res ⊕ W₁'.Res → ℝ)}
    (hU : ∀ v ∈ componentSubspace ι U,
      (∀ i r, v (true, i, Sum.inr r) = 0) ∧ ∀ i r, v (false, i, Sum.inl r) = 0)
    {m₂ m₁ : ℕ} {e₂ : Fin m₂ → Bool × ι × W₂.Res → ℝ} {e₁ : Fin m₁ → Bool × ι × W₁.Res → ℝ}
    (hK₂ : Submodule.span ℝ (Set.range e₂) = componentSubspace ι K₂)
    (hdet₂ : (Matrix.of fun r s => actionValue W₂ (e₂ r) (e₂ s)).det ≠ 0)
    (hK₁ : Submodule.span ℝ (Set.range e₁) = componentSubspace ι K₁)
    (hdet₁ : (Matrix.of fun r s => actionValue W₁ (e₁ r) (e₁ s)).det ≠ 0)
    {S L : Submodule ℝ (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ)}
    (hS : S = (componentSubspace ι U).map (Matrix.of (pairMatrix ι R₂ R₁)).vecMulLinear)
    (hLS : L = (componentSubspace ι K₂).map (extendVector (.refl _)) ⊔
      (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) ⊔ S)
    (hL : ∀ v ∈ L, (∀ w ∈ L, seamForm G ι W₂ W₁ w v = 0) → v = 0)
    {u : Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ} (hu : u ∈ S)
    (h : ∀ w ∈ S, seamForm G ι W₂ W₁ w u = 0) : u = 0 := by
  have hSk : ∀ b, ∀ v ∈ S, kindPart b v ∈ S := fun b v hv => by
    have hT := hS.trans (map_componentSubspace _ U)
    exact hT ▸ kindPart_mem (hT ▸ hv) b
  have hS₂ : ∀ v ∈ S, ∃ x, kindPart true v =
      extendVector (.refl _) (x ᵥ* Matrix.of (componentMatrix ι R₂)) := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := hS ▸ hv
    exact ⟨_, (kindPart_vecMul_pairMatrix (hU x hx)).1⟩
  have hS₁ : ∀ v ∈ S, ∃ x, kindPart false v =
      extendVector (.sumComm _ _) (x ᵥ* Matrix.of (componentMatrix ι R₁)) := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := hS ▸ hv
    exact ⟨_, (kindPart_vecMul_pairMatrix (hU x hx)).2⟩
  -- the fields of one kind
  have key : ∀ (b : Bool) {K K' : Submodule ℝ (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ)},
      (∀ φ : (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) →ₗ[ℝ] ℝ, ∃ k ∈ K, ∀ w ∈ K,
        seamForm G ι W₂ W₁ w k = φ w) → (∀ k ∈ K, kindPart b k ∈ K) →
      (∀ w ∈ K', ∀ k ∈ K, seamForm G ι W₂ W₁ w (kindPart b k) = 0) →
      (∀ w ∈ S, ∀ k ∈ K, seamForm G ι W₂ W₁ (kindPart (!b) w) (kindPart b k) = 0) →
      K ⊔ K' ⊔ S = L → (∀ w ∈ K', seamForm G ι W₂ W₁ w (kindPart b u) = 0) → kindPart b u ∈ K := by
    intro b K K' hK hKb hK' hSK hKL hu'
    have hsplit : ∀ w v, seamForm G ι W₂ W₁ w (kindPart b v) =
        seamForm G ι W₂ W₁ (kindPart (!b) w) (kindPart b v) := fun w v => by
      nth_rw 1 [← kindPart_add b w]
      rw [map_add, LinearMap.add_apply, seamForm_kindPart, zero_add]
    refine mem_of_form_eq_zero (kindPart_add b) (seamForm_kindPart b) (seamForm_kindPart (!b)) hK
      hKb hK' (fun w hw k hk => (hsplit w k).trans (hSK w hw k hk)) (hKL ▸ hL) (hSk b u hu) hu'
      fun w hw => (hsplit w u).trans ?_
    have h1 := h _ (hSk (!b) w hw)
    nth_rw 1 [← kindPart_add b u] at h1
    rwa [map_add, seamForm_kindPart, add_zero] at h1
  -- the free actions are nondegenerate on the fields of the pieces
  have hrep₂ : ∀ φ : (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) →ₗ[ℝ] ℝ,
      ∃ k ∈ (componentSubspace ι K₂).map (extendVector (.refl _)),
        ∀ w ∈ (componentSubspace ι K₂).map (extendVector (.refl _)),
          seamForm G ι W₂ W₁ w k = φ w := by
    rw [← hK₂, Submodule.map_span, ← Set.range_comp]
    refine exists_forall_form_eq (x := fun r => extendVector (.refl _) (e₂ r)) ?_
    simpa only [seamForm_extendVector_refl] using hdet₂
  have hrep₁ : ∀ φ : (Bool × ι × (W₂.Res ⊕ W₁.Res) → ℝ) →ₗ[ℝ] ℝ,
      ∃ k ∈ (componentSubspace ι K₁).map (extendVector (.sumComm _ _)),
        ∀ w ∈ (componentSubspace ι K₁).map (extendVector (.sumComm _ _)),
          seamForm G ι W₂ W₁ w k = φ w := by
    rw [← hK₁, Submodule.map_span, ← Set.range_comp]
    refine exists_forall_form_eq (x := fun r => extendVector (.sumComm _ _) (e₁ r)) ?_
    simpa only [seamForm_extendVector_sumComm] using hdet₁
  obtain ⟨x, hx⟩ := hS₂ u hu
  obtain ⟨z, hz⟩ := hS₁ u hu
  have hT : kindPart true u ∈ (componentSubspace ι K₁).map (extendVector (.sumComm _ _)) := by
    refine key true hrep₁ ?_ ?_ ?_ (by rw [hLS, sup_comm (Submodule.map _ _)]) ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, kindPart_mem hk true, (kindPart_extendVector _ true k).symm⟩
    · rintro _ ⟨w, -, rfl⟩ _ ⟨k, -, rfl⟩
      exact (seamForm_cross w k).1
    · rintro w hw _ ⟨k, -, rfl⟩
      obtain ⟨y, hy⟩ := hS₁ w hw
      rw [Bool.not_true, hy, kindPart_extendVector, seamForm_extendVector_sumComm]
      exact (actionValue_vecMul_eq_zero hR₁ h0₁ y _).1
    · rintro _ ⟨w, -, rfl⟩
      rw [hx, seamForm_extendVector_refl]
      exact (actionValue_vecMul_eq_zero hR₂ h0₂ x w).2
  have hF : kindPart false u ∈ (componentSubspace ι K₂).map (extendVector (.refl _)) := by
    refine key false hrep₂ ?_ ?_ ?_ hLS.symm ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨_, kindPart_mem hk false, (kindPart_extendVector _ false k).symm⟩
    · rintro _ ⟨w, -, rfl⟩ _ ⟨k, -, rfl⟩
      exact (seamForm_cross k w).2
    · rintro w hw _ ⟨k, -, rfl⟩
      obtain ⟨y, hy⟩ := hS₂ w hw
      rw [Bool.not_false, hy, kindPart_extendVector, seamForm_extendVector_refl]
      exact (actionValue_vecMul_eq_zero hR₂ h0₂ y _).1
    · rintro _ ⟨w, -, rfl⟩
      rw [hz, seamForm_extendVector_sumComm]
      exact (actionValue_vecMul_eq_zero hR₁ h0₁ z w).2
  obtain ⟨k, -, hk⟩ := hT
  obtain ⟨k', -, hk'⟩ := hF
  rw [← kindPart_add true u, Bool.not_true, ← hk', extendVector_eq_zero_of_eq (hk'.trans hz), hx,
    extendVector_eq_zero_of_eq (hx.symm.trans hk.symm), add_zero]

end FieldTheoryResults.BVBFV
