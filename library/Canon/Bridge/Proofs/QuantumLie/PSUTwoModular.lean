/-
The labels of `PSU(2)` at an odd level are modular.
-/
import Canon.Bridge.Proofs.QuantumLie.PSUTwoLevel
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ColouringSumBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertModel.Pieces
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LineTrace
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Modularity of `PSU(2)` at an odd level

The coloured number of the Hopf link in even weights is the Hopf link of the simple objects of
`PSU(2)_k`, whose `S`-matrix is invertible for odd `k`.

## Main statements

* `Canon.Sl2Level.eq_hopfLinkScalar_of_isColouredInvariant`
* `WRT.IsPSUValue.isModular_two`
-/

noncomputable section

open CategoryTheory MonoidalCategory

/-- A matrix with a column a multiple of another one has no inverse. -/
theorem Canon.not_isUnit_of_col_eq_mul {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℂ)
    {a u : n} (hau : a ≠ u) (d : ℂ) (h : ∀ t, S t a = d * S t u) : ¬ IsUnit S := fun hS => by
  have h0 : S.mulVec (Pi.single a (1 : ℂ)) = S.mulVec (d • Pi.single u (1 : ℂ)) := by
    funext t
    simp [Matrix.mulVec_smul, h t]
  have := congrFun (Matrix.mulVec_injective_of_isUnit hS h0) a
  simp [hau] at this

namespace Canon.Sl2Level

open LusztigSpecialisation BraidLine BraidGroup BraidWord CableFormula
open CartanDatum (typeA)

variable {k : ℕ}

/-- The coloured number of the Hopf link in even weights is the Hopf link of the simple objects. -/
theorem eq_hopfLinkScalar_of_isColouredInvariant {J : Type} [Fintype J] (c : Fin 2 → J)
    (b : J → Fin (k / 2 + 1)) {x : ℂ}
    (hx : IsColouredInvariant (typeA 1) (param k) ((typeA 1).levelRoot (k + 2))
      (fun j => WeylModule (typeA 1) (param k) fun _ => 2 * (b j : ℕ))
      (ofWord ([(0, true), (0, true)] : BraidWord 2)) c x) :
    x = hopfLinkScalar ℂ (integerObj (b (c 0))) (integerObj (b (c 1))) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory ℂ (C := (integer k).prop.FullSubcategory)
  let T : J → Tilting k := fun j => weyl k (2 * (b j : ℕ)) (by have := (b j).2; omega)
  have hv : top (List.ofFn c) (natLetters ([(0, true), (0, true)] : BraidWord 2).reverse) =
      List.ofFn c := rfl
  have h₀ := IsColouredInvariant.eq_endScalar_catTrace (P := tiltingModules (typeA 1) (param k))
    (X := T) CartanDatum.TypeA.isFiniteType (isRMatrixCommutor_rankOneBraiding (levelRoot_sq k))
    (isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k))) hx hv
  have h₁ := endScalar_catTrace_act_map (F := (integer k).prop.ι) (k := ℂ)
    isRibbonFunctor_integer_ι (fun j => integerObj (b j)) hv
  have h₂ := endScalar_catTrace_act_map (F := proj k) (k := ℂ)
    NegligibleQuotient.isRibbonFunctor_functor T hv
  rw [h₀]
  refine (h₂.symm.trans h₁).trans ?_
  refine ((lineTrace_eq (k := ℂ) (f := fun j => integerObj (b j)) hv).trans rfl).symm.trans ?_
  exact lineTrace_clasp _ _ _

/-- In `PSU(2)_k`, `k` odd, every positive even weight has a non-trivial Hopf link with a positive
even weight. -/
theorem exists_hopfLinkScalar_integerObj_ne (hk : Odd k) {a : Fin (k / 2 + 1)} (ha : a ≠ 0) :
    ∃ b : Fin (k / 2 + 1), b ≠ 0 ∧ hopfLinkScalar ℂ (integerObj b) (integerObj a) ≠
      qdim ℂ (integerObj b) * qdim ℂ (integerObj a) := by
  classical
  have := isModularCategory_integer_of_odd hk
  have : Finite (SimpleClass (integer k).prop.FullSubcategory) :=
    Finite.of_equiv _ (integerClassEquiv k)
  by_contra hcon
  push Not at hcon
  set U := (integer k).prop.FullSubcategory
  have e₀ := (integerObj_zero_iso_unit k).some
  have hall : ∀ b : Fin (k / 2 + 1), hopfLinkScalar ℂ (integerObj b) (integerObj a) =
      qdim ℂ (integerObj b) * qdim ℂ (integerObj a) := fun b => by
    by_cases hb : b = 0
    · subst hb
      rw [hopfLinkScalar_congr e₀ (Iso.refl _), qdim_congr e₀, hopfLinkScalar_unit_left,
        qdim_tensorUnit, one_mul]
    · exact hcon b hb
  set S := sMatrix ℂ U with hS
  have hrow : ∀ b, S (integerClassEquiv k b) (integerClassEquiv k a) =
      qdim ℂ (integerObj a) * S (integerClassEquiv k b) (integerClassEquiv k 0) := fun b => by
    have eb := (rep_integerClassEquiv_iso b).some
    show hopfLinkScalar ℂ (integerClassEquiv k b).rep (integerClassEquiv k a).rep =
      _ * hopfLinkScalar ℂ (integerClassEquiv k b).rep (integerClassEquiv k 0).rep
    rw [hopfLinkScalar_congr eb (rep_integerClassEquiv_iso a).some,
      hopfLinkScalar_congr eb ((rep_integerClassEquiv_iso 0).some ≪≫ e₀),
      hopfLinkScalar_unit_right, hall, mul_comm]
  refine not_isUnit_of_col_eq_mul S (fun h => ha ((integerClassEquiv k).injective h))
    (qdim ℂ (integerObj a)) (fun t => ?_) IsModularCategory.isUnit_sMatrix
  obtain ⟨b, rfl⟩ := (integerClassEquiv k).surjective t
  exact hrow b

end Canon.Sl2Level

namespace WRT.IsPSUValue

open QuantumGroup QuantumInvariant
open Canon.CartanDatum (suLevelRoot)

variable {k N : ℕ}
  {ρ : Uq (RatFunc ℂ) (Lie.ratParam ^ (CartanDatum.typeA 1).index)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)}

/-- At an odd level the labels of `PSU(2)` are modular. -/
theorem isModular_two (hk : Odd k)
    (hmod : Lie.IsLevelValue.IsModule (CartanDatum.typeA 1) k ρ col w₀) :
    Lie.IsLevelValue.IsModular (CartanDatum.typeA 1) k (rootWeights 2) ρ col
      (braiding (CartanDatum.typeA 1) Lie.ratParam ρ ρ w₀) := by
  classical
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply _ hw₀
  have hneg : ∀ g : Fin 1 → ℕ,
      (-(CartanDatum.typeA 1).weightWord w₀ fun i => (g i : ℤ)) = fun i => (g i : ℤ) := fun g =>
    funext fun i => by rw [Pi.neg_apply, hσ, neg_neg, Subsingleton.elim (σ i) i]
  have hev : ∀ μ : Fin 1 → ℤ, μ ∈ (CartanDatum.typeA 1).levelWeights k → μ ∈ rootWeights 2 →
      ∃ a : Fin (k / 2 + 1), μ = fun _ => ((2 * (a : ℕ) : ℕ) : ℤ) := fun μ h₁ h₂ => by
    obtain ⟨h₀, h₁⟩ := CartanDatum.typeA1_mem_levelWeights_iff.1 h₁
    obtain ⟨m, hm⟩ := mem_rootWeights_two.1 h₂
    refine ⟨⟨m.toNat, by omega⟩, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    push_cast
    omega
  have hmem : ∀ a : Fin (k / 2 + 1),
      (fun _ : Fin 1 => ((2 * (a : ℕ) : ℕ) : ℤ)) ∈ (CartanDatum.typeA 1).levelWeights k ∧
        (fun _ : Fin 1 => ((2 * (a : ℕ) : ℕ) : ℤ)) ∈ rootWeights 2 := fun a => by
    refine ⟨CartanDatum.typeA1_mem_levelWeights_iff.2 ?_, mem_rootWeights_two.2 ?_⟩
    · have := a.isLt
      omega
    · exact ⟨a, by push_cast; ring⟩
  intro μ hμ hμL hμ0
  obtain ⟨a, rfl⟩ := hev μ hμ hμL
  have ha : a ≠ 0 := fun h => hμ0 (by subst h; funext i; simp)
  obtain ⟨b, hb, hne⟩ := Canon.Sl2Level.exists_hopfLinkScalar_integerObj_ne hk ha
  refine ⟨_, (hmem b).1, (hmem b).2, fun h => hb (Fin.ext ?_), fun heq => hne ?_⟩
  · have := congrFun h 0
    simpa using this
  set w : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)] with hw
  let g : ReshetikhinTuraev.Component w → Fin (k / 2 + 1) :=
    fun j => if j = ReshetikhinTuraev.Component.mk w 0 then b else a
  have hN : (Canon.CartanDatum.typeA 1).connectionIndex = 2 := by
    rw [Canon.CartanDatum.TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [Canon.CartanDatum.typeA, CartanMatrix.A]
  have hr : (Canon.CartanDatum.typeA 1).rMatrixRoot (suLevelRoot 2 k) =
      (Canon.CartanDatum.typeA 1).levelRoot (k + 2) := by
    rw [Canon.CartanDatum.rMatrixRoot, hN, Canon.NaturalModule.weightDenominator_A1,
      Nat.div_self two_pos, pow_one]
    rfl
  have hq : (Canon.CartanDatum.typeA 1).quantumParameter (suLevelRoot 2 k) = Canon.Sl2Level.param k := by
    rw [Canon.CartanDatum.quantumParameter, hN, ← Canon.Sl2Level.levelRoot_sq k]
    rfl
  have hconv : ∀ (q s : ℂˣ), q = Canon.Sl2Level.param k →
      s = (Canon.CartanDatum.typeA 1).levelRoot (k + 2) → ∀ y : ℂ,
      Canon.LusztigSpecialisation.IsColouredInvariant (Canon.CartanDatum.typeA 1) q s
        (fun j => Canon.LusztigSpecialisation.WeylModule (Canon.CartanDatum.typeA 1) q
          fun _ => 2 * (g j : ℕ))
        (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w) y →
      y = Canon.hopfLinkScalar ℂ
        (Canon.Sl2Level.integerObj (g (ReshetikhinTuraev.Component.mk w 0)))
        (Canon.Sl2Level.integerObj (g (ReshetikhinTuraev.Component.mk w 1))) := by
    rintro _ _ rfl rfl y hy
    exact Canon.Sl2Level.eq_hopfLinkScalar_of_isColouredInvariant _ _ hy
  have hval := hconv _ _ hq hr _ (isColouredInvariant_eval_braidValue hρ hw₀ ⟨0, rfl⟩ w
    (suLevelRoot 2 k) (fun j _ => 2 * (g j : ℕ)) fun j =>
      hlev ((hneg _).symm ▸ (hmem (g j)).1)).2
  have hg1 : g (ReshetikhinTuraev.Component.mk w 1) = a := if_neg Braid.component_mk_sq_ne
  have hg0 : g (ReshetikhinTuraev.Component.mk w 0) = b := if_pos rfl
  have hdim : ∀ c : Fin (k / 2 + 1),
      RatFunc.eval (RingHom.id ℂ) (suLevelRoot 2 k : ℂ)
          (Lie.IsStrongKirbyLevel.quantumDim (CartanDatum.typeA 1) Lie.ratParam ρ col
            fun _ => ((2 * (c : ℕ) : ℕ) : ℤ)) =
        Canon.qdim ℂ (Canon.Sl2Level.integerObj c) := fun c => by
    have h := (eval_quantumDim hρ hw₀ ⟨0, rfl⟩ (suLevelRoot 2 k) (fun _ => 2 * (c : ℕ))
      (hlev ((hneg _).symm ▸ (hmem c).1))).2
    rw [hneg] at h
    rw [h, CartanDatum.toOther_typeA, Canon.Sl2Level.qdim_integerObj, Canon.colorWeight,
      Canon.qInt_natCast, pow_mul, neg_one_sq, one_pow, one_mul, hq]
    exact Canon.LusztigSpecialisation.trace_pivotalElement_weylModule_A1 _ _
  rw [param_two, hdim, hdim] at heq
  rw [← heq, ← hg0, ← hg1, ← hval]
  congr 1
  congr 1
  funext j μ'
  simp only [hneg, g, Pi.single_apply]
  split_ifs <;> first | rfl | simp_all

end WRT.IsPSUValue

end
