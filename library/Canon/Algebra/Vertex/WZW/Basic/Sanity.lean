import Canon.Algebra.Vertex.WZW.Basic
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Decomposition
import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Sugawara
import Canon.Lemmas.Supplements.BasicLineBundle.NormalisedForm
import Canon.Lemmas.FurtherNotions.NormalisedForm

/-!
# Tests for the Wess–Zumino–Witten model

* The modes of the affine algebra satisfy `[aₘ, bₙ] = [a, b]ₘ₊ₙ + m κ(a, b) δₘ₊ₙ,₀ 𝟏`, and so do the
  currents of a model, with `κ = k tr`.
* The form `tr` of a model is fixed by the Lie algebra and not degenerate; for `sl₂` it is the trace
  form.
* The currents of a model are linearly independent, so that the trivial theory with state space `ℂ`
  is a model of no Lie algebra that is not abelian.
* The boson on the lattice `√2 ℤ`, with the sum of the tensor squares of its two sectors, is the
  model of `SU(2)` at level one. The field of spin one half has the weight `1/4`.
-/

noncomputable section

open VertexOperator LieAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.WZW

section Modes

variable {R g : Type*} [CommRing R] [IsAddTorsionFree R] [LieRing g] [LieAlgebra R g]
  {κ : LinearMap.BilinForm R g} {hκ : κ.lieInvariant g} {hs : κ.IsSymm}

/-- The relations of the affine algebra. -/
theorem lie_mode (a b : g) (m n : ℤ) :
    ⁅AffineKacMoody.mode R g κ hκ hs a m, AffineKacMoody.mode R g κ hκ hs b n⁆ =
      AffineKacMoody.mode R g κ hκ hs ⁅a, b⁆ (m + n) +
        (if m + n = 0 then (m : R) * κ a b else 0) • AffineKacMoody.center R g κ hκ hs := by
  have key : LoopAlgebra.residuePairing R ℤ g (-κ) (AddMonoidAlgebra.single m 1 ⊗ₜ[R] a)
      (AddMonoidAlgebra.single n 1 ⊗ₜ[R] b) = if m + n = 0 then (m : R) * κ a b else 0 := by
    rw [LoopAlgebra.residuePairing_apply_apply]
    simp only [LoopAlgebra.toFinsupp_single_tmul]
    rw [Finsupp.sum_single_index (by simp)]
    by_cases h : m + n = 0
    · obtain rfl : n = -m := by omega
      simp
    · rw [if_neg h, Finsupp.single_eq_of_ne (by omega)]
      simp
  rw [bracket_ofTwoCocycle]
  unfold AffineKacMoody.mode AffineKacMoody.center
  rw [← of_smul, ← of_add]
  refine congrArg (ofProd _) (Prod.ext ?_ ?_)
  · change ⁅(AddMonoidAlgebra.single m 1 : AddMonoidAlgebra R ℤ) ⊗ₜ[R] a,
      (AddMonoidAlgebra.single n 1 : AddMonoidAlgebra R ℤ) ⊗ₜ[R] b⁆ = _ + _ • (0 : loopAlgebra R ℤ g)
    rw [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul, smul_zero, add_zero]
  · change (TrivialLieModule.equiv R (loopAlgebra R ℤ g) R).symm
      (LoopAlgebra.residuePairing R ℤ g (-κ) (AddMonoidAlgebra.single m 1 ⊗ₜ[R] a)
        (AddMonoidAlgebra.single n 1 ⊗ₜ[R] b)) + ⁅_, (0 : TrivialLieModule R (loopAlgebra R ℤ g) R)⁆ -
      ⁅_, (0 : TrivialLieModule R (loopAlgebra R ℤ g) R)⁆ = 0 + _ • _
    rw [key, lie_zero, lie_zero, add_zero, sub_zero, zero_add, ← map_smul, smul_eq_mul, mul_one]

end Modes

section Form

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

/-- The form `0` is not normalised on a simple Lie algebra. -/
theorem not_isLongRootNormalized_zero [IsSimple ℂ L] (T : LieSubalgebra ℂ L) :
    ¬T.IsLongRootNormalized (0 : LinearMap.BilinForm ℂ L) := by
  intro h
  have := h.1
  obtain ⟨θ, hθ, -⟩ := FurtherProofs.CompactFactors.exists_longRoot (H := T)
  have h0 : T.dualForm (0 : LinearMap.BilinForm ℂ L) = 0 := by
    unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
    split_ifs <;> rfl
  have hs : IsSimple ℂ (⊤ : LieIdeal ℂ L) :=
    FurtherProofs.CompactFactors.isSimple_of_range (s := LieHom.id) (by simp)
      Function.injective_id
  have h2 := h.2.2.2.2 ⊤ hs θ hθ fun γ _ => ⟨0, zero_le_one, by simp [h0]⟩
  simp [h0] at h2

/-- The normalised form of a semisimple Lie algebra is not degenerate. -/
theorem nondegenerate_of_isLongRootNormalized [IsKilling ℂ L] {T : LieSubalgebra ℂ L}
    {b : LinearMap.BilinForm ℂ L} (h : T.IsLongRootNormalized b) : b.Nondegenerate := by
  have hI : InvariantForm.orthogonal b h.2.2.2.1 ⊤ = ⊥ := by
    refine (IsAtomic.eq_bot_or_exists_atom_le _).resolve_right ?_
    rintro ⟨J, hJ, hJI⟩
    have hs : IsSimple ℂ J := IsSemisimple.isSimple_of_isAtom J hJ
    have hr : ∃ I : LieIdeal ℂ L, (I : Set L) = Set.range (LieIdeal.incl J) :=
      ⟨J, Subtype.range_coe.symm⟩
    obtain ⟨S, hS⟩ := FurtherProofs.CompactFactors.exists_isLongRootNormalized_restrict h
      (LieIdeal.incl J) Subtype.val_injective hr
    refine not_isLongRootNormalized_zero S ?_
    convert hS using 1
    refine LinearMap.ext₂ fun x y => ?_
    exact ((InvariantForm.mem_orthogonal b _ _ _).1 (hJI y.2) x (LieSubmodule.mem_top _)).symm
  refine (h.2.2.1.isRefl.nondegenerate_iff_separatingRight).2 fun y hy => ?_
  refine (LieSubmodule.mem_bot (R := ℂ) (L := L) y).1 (hI ▸ ?_)
  exact (InvariantForm.mem_orthogonal b _ _ _).2 fun x _ => hy x

end Form

section Model

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {tr : LinearMap.BilinForm ℂ g} {htr : tr.lieInvariant g} {hs : tr.IsSymm} {k : ℤ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The operator products (4.23) of the currents. -/
theorem lie_current (M : WZWModel g tr htr hs k V H) (a b : g) (m n : ℤ) :
    ⁅ncoeff (M.chiralAlgebra.field (M.current a)) m,
        ncoeff (M.chiralAlgebra.field (M.current b)) n⁆ =
      ncoeff (M.chiralAlgebra.field (M.current ⁅a, b⁆)) (m + n) +
        (if m + n = 0 then (m : ℂ) * (k * tr a b) else 0) • (1 : Module.End ℂ V) := by
  rw [← M.currentAction_mode, ← M.currentAction_mode, ← LieHom.map_lie]
  refine (congrArg M.currentAction (lie_mode a b m n)).trans ?_
  rw [map_add, map_smul]
  exact congrArg₂ (· + ·) (M.currentAction_mode _ _) (congrArg _ M.currentAction_center)

/-- The two-point function of the currents. -/
theorem ncoeff_one_current (M : WZWModel g tr htr hs k V H) (a b : g) :
    ncoeff (M.chiralAlgebra.field (M.current a)) 1 (M.current b) =
      ((k : ℂ) * tr a b) • M.chiralAlgebra.vacuum := by
  have h := LinearMap.congr_fun (lie_current M a b 1 (-1)) M.chiralAlgebra.vacuum
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    M.chiralAlgebra.ncoeff_neg_one_vacuum, M.chiralAlgebra.ncoeff_vacuum_of_nonneg _ _ zero_le_one,
    map_zero, sub_zero, LinearMap.add_apply, add_neg_cancel,
    M.chiralAlgebra.ncoeff_vacuum_of_nonneg _ _ le_rfl, zero_add, if_pos rfl, Int.cast_one,
    one_mul] at h
  exact h

/-- The form of a model is not degenerate. -/
theorem nondegenerate (M : WZWModel g tr htr hs k V H) : tr.Nondegenerate := by
  have := M.isSemisimple
  obtain ⟨T, hT⟩ := M.exists_isLongRootNormalized
  exact nondegenerate_of_isLongRootNormalized hT

/-- The form of a model is fixed by its Lie algebra. -/
theorem form_eq (M : WZWModel g tr htr hs k V H) {tr' : LinearMap.BilinForm ℂ g}
    {htr' : tr'.lieInvariant g} {hs' : tr'.IsSymm} {k' : ℤ} {V' : Type*} [AddCommGroup V']
    [Module ℂ V'] {H' : Type*} [AddCommGroup H'] [Module ℂ H']
    (M' : WZWModel g tr' htr' hs' k' V' H') : tr = tr' := by
  have := M.isSemisimple
  obtain ⟨T, hT⟩ := M.exists_isLongRootNormalized
  obtain ⟨T', hT'⟩ := M'.exists_isLongRootNormalized
  exact Supplements.eq_of_isLongRootNormalized hT hT'

/-- The currents are linearly independent. -/
theorem current_injective (M : WZWModel g tr htr hs k V H) : Function.Injective M.current := by
  refine (injective_iff_map_eq_zero _).2 fun b hb => (nondegenerate M).2 b fun a => ?_
  have h := ncoeff_one_current M a b
  rw [hb, map_zero, eq_comm, smul_eq_zero_iff_left M.chiralAlgebra.vacuum_ne_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 M.level_pos.ne')

/-- The trivial theory is no model of a Lie algebra that is not abelian, at any level. -/
theorem isEmpty_complex (hg : ¬IsLieAbelian g) : IsEmpty (WZWModel g tr htr hs k ℂ H) := by
  refine ⟨fun M => hg ⟨fun a b => ?_⟩⟩
  have h : M.current b • a = M.current a • b := current_injective M <| by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rcases eq_or_ne (M.current b) 0 with h0 | h0
  · rw [(injective_iff_map_eq_zero _).1 (current_injective M) b h0, lie_zero]
  · refine (smul_eq_zero_iff_right h0).1 ?_
    rw [← smul_lie, h, smul_lie, lie_self, smul_zero]

open Sl2Chevalley in
/-- For `sl₂`, so for the group `SU(2)`, the level is measured against the trace form. -/
theorem form_eq_traceForm {tr : LinearMap.BilinForm ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)}
    {htr : tr.lieInvariant _} {hs : tr.IsSymm} (M : WZWModel _ tr htr hs k V H) :
    tr = traceForm ℂ := by
  have := M.isSemisimple
  obtain ⟨T, hT⟩ := M.exists_isLongRootNormalized
  exact Supplements.eq_of_isLongRootNormalized hT FurtherNotions.isLongRootNormalized_traceForm

end Model

section SUTwo

open LatticeBoson SpecialLinear Sl2Chevalley

/-- The current algebra of `SU(2)` at level one acts on every representation of the boson on the
lattice `√2 ℤ`. -/
theorem exists_currentAction {M : Type*} [AddCommGroup M] [Module ℂ M]
    {YM : sector 1 0 →ₗ[ℂ] VertexOperator ℂ M} (hM : (latticeAlgebra 1).IsRepresentation YM) :
    ∃ ρ : currentAlgebra (traceForm ℂ) (lieInvariant_traceForm ℂ) (isSymm_traceForm ℂ) (1 : ℤ)
        →ₗ⁅ℂ⁆ Module.End ℂ M,
      (∀ x n, ρ (AffineKacMoody.mode ℂ (sl (Fin 2) ℂ) _ _ _ x n) = ncoeff (YM (current x)) n) ∧
        ρ (AffineKacMoody.center ℂ (sl (Fin 2) ℂ) _ _ _) = 1 := by
  refine AffineAction.exists_lieHom (ncoeff ∘ₗ YM ∘ₗ current) fun x y m n => ?_
  rw [Int.cast_one, one_smul]
  exact LatticeBoson.lie_current hM x y m n

/-- The Wess–Zumino–Witten model of `SU(2)` at level one. -/
def suTwo : WZWModel (sl (Fin 2) ℂ) (traceForm ℂ) (lieInvariant_traceForm ℂ) (isSymm_traceForm ℂ) 1
    (sector 1 0) (StateSpace 1) where
  isSemisimple := inferInstance
  exists_isLongRootNormalized := ⟨_, FurtherNotions.isLongRootNormalized_traceForm⟩
  level_pos := one_pos
  chiralAlgebra := latticeAlgebra 1
  current := current
  currentAction := (exists_currentAction (isRepresentation_action 1 0)).choose
  currentAction_mode := (exists_currentAction (isRepresentation_action 1 0)).choose_spec.1
  currentAction_center := (exists_currentAction (isRepresentation_action 1 0)).choose_spec.2
  eq_top_of_vacuum_mem _ := eq_top_of_vacuum_mem
  isIrreducible_field := isIrreducible_action 1 0
  ncoeff_conformalVector n v := by
    have h : ((1 : ℤ) : ℂ) • traceForm ℂ + (2 : ℂ)⁻¹ • killingForm ℂ (sl (Fin 2) ℂ) =
        (3 : ℂ) • traceForm ℂ := by
      rw [Int.cast_one, one_smul, traceForm_add_killingForm]
    have hβ : (((1 : ℤ) : ℂ) • traceForm ℂ +
        (2 : ℂ)⁻¹ • killingForm ℂ (sl (Fin 2) ℂ)).Nondegenerate := by
      rw [h]
      exact ⟨fun x hx => (nondegenerate_traceForm ℂ).1 x fun y =>
        (mul_eq_zero.1 (hx y)).resolve_left three_ne_zero, fun y hy =>
        (nondegenerate_traceForm ℂ).2 y fun x =>
          (mul_eq_zero.1 (hy x)).resolve_left three_ne_zero⟩
    rw [sugawaraMode, dif_pos hβ]
    exact sugawara _ hβ h n v
  Y := leftField 1
  Ybar := rightField 1
  decomposition := decomposition 1
  isDiagonal _ := rfl
  exists_sector _ _ _ _ hM hirr hfin hhw := exists_equiv_sector hM hirr hfin hhw

/-- The primary field of spin `j = 1/2` has the weight `j(j+1)/(k+2) = 1/4`. -/
theorem exists_weight_suTwo : ∃ (i : suTwo.decomposition.Label) (x : suTwo.decomposition.Sector i),
    x ≠ 0 ∧ ncoeff (suTwo.decomposition.action i suTwo.chiralAlgebra.conformalVector) 1 x =
      (4 : ℂ)⁻¹ • x := by
  let x : sector 1 ((1 : ℤ) : ZMod (2 * 1)) := ⟨Finsupp.single 1 1, single_mem_sector 1 1 1⟩
  refine ⟨((1 : ℤ) : ZMod (2 * 1)), x, fun h => one_ne_zero (α := BosonFock.Fock)
    (Finsupp.single_eq_zero.1 (congrArg Subtype.val h)),
    Subtype.ext ((coe_ncoeff_action_conformalVector 1 _ 1 x).trans ?_)⟩
  have h := ncoeff_conformal_one_monomial 1 1 0
  rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, LatticeBoson.weight, map_zero] at h
  refine h.trans (congrArg (· • _) ?_)
  norm_num

end SUTwo

end ComplementaryLemmas.WZW

end
