import Canon.Bridge.Proofs.ShadowStateSum.RowEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationMoves

/-!
# Joints of two strands

A joint of two strands in opposite directions, as at an edge in the interior of a region, has a
vector only when their colours agree, and then it is the minimum. Its dual functional is the
maximum divided by the dimension, and the mirror of the minimum is the maximum.

## Main definitions

* `Canon.ShadowRow.pairVector`, `Canon.ShadowRow.pairFunctional`: the minimum and the maximum on a
  bundle of two strands.

## Main results

* `Canon.ShadowRow.mirrorFunctional_pairVector`
* `Canon.ShadowRow.exists_basis_pair`, `Canon.ShadowRow.finrank_pair_of_ne`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.ShadowRow

open SlicedTangle StateSum RibbonCategory

universe v u w w' s

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)

/-- The minimum on two strands, as a vector of their bundle. -/
def pairVector (a : TangleEnd κ) : 𝟙_ C ⟶ endsObject F [a, a.flip] :=
  cupMap F a ≫ endObject F a ◁ (ρ_ (endObject F a.flip)).inv

/-- The maximum on two strands, as a functional on their bundle. -/
def pairFunctional (a : TangleEnd κ) : endsObject F [a, a.flip] ⟶ 𝟙_ C :=
  endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ capMap F a

/-- A minimum under a maximum is a circle, whose value is the dimension of its colour. -/
theorem pairVector_comp_pairFunctional (a : TangleEnd κ) :
    pairVector F a ≫ pairFunctional F a = catDim (F a.1) := by
  refine ((Category.assoc _ _ _).trans (congrArg (cupMap F a ≫ ·)
    (whiskerLeft_inv_hom_assoc (endObject F a) (ρ_ (endObject F a.flip)) (capMap F a)))).trans ?_
  rw [← catTrace_id, catTrace_eq_leftEvaluation, id_whiskerRight, Category.id_comp]
  obtain ⟨c, _ | _⟩ := a
  · change leftCoevaluation (F c) ≫ ε_ (F c) (F c)ᘁ = η_ (F c) (F c)ᘁ ≫ leftEvaluation (F c)
    simp [leftCoevaluation, leftEvaluation, BraidedCategory.braiding_naturality_left_assoc]
  · rfl

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- The mirror of the minimum on two strands is the maximum. -/
theorem mirrorFunctional_pairVector (a : TangleEnd κ)
    (h : [a, a.flip] = dualEnds [a, a.flip]) :
    eqToHom (congrArg (endsObject F) h) ≫ mirrorFunctional F G (pairVector F a) =
      pairFunctional F a := by
  let d : SlicedTangle κ Coupon (dualEnds [a, a.flip]) [] :=
    (((ofGenerator (.cup a)).whiskerRight (dualEnds [a, a.flip])).copy
      (t' := [a, a.flip] ++ dualEnds [a, a.flip]) (by simp [Generator.src])
      (by simp [Generator.tgt])).comp (nestedCaps [a, a.flip])
  let d' : SlicedTangle κ Coupon (dualEnds [a, a.flip]) [] :=
    (ofGenerator (.cap a)).copy h (by rfl)
  have he : d.eval F G = d'.eval F G := by
    refine eval_eq_of_locallyEquivalent (R := Move) F G (fun w w' hw => evalEq_of_move F G hw)
      (Relation.EqvGen.rel _ _ ⟨[], [⟨[], .cap a, []⟩], _, _, [], [a.flip],
        Move.zigzagRight a, ?_, ?_⟩)
    · simp [d, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerRight,
        SlicedTangle.ofGenerator, nestedCaps, capsWord, Slice.whisker, dualEnds, TangleEnd.flip]
    · simp [d', SlicedTangle.copy, SlicedTangle.ofGenerator]
  have h₁ : d.eval F G = mirrorFunctional F G (pairVector F a) := by
    simp only [d, eval_comp, eval_copy, eval_whiskerRight, eval_ofGenerator,
      mirrorFunctional, padRight, Category.assoc]
    erw [Category.id_comp, Category.id_comp]
    rfl
  rw [← h₁, he]
  erw [eval_copy, eqToHom_trans_assoc]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (eval_ofGenerator F G _))

end Ribbon

section Modular

variable {k : Type s} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ a : SimpleClass C, HasScalarEnd_o k a.rep] [DecidableEq (SimpleClass C)]

/-- The bundle of two simple colours in opposite directions has one vector if they agree and none
otherwise. -/
theorem finrank_pair (x y : SimpleClass C) : ∀ d : Bool,
    Module.finrank k (𝟙_ C ⟶ endsObject (fun X : C => X) [(x.rep, d), (y.rep, !d)]) =
      if x = y then 1 else 0 := by
  have hl : ∀ A B : C, Module.finrank k (A ⟶ B) = Module.finrank k ((Bᘁ : C) ⟶ (Aᘁ : C)) :=
    fun A B => (HomFinrank.finrank_hom_dual A (Aᘁ : C) B (Bᘁ : C)).symm
  have hxy : ∀ a b : SimpleClass C,
      Module.finrank k (b.rep ⟶ a.rep) = if a = b then 1 else 0 := by
    intro a b
    split_ifs with e
    · rw [e]; exact (isSplittingFamily_simpleRep k).finrank_end_eq_one b
    · have : Subsingleton (b.rep ⟶ a.rep) := ⟨fun f g => by
        rw [(isSplittingFamily_simpleRep k).eq_zero b a (Ne.symm e) f,
          (isSplittingFamily_simpleRep k).eq_zero b a (Ne.symm e) g]⟩
      exact Module.finrank_zero_of_subsingleton
  have key : ∀ a b : SimpleClass C,
      Module.finrank k (𝟙_ C ⟶ a.rep ⊗ (b.repᘁ : C)) = if a = b then 1 else 0 := by
    intro a b
    rw [HomFinrank.finrank_hom_unit_tensor a.rep (a.repᘁ : C) (b.repᘁ : C), ← hl, hxy]
  intro d
  cases d
  · change Module.finrank k (𝟙_ C ⟶ (x.repᘁ : C) ⊗ y.rep ⊗ 𝟙_ C) = _
    rw [HomFinrank.finrank_hom_congr (Iso.refl _)
      (whiskerLeftIso _ (ρ_ y.rep) ≪≫ β_ (x.repᘁ : C) y.rep), key]
    simp only [eq_comm]
  · change Module.finrank k (𝟙_ C ⟶ x.rep ⊗ (y.repᘁ : C) ⊗ 𝟙_ C) = _
    rw [HomFinrank.finrank_hom_congr (Iso.refl _) (whiskerLeftIso _ (ρ_ (y.repᘁ : C))), key]

/-- Two colours that differ have no vector on their bundle. -/
theorem finrank_pair_of_ne {x y : SimpleClass C} (h : x ≠ y) (d : Bool) :
    Module.finrank k (𝟙_ C ⟶ endsObject (fun X : C => X) [(x.rep, d), (y.rep, !d)]) = 0 := by
  rw [finrank_pair, if_neg h]

/-- One colour in opposite directions: the minimum is a basis, and the maximum divided by the
dimension is dual to it. -/
theorem exists_basis_pair.{n} (x : SimpleClass C) (d : Bool) :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∃ b : Module.Basis PUnit.{n + 1} k (𝟙_ C ⟶ endsObject (fun X : C => X) [(x.rep, d), (x.rep, !d)]),
      b .unit = pairVector (fun X : C => X) (x.rep, d) ∧
        traceDual b .unit = (qdim k x.rep)⁻¹ • pairFunctional (fun X : C => X) (x.rep, d) := by
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := simple_unit k (C := C)
  let I : C → C := fun X => X
  let c : 𝟙_ C ⟶ endsObject I [(x.rep, d), (x.rep, !d)] := pairVector I (x.rep, d)
  let u : endsObject I [(x.rep, d), (x.rep, !d)] ⟶ 𝟙_ C := pairFunctional I (x.rep, d)
  have hd : qdim k x.rep ≠ 0 := qdim_ne_zero (k := k) x.rep (id_nonzero _)
  have hce : endScalar k (c ≫ u) = qdim k x.rep :=
    congrArg (endScalar k) (pairVector_comp_pairFunctional I (x.rep, d))
  have hc0 : c ≠ 0 := fun h => hd (by rw [← hce, h, Limits.zero_comp, endScalar_eq_iff, zero_smul])
  have hrank := finrank_pair (k := k) x x d
  rw [if_pos rfl] at hrank
  let b : Module.Basis PUnit.{n + 1} k (𝟙_ C ⟶ endsObject I [(x.rep, d), (x.rep, !d)]) :=
    FiniteDimensional.basisSingleton PUnit.{n + 1} hrank c hc0
  have hb : b .unit = c := FiniteDimensional.basisSingleton_apply PUnit.{n + 1} hrank c hc0 .unit
  refine ⟨b, hb, ?_⟩
  have ht : traceScalar k (𝟙_ C) (c ≫ u) = qdim k x.rep := by
    rw [← hce]
    conv_lhs => rw [← endScalar_smul_id (k := k) (c ≫ u), map_smul,
      traceScalar_id, qdim_tensorUnit, smul_eq_mul, mul_one]
  refine ((sum_traceScalar_smul_dual b ((qdim k x.rep)⁻¹ • u)).symm.trans ?_).symm
  rw [Fintype.sum_unique]
  show traceScalar k (𝟙_ C) (b .unit ≫ _) • traceDual b .unit = _
  rw [hb, Linear.comp_smul, LinearMap.map_smul, ht, smul_eq_mul, inv_mul_cancel₀ hd, one_smul]

end Modular

end Canon.ShadowRow
