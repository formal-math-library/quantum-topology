/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.CliffordTwisting.Sanity
import Canon.KTheory.VirtualBundle
import Canon.Lemmas.KTheory.Monodromy
import Canon.Lemmas.KTheory.TwistingCancel

noncomputable section

open KTheory TensorProduct

namespace Bundle.VirtualBundle

variable {X : Type} [TopologicalSpace X]

/-- The rank of the fibres of a virtual bundle is locally constant. -/
theorem isLocallyConstant_rank (V : VirtualBundle X) : IsLocallyConstant fun x =>
    (Module.finrank ℝ (V.plus x) : ℤ) - Module.finrank ℝ (V.minus x) := by
  have key : ∀ {P : X → Type} [∀ x, AddCommGroup (P x)] [∀ x, Module ℝ (P x)] (A : LinearAtlas P)
      (x : X), ∀ᶠ y in nhds x, Module.finrank ℝ (P y) = Module.finrank ℝ (P x) := by
    intro P _ _ A x
    obtain ⟨c, hc⟩ := A.exists_mem_dom x
    filter_upwards [(A.isOpen_dom c).mem_nhds hc] with y hy
    rw [← (A.frame c y hy).finrank_eq, ← (A.frame c x hc).finrank_eq]
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
  filter_upwards [key V.plusAtlas x, key V.minusAtlas x] with y h₁ h₂
  rw [h₁, h₂]

/-- Over two points, a virtual bundle which is `ℝ` over one of them and `0` over the other. -/
def step : VirtualBundle Bool where
  plus b := Fin b.toNat → ℝ
  minus _ := Fin 0 → ℝ
  plusAtlas :=
    { Chart := Bool
      dom := fun c => {c}
      isOpen_dom := fun _ => isOpen_discrete _
      exists_mem_dom := fun b => ⟨b, rfl⟩
      rank := Bool.toNat
      frame := fun _ _ hb => LinearEquiv.funCongrLeft ℝ ℝ (finCongr (congrArg Bool.toNat hb))
      continuous_transition := fun _ _ _ => continuous_of_discreteTopology }
  minusAtlas := .trivial Bool 0

/-- The rank may change from one component to another. -/
theorem finrank_step (b : Bool) : Module.finrank ℝ (step.plus b) = b.toNat :=
  Module.finrank_fin_fun ℝ

/-- There are virtual bundles of any ranks, not only differences of bundles of one rank. -/
theorem exists_finrank_eq (X : Type) [TopologicalSpace X] (p n : ℕ) : ∃ V : VirtualBundle X,
    ∀ x, Module.finrank ℝ (V.plus x) = p ∧ Module.finrank ℝ (V.minus x) = n :=
  ⟨trivial X p n, fun _ => ⟨Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ⟩⟩

/-- The rank of a sum is the sum of the ranks. -/
theorem finrank_add (V W : VirtualBundle X) (x : X) :
    (Module.finrank ℝ ((V.add W).plus x) : ℤ) - Module.finrank ℝ ((V.add W).minus x) =
      (Module.finrank ℝ (V.plus x) - Module.finrank ℝ (V.minus x)) +
        (Module.finrank ℝ (W.plus x) - Module.finrank ℝ (W.minus x)) := by
  have key : ∀ {P N : X → Type} [∀ x, AddCommGroup (P x)] [∀ x, Module ℝ (P x)]
      [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)], LinearAtlas P → LinearAtlas N →
      Module.finrank ℝ (P x × N x) = Module.finrank ℝ (P x) + Module.finrank ℝ (N x) := by
    intro P N _ _ _ _ A B
    obtain ⟨c, hc⟩ := A.exists_mem_dom x
    obtain ⟨d, hd⟩ := B.exists_mem_dom x
    have := Module.Finite.equiv (A.frame c x hc)
    have := Module.Finite.equiv (B.frame d x hd)
    exact Module.finrank_prod
  have h₁ := key V.plusAtlas W.plusAtlas
  have h₂ := key V.minusAtlas W.minusAtlas
  change ((Module.finrank ℝ (V.plus x × W.plus x) : ℕ) : ℤ) -
    (Module.finrank ℝ (V.minus x × W.minus x) : ℕ) = _
  rw [h₁, h₂]
  push_cast
  ring

/-- The negative of the negative is the virtual bundle itself. -/
theorem negate_negate (V : VirtualBundle X) : V.negate.negate = V :=
  rfl

/-- A vector of `V₊ ⊕ V₋` as an element of the twisting `τ_V`. -/
def vector (V : VirtualBundle X) (hV : V.IsEuclidean) (x : X) (v : V.plus x × V.minus x) :
    ((V.DonovanKaroubi hV).fiber x).carrier :=
  CliffordAlgebra.ι ((LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ) (1 ⊗ₜ v)

/-- In orthonormal frames a vector `u + t` of `V₊ ⊕ V₋` squares to `|u|² - |t|²` in `τ_V`. -/
theorem vector_mul_self (V : VirtualBundle X) (hV : V.IsEuclidean) {c : V.plusAtlas.Chart}
    {d : V.minusAtlas.Chart} {x : X} (hc : x ∈ V.plusAtlas.dom c) (hd : x ∈ V.minusAtlas.dom d)
    (u : Fin (V.plusAtlas.rank c) → ℝ) (t : Fin (V.minusAtlas.rank d) → ℝ) :
    V.vector hV x (V.plusAtlas.frame c x hc u, V.minusAtlas.frame d x hd t) *
        V.vector hV x (V.plusAtlas.frame c x hc u, V.minusAtlas.frame d x hd t) =
      algebraMap ℂ _ ((∑ i, u i ^ 2 - ∑ i, t i ^ 2 : ℝ) : ℂ) := by
  refine (CliffordAlgebra.ι_sq_scalar _ _).trans (congrArg _ ?_)
  rw [QuadraticForm.baseChange_tmul]
  simp [LinearAtlas.virtualForm, hV.plus.fiberForm_frame, hV.minus.fiberForm_frame,
    LinearAtlas.sumSquares_apply, sub_eq_add_neg]

/-- The vectors are odd. -/
theorem vector_mem (V : VirtualBundle X) (hV : V.IsEuclidean) (x : X) (v : V.plus x × V.minus x) :
    V.vector hV x v ∈ ((V.DonovanKaroubi hV).fiber x).grading 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

/-- The algebras of the twisting have dimension `2 ^ (p + n)` for the ranks `p` of `V₊` and `n` of
`V₋`. -/
theorem finrank_fiber (V : VirtualBundle X) (hV : V.IsEuclidean) (x : X) :
    Module.finrank ℂ ((V.DonovanKaroubi hV).fiber x).carrier =
      2 ^ (Module.finrank ℝ (V.plus x) + Module.finrank ℝ (V.minus x)) :=
  V.finrank_fiber_eq_two_pow hV x

/-- The Whitney sum formula `τ_{V + W} = τ_V + τ_W`: over each point the twisting of `V + W` is the
graded tensor product of those of `V` and `W`, and a vector `v + w` goes to `v ⊗ 1 + 1 ⊗ w`. -/
theorem exists_add_equiv (V W : VirtualBundle X) (hV : V.IsEuclidean) (hW : W.IsEuclidean) (x : X) :
    ∃ e : (((V.add W).DonovanKaroubi (hV.add hW)).fiber x).carrier ≃ₐ[ℂ]
        (((V.DonovanKaroubi hV).fiber x).grading ᵍ⊗[ℂ] ((W.DonovanKaroubi hW).fiber x).grading),
      ∀ v w v' w', e ((V.add W).vector (hV.add hW) x ((v, w), (v', w'))) =
        V.vector hV x (v, v') ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ W.vector hW x (w, w') := by
  let M : ℂ ⊗[ℝ] ((V.plus x × W.plus x) × (V.minus x × W.minus x)) ≃ₗ[ℂ]
      (ℂ ⊗[ℝ] (V.plus x × V.minus x)) × (ℂ ⊗[ℝ] (W.plus x × W.minus x)) :=
    ((LinearEquiv.prodProdProdComm ℝ _ _ _ _).baseChange ℝ ℂ _ _).trans
      (TensorProduct.prodRight ℝ ℂ ℂ _ _)
  let Q := (LinearAtlas.virtualForm V.plusAtlas V.minusAtlas x).baseChange ℂ
  let Q' := (LinearAtlas.virtualForm W.plusAtlas W.minusAtlas x).baseChange ℂ
  have key : (Q.prod Q').comp M.toLinearMap =
      (LinearAtlas.virtualForm (V.add W).plusAtlas (V.add W).minusAtlas x).baseChange ℂ := by
    refine baseChange_ext fun ⟨⟨v, w⟩, ⟨v', w'⟩⟩ => ?_
    have h := LinearAtlas.fiberForm_sum_apply hV.plus hW.plus x v w
    have h' := LinearAtlas.fiberForm_sum_apply hV.minus hW.minus x v' w'
    change Q (1 ⊗ₜ (v, v')) + Q' (1 ⊗ₜ (w, w')) = _
    refine Eq.trans ?_ (QuadraticForm.baseChange_tmul _ _ _).symm
    refine Eq.trans ?_
      (congrArg (· • ((1 : ℂ) * 1)) (congrArg₂ (· + ·) h (congrArg Neg.neg h'))).symm
    simp only [Q, Q', QuadraticForm.baseChange_tmul, LinearAtlas.virtualForm,
      QuadraticMap.prod_apply, neg_apply]
    rw [← add_smul]
    congr 1
    ring
  let i : ((LinearAtlas.virtualForm (V.add W).plusAtlas (V.add W).minusAtlas x).baseChange
      ℂ).IsometryEquiv (Q.prod Q') := ⟨M, fun y => DFunLike.congr_fun key y⟩
  refine ⟨(CliffordAlgebra.equivOfIsometry i).trans (CliffordAlgebra.prodEquiv _ _),
    fun v w v' w' => ?_⟩
  change CliffordAlgebra.ofProd _ _ (CliffordAlgebra.map i.toIsometry (CliffordAlgebra.ι _ _)) = _
  rw [CliffordAlgebra.map_apply_ι]
  exact CliffordAlgebra.ofProd_ι_mk _ _ _ _

/-- The twistings of `V` and `-V` cancel: the twisting of `V - V` is trivial. -/
theorem isTwistingTrivial_sub_self (V : VirtualBundle X) (hV : V.IsEuclidean) :
    (V.add V.negate).IsTwistingTrivial (hV.add hV.negate) :=
  ⟨V.twistingTrivializationSubSelf hV⟩

/-- The twisting of a virtual bundle of odd rank is not trivial. -/
theorem even_finrank (V : VirtualBundle X) (hV : V.IsEuclidean) (h : V.IsTwistingTrivial hV)
    (x : X) : Even (Module.finrank ℝ (V.plus x) + Module.finrank ℝ (V.minus x)) := by
  obtain ⟨T⟩ := h
  have := Monodromy.finite_fibre T.bundle x
  have h₁ : 2 ^ (Module.finrank ℝ (V.plus x) + Module.finrank ℝ (V.minus x)) =
      Module.finrank ℂ (T.bundle.E x) * Module.finrank ℂ (T.bundle.E x) := by
    rw [← finrank_fiber V hV x, ← Module.finrank_linearMap]
    exact (T.fiberIso x).toLinearEquiv.finrank_eq
  have h₂ : Module.finrank ℂ (T.bundle.E x) ≠ 0 := fun h => by simp [h] at h₁
  have h₃ := congrArg (fun n => n.factorization 2) h₁
  simp only [Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_mul h₂ h₂,
    Finsupp.single_eq_same, Finsupp.add_apply] at h₃
  exact ⟨_, h₃⟩

/-- The trivial bundles are oriented for `K`-theory. -/
theorem nonempty_kOrientation_trivial (X : Type) [TopologicalSpace X] (p n : ℕ) :
    Nonempty ((trivial X p n).KOrientation (isEuclidean_trivial p n) p n) :=
  ⟨⟨(trivial X p n).twistingTrivializationSubSelf (isEuclidean_trivial p n),
    fun _ => Module.finrank_fin_fun ℝ, fun _ => Module.finrank_fin_fun ℝ⟩⟩

end Bundle.VirtualBundle

end
