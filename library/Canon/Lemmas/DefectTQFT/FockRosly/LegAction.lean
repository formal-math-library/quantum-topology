/-
The operators of a leg adjoined to a module with a half braiding.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegAlgebra

/-!
# Adjoining a leg

To a module `M` with a half braiding `P` a copy of the coend is adjoined for a new leg: on
`C ⊗ M` the entries act through the outer factor passing `M` by `P` and then by multiplication
on `C`; the operators on `M` act on the last factor.

## Main definitions

* `DefectTQFT.FockRosly.newOp`: the operators of the new leg.
* `DefectTQFT.FockRosly.oldOp`: the operators on the last factor.

## Main results

* `DefectTQFT.FockRosly.newOp_mul`, `newOp_trivial`, `isEntryNatural_newOp`
* `DefectTQFT.FockRosly.newOp_push`, `newOp_exchange`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

section Slots

variable {R : Type*} [CommSemiring R] {X X' Y C C' C'' M : Type*} [AddCommMonoid X] [Module R X]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid Y] [Module R Y] [AddCommMonoid C] [Module R C]
  [AddCommMonoid C'] [Module R C'] [AddCommMonoid C''] [Module R C''] [AddCommMonoid M]
  [Module R M]

/-- The product of two families of operators. -/
def mulMap (f : X →ₗ[R] Module.End R M) (g : X' →ₗ[R] Module.End R M) :
    X ⊗[R] X' →ₗ[R] Module.End R M :=
  TensorProduct.lift ((LinearMap.mul R (Module.End R M)).compl₁₂ f g)

/-- The value of a product of families on pure tensors. -/
theorem mulMap_tmul (f : X →ₗ[R] Module.End R M) (g : X' →ₗ[R] Module.End R M) (x : X) (x' : X') :
    mulMap f g (x ⊗ₜ[R] x') = f x * g x' :=
  rfl

/-- The action of a product of families is the composite of the actions. -/
theorem mulMap_apply (f : X →ₗ[R] Module.End R M) (g : X' →ₗ[R] Module.End R M) (u : X ⊗[R] X')
    (m : M) : mulMap f g u m =
      TensorProduct.lift f ((TensorProduct.lift g).lTensor X
        (TensorProduct.assoc R X X' M (u ⊗ₜ[R] m))) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_tmul, LinearMap.add_apply, ha, hb]
  | tmul x x' => simp [mulMap]

/-- A map of the outer slots passes a map of the middle two. -/
theorem past_comp_middle_pair (f : Module.End R (Y ⊗[R] M)) (T : X ⊗[R] C →ₗ[R] C')
    (z : Y ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    past C' f ((T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap).lTensor Y z) =
      (T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap).lTensor Y
        (past X (past C f) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          assoc_symm_tmul, LinearMap.rTensor_tmul, past_tmul]
        induction f (y ⊗ₜ[R] m) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul y' m' => simp

/-- A map of the first two slots passes a map of a middle and the last one. -/
theorem front_comp_middle_last (k : Module.End R (Y ⊗[R] C)) (a : X ⊗[R] M →ₗ[R] M)
    (z : Y ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    front M k ((a.lTensor C ∘ₗ (TensorProduct.leftComm R X C M).toLinearMap).lTensor Y z) =
      (a.lTensor C ∘ₗ (TensorProduct.leftComm R X C M).toLinearMap).lTensor Y
        (past X (front M k) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          leftComm_tmul, past_tmul, front_tmul]
        induction k (y ⊗ₜ[R] c) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
        | tmul y' c' => simp

/-- A bystander moves out of a map of the outer slots. -/
theorem past_past_leftComm (p : Module.End R (Y ⊗[R] M)) (z : Y ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    past C (past X p) ((TensorProduct.leftComm R X C M).toLinearMap.lTensor Y z) =
      (TensorProduct.leftComm R X C M).toLinearMap.lTensor Y (past X (past C p) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, leftComm_tmul, past_tmul]
        induction p (y ⊗ₜ[R] m) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
        | tmul y' m' => simp

/-- A bystander moves out of a map of the first two slots. -/
theorem past_front_leftComm (f : Module.End R (Y ⊗[R] X)) (z : Y ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    past C (front M f) ((TensorProduct.leftComm R X C M).toLinearMap.lTensor Y z) =
      (TensorProduct.leftComm R X C M).toLinearMap.lTensor Y (front (C ⊗[R] M) f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, leftComm_tmul, past_tmul,
          front_tmul]
        induction f (y ⊗ₜ[R] x) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
        | tmul y' x' => simp

/-- Operators on different factors commute. -/
theorem middle_last_comm (T : X ⊗[R] C →ₗ[R] C) (a : X' ⊗[R] M →ₗ[R] M)
    (z : X' ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    (a.lTensor C ∘ₗ (TensorProduct.leftComm R X' C M).toLinearMap)
        ((T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap).lTensor X' z) =
      (T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap)
        ((a.lTensor C ∘ₗ (TensorProduct.leftComm R X' C M).toLinearMap).lTensor X
          (TensorProduct.leftComm R X' X (C ⊗[R] M) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x' u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m => simp

/-- A rule for moving a map past the first two of three slots, on four. -/
theorem front_middle_pair {T : X ⊗[R] C →ₗ[R] C} {k : Module.End R (Y ⊗[R] C)}
    {f : Module.End R (Y ⊗[R] X)}
    (h : ∀ z, k (T.lTensor Y z) = T.lTensor Y (past X k (front C f z)))
    (z : Y ⊗[R] (X ⊗[R] (C ⊗[R] M))) :
    front M k ((T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap).lTensor Y z) =
      (T.rTensor M ∘ₗ (TensorProduct.assoc R X C M).symm.toLinearMap).lTensor Y
        (past X (front M k) (front (C ⊗[R] M) f z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m =>
        have e := h (y ⊗ₜ[R] (x ⊗ₜ[R] c))
        rw [LinearMap.lTensor_tmul, front_tmul] at e
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          assoc_symm_tmul, LinearMap.rTensor_tmul, front_tmul]
        rw [e]
        induction f (y ⊗ₜ[R] x) using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [add_tmul, map_add, ha, hb]
        | tmul y' x' =>
          simp only [assoc_tmul, past_tmul, front_tmul]
          induction k (y' ⊗ₜ[R] c) using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp only [add_tmul, tmul_add, map_add, ha, hb]
          | tmul y'' c' => simp

/-- A rule for composing two maps of the first two of three slots, on four. -/
theorem middle_pair_comp {T : X ⊗[R] C' →ₗ[R] C''} {T' : X' ⊗[R] C →ₗ[R] C'}
    {μ : X ⊗[R] X' →ₗ[R] Y} {T'' : Y ⊗[R] C →ₗ[R] C''}
    (h : ∀ x x' c, T (x ⊗ₜ[R] T' (x' ⊗ₜ[R] c)) = T'' (μ (x ⊗ₜ[R] x') ⊗ₜ[R] c))
    (z : X ⊗[R] (X' ⊗[R] (C ⊗[R] M))) :
    (T.rTensor M ∘ₗ (TensorProduct.assoc R X C' M).symm.toLinearMap)
        ((T'.rTensor M ∘ₗ (TensorProduct.assoc R X' C M).symm.toLinearMap).lTensor X z) =
      (T''.rTensor M ∘ₗ (TensorProduct.assoc R Y C M).symm.toLinearMap)
        (μ.rTensor (C ⊗[R] M) ((TensorProduct.assoc R X X' (C ⊗[R] M)).symm z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | tmul x' v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
      | tmul c m => simp [h]

end Slots

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]

/-- The action of the outer factor of a leg at a fixed inner one. -/
abbrev legAct (A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N) (b : Bool)
    (W : HadicWeightRep Λ B α) (i : (legInt b W).M) : (legExt b W).M ⊗[ℂ⟦X⟧] N →ₗ[ℂ⟦X⟧] N :=
  TensorProduct.lift (legOp A b W i)

/-- A map on entries from one of the outer and inner factors. -/
def legDesc : ∀ (b : Bool) (W : HadicWeightRep Λ B α),
    ((legExt b W).M →ₗ[ℂ⟦X⟧] (legInt b W).M →ₗ[ℂ⟦X⟧] N) → (EntryPair W →ₗ[ℂ⟦X⟧] N)
  | false, _, F => TensorProduct.lift F.flip
  | true, _, F => TensorProduct.lift F

/-- The value of `legDesc` on an entry. -/
theorem legDesc_legPair (b : Bool) {W : HadicWeightRep Λ B α}
    (F : (legExt b W).M →ₗ[ℂ⟦X⟧] (legInt b W).M →ₗ[ℂ⟦X⟧] N) (x : (legExt b W).M)
    (i : (legInt b W).M) : legDesc b W F (legPair b W x i) = F x i := by
  cases b <;> rfl

/-- Maps on entries are equal when they agree at all outer and inner factors. -/
theorem legPair_ext (b : Bool) {W : HadicWeightRep Λ B α} {f g : EntryPair W →ₗ[ℂ⟦X⟧] N}
    (h : ∀ x i, f (legPair b W x i) = g (legPair b W x i)) : f = g := by
  cases b
  · exact TensorProduct.ext' fun φ v => h v φ
  · exact TensorProduct.ext' fun φ v => h φ v

variable [BraidedCategory (HadicWeightRep Λ B α)]
  {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- A half braiding is trivial at the outer factor of the trivial representation. -/
theorem HalfBraiding.map_legExt_trivial (P : HalfBraiding Λ B α M) (b : Bool) :
    P.map (legExt b (trivial Λ B α)) = LinearMap.id := by
  cases b
  · exact P.map_trivial
  · refine TensorProduct.ext' fun (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) m => ?_
    have hφ : φ = LinearMap.lsmul ℂ⟦X⟧ ℂ⟦X⟧ (φ 1) := LinearMap.ext_ring (by simp)
    rw [hφ]
    refine (P.natural dualTrivialHom (φ 1 ⊗ₜ[ℂ⟦X⟧] m)).trans ?_
    rw [P.map_trivial]
    rfl

/-- Multiplication on the coend, with a bystander. -/
abbrev legTail (M : Type*) [AddCommGroup M] [Module ℂ⟦X⟧ M] (b : Bool)
    (W : HadicWeightRep Λ B α) (i : (legInt b W).M) :
    (legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) →ₗ[ℂ⟦X⟧]
      EntryCoend Λ B α ⊗[ℂ⟦X⟧] M :=
  (legAct (legMul b) b W i).rTensor M ∘ₗ
    (TensorProduct.assoc ℂ⟦X⟧ (legExt b W).M (EntryCoend Λ B α) M).symm.toLinearMap

/-- The action of a new leg at a fixed inner factor, linear in it. -/
def newActHom (b : Bool) (P : HalfBraiding Λ B α M) (W : HadicWeightRep Λ B α) :
    (legInt b W).M →ₗ[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) →ₗ[ℂ⟦X⟧]
      EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :=
  LinearMap.lcomp ℂ⟦X⟧ _ ((TensorProduct.assoc ℂ⟦X⟧ (legExt b W).M (EntryCoend Λ B α) M).symm.toLinearMap
      ∘ₗ past (EntryCoend Λ B α) (P.map (legExt b W))) ∘ₗ
    LinearMap.rTensorHom M ∘ₗ
      TensorProduct.uncurry (RingHom.id ℂ⟦X⟧) (legExt b W).M (EntryCoend Λ B α) (EntryCoend Λ B α) ∘ₗ
        LinearMap.llcomp ℂ⟦X⟧ (legExt b W).M (EntryPair W)
          (Module.End ℂ⟦X⟧ (EntryCoend Λ B α)) (legMul b W) ∘ₗ (legPair b W).flip

/-- **The operators of a new leg.** -/
def newOp (b : Bool) (P : HalfBraiding Λ B α M) (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :=
  legDesc b W ((TensorProduct.lcurry (RingHom.id ℂ⟦X⟧) (legExt b W).M
    (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) ∘ₗ newActHom b P W).flip)

/-- The value of the operators of a new leg: pass by the half braiding, then multiply. -/
theorem newOp_legPair (b : Bool) (P : HalfBraiding Λ B α M) {W : HadicWeightRep Λ B α}
    (x : (legExt b W).M) (i : (legInt b W).M) (u : EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :
    newOp b P W (legPair b W x i) u =
      legTail M b W i (past (EntryCoend Λ B α) (P.map (legExt b W)) (x ⊗ₜ[ℂ⟦X⟧] u)) := by
  rw [newOp, legDesc_legPair]
  rfl

/-- The action of a new leg at a fixed inner factor. -/
theorem legAct_newOp (b : Bool) (P : HalfBraiding Λ B α M) {W : HadicWeightRep Λ B α}
    (i : (legInt b W).M) :
    legAct (newOp b P) b W i =
      legTail M b W i ∘ₗ past (EntryCoend Λ B α) (P.map (legExt b W)) :=
  TensorProduct.ext' fun x u => newOp_legPair b P x i u

/-- The operators on the last factor. -/
def oldOp (A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M)
    (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :=
  LinearMap.lTensorHom (EntryCoend Λ B α) ∘ₗ A W

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The action of the last factor at a fixed inner factor. -/
theorem legAct_oldOp (A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M)
    (b : Bool) {W : HadicWeightRep Λ B α} (i : (legInt b W).M) :
    legAct (oldOp A) b W i = (legAct A b W i).lTensor (EntryCoend Λ B α) ∘ₗ
      (TensorProduct.leftComm ℂ⟦X⟧ (legExt b W).M (EntryCoend Λ B α) M).toLinearMap :=
  TensorProduct.ext' fun x u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
    | tmul c m => rfl

/-- The operators of a new leg are natural. -/
theorem isEntryNatural_newOp (b : Bool) (P : HalfBraiding Λ B α M) :
    IsEntryNatural (newOp b P) := by
  intro W W' g φ v
  refine LinearMap.ext fun u => ?_
  cases b
  · refine (newOp_legPair false P (W := W) v (LinearMap.dualMap g.hom φ) u).trans
      (Eq.trans ?_ (newOp_legPair false P (W := W') (g.hom v) φ u).symm)
    have hp : past (EntryCoend Λ B α) (P.map W') (g.hom v ⊗ₜ[ℂ⟦X⟧] u) =
        g.hom.rTensor _ (past (EntryCoend Λ B α) (P.map W) (v ⊗ₜ[ℂ⟦X⟧] u)) :=
      P.onLast.natural g (v ⊗ₜ[ℂ⟦X⟧] u)
    refine Eq.trans ?_ (congrArg (legTail M false W' φ) hp).symm
    refine LinearMap.congr_fun (f := legTail M false W (LinearMap.dualMap g.hom φ))
      (g := legTail M false W' φ ∘ₗ g.hom.rTensor _) (TensorProduct.ext' fun (x : W.M) u => ?_) _
    refine LinearMap.congr_fun
      (f := legTail M false W (LinearMap.dualMap g.hom φ) ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ x)
      (g := legTail M false W' φ ∘ₗ g.hom.rTensor _ ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ x)
      (TensorProduct.ext' fun c m => ?_) u
    exact congrArg (fun t => t ⊗ₜ[ℂ⟦X⟧] m)
        (LinearMap.congr_fun (isEntryNatural_legMul false W W' g φ x) c)
  · refine (newOp_legPair true P (W := W) (LinearMap.dualMap g.hom φ) v u).trans
      (Eq.trans ?_ (newOp_legPair true P (W := W') φ (g.hom v) u).symm)
    have hp : past (EntryCoend Λ B α) (P.map (dual W)) (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] u) =
        (dualHom g).hom.rTensor _ (past (EntryCoend Λ B α) (P.map (dual W')) (φ ⊗ₜ[ℂ⟦X⟧] u)) :=
      P.onLast.natural (dualHom g) (φ ⊗ₜ[ℂ⟦X⟧] u)
    refine (congrArg (legTail M true W v) hp).trans ?_
    refine LinearMap.congr_fun (f := legTail M true W v ∘ₗ (dualHom g).hom.rTensor _)
      (g := legTail M true W' (g.hom v)) (TensorProduct.ext' fun (x : (dual W').M) u => ?_) _
    refine LinearMap.congr_fun
      (f := legTail M true W v ∘ₗ (dualHom g).hom.rTensor _ ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ x)
      (g := legTail M true W' (g.hom v) ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ x)
      (TensorProduct.ext' fun c m => ?_) u
    exact congrArg (fun t => t ⊗ₜ[ℂ⟦X⟧] m)
      (LinearMap.congr_fun (isEntryNatural_legMul true W W' g x v) c)

/-- The entries of the trivial representation act at a new leg by their values. -/
theorem newOp_trivial (b : Bool) (P : HalfBraiding Λ B α M) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧)
    (v : ℂ⟦X⟧) : newOp b P (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = φ v • LinearMap.id := by
  obtain ⟨x, i, hxi⟩ : ∃ x i, legPair b (trivial Λ B α) x i = φ ⊗ₜ[ℂ⟦X⟧] v := by
    cases b
    · exact ⟨v, φ, rfl⟩
    · exact ⟨φ, v, rfl⟩
  refine LinearMap.ext fun u => ?_
  refine (congrArg (fun z => newOp b P _ z u) hxi.symm).trans ((newOp_legPair b P x i u).trans ?_)
  have hP : past (EntryCoend Λ B α) (P.map (legExt b (trivial Λ B α))) = LinearMap.id := by
    rw [P.map_legExt_trivial, past_id]
  rw [hP, LinearMap.id_apply]
  have hT := legMul_trivial (Λ := Λ) (B := B) (α := α) b φ v
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [tmul_add, map_add, ha, hc, LinearMap.smul_apply]
  | tmul c m =>
    have e : legMul b (trivial Λ B α) (legPair b (trivial Λ B α) x i) c = φ v • c :=
      LinearMap.congr_fun ((congrArg (legMul b _) hxi).trans hT) c
    change (legMul b (trivial Λ B α) (legPair b (trivial Λ B α) x i) c) ⊗ₜ[ℂ⟦X⟧] m = _
    rw [e, LinearMap.smul_apply, LinearMap.id_apply, smul_tmul']

variable (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hβ

/-- **The operators of a new leg are multiplicative.** -/
theorem newOp_mul (b : Bool) (P : HalfBraiding Λ B α M) {W W' : HadicWeightRep Λ B α}
    (z : EntryPair W) (z' : EntryPair W') :
    newOp b P W z * newOp b P W' z' = newOp b P (W ⊗ W') (pairMul b W W' (z ⊗ₜ[ℂ⟦X⟧] z')) := by
  suffices h : ∀ x i x' i', newOp b P W (legPair b W x i) * newOp b P W' (legPair b W' x' i') =
      newOp b P (W ⊗ W') (pairMul b W W' (legPair b W x i ⊗ₜ[ℂ⟦X⟧] legPair b W' x' i')) by
    have h2 : ∀ x i z', newOp b P W (legPair b W x i) * newOp b P W' z' =
        newOp b P (W ⊗ W') (pairMul b W W' (legPair b W x i ⊗ₜ[ℂ⟦X⟧] z')) := fun x i z' =>
      LinearMap.congr_fun (legPair_ext b (f := LinearMap.mulLeft ℂ⟦X⟧ _ ∘ₗ newOp b P W')
        (g := newOp b P (W ⊗ W') ∘ₗ pairMul b W W' ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ _) (h x i)) z'
    exact LinearMap.congr_fun (legPair_ext b (f := LinearMap.mulRight ℂ⟦X⟧ _ ∘ₗ newOp b P W)
      (g := newOp b P (W ⊗ W') ∘ₗ pairMul b W W' ∘ₗ (TensorProduct.mk ℂ⟦X⟧ _ _).flip z')
      fun x i => h2 x i z') z
  intro x i x' i'
  refine LinearMap.ext fun u => ?_
  rw [Module.End.mul_apply, pairMul_legPair, newOp_legPair, newOp_legPair, newOp_legPair]
  -- move the first half braiding past the second multiplication
  have h1 := past_comp_middle_pair (P.map (legExt b W)) (legAct (legMul b) b W' i')
    (x ⊗ₜ[ℂ⟦X⟧] past (EntryCoend Λ B α) (P.map (legExt b W')) (x' ⊗ₜ[ℂ⟦X⟧] u))
  refine (congrArg (legTail M b W i) h1).trans ?_
  refine (middle_pair_comp (μ := (legExtMerge b W W').hom)
    (T'' := legAct (legMul b) b (W ⊗ W') (legIntMerge b W W' (i ⊗ₜ[ℂ⟦X⟧] i'))) (fun x x' c => ?_)
      _).trans (congrArg _ ?_)
  · have e := LinearMap.congr_fun (legMul_mul hβ b (legPair b W x i) (legPair b W' x' i')) c
    rw [pairMul_legPair] at e
    exact e
  · exact ((P.onLast (C := EntryCoend Λ B α)).natural (legExtMerge b W W')
      ((x ⊗ₜ[ℂ⟦X⟧] x') ⊗ₜ[ℂ⟦X⟧] u)).trans (congrArg _
        ((P.onLast (C := EntryCoend Λ B α)).tensor (legExt b W) (legExt b W')
          (x ⊗ₜ[ℂ⟦X⟧] (x' ⊗ₜ[ℂ⟦X⟧] u)))) |>.symm

omit hβ in
/-- Moving a factor that passes only `M` past a new leg costs nothing. -/
theorem newOp_push_last (b : Bool) {P Q : HalfBraiding Λ B α M}
    (h : HalfBraiding.Independent Q P) {W : HadicWeightRep Λ B α} (i : (legInt b W).M)
    (Y : HadicWeightRep Λ B α)
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M))) :
    (Q.onLast (C := EntryCoend Λ B α)).map Y ((legAct (newOp b P) b W i).lTensor Y.M z) =
      (legAct (newOp b P) b W i).lTensor Y.M
        (past (legExt b W).M ((Q.onLast (C := EntryCoend Λ B α)).map Y) z) := by
  rw [legAct_newOp, LinearMap.lTensor_comp]
  simp only [LinearMap.comp_apply]
  refine (past_comp_middle_pair (Q.map Y) (legAct (legMul b) b W i) _).trans (congrArg _ ?_)
  exact h.onLast Y (legExt b W) z

/-- **Moving a factor past a new leg costs one crossing.** -/
theorem newOp_push (b : Bool) (P : HalfBraiding Λ B α M) {W : HadicWeightRep Λ B α}
    (i : (legInt b W).M) (Y : HadicWeightRep Λ B α)
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M))) :
    (((legBraiding hβ b).onFirst).comp P.onLast
        (HalfBraiding.independent_onFirst_onLast _ P).symm).map Y
          ((legAct (newOp b P) b W i).lTensor Y.M z) =
      (legAct (newOp b P) b W i).lTensor Y.M (past (legExt b W).M
        ((((legBraiding hβ b).onFirst).comp P.onLast
          (HalfBraiding.independent_onFirst_onLast _ P).symm).map Y)
            (front (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) (crossInv (legExt b W) Y) z)) := by
  rw [legAct_newOp, LinearMap.lTensor_comp]
  simp only [HalfBraiding.comp, LinearMap.comp_apply, ← past_comp_past]
  refine (congrArg ((legBraiding hβ b).onFirst.map Y)
    (past_comp_middle_pair (P.map Y) (legAct (legMul b) b W i) _)).trans ?_
  refine (front_middle_pair (legMul_push hβ b i Y) _).trans (congrArg _ ?_)
  have hYB := (P.onLast (C := EntryCoend Λ B α)).yangBaxter (legExt b W) Y z
  refine Eq.trans (congrArg _ hYB.symm) ?_
  exact (HalfBraiding.independent_onFirst_onLast (legBraiding hβ b) P) Y (legExt b W) _

omit [BraidedCategory (HadicWeightRep Λ B α)] hβ in
/-- A push rule on the last factor gives one on `C ⊗ M`. -/
theorem oldOp_push {Q : HalfBraiding Λ B α M}
    {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M} {b : Bool}
    {W Y : HadicWeightRep Λ B α} {i : (legInt b W).M}
    {f : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] (legExt b W).M)}
    (h : ∀ z, Q.map Y ((legAct A b W i).lTensor Y.M z) =
      (legAct A b W i).lTensor Y.M (past (legExt b W).M (Q.map Y) (front M f z)))
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M))) :
    (Q.onLast (C := EntryCoend Λ B α)).map Y ((legAct (oldOp A) b W i).lTensor Y.M z) =
      (legAct (oldOp A) b W i).lTensor Y.M (past (legExt b W).M
        ((Q.onLast (C := EntryCoend Λ B α)).map Y) (front (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) f z)) := by
  rw [legAct_oldOp, LinearMap.lTensor_comp]
  simp only [LinearMap.comp_apply, ← past_lTensor]
  have h' : Q.map Y ∘ₗ (legAct A b W i).lTensor Y.M =
      (legAct A b W i).lTensor Y.M ∘ₗ past (legExt b W).M (Q.map Y) ∘ₗ front M f :=
    LinearMap.ext h
  refine (LinearMap.congr_fun (past_comp_past (Q.map Y) ((legAct A b W i).lTensor Y.M)) _).trans ?_
  rw [h', ← past_comp_past, LinearMap.comp_apply, ← past_comp_past, LinearMap.comp_apply,
    past_front_leftComm]
  exact congrArg _ (past_past_leftComm _ _)

/-- The half braiding of the new factor passes the operators on the last one. -/
theorem oldOp_push_first (b' : Bool)
    (A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M) {b : Bool}
    {W : HadicWeightRep Λ B α} (i : (legInt b W).M) (Y : HadicWeightRep Λ B α)
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M))) :
    ((legBraiding hβ b').onFirst (M := M)).map Y ((legAct (oldOp A) b W i).lTensor Y.M z) =
      (legAct (oldOp A) b W i).lTensor Y.M
        (past (legExt b W).M (((legBraiding hβ b').onFirst (M := M)).map Y) z) := by
  rw [legAct_oldOp]
  exact front_comp_middle_last _ _ z

omit hβ in
/-- The operators of a new leg and those of an old one, for a given way past the old one. -/
theorem newOp_exchange (b : Bool) (P : HalfBraiding Λ B α M)
    {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M} {b' : Bool}
    {W W' : HadicWeightRep Λ B α} (i : (legInt b W).M) (i' : (legInt b' W').M)
    {f : Module.End ℂ⟦X⟧ ((legExt b W).M ⊗[ℂ⟦X⟧] (legExt b' W').M)}
    (h : ∀ z, P.map (legExt b W) ((legAct A b' W' i').lTensor (legExt b W).M z) =
      (legAct A b' W' i').lTensor (legExt b W).M
        (past (legExt b' W').M (P.map (legExt b W)) (front M f z)))
    (u : (legExt b W).M ⊗[ℂ⟦X⟧] (legExt b' W').M) :
    mulMap (legOp (newOp b P) b W i) (legOp (oldOp A) b' W' i') u =
      mulMap (legOp (oldOp A) b' W' i') (legOp (newOp b P) b W i)
        (TensorProduct.comm ℂ⟦X⟧ _ _ (f u)) := by
  refine LinearMap.ext fun m => ?_
  rw [mulMap_apply, mulMap_apply]
  change legAct (newOp b P) b W i ((legAct (oldOp A) b' W' i').lTensor _ _) =
    legAct (oldOp A) b' W' i' ((legAct (newOp b P) b W i).lTensor _ _)
  rw [legAct_newOp, LinearMap.comp_apply]
  refine (congrArg (legTail M b W i) (oldOp_push h _)).trans ?_
  rw [legAct_oldOp]
  -- the two sides differ by the order of operators on different factors
  have hmid := middle_last_comm (legAct (legMul b) b W i) (legAct A b' W' i')
    ((past (EntryCoend Λ B α) (P.map (legExt b W))).lTensor (legExt b' W').M
      (TensorProduct.assoc ℂ⟦X⟧ (legExt b' W').M (legExt b W).M (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M)
        (TensorProduct.comm ℂ⟦X⟧ _ _ (f u) ⊗ₜ[ℂ⟦X⟧] m)))
  refine Eq.trans ?_ (hmid.symm.trans (congrArg _ (LinearMap.lTensor_comp_apply (legExt b' W').M
    (legTail M b W i) (past (EntryCoend Λ B α) (P.map (legExt b W))) _).symm))
  refine congrArg _ (congrArg _ ?_)
  rw [HalfBraiding.leftComm_lTensor]
  refine congrArg _ ?_
  rw [front, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul]
  induction f u using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [add_tmul, map_add, ha, hc]
  | tmul x x' => simp

end DefectTQFT.FockRosly
