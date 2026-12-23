/-
The product and the half braiding of the coend of entries at a source or target leg.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.DualMerge
import Canon.Lemmas.DefectTQFT.FockRosly.EntryCoend

/-!
# The algebra of one leg

A leg is at the source (`false`) or at the target (`true`) of an edge: its outer representation is
`W`, resp. `dual W`, and the other factor of the entries is inner. For each kind the coend of
entries is acted on by the entries, from the left, and has the half braiding that crosses the
outer factor; moving past the action costs one crossing.

## Main definitions

* `DefectTQFT.FockRosly.legMul`: the action of the entries on the coend.
* `DefectTQFT.FockRosly.legBraiding`: the half braiding of the coend.

## Main results

* `DefectTQFT.FockRosly.legMul_mul`, `legMul_trivial`, `legMul_push`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace DefectTQFT.FockRosly

/-- A map of the last factor is a map of the outer slots, on three slots. -/
theorem past_lTensor {R Y C M M' : Type*} [CommSemiring R] [AddCommMonoid Y] [Module R Y]
    [AddCommMonoid C] [Module R C] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    (g : M →ₗ[R] M') : past C (g.lTensor Y) = (g.lTensor C).lTensor Y := by
  refine TensorProduct.ext' fun y u => ?_
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
  | tmul c m => simp [past_tmul]

section Slots

variable {R Y D D' D'' X X' N : Type*} [CommSemiring R] [AddCommMonoid Y] [Module R Y]
  [AddCommMonoid D] [Module R D] [AddCommMonoid D'] [Module R D'] [AddCommMonoid D'']
  [Module R D''] [AddCommMonoid X] [Module R X] [AddCommMonoid X'] [Module R X'] [AddCommMonoid N]
  [Module R N]

/-- Two maps that a factor passes one after the other, with a bystander in the middle. -/
private theorem pass_bystander (a : Module.End R (Y ⊗[R] X)) (a' : Module.End R (Y ⊗[R] X'))
    (g : D' →ₗ[R] D) (m : X ⊗[R] (D' ⊗[R] X') →ₗ[R] D ⊗[R] (X ⊗[R] X'))
    (hm : ∀ x ψ w, m (x ⊗ₜ[R] (ψ ⊗ₜ[R] w)) = g ψ ⊗ₜ[R] (x ⊗ₜ[R] w)) (y : Y) (x : X) (ψ : D')
    (w : X') :
    TensorProduct.leftComm R D Y (X ⊗[R] X')
        (g ψ ⊗ₜ[R] past X a' (front X' a (y ⊗ₜ[R] (x ⊗ₜ[R] w)))) =
      m.lTensor Y (past X (past D' a') (front (D' ⊗[R] X') a
        (y ⊗ₜ[R] (x ⊗ₜ[R] (ψ ⊗ₜ[R] w))))) := by
  rw [front_tmul, front_tmul]
  induction a (y ⊗ₜ[R] x) using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, tmul_zero, map_zero]
  | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
  | tmul y₁ x₁ =>
    simp only [assoc_tmul, past_tmul]
    induction a' (y₁ ⊗ₜ[R] w) using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
    | tmul y₂ w₂ => simp [hm]

/-- Two maps that a factor passes one after the other, with the two factors merged by `f`. -/
private theorem pass_merge (a : Module.End R (Y ⊗[R] D)) (a' : Module.End R (Y ⊗[R] D'))
    (f : D ⊗[R] D' →ₗ[R] D'') (h : X' →ₗ[R] N) (m : D ⊗[R] (D' ⊗[R] X') →ₗ[R] D'' ⊗[R] N)
    (hm : ∀ φ ψ w, m (φ ⊗ₜ[R] (ψ ⊗ₜ[R] w)) = f (φ ⊗ₜ[R] ψ) ⊗ₜ[R] h w) (y : Y) (φ : D) (ψ : D')
    (w : X') :
    TensorProduct.assoc R Y D'' N
        (f.lTensor Y (past D a' (front D' a (y ⊗ₜ[R] (φ ⊗ₜ[R] ψ)))) ⊗ₜ[R] h w) =
      m.lTensor Y (past D (front X' a') (front (D' ⊗[R] X') a
        (y ⊗ₜ[R] (φ ⊗ₜ[R] (ψ ⊗ₜ[R] w))))) := by
  rw [front_tmul, front_tmul]
  induction a (y ⊗ₜ[R] φ) using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero]
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
  | tmul y₁ x₁ =>
    simp only [assoc_tmul, past_tmul, front_tmul]
    induction a' (y₁ ⊗ₜ[R] ψ) using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, tmul_zero, map_zero]
    | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
    | tmul y₂ ψ₂ => simp [hm]

end Slots

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The outer representation of a leg: the dual at a target. -/
def legExt : Bool → HadicWeightRep Λ B α → HadicWeightRep Λ B α
  | false, W => W
  | true, W => dual W

/-- The inner factor of a leg. -/
def legInt : Bool → HadicWeightRep Λ B α → HadicWeightRep Λ B α
  | false, W => dual W
  | true, W => W

/-- The entry with given outer and inner factors. -/
def legPair : ∀ (b : Bool) (W : HadicWeightRep Λ B α),
    (legExt b W).M →ₗ[ℂ⟦X⟧] (legInt b W).M →ₗ[ℂ⟦X⟧] EntryPair W
  | false, W => (TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M).flip
  | true, W => TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M

/-- An operator given on the entries, at a fixed inner factor, as a function of the outer one. -/
def legOp {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
    (A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N) (b : Bool)
    (W : HadicWeightRep Λ B α) (i : (legInt b W).M) :
    (legExt b W).M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N :=
  A W ∘ₗ (legPair b W).flip i

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The merge of the outer factors of two legs. -/
def legExtMerge : ∀ (b : Bool) (W W' : HadicWeightRep Λ B α),
    legExt b W ⊗ legExt b W' ⟶ legExt b (W ⊗ W')
  | false, W, W' => 𝟙 (W ⊗ W')
  | true, W, W' => formMergeHom W W'

/-- The merge of the inner factors of two legs. -/
def legIntMerge : ∀ (b : Bool) (W W' : HadicWeightRep Λ B α),
    (legInt b W).M ⊗[ℂ⟦X⟧] (legInt b W').M →ₗ[ℂ⟦X⟧] (legInt b (W ⊗ W')).M
  | false, W, W' => formMerge W W' false
  | true, _, _ => LinearMap.id

/-- The product of two entries at a leg. -/
def pairMul (b : Bool) (W W' : HadicWeightRep Λ B α) :
    EntryPair W ⊗[ℂ⟦X⟧] EntryPair W' →ₗ[ℂ⟦X⟧] EntryPair (W ⊗ W') :=
  TensorProduct.map (formMerge W W' b) LinearMap.id ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M
      (Module.Dual ℂ⟦X⟧ W'.M) W'.M).toLinearMap

/-- The product of two entries on pure tensors. -/
theorem pairMul_tmul (b : Bool) {W W' : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    pairMul b W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
      formMerge W W' b (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w) :=
  rfl

/-- The product of entries is the entry of the merged factors. -/
theorem pairMul_legPair (b : Bool) {W W' : HadicWeightRep Λ B α} (x : (legExt b W).M)
    (i : (legInt b W).M) (x' : (legExt b W').M) (i' : (legInt b W').M) :
    pairMul b W W' (legPair b W x i ⊗ₜ[ℂ⟦X⟧] legPair b W' x' i') =
      legPair b (W ⊗ W') ((legExtMerge b W W').hom (x ⊗ₜ[ℂ⟦X⟧] x'))
        (legIntMerge b W W' (i ⊗ₜ[ℂ⟦X⟧] i')) := by
  cases b <;> rfl

/-- The products of entries are natural in both factors. -/
theorem incl_pairMul_natural (b : Bool) {W W' V V' : HadicWeightRep Λ B α} (g : W ⟶ V)
    (g' : W' ⟶ V') (φ : Module.Dual ℂ⟦X⟧ V.M) (v : W.M) (ψ : Module.Dual ℂ⟦X⟧ V'.M) (w : W'.M) :
    EntryCoend.incl (W ⊗ W') (pairMul b W W'
        ((LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧]
          (LinearMap.dualMap g'.hom ψ ⊗ₜ[ℂ⟦X⟧] w))) =
      EntryCoend.incl (V ⊗ V') (pairMul b V V'
        ((φ ⊗ₜ[ℂ⟦X⟧] g.hom v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] g'.hom w))) := by
  rw [pairMul_tmul, pairMul_tmul, ← TensorProduct.map_tmul, formMerge_natural b g g']
  exact EntryCoend.isEntryNatural_incl (W ⊗ W') (V ⊗ V') (g ⊗ₘ g') _ (v ⊗ₜ[ℂ⟦X⟧] w)

variable (Λ B α) in
/-- The products with an entry of `W`, as families on the entries of the other representation. -/
def mulFamily (b : Bool) (W : HadicWeightRep Λ B α) (W' : HadicWeightRep Λ B α) :
    EntryPair W' →ₗ[ℂ⟦X⟧] EntryPair W →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  (TensorProduct.curry (EntryCoend.incl (W ⊗ W') ∘ₗ pairMul b W W')).flip

/-- **The action of the entries on the coend at a leg.** -/
def legMul (b : Bool) (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α) :=
  (EntryCoend.desc (mulFamily Λ B α b W)).flip

/-- The action on an entry is the product. -/
theorem legMul_incl (b : Bool) {W W' : HadicWeightRep Λ B α} (z : EntryPair W)
    (z' : EntryPair W') :
    legMul b W z (EntryCoend.incl W' z') =
      EntryCoend.incl (W ⊗ W') (pairMul b W W' (z ⊗ₜ[ℂ⟦X⟧] z')) :=
  LinearMap.congr_fun (EntryCoend.desc_incl (Φ := mulFamily Λ B α b W) (fun U U' g φ v =>
    LinearMap.ext fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | tmul ψ w => exact incl_pairMul_natural b (𝟙 W) g ψ w φ v) z') z

/-- The action is natural in the representation. -/
theorem isEntryNatural_legMul (b : Bool) : IsEntryNatural (legMul (Λ := Λ) (B := B) (α := α) b) :=
  fun W W' g φ v => EntryCoend.hom_ext fun U ψ w => by
    rw [legMul_incl, legMul_incl]
    exact incl_pairMul_natural b g (𝟙 U) φ v ψ w

/-- A form on the trivial representation, as the image of a scalar. -/
def dualTrivialHom : trivial Λ B α ⟶ dual (trivial Λ B α) where
  hom := LinearMap.lsmul ℂ⟦X⟧ ℂ⟦X⟧
  comm_H x := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) • s = -(r • (0 : ℂ⟦X⟧))
    simp
  comm_E i := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) • s = -(r • (0 : ℂ⟦X⟧))
    simp
  comm_F i := LinearMap.ext fun (r : ℂ⟦X⟧) => LinearMap.ext fun (s : ℂ⟦X⟧) => by
    change (0 : ℂ⟦X⟧) • s = -(r • (0 : ℂ⟦X⟧))
    simp

/-- A form of the trivial representation merges as a product. -/
private theorem formMerge_trivial (b : Bool) {W' : HadicWeightRep Λ B α}
    (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (ψ : Module.Dual ℂ⟦X⟧ W'.M) :
    formMerge (trivial Λ B α) W' b (φ ⊗ₜ[ℂ⟦X⟧] ψ) =
      TensorProduct.dualDistrib ℂ⟦X⟧ ℂ⟦X⟧ W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) := by
  cases b
  · rfl
  · refine congrArg (TensorProduct.dualDistrib ℂ⟦X⟧ ℂ⟦X⟧ W'.M) ?_
    have hφ : φ = LinearMap.lsmul ℂ⟦X⟧ ℂ⟦X⟧ (φ 1) := LinearMap.ext_ring (by simp)
    rw [hφ]
    exact (crossInv_natural (𝟙 (dual W')) dualTrivialHom (φ 1 ⊗ₜ[ℂ⟦X⟧] ψ)).trans
      (congrArg _ (LinearMap.congr_fun (crossInv_trivial (dual W')) _))

/-- **The entries of the trivial representation act by their values.** -/
theorem legMul_trivial (b : Bool) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : ℂ⟦X⟧) :
    legMul b (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = φ v • LinearMap.id := by
  refine EntryCoend.hom_ext fun W' ψ w => ?_
  have hg : TensorProduct.dualDistrib ℂ⟦X⟧ ℂ⟦X⟧ W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) =
      LinearMap.dualMap (TensorProduct.lid ℂ⟦X⟧ W'.M).toLinearMap (φ 1 • ψ) :=
    TensorProduct.ext' fun r x => by
      have hr : φ r = r * φ 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      simp only [dualDistrib_apply, LinearMap.dualMap_apply, LinearEquiv.coe_coe, lid_tmul,
        LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [hr]
      ring
  rw [legMul_incl]
  refine (congrArg (fun Φ => EntryCoend.incl (trivial Λ B α ⊗ W') (Φ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)))
    ((formMerge_trivial b φ ψ).trans hg)).trans ?_
  refine (EntryCoend.isEntryNatural_incl _ _ (λ_ W').hom (φ 1 • ψ) (v ⊗ₜ[ℂ⟦X⟧] w)).trans ?_
  change EntryCoend.incl W' ((φ 1 • ψ) ⊗ₜ[ℂ⟦X⟧] (v • w)) = φ v • EntryCoend.incl W' (ψ ⊗ₜ[ℂ⟦X⟧] w)
  rw [← smul_tmul', tmul_smul, smul_smul, map_smul]
  congr 1
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hβ

/-- **The action is multiplicative.** -/
theorem legMul_mul (b : Bool) {W W' : HadicWeightRep Λ B α} (z : EntryPair W) (z' : EntryPair W') :
    legMul b W z * legMul b W' z' = legMul b (W ⊗ W') (pairMul b W W' (z ⊗ₜ[ℂ⟦X⟧] z')) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, add_mul, add_tmul, ha, hc]
  | tmul φ v =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, mul_add, tmul_add, ha, hc]
    | tmul φ' v' =>
      refine EntryCoend.hom_ext fun W'' φ'' v'' => ?_
      rw [Module.End.mul_apply, legMul_incl]
      refine (legMul_incl b _ _).trans (Eq.trans ?_ (legMul_incl b _ _).symm)
      refine Eq.trans ?_ ((congrArg (fun Φ => EntryCoend.incl ((W ⊗ W') ⊗ W'')
        (Φ ⊗ₜ[ℂ⟦X⟧] ((v ⊗ₜ[ℂ⟦X⟧] v') ⊗ₜ[ℂ⟦X⟧] v'')))
          (formMerge_assoc hβ b W W' W'' (φ ⊗ₜ[ℂ⟦X⟧] (φ' ⊗ₜ[ℂ⟦X⟧] φ'')))).trans rfl)
      exact (EntryCoend.isEntryNatural_incl _ _ (α_ W W' W'').hom
        (formMerge W (W' ⊗ W'') b (φ ⊗ₜ[ℂ⟦X⟧] formMerge W' W'' b (φ' ⊗ₜ[ℂ⟦X⟧] φ'')))
        ((v ⊗ₜ[ℂ⟦X⟧] v') ⊗ₜ[ℂ⟦X⟧] v'')).symm

/-- The half braiding of the entries of one representation at a leg. -/
def pairBraiding : ∀ (_ : Bool) (W : HadicWeightRep Λ B α), HalfBraiding Λ B α (EntryPair W)
  | false, W => (HalfBraiding.ofRep hβ W).onLast (C := Module.Dual ℂ⟦X⟧ W.M)
  | true, W => (HalfBraiding.ofRep hβ (dual W)).onFirst (M := W.M)

/-- Moving a morphism across an entry commutes with the half braidings. -/
theorem incl_pairBraiding_natural (b : Bool) (Y : HadicWeightRep Λ B α)
    {W W' : HadicWeightRep Λ B α} (g : W ⟶ W')
    (z : Y.M ⊗[ℂ⟦X⟧] (Module.Dual ℂ⟦X⟧ W'.M ⊗[ℂ⟦X⟧] W.M)) :
    (EntryCoend.incl W).lTensor Y.M ((pairBraiding hβ b W).map Y
        (((LinearMap.dualMap g.hom).rTensor W.M).lTensor Y.M z)) =
      (EntryCoend.incl W').lTensor Y.M ((pairBraiding hβ b W').map Y
        ((g.hom.lTensor (Module.Dual ℂ⟦X⟧ W'.M)).lTensor Y.M z)) := by
  have hinc : EntryCoend.incl W ∘ₗ (LinearMap.dualMap g.hom).rTensor W.M =
      EntryCoend.incl W' ∘ₗ g.hom.lTensor (Module.Dual ℂ⟦X⟧ W'.M) :=
    TensorProduct.ext' fun φ v => EntryCoend.isEntryNatural_incl W W' g φ v
  -- the half braiding of the product of the two outer factors
  obtain ⟨Q, hQ, hQ'⟩ : ∃ Q : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] (Module.Dual ℂ⟦X⟧ W'.M ⊗[ℂ⟦X⟧] W.M)),
      (pairBraiding hβ b W).map Y ∘ₗ ((LinearMap.dualMap g.hom).rTensor W.M).lTensor Y.M =
          ((LinearMap.dualMap g.hom).rTensor W.M).lTensor Y.M ∘ₗ Q ∧
        (pairBraiding hβ b W').map Y ∘ₗ (g.hom.lTensor (Module.Dual ℂ⟦X⟧ W'.M)).lTensor Y.M =
          (g.hom.lTensor (Module.Dual ℂ⟦X⟧ W'.M)).lTensor Y.M ∘ₗ Q := by
    cases b
    · refine ⟨past (Module.Dual ℂ⟦X⟧ W'.M) (crossInv W Y),
        past_comp_map_middle (crossInv W Y) (LinearMap.dualMap g.hom), ?_⟩
      change past _ (crossInv W' Y) ∘ₗ _ = _
      rw [← past_lTensor, past_comp_past, past_comp_past]
      exact congrArg _ (LinearMap.ext fun u => crossInv_natural g (𝟙 Y) u)
    · refine ⟨front W.M (crossInv (dual W') Y), ?_, front_comp_map_last _ g.hom⟩
      refine (front_comp_map_middle (crossInv (dual W) Y) (dualHom g).hom).trans
        (Eq.trans ?_ (map_middle_comp_front (crossInv (dual W') Y) (dualHom g).hom).symm)
      exact congrArg _ (LinearMap.ext fun u => crossInv_natural (dualHom g) (𝟙 Y) u)
  refine (congrArg _ (LinearMap.congr_fun hQ z)).trans
    (Eq.trans ?_ (congrArg _ (LinearMap.congr_fun hQ' z)).symm)
  simp only [LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply, hinc]

/-- The half braidings of the entries, as families of maps. -/
def braidingFamily (b : Bool) (Y : HadicWeightRep Λ B α) (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Y.M →ₗ[ℂ⟦X⟧] Y.M ⊗[ℂ⟦X⟧] EntryCoend Λ B α :=
  (TensorProduct.curry ((EntryCoend.incl W).lTensor Y.M ∘ₗ (pairBraiding hβ b W).map Y)).flip

/-- The operator of the half braiding of the coend. -/
def legBraidingMap (b : Bool) (Y : HadicWeightRep Λ B α) :
    Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] EntryCoend Λ B α) :=
  TensorProduct.lift (EntryCoend.desc (braidingFamily hβ b Y)).flip

/-- The half braiding of the coend on entries is that of the entries. -/
theorem legBraidingMap_incl (b : Bool) (Y : HadicWeightRep Λ B α) {W : HadicWeightRep Λ B α}
    (z : Y.M ⊗[ℂ⟦X⟧] EntryPair W) :
    legBraidingMap hβ b Y ((EntryCoend.incl W).lTensor Y.M z) =
      (EntryCoend.incl W).lTensor Y.M ((pairBraiding hβ b W).map Y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul y u =>
    exact LinearMap.congr_fun (EntryCoend.desc_incl (Φ := braidingFamily hβ b Y)
      (fun W W' g φ v => LinearMap.ext fun y =>
        incl_pairBraiding_natural hβ b Y g (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v))) u) y

/-- **The half braiding of the coend at a leg.** -/
def legBraiding (b : Bool) : HalfBraiding Λ B α (EntryCoend Λ B α) where
  map := legBraidingMap hβ b
  natural {Y Y'} g z := by
    refine LinearMap.congr_fun (EntryCoend.hom_ext₂ (f := legBraidingMap hβ b Y' ∘ₗ g.hom.rTensor _)
      (g := g.hom.rTensor _ ∘ₗ legBraidingMap hβ b Y) fun y W φ v => ?_) z
    have h := legBraidingMap_incl hβ b Y (W := W) (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v))
    have h' := legBraidingMap_incl hβ b Y' (W := W) (g.hom y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v))
    rw [LinearMap.lTensor_tmul] at h h'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, h, h',
      ← LinearMap.rTensor_tmul (EntryPair W) g.hom (φ ⊗ₜ[ℂ⟦X⟧] v) y,
      (pairBraiding hβ b W).natural]
    exact (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ _ _) _).trans
      (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ _ _) _).symm
  tensor Y Y' z := by
    induction z using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero, map_zero]
      exact map_zero _
    | add a c ha hc =>
      rw [map_add, map_add, map_add, map_add, ← ha, ← hc]
      exact map_add (legBraidingMap hβ b (Y ⊗ Y')) _ _
    | tmul y u =>
      refine LinearMap.congr_fun (EntryCoend.hom_ext₂
        (f := (legBraidingMap hβ b (Y ⊗ Y') ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M (EntryCoend Λ B α)).symm.toLinearMap) ∘ₗ
            TensorProduct.mk ℂ⟦X⟧ Y.M _ y)
        (g := ((TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M (EntryCoend Λ B α)).symm.toLinearMap ∘ₗ
          past Y'.M (legBraidingMap hβ b Y) ∘ₗ (legBraidingMap hβ b Y').lTensor Y.M) ∘ₗ
            TensorProduct.mk ℂ⟦X⟧ Y.M _ y) fun y' W φ v => ?_) u
      have hassoc : ∀ u : Y.M ⊗[ℂ⟦X⟧] (Y'.M ⊗[ℂ⟦X⟧] EntryPair W),
          (TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M (EntryCoend Λ B α)).symm
              (((EntryCoend.incl W).lTensor Y'.M).lTensor Y.M u) =
            (EntryCoend.incl W).lTensor (Y.M ⊗[ℂ⟦X⟧] Y'.M)
              ((TensorProduct.assoc ℂ⟦X⟧ Y.M Y'.M (EntryPair W)).symm u) := by
        intro u
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a c ha hc => simp only [map_add, ha, hc]
        | tmul y u =>
          induction u using TensorProduct.induction_on with
          | zero => simp
          | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
          | tmul y' e => simp
      have h2 : past Y'.M (legBraidingMap hβ b Y) ∘ₗ
            ((EntryCoend.incl W).lTensor Y'.M).lTensor Y.M =
          ((EntryCoend.incl W).lTensor Y'.M).lTensor Y.M ∘ₗ
            past Y'.M ((pairBraiding hβ b W).map Y) := by
        rw [← past_lTensor, past_comp_past, past_comp_past]
        exact congrArg _ (LinearMap.ext (legBraidingMap_incl hβ b Y))
      let e := y ⊗ₜ[ℂ⟦X⟧] (y' ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v))
      have hl : (legBraidingMap hβ b Y').lTensor Y.M
          (((EntryCoend.incl W).lTensor Y'.M).lTensor Y.M e) =
          ((EntryCoend.incl W).lTensor Y'.M).lTensor Y.M
            (((pairBraiding hβ b W).map Y').lTensor Y.M e) :=
        congrArg (fun t => y ⊗ₜ[ℂ⟦X⟧] t)
          (legBraidingMap_incl hβ b Y' (y' ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v)))
      refine ((congrArg (legBraidingMap hβ b (Y ⊗ Y')) (hassoc e)).trans
        ((legBraidingMap_incl hβ b (Y ⊗ Y') _).trans
          (congrArg _ ((pairBraiding hβ b W).tensor Y Y' e)))).trans ?_
      refine (hassoc _).symm.trans (congrArg _ ?_)
      exact (LinearMap.congr_fun h2 _).symm.trans (congrArg (past Y'.M (legBraidingMap hβ b Y)) hl).symm
  map_trivial := EntryCoend.hom_ext₂ fun r W φ v => by
    have h := legBraidingMap_incl hβ b (trivial Λ B α) (W := W) (r ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v))
    rw [LinearMap.lTensor_tmul, (pairBraiding hβ b W).map_trivial] at h
    exact h
  sub_mem Y z := by
    refine (Submodule.Quotient.eq _).1 (LinearMap.congr_fun (EntryCoend.hom_ext₂
      (f := (varSubmodule (Y.M ⊗[ℂ⟦X⟧] EntryCoend Λ B α)).mkQ ∘ₗ legBraidingMap hβ b Y)
      (g := (varSubmodule _).mkQ) fun y W φ v => ?_) z)
    refine (Submodule.Quotient.eq _).2 ?_
    have h := map_mem_varSubmodule ((EntryCoend.incl W).lTensor Y.M)
      ((pairBraiding hβ b W).sub_mem Y (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] v)))
    rw [LinearMap.map_sub, ← legBraidingMap_incl, LinearMap.lTensor_tmul] at h
    exact h

omit hβ in
/-- Moving a factor past the product with an entry at a source costs one crossing. -/
private theorem push_source {W W' Y : HadicWeightRep Λ B α} (η : Module.Dual ℂ⟦X⟧ W.M) (y : Y.M)
    (x : W.M) (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    past (Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)) (crossInv (W ⊗ W') Y)
        (y ⊗ₜ[ℂ⟦X⟧] (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (η ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧]
          (x ⊗ₜ[ℂ⟦X⟧] w))) =
      (pairMul false W W' ∘ₗ
          ((TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M) η).rTensor (EntryPair W')).lTensor Y.M
        (past W.M (past (Module.Dual ℂ⟦X⟧ W'.M) (crossInv W' Y))
          (front (EntryPair W') (crossInv W Y) (y ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))))) := by
  refine (congrArg (fun t => TensorProduct.leftComm ℂ⟦X⟧
    (Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)) Y.M (W.M ⊗[ℂ⟦X⟧] W'.M)
      (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (η ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] t))
    (crossInv_tensor_left W Y W' (y ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] w)))).trans ?_
  exact pass_bystander (crossInv W Y) (crossInv W' Y)
    (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ η) _
    (fun x ψ w => rfl) y x ψ w

omit hβ in
/-- Moving a factor past the product with an entry at a target costs one crossing. -/
private theorem push_target {W W' Y : HadicWeightRep Λ B α} (i : W.M) (y : Y.M)
    (φ : (dual W).M) (ψ : (dual W').M) (w : W'.M) :
    front (W.M ⊗[ℂ⟦X⟧] W'.M) (crossInv (dual (W ⊗ W')) Y)
        (y ⊗ₜ[ℂ⟦X⟧] ((formMergeHom W W').hom (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (i ⊗ₜ[ℂ⟦X⟧] w))) =
      (pairMul true W W' ∘ₗ
          ((TensorProduct.mk ℂ⟦X⟧ (dual W).M W.M).flip i).rTensor ((dual W').M ⊗[ℂ⟦X⟧] W'.M)).lTensor
            Y.M
        (past (dual W).M (front W'.M (crossInv (dual W') Y))
          (front ((dual W').M ⊗[ℂ⟦X⟧] W'.M) (crossInv (dual W) Y)
            (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))))) := by
  refine (congrArg (fun t => TensorProduct.assoc ℂ⟦X⟧ Y.M (dual (W ⊗ W')).M (W.M ⊗[ℂ⟦X⟧] W'.M)
      (t ⊗ₜ[ℂ⟦X⟧] (i ⊗ₜ[ℂ⟦X⟧] w)))
    ((crossInv_natural (formMergeHom W W') (𝟙 Y) (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] ψ))).trans
      (congrArg _ (crossInv_tensor_left (dual W) Y (dual W')
        (y ⊗ₜ[ℂ⟦X⟧] (φ ⊗ₜ[ℂ⟦X⟧] ψ)))))).trans ?_
  exact pass_merge (crossInv (dual W) Y) (crossInv (dual W') Y) (formMergeHom W W').hom
    (TensorProduct.mk ℂ⟦X⟧ W.M W'.M i) _ (fun φ ψ w => rfl) y φ ψ w

/-- Moving a factor past the product with an entry costs one crossing of the outer factor. -/
theorem pairBraiding_push (b : Bool) {W : HadicWeightRep Λ B α} (i : (legInt b W).M)
    (W' Y : HadicWeightRep Λ B α) (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] EntryPair W')) :
    (pairBraiding hβ b (W ⊗ W')).map Y
        ((pairMul b W W' ∘ₗ ((legPair b W).flip i).rTensor (EntryPair W')).lTensor Y.M z) =
      (pairMul b W W' ∘ₗ ((legPair b W).flip i).rTensor (EntryPair W')).lTensor Y.M
        (past (legExt b W).M ((pairBraiding hβ b W').map Y)
          (front (EntryPair W') (crossInv (legExt b W) Y) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
    | tmul x e =>
      induction e using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
      | tmul ψ w =>
        cases b
        · exact push_source i y x ψ w
        · exact push_target i y x ψ w

/-- **Moving a factor past the action of an entry costs one crossing.** -/
theorem legMul_push (b : Bool) {W : HadicWeightRep Λ B α} (i : (legInt b W).M)
    (Y : HadicWeightRep Λ B α) (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] EntryCoend Λ B α)) :
    (legBraiding hβ b).map Y
        ((TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M z) =
      (TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M
        (past (legExt b W).M ((legBraiding hβ b).map Y)
          (front (EntryCoend Λ B α) (crossInv (legExt b W) Y) z)) := by
  change legBraidingMap hβ b Y _ = (TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M
    (past (legExt b W).M (legBraidingMap hβ b Y) _)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul y u =>
    induction u using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add a c ha hc => simp only [tmul_add, map_add, ha, hc]
    | tmul x c =>
      refine LinearMap.congr_fun (EntryCoend.hom_ext
        (f := legBraidingMap hβ b Y ∘ₗ ((TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M) ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ Y.M _ y ∘ₗ TensorProduct.mk ℂ⟦X⟧ (legExt b W).M _ x)
        (g := ((TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M) ∘ₗ
          past (legExt b W).M (legBraidingMap hβ b Y) ∘ₗ
          front (EntryCoend Λ B α) (crossInv (legExt b W) Y) ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ Y.M _ y ∘ₗ TensorProduct.mk ℂ⟦X⟧ (legExt b W).M _ x)
        fun W' ψ w => ?_) c
      let m := pairMul b W W' ∘ₗ ((legPair b W).flip i).rTensor (EntryPair W')
      let e := y ⊗ₜ[ℂ⟦X⟧] (x ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
      let J := ((EntryCoend.incl W').lTensor (legExt b W).M).lTensor Y.M
      have hm : TensorProduct.lift (legOp (legMul b) b W i) ∘ₗ
          (EntryCoend.incl W').lTensor (legExt b W).M = EntryCoend.incl (W ⊗ W') ∘ₗ m :=
        TensorProduct.ext' fun x z => legMul_incl b _ z
      have hJ : ∀ u, (TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M (J u) =
          (EntryCoend.incl (W ⊗ W')).lTensor Y.M (m.lTensor Y.M u) := fun u => by
        rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hm]
      have hp : past (legExt b W).M (legBraidingMap hβ b Y) ∘ₗ J =
          J ∘ₗ past (legExt b W).M ((pairBraiding hβ b W').map Y) := by
        change past (legExt b W).M (legBraidingMap hβ b Y) ∘ₗ
            ((EntryCoend.incl W').lTensor (legExt b W).M).lTensor Y.M =
          ((EntryCoend.incl W').lTensor (legExt b W).M).lTensor Y.M ∘ₗ _
        rw [← past_lTensor, past_comp_past, past_comp_past]
        exact congrArg _ (LinearMap.ext (legBraidingMap_incl hβ b Y))
      have hf : front (EntryCoend Λ B α) (crossInv (legExt b W) Y) (J e) =
          J (front (EntryPair W') (crossInv (legExt b W) Y) e) :=
        LinearMap.congr_fun (front_comp_map_last _ _) e
      change legBraidingMap hβ b Y ((TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M (J e))
        = (TensorProduct.lift (legOp (legMul b) b W i)).lTensor Y.M
          (past (legExt b W).M (legBraidingMap hβ b Y)
            (front (EntryCoend Λ B α) (crossInv (legExt b W) Y) (J e)))
      rw [hJ, legBraidingMap_incl, hf, pairBraiding_push hβ b i W' Y e]
      exact ((congrArg _ (LinearMap.congr_fun hp _)).trans (hJ _)).symm

end DefectTQFT.FockRosly
