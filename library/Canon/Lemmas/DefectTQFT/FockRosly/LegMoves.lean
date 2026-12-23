/-
The crossings of the graph algebra on the operators of a system of legs.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.HolonomyOperators
import Canon.Lemmas.DefectTQFT.FockRosly.LegSlots

/-!
# Moving legs

The sorting braid of two entries is a product of four optional crossings of slots, and the
operators of a system of legs pass one another, or merge, at the cost of such crossings.

## Main results

* `DefectTQFT.FockRosly.reorder_edgePair`: the braid on the slots.
* `DefectTQFT.FockRosly.leg_move`, `leg_merge`: passing and merging operators of legs.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

section Graph

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

/-- The order of the half-edges at a vertex is transitive. -/
theorem before_trans {a b c : H} (h : Γ.Before a b) (h' : Γ.Before b c) : Γ.Before a c := by
  obtain ⟨hab, h1⟩ := h
  obtain ⟨hbc, h2⟩ := h'
  rw [order_lt_congr Γ hbc] at h1
  let _ := Γ.order (Γ.vert c)
  exact ⟨hab.trans hbc, lt_trans h1 h2⟩

/-- Two different half-edges at one vertex are ordered. -/
theorem before_or_before {a b : H} (hne : a ≠ b) (hv : Γ.vert a = Γ.vert b) :
    Γ.Before a b ∨ Γ.Before b a := by
  let _ := Γ.order (Γ.vert b)
  rcases lt_or_gt_of_ne (show (⟨a, hv⟩ : {x : H // Γ.vert x = Γ.vert b}) ≠ ⟨b, rfl⟩ from
    fun e => hne (congrArg Subtype.val e)) with h | h
  · exact Or.inl ⟨hv, h⟩
  · exact Or.inr ⟨hv.symm, (order_lt_congr Γ hv _ _ _ _).2 h⟩

open scoped Classical in
/-- The side of the leg that is first along an edge: the source only when it comes before the
target at a common vertex. -/
def firstSide (e : H) : Bool :=
  if Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) then false else true

/-- The second leg along an edge is not before the first. -/
theorem not_before_firstSide (e : H) :
    ¬Γ.Before (Γ.edgeEnd e !firstSide Γ e) (Γ.edgeEnd e (firstSide Γ e)) := by
  unfold firstSide
  split_ifs with h
  · exact before_asymm Γ h
  · exact h

/-- The condition for the crossing of the leg `b` of `f` over the leg `a` of `e`. -/
def Crosses (e f : H) (a b : Bool) : Prop :=
  Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd e a) ∨ (b = true ∧ Γ.edgeEnd f b = Γ.edgeEnd e a)

end Graph

/-- The product of the values on the kept elements of a list, last first. -/
theorem prod_reverse_map_filter {A M : Type*} [Monoid M] (p : A → Bool) (g : A → M) (l : List A) :
    ((l.filter p).map g).reverse.prod =
      ((l.map fun x => if p x then g x else 1).reverse).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [h, List.prod_append, ih]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The entry with the outer factor of the leg `a` and that of the other leg of its edge. -/
def edgePair : ∀ (a : Bool) (W : HadicWeightRep Λ B α),
    (legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M →ₗ[ℂ⟦X⟧] EntrySpace W
  | false, W => (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).toLinearMap
  | true, _ => LinearMap.id

/-- Every entry has this form. -/
theorem edgePair_surjective (a : Bool) (W : HadicWeightRep Λ B α) :
    Function.Surjective (edgePair a W) := by
  cases a
  · exact (TensorProduct.comm ℂ⟦X⟧ W.M (dual W).M).surjective
  · exact Function.surjective_id

/-- The inner factor of a leg at an element of a basis: the coordinate at a source. -/
def basisInner {W : HadicWeightRep Λ B α} {J : Type*} (b : Module.Basis J ℂ⟦X⟧ W.M) :
    J → ∀ a : Bool, (legInt a W).M
  | k, false => b.coord k
  | k, true => b k

/-- The plain product of the outer factors of two legs of one side. -/
def extPlain : ∀ (a : Bool) (W W' : HadicWeightRep Λ B α),
    (legExt a W).M ⊗[ℂ⟦X⟧] (legExt a W').M →ₗ[ℂ⟦X⟧] (legExt a (W ⊗ W')).M
  | false, _, _ => LinearMap.id
  | true, W, W' => TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M

/-- The plain product of the inner factors of two legs of one side. -/
def intPlain : ∀ (a : Bool) (W W' : HadicWeightRep Λ B α),
    (legInt a W).M ⊗[ℂ⟦X⟧] (legInt a W').M →ₗ[ℂ⟦X⟧] (legInt a (W ⊗ W')).M
  | false, W, W' => TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M
  | true, _, _ => LinearMap.id

variable [BraidedCategory (HadicWeightRep Λ B α)]

open scoped Classical in
/-- A crossing of two factors under a condition. -/
def crossIf (p : Prop) (X Y : HadicWeightRep Λ B α) : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) :=
  if p then crossingOp X Y else LinearMap.id

theorem crossIf_pos {p : Prop} (hp : p) (X Y : HadicWeightRep Λ B α) :
    crossIf p X Y = crossingOp X Y :=
  if_pos hp

theorem crossIf_neg {p : Prop} (hp : ¬p) (X Y : HadicWeightRep Λ B α) :
    crossIf p X Y = LinearMap.id :=
  if_neg hp

section Slots

variable (W W' : HadicWeightRep Λ B α) (a b : Bool)

/-- The crossing of a source leg over a target leg is that of the outer slots. -/
theorem legCrossing_true_false :
    legCrossing W W' true false = slot12 (crossingOp W' (dual W)) := by
  refine TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => ?_
  simp only [legCrossing, slot12, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, congr_tmul, comm_tmul, LinearEquiv.refl_apply,
    tensorTensorTensorComm_tmul, map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul]
  induction crossingOp W' (dual W) (x₁ ⊗ₜ[ℂ⟦X⟧] y₂) using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [tmul_add, add_tmul, map_add, ha, hb]
  | tmul x y => simp

/-- A crossing of the first legs, on the slots. -/
theorem legCrossing_slot11 :
    legCrossing W W' a b ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        slot11 (crossingOp (legExt b W') (legExt a W)) := by
  cases a <;> cases b
  · exact comp_map_comm_comm (slot22_map_left _) (slot12_map_right _)
  · exact slot21_map_left _
  · rw [legCrossing_true_false]; exact slot12_map_right _
  · exact comp_map_id_id rfl

/-- A crossing of the second legs, on the slots. -/
theorem legCrossing_slot22 :
    legCrossing W W' (!a) (!b) ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        slot22 (crossingOp (legExt (!b) W') (legExt (!a) W)) := by
  cases a <;> cases b
  · exact comp_map_comm_comm (slot11_map_left _) (slot21_map_right _)
  · simp only [Bool.not_false, Bool.not_true, legCrossing_true_false]; exact slot12_map_left _
  · exact slot21_map_right _
  · exact comp_map_id_id rfl

/-- A crossing of the middle legs, on the slots. -/
theorem legCrossing_slot21 :
    legCrossing W W' (!a) b ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        slot21 (crossingOp (legExt b W') (legExt (!a) W)) := by
  cases a <;> cases b
  · simp only [Bool.not_false, legCrossing_true_false]
    exact comp_map_comm_comm (slot12_map_left _) (slot22_map_right _)
  · exact slot11_map_left _
  · exact slot22_map_right _
  · exact comp_map_id_id rfl

/-- A crossing of the outer legs, on the slots. -/
theorem legCrossing_slot12 :
    legCrossing W W' a (!b) ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        slot12 (crossingOp (legExt (!b) W') (legExt a W)) := by
  cases a <;> cases b
  · exact comp_map_comm_comm (slot21_map_left _) (slot11_map_right _)
  · exact slot22_map_left _
  · exact slot11_map_right _
  · exact comp_map_id_id (legCrossing_true_false W W')

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

open scoped Classical in
/-- The sorting braid, as the product of four optional crossings. -/
theorem reorder_eq {e f : H} (ha : firstSide Γ e = a) (hb : firstSide Γ f = b) :
    Γ.reorder e f W W' =
      (if Crosses Γ e f (!a) b then legCrossing W W' (!a) b else 1) *
      (if Crosses Γ e f a b then legCrossing W W' a b else 1) *
      (if Crosses Γ e f (!a) (!b) then legCrossing W W' (!a) (!b) else 1) *
      (if Crosses Γ e f a (!b) then legCrossing W W' a (!b) else 1) := by
  have hf : (if Γ.Before (Γ.edgeEnd f false) (Γ.edgeEnd f true) then [true, false]
      else [false, true]) = [!b, b] := by
    subst hb; unfold firstSide; split <;> rfl
  have he : (if Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) then [false, true]
      else [true, false]) = [a, !a] := by
    subst ha; unfold firstSide; split <;> rfl
  simp only [CiliatedGraph.reorder, CiliatedGraph.crossingList, hf, he, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.map_map, Function.comp_def,
    List.reverse_append, List.prod_append, prod_reverse_map_filter, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
    decide_eq_true_eq, Crosses, mul_assoc]
  congr

/-- **The sorting braid on the slots of the legs in their order.** -/
theorem reorder_edgePair {e f : H} (ha : firstSide Γ e = a) (hb : firstSide Γ f = b) :
    Γ.reorder e f W W' ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ
        (slot21 (crossIf (Crosses Γ e f (!a) b) (legExt b W') (legExt (!a) W)) *
          slot11 (crossIf (Crosses Γ e f a b) (legExt b W') (legExt a W)) *
          slot22 (crossIf (Crosses Γ e f (!a) (!b)) (legExt (!b) W') (legExt (!a) W)) *
          slot12 (crossIf (Crosses Γ e f a (!b)) (legExt (!b) W') (legExt a W))) := by
  classical
  have key : ∀ {p : Prop} [Decidable p] (L : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W'))
      (T : Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
        ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))),
      L ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
        TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ T →
      (if p then L else 1) ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
        TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ if p then T else 1 := by
    intro p _ L T h
    split
    · exact h
    · rfl
  have s21 : ∀ p, slot21 (crossIf p (legExt b W') (legExt (!a) W)) =
      (if p then slot21 (crossingOp (legExt b W') (legExt (!a) W)) else 1 :
        Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
          ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))) := fun p => by
    by_cases hp : p <;> simp [crossIf, hp, slot21_id]
  have s11 : ∀ p, slot11 (crossIf p (legExt b W') (legExt a W)) =
      (if p then slot11 (crossingOp (legExt b W') (legExt a W)) else 1 :
        Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
          ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))) := fun p => by
    by_cases hp : p <;> simp [crossIf, hp, slot11_id]
  have s22 : ∀ p, slot22 (crossIf p (legExt (!b) W') (legExt (!a) W)) =
      (if p then slot22 (crossingOp (legExt (!b) W') (legExt (!a) W)) else 1 :
        Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
          ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))) := fun p => by
    by_cases hp : p <;> simp [crossIf, hp, slot22_id]
  have s12 : ∀ p, slot12 (crossIf p (legExt (!b) W') (legExt a W)) =
      (if p then slot12 (crossingOp (legExt (!b) W') (legExt a W)) else 1 :
        Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
          ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))) := fun p => by
    by_cases hp : p <;> simp [crossIf, hp, slot12_id]
  have mul : ∀ {L L' : Module.End ℂ⟦X⟧ (EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W')}
      {T T' : Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
        ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M))},
      L ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
        TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ T →
      L' ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
        TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ T' →
      (L * L') ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
        TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ (T * T') := by
    intro L L' T T' h h'
    rw [Module.End.mul_eq_comp, LinearMap.comp_assoc, h', ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc, Module.End.mul_eq_comp]
  rw [reorder_eq W W' a b Γ ha hb, s21, s11, s22, s12]
  exact mul (mul (mul (key _ _ (legCrossing_slot21 W W' a b))
    (key _ _ (legCrossing_slot11 W W' a b))) (key _ _ (legCrossing_slot22 W W' a b)))
      (key _ _ (legCrossing_slot12 W W' a b))

end Slots

section Legs

variable {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {side : H → Bool}
  {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
  {op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N}
  (hop : IsLegSystem Γ.vert side Γ.Before op) {W W' : HadicWeightRep Λ B α}

include hop

/-- **Operators of different legs pass one another at the cost of a crossing.** -/
theorem leg_move {h h' : H} (hne : h ≠ h') {a b : Bool} (ha : side h = a) (hb : side h' = b)
    (i : (legInt a W).M) (i' : (legInt b W').M) :
    mulMap (legOp (op h) a W i) (legOp (op h') b W' i') ∘ₗ
        crossIf (Γ.Before h' h) (legExt b W') (legExt a W) =
      mulMap (legOp (op h') b W' i') (legOp (op h) a W i) ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ (legExt a W).M (legExt b W').M).toLinearMap ∘ₗ
          slotFlip (crossIf (Γ.Before h h') (legExt a W) (legExt b W')) := by
  subst ha hb
  by_cases hv : Γ.vert h = Γ.vert h'
  · rcases before_or_before Γ hne hv with hb | hb
    · rw [crossIf_neg (before_asymm Γ hb), crossIf_pos hb, LinearMap.comp_id]
      refine TensorProduct.ext' fun x y => ?_
      have e := hop.exchange h h' hb W W' i i' (y ⊗ₜ[ℂ⟦X⟧] x)
      simp only [LinearMap.comp_apply, slotFlip, LinearEquiv.coe_coe, comm_tmul]
      rw [TensorProduct.comm_tmul] at e
      rw [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply, e]
    · rw [crossIf_pos hb, crossIf_neg (before_asymm Γ hb), slotFlip_id, LinearMap.comp_id]
      exact LinearMap.ext fun u => hop.exchange h' h hb W' W i' i u
  · rw [crossIf_neg (fun hb => hv (hb.choose).symm), crossIf_neg (fun hb => hv hb.choose),
      slotFlip_id, LinearMap.comp_id, LinearMap.comp_id]
    exact TensorProduct.ext' fun x y => hop.commute h h' hv W W' _ _

/-- **The operators of one leg merge**; at a target a crossing cancels the twist of the merge. -/
theorem leg_merge {h : H} {a : Bool} (ha : side h = a) (i : (legInt a W).M)
    (i' : (legInt a W').M) :
    mulMap (legOp (op h) a W i) (legOp (op h) a W' i') ∘ₗ
        crossIf (a = true) (legExt a W') (legExt a W) =
      legOp (op h) a (W ⊗ W') (intPlain a W W' (i ⊗ₜ[ℂ⟦X⟧] i')) ∘ₗ extPlain a W W' := by
  subst ha
  have key : mulMap (legOp (op h) (side h) W i) (legOp (op h) (side h) W' i') =
      legOp (op h) (side h) (W ⊗ W') (legIntMerge (side h) W W' (i ⊗ₜ[ℂ⟦X⟧] i')) ∘ₗ
        (legExtMerge (side h) W W').hom := by
    refine TensorProduct.ext' fun x y => ?_
    rw [mulMap_tmul]
    change op h W (legPair (side h) W x i) * op h W' (legPair (side h) W' y i') = _
    rw [hop.mul, pairMul_legPair]
    rfl
  refine LinearMap.ext fun u => (LinearMap.congr_fun key _).trans ?_
  generalize side h = s at i i' u ⊢
  cases s
  · exact congrArg (legOp (op h) false (W ⊗ W') (formMerge W W' false (i ⊗ₜ[ℂ⟦X⟧] i')))
      (LinearMap.congr_fun (crossIf_neg Bool.false_ne_true (legExt false W') (legExt false W)) u)
  · exact congrArg (fun z => legOp (op h) true (W ⊗ W') (i ⊗ₜ[ℂ⟦X⟧] i')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M z))
      ((congrArg (fun z => crossInv (dual W') (dual W) z)
          (LinearMap.congr_fun (crossIf_pos rfl (legExt true W') (legExt true W)) u)).trans
        (crossInv_crossingOp (dual W') (dual W) u))

end Legs

end DefectTQFT.FockRosly
