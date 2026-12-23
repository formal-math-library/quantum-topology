/-
Existence of systems of legs with an evaluation.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegSystem
import Mathlib.Data.List.Sort

/-!
# The chain of legs

The legs are adjoined one by one, each half-edge after those before it at its vertex. Along the
chain every vertex keeps a half braiding of the module, which passes each leg at a cost of one
crossing if the leg is at that vertex, and an evaluation to functions of one group element for
each half-edge carries the operators of a leg to multiplication by the values of the entries.

## Main definitions

* `DefectTQFT.FockRosly.IsEvaluation`: evaluations of the coend.

## Main results

* `DefectTQFT.FockRosly.exists_isLegSystem`: a system of legs on a free module with a vacuum and
  an evaluation.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

universe u

variable {𝔥 : Type u} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {G : Type*}

/-- An evaluation of the coend of entries: the product of forms and vectors goes to the product
of functions and the entry of the trivial representation to one. -/
structure IsEvaluation (ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)) :
    Prop where
  /-- The product of forms and vectors goes to the product of functions. -/
  map_tensor : ∀ (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M),
    ev (EntryCoend.incl (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w))) =
      ev (EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v)) * ev (EntryCoend.incl W' (ψ ⊗ₜ[ℂ⟦X⟧] w))
  /-- The entry of the trivial representation at `1` goes to one. -/
  map_trivial : ev (EntryCoend.incl (trivial Λ B α)
    ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))) = 1

/-- A map that is semilinear for the constant coefficient kills the multiples of the variable. -/
theorem apply_eq_of_sub_mem {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ W] (f : V →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) {x y : V}
    (h : x - y ∈ varSubmodule V) : f x = f y := by
  obtain ⟨z, hz⟩ := mem_varSubmodule.1 h
  have e := congrArg f hz
  rw [map_smulₛₗ, constantCoeff_X, zero_smul, map_sub] at e
  exact sub_eq_zero.1 e.symm

omit [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] in
/-- An induction over the entries by outer and inner factors. -/
theorem exists_legPair_eq [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (b : Bool)
    {W : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    ∃ x i, legPair b W x i = φ ⊗ₜ[ℂ⟦X⟧] v := by
  cases b
  · exact ⟨v, φ, rfl⟩
  · exact ⟨φ, v, rfl⟩

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- An evaluation carries the action of an entry to multiplication. -/
theorem IsEvaluation.map_legMul
    {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)} (hev : IsEvaluation ev)
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) (b : Bool)
    {W : HadicWeightRep Λ B α} (z : EntryPair W) (c : EntryCoend Λ B α) :
    ev (legMul b W z c) = ev (EntryCoend.incl W z) * ev c := by
  classical
  induction c using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
  | of μ z' =>
    have e : DirectSum.of (fun ν => EntryPair (highestRep ν)) μ z' =
        EntryCoend.incl (highestRep μ) z' := by
      rw [EntryCoend.incl_highestRep]
      rfl
    rw [e]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, add_mul, ha, ha']
    | tmul φ v =>
      clear e
      induction z' using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, mul_add, ha, ha']
      | tmul ψ w =>
        rw [legMul_incl, ← hev.map_tensor, pairMul_tmul]
        let Φ := EntryCoend.incl (W ⊗ highestRep μ) ∘ₗ
          (TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] (highestRep μ).M))
            (W.M ⊗[ℂ⟦X⟧] (highestRep μ).M)).flip (v ⊗ₜ[ℂ⟦X⟧] w)
        have h := map_mem_varSubmodule Φ (formMerge_sub_mem hβ b (φ ⊗ₜ[ℂ⟦X⟧] ψ))
        rw [Φ.map_sub] at h
        exact apply_eq_of_sub_mem ev h

variable {H V : Type*} (vert : H → V) (side : H → Bool)

/-- A stage of the chain: the legs of a list, the last adjoined first in the list. -/
structure LegStage (ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ))
    (l : List H) where
  /-- The module. -/
  M : Type u
  [addCommGroup : AddCommGroup M]
  [module : Module ℂ⟦X⟧ M]
  /-- It is free. -/
  free : Module.Free ℂ⟦X⟧ M
  /-- The operators. -/
  op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M
  /-- The half braidings of the vertices. -/
  braid : V → HalfBraiding Λ B α M
  /-- The evaluation. -/
  eval : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)
  /-- The vacuum. -/
  vac : M
  indep : ∀ v w, v ≠ w → HalfBraiding.Independent (braid v) (braid w)
  natural : ∀ h ∈ l, IsEntryNatural (op h)
  mul : ∀ h ∈ l, ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W'),
    op h W z * op h W' z' = op h (W ⊗ W') (pairMul (side h) W W' (z ⊗ₜ[ℂ⟦X⟧] z'))
  map_trivial : ∀ h ∈ l, ∀ (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : ℂ⟦X⟧),
    op h (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = φ v • LinearMap.id
  push_same : ∀ h ∈ l, ∀ (W Y : HadicWeightRep Λ B α) (i : (legInt (side h) W).M)
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt (side h) W).M ⊗[ℂ⟦X⟧] M)),
    (braid (vert h)).map Y ((legAct (op h) (side h) W i).lTensor Y.M z) =
      (legAct (op h) (side h) W i).lTensor Y.M (past (legExt (side h) W).M
        ((braid (vert h)).map Y) (front M (crossInv (legExt (side h) W) Y) z))
  push_ne : ∀ h ∈ l, ∀ v, vert h ≠ v → ∀ (W Y : HadicWeightRep Λ B α)
    (i : (legInt (side h) W).M) (z : Y.M ⊗[ℂ⟦X⟧] ((legExt (side h) W).M ⊗[ℂ⟦X⟧] M)),
    (braid v).map Y ((legAct (op h) (side h) W i).lTensor Y.M z) =
      (legAct (op h) (side h) W i).lTensor Y.M (past (legExt (side h) W).M
        ((braid v).map Y) (front M LinearMap.id z))
  commute : l.Pairwise fun c a => vert c ≠ vert a →
    ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W'),
      Commute (op c W z) (op a W' z')
  exchange : l.Pairwise fun c a => vert c = vert a →
    ∀ (W W' : HadicWeightRep Λ B α) (i : (legInt (side a) W).M) (i' : (legInt (side c) W').M)
      (u : (legExt (side c) W').M ⊗[ℂ⟦X⟧] (legExt (side a) W).M),
      mulMap (legOp (op c) (side c) W' i') (legOp (op a) (side a) W i)
          (crossingOp (legExt (side a) W) (legExt (side c) W') u) =
        mulMap (legOp (op a) (side a) W i) (legOp (op c) (side c) W' i')
          (TensorProduct.comm ℂ⟦X⟧ (legExt (side c) W').M (legExt (side a) W).M u)
  eval_op : ∀ h ∈ l, ∀ (W : HadicWeightRep Λ B α) (z : EntryPair W) (m : M) (g : H → G),
    eval (op h W z m) g = ev (EntryCoend.incl W z) (g h) * eval m g
  eval_vac : eval vac = 1

instance LegStage.instAddCommGroup {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}
    {l : List H} (P : LegStage vert side ev l) : AddCommGroup P.M :=
  P.addCommGroup

instance LegStage.instModule {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}
    {l : List H} (P : LegStage vert side ev l) : Module ℂ⟦X⟧ P.M :=
  P.module

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The product of operators on the last factor. -/
theorem mulMap_oldOp {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (A A' : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M) (b b' : Bool)
    {W W' : HadicWeightRep Λ B α} (i : (legInt b W).M) (i' : (legInt b' W').M)
    (u : (legExt b W).M ⊗[ℂ⟦X⟧] (legExt b' W').M) :
    mulMap (legOp (oldOp A) b W i) (legOp (oldOp A') b' W' i') u =
      (mulMap (legOp A b W i) (legOp A' b' W' i') u).lTensor (EntryCoend Λ B α) := by
  induction u using TensorProduct.induction_on with
  | zero => simp [LinearMap.lTensor_zero]
  | add a c ha hc => rw [map_add, map_add, ha, hc, LinearMap.lTensor_add]
  | tmul x x' => exact (LinearMap.lTensor_comp _ _ _).symm

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- Two families whose products at outer factors agree in both orders commute. -/
theorem commute_of_mulMap {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
    {A A' : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N} {b b' : Bool}
    (h : ∀ (W W' : HadicWeightRep Λ B α) (i : (legInt b W).M) (i' : (legInt b' W').M)
      (u : (legExt b W).M ⊗[ℂ⟦X⟧] (legExt b' W').M),
      mulMap (legOp A b W i) (legOp A' b' W' i') u =
        mulMap (legOp A' b' W' i') (legOp A b W i)
          (TensorProduct.comm ℂ⟦X⟧ (legExt b W).M (legExt b' W').M u))
    (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W') :
    Commute (A W z) (A' W' z') := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add a c ha hc => rw [map_add]; exact ha.add_left hc
  | tmul φ v =>
    induction z' using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add a c ha hc => rw [map_add]; exact ha.add_right hc
    | tmul ψ w =>
      obtain ⟨x, i, e⟩ := exists_legPair_eq b φ v
      obtain ⟨x', i', e'⟩ := exists_legPair_eq b' ψ w
      rw [← e, ← e']
      exact h W W' i i' (x ⊗ₜ[ℂ⟦X⟧] x')

variable {vert side}
variable {ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)}

/-- The stage with no legs. -/
theorem exists_legStage_nil : Nonempty (LegStage vert side ev []) :=
  ⟨{ M := PUnit.{u + 1} →₀ ℂ⟦X⟧
     free := inferInstance
     op := fun _ _ => 0
     braid := fun _ => HalfBraiding.refl Λ B α _
     eval :=
      { toFun := fun m _ => constantCoeff (m PUnit.unit)
        map_add' := fun a b => funext fun _ => by simp
        map_smul' := fun r a => funext fun _ => by simp }
     vac := Finsupp.single PUnit.unit 1
     indep := fun _ _ _ Y Y' z => by simp [HalfBraiding.refl]
     natural := fun _ h => absurd h List.not_mem_nil
     mul := fun _ h => absurd h List.not_mem_nil
     map_trivial := fun _ h => absurd h List.not_mem_nil
     push_same := fun _ h => absurd h List.not_mem_nil
     push_ne := fun _ h => absurd h List.not_mem_nil
     commute := List.Pairwise.nil
     exchange := List.Pairwise.nil
     eval_op := fun _ h => absurd h List.not_mem_nil
     eval_vac := funext fun _ => by simp }⟩

variable (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hβ

section Step

variable {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] (braid : V → HalfBraiding Λ B α M)

open scoped Classical in
/-- The half braidings of the vertices after a leg `j` is adjoined. -/
def chainBraid (side : H → Bool) (vert : H → V) (j : H) (w : V) :
    HalfBraiding Λ B α (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :=
  if w = vert j then (legBraiding hβ (side j)).onFirst.comp (braid (vert j)).onLast
      (HalfBraiding.independent_onFirst_onLast _ _).symm
    else (braid w).onLast

variable {j : H}

/-- The half braiding of the vertex of a new leg. -/
theorem chainBraid_self :
    chainBraid hβ braid side vert j (vert j) =
      (legBraiding hβ (side j)).onFirst.comp (braid (vert j)).onLast
        (HalfBraiding.independent_onFirst_onLast _ _).symm :=
  if_pos rfl

/-- The half braiding of another vertex. -/
theorem chainBraid_ne {w : V} (hw : w ≠ vert j) :
    chainBraid hβ braid side vert j w = (braid w).onLast :=
  if_neg hw

/-- The half braidings of different vertices stay independent. -/
theorem chainBraid_independent
    (hind : ∀ v w, v ≠ w → HalfBraiding.Independent (braid v) (braid w)) {v w : V} (hvw : v ≠ w) :
    HalfBraiding.Independent (chainBraid hβ braid side vert j v)
      (chainBraid hβ braid side vert j w) := by
  have hnew : ∀ u, u ≠ vert j → HalfBraiding.Independent (chainBraid hβ braid side vert j (vert j))
      (chainBraid hβ braid side vert j u) := fun u hu => by
    rw [chainBraid_self, chainBraid_ne hβ braid hu]
    exact HalfBraiding.independent_comp (HalfBraiding.independent_onFirst_onLast _ _)
      (hind _ _ hu.symm).onLast
  rcases eq_or_ne v (vert j) with rfl | hv
  · exact hnew w hvw.symm
  · rcases eq_or_ne w (vert j) with rfl | hw
    · exact (hnew v hv).symm
    · rw [chainBraid_ne hβ braid hv, chainBraid_ne hβ braid hw]
      exact (hind v w hvw).onLast

/-- An old leg passes the half braidings after the new leg as it did before. -/
theorem chainBraid_push_old {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M}
    {b : Bool} {W Y : HadicWeightRep Λ B α} {i : (legInt b W).M} {v : V}
    {f : Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] (legExt b W).M)}
    (h : ∀ z, (braid v).map Y ((legAct A b W i).lTensor Y.M z) =
      (legAct A b W i).lTensor Y.M (past (legExt b W).M ((braid v).map Y) (front M f z)))
    (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b W).M ⊗[ℂ⟦X⟧] (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M))) :
    (chainBraid hβ braid side vert j v).map Y ((legAct (oldOp A) b W i).lTensor Y.M z) =
      (legAct (oldOp A) b W i).lTensor Y.M (past (legExt b W).M
        ((chainBraid hβ braid side vert j v).map Y)
          (front (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) f z)) := by
  rcases eq_or_ne v (vert j) with rfl | hv
  · rw [chainBraid_self]
    have e2 := oldOp_push h z
    refine (congrArg ((legBraiding hβ (side j)).onFirst.map Y) e2).trans ?_
    rw [oldOp_push_first hβ (side j) A i Y]
    exact congrArg _ (LinearMap.congr_fun (past_comp_past ((legBraiding hβ (side j)).onFirst.map Y)
      ((braid (vert j)).onLast.map Y)) _)
  · rw [chainBraid_ne hβ braid hv]
    exact oldOp_push h z

end Step

open scoped Classical in
/-- The operators after a leg `j` is adjoined. -/
def chainOp {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M)
    (P : HalfBraiding Λ B α M) (b : Bool) (j h : H) (W : HadicWeightRep Λ B α) :
    EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) :=
  if h = j then newOp b P W else oldOp (op h) W

omit hβ in
/-- The operators of the new leg. -/
theorem chainOp_self {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M)
    (P : HalfBraiding Λ B α M) (b : Bool) (j : H) : chainOp op P b j j = newOp b P :=
  funext fun _ => if_pos rfl

omit hβ in
/-- The operators of an old leg. -/
theorem chainOp_ne {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M)
    (P : HalfBraiding Λ B α M) (b : Bool) {j h : H} (hh : h ≠ j) :
    chainOp op P b j h = oldOp (op h) :=
  funext fun _ => if_neg hh

omit [BraidedCategory (HadicWeightRep Λ B α)] hβ in
/-- The evaluation after a leg `j` is adjoined. -/
def chainEval (ev : EntryCoend Λ B α →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (G → ℂ)) (j : H)
    {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (θ : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)) :
    EntryCoend Λ B α ⊗[ℂ⟦X⟧] M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ) :=
  TensorProduct.lift (LinearMap.mk₂'ₛₗ _ _
    (fun (c : EntryCoend Λ B α) (m : M) g => ev c (g j) * θ m g)
    (fun _ _ _ => funext fun g => by simp [add_mul])
    (fun _ _ _ => funext fun g => by simp [mul_assoc])
    (fun _ _ _ => funext fun g => by simp [mul_add])
    (fun _ _ _ => funext fun g => by simp [mul_left_comm]))

/-- The new leg is carried by the evaluation to multiplication. -/
theorem chainEval_newOp (hev : IsEvaluation ev) {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    (P : HalfBraiding Λ B α M) (θ : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)) (b : Bool)
    (j : H) {W : HadicWeightRep Λ B α} (z : EntryPair W) (c : EntryCoend Λ B α) (m : M)
    (g : H → G) :
    chainEval ev j θ (newOp b P W z (c ⊗ₜ[ℂ⟦X⟧] m)) g =
      ev (EntryCoend.incl W z) (g j) * (ev c (g j) * θ m g) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, ha, ha']
  | tmul φ v =>
    obtain ⟨x, i, e⟩ := exists_legPair_eq b φ v
    rw [← e]
    have h0 : newOp b P W (legPair b W x i) (c ⊗ₜ[ℂ⟦X⟧] m) -
        legTail M b W i (x ⊗ₜ[ℂ⟦X⟧] (c ⊗ₜ[ℂ⟦X⟧] m)) ∈
          varSubmodule (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M) := by
      rw [newOp_legPair, ← LinearMap.map_sub]
      exact map_mem_varSubmodule _ (P.onLast.sub_mem _ _)
    refine (congrFun (apply_eq_of_sub_mem (chainEval ev j θ) h0) g).trans ?_
    change ev (legMul b W (legPair b W x i) c) (g j) * θ m g =
      ev (EntryCoend.incl W (legPair b W x i)) (g j) * (ev c (g j) * θ m g)
    rw [hev.map_legMul hβ, Pi.mul_apply, mul_assoc]

omit hβ in
/-- A new leg is exchanged with an old one that its half braiding passes at a crossing. -/
theorem exchange_newOp_oldOp {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {b b' : Bool}
    {P : HalfBraiding Λ B α M}
    {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M}
    {A₁ A₂ : ∀ W : HadicWeightRep Λ B α,
      EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M)}
    (e₁ : A₁ = newOp b P) (e₂ : A₂ = oldOp A) {W W' : HadicWeightRep Λ B α}
    (i : (legInt b' W).M) (i' : (legInt b W').M)
    (h : ∀ z, P.map (legExt b W') ((legAct A b' W i).lTensor (legExt b W').M z) =
      (legAct A b' W i).lTensor (legExt b W').M (past (legExt b' W).M (P.map (legExt b W'))
        (front M (crossInv (legExt b' W) (legExt b W')) z)))
    (u : (legExt b W').M ⊗[ℂ⟦X⟧] (legExt b' W).M) :
    mulMap (legOp A₁ b W' i') (legOp A₂ b' W i) (crossingOp (legExt b' W) (legExt b W') u) =
      mulMap (legOp A₂ b' W i) (legOp A₁ b W' i')
        (TensorProduct.comm ℂ⟦X⟧ (legExt b W').M (legExt b' W).M u) := by
  subst e₁ e₂
  refine (newOp_exchange b P i' i (f := crossInv (legExt b' W) (legExt b W')) h _).trans ?_
  rw [crossInv_crossingOp]

omit hβ in
/-- A new leg commutes with an old one that its half braiding passes freely. -/
theorem commute_newOp_oldOp {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] (b b' : Bool)
    (P : HalfBraiding Λ B α M)
    {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M}
    (h : ∀ (W Y : HadicWeightRep Λ B α) (i : (legInt b' W).M)
      (z : Y.M ⊗[ℂ⟦X⟧] ((legExt b' W).M ⊗[ℂ⟦X⟧] M)),
      P.map Y ((legAct A b' W i).lTensor Y.M z) =
        (legAct A b' W i).lTensor Y.M
          (past (legExt b' W).M (P.map Y) (front M LinearMap.id z)))
    (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W') :
    Commute (newOp b P W z) (oldOp A W' z') := by
  refine commute_of_mulMap (A := newOp b P) (A' := oldOp A) (b := b) (b' := b')
    (fun W W' i i' u => ?_) W W' z z'
  exact newOp_exchange b P (A := A) (b' := b') i i' (f := LinearMap.id)
    (h W' (legExt b W) i') u

omit hβ in
/-- An exchange of two legs passes to their operators on the last factor. -/
theorem exchange_oldOp {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] {b b' : Bool}
    {A A' : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M}
    {A₁ A₂ : ∀ W : HadicWeightRep Λ B α,
      EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M)}
    (e₁ : A₁ = oldOp A) (e₂ : A₂ = oldOp A') {W W' : HadicWeightRep Λ B α}
    (i : (legInt b' W).M) (i' : (legInt b W').M)
    (u : (legExt b W').M ⊗[ℂ⟦X⟧] (legExt b' W).M)
    (h : mulMap (legOp A b W' i') (legOp A' b' W i) (crossingOp (legExt b' W) (legExt b W') u) =
      mulMap (legOp A' b' W i) (legOp A b W' i')
        (TensorProduct.comm ℂ⟦X⟧ (legExt b W').M (legExt b' W).M u)) :
    mulMap (legOp A₁ b W' i') (legOp A₂ b' W i) (crossingOp (legExt b' W) (legExt b W') u) =
      mulMap (legOp A₂ b' W i) (legOp A₁ b W' i')
        (TensorProduct.comm ℂ⟦X⟧ (legExt b W').M (legExt b' W).M u) := by
  subst e₁ e₂
  rw [mulMap_oldOp, mulMap_oldOp, h]

/-- The operators of either kind are carried by the evaluation to multiplication. -/
theorem chainEval_of_eq (hev : IsEvaluation ev) {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    {P : HalfBraiding Λ B α M} {θ : M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)} {b : Bool}
    {j h : H} {A : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ M}
    {A₁ : ∀ W : HadicWeightRep Λ B α,
      EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ (EntryCoend Λ B α ⊗[ℂ⟦X⟧] M)}
    (e : h = j ∧ A₁ = newOp b P ∨ A₁ = oldOp A ∧
      ∀ (W : HadicWeightRep Λ B α) (z : EntryPair W) (m : M) (g : H → G),
        θ (A W z m) g = ev (EntryCoend.incl W z) (g h) * θ m g)
    {W : HadicWeightRep Λ B α} (z : EntryPair W) (c : EntryCoend Λ B α) (m : M) (g : H → G) :
    chainEval ev j θ (A₁ W z (c ⊗ₜ[ℂ⟦X⟧] m)) g =
      ev (EntryCoend.incl W z) (g h) * (ev c (g j) * θ m g) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, hA⟩
  · exact chainEval_newOp hβ hev P θ b h z c m g
  · change ev c (g j) * θ (A W z m) g = _
    rw [hA, mul_left_comm]

omit hβ in
/-- **The operators of different legs of the adjoined stage commute** at different vertices. -/
theorem pairwise_commute_chainOp {j : H} {l : List H} (hj : j ∉ l)
    (S : LegStage vert side ev l) :
    (j :: l).Pairwise fun c a => vert c ≠ vert a →
      ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W'),
        Commute (chainOp S.op (S.braid (vert j)) (side j) j c W z)
          (chainOp S.op (S.braid (vert j)) (side j) j a W' z') := by
  have hne : ∀ h ∈ l, h ≠ j := fun h hh e => hj (e ▸ hh)
  refine List.pairwise_cons.2 ⟨fun a ha hva => ?_, S.commute.imp_of_mem ?_⟩
  · rw [chainOp_self, chainOp_ne _ _ _ (hne a ha)]
    exact commute_newOp_oldOp (side j) (side a) _
      fun W Y i z => S.push_ne a ha (vert j) hva.symm W Y i z
  · intro c a hc ha h hca W W' z z'
    rw [chainOp_ne _ _ _ (hne c hc), chainOp_ne _ _ _ (hne a ha)]
    exact ((LinearMap.lTensor_comp _ _ _).symm.trans (congrArg
      (LinearMap.lTensorHom (EntryCoend Λ B α)) (h hca W W' z z').eq)).trans
        (LinearMap.lTensor_comp _ _ _)

omit hβ in
/-- **The operators of two legs at one vertex of the adjoined stage exchange.** -/
theorem pairwise_exchange_chainOp {j : H} {l : List H} (hj : j ∉ l)
    (S : LegStage vert side ev l) :
    (j :: l).Pairwise fun c a => vert c = vert a →
      ∀ (W W' : HadicWeightRep Λ B α) (i : (legInt (side a) W).M) (i' : (legInt (side c) W').M)
        (u : (legExt (side c) W').M ⊗[ℂ⟦X⟧] (legExt (side a) W).M),
        mulMap (legOp (chainOp S.op (S.braid (vert j)) (side j) j c) (side c) W' i')
            (legOp (chainOp S.op (S.braid (vert j)) (side j) j a) (side a) W i)
            (crossingOp (legExt (side a) W) (legExt (side c) W') u) =
          mulMap (legOp (chainOp S.op (S.braid (vert j)) (side j) j a) (side a) W i)
            (legOp (chainOp S.op (S.braid (vert j)) (side j) j c) (side c) W' i')
            (TensorProduct.comm ℂ⟦X⟧ (legExt (side c) W').M (legExt (side a) W).M u) := by
  have hne : ∀ h ∈ l, h ≠ j := fun h hh e => hj (e ▸ hh)
  refine List.pairwise_cons.2 ⟨fun a ha heq W W' i i' u => ?_, S.exchange.imp_of_mem ?_⟩
  · exact exchange_newOp_oldOp (chainOp_self S.op (S.braid (vert j)) (side j) j)
      (chainOp_ne S.op (S.braid (vert j)) (side j) (hne a ha)) i i'
      (fun z => heq ▸ S.push_same a ha W (legExt (side j) W') i z) u
  · intro c a hc ha h heq W W' i i' u
    exact exchange_oldOp (chainOp_ne S.op (S.braid (vert j)) (side j) (hne c hc))
      (chainOp_ne S.op (S.braid (vert j)) (side j) (hne a ha)) i i' u (h heq W W' i i' u)

/-- **A leg can be adjoined.** -/
theorem exists_legStage_cons (hev : IsEvaluation ev) {j : H} {l : List H} (hj : j ∉ l)
    (S : LegStage vert side ev l) : Nonempty (LegStage vert side ev (j :: l)) := by
  have : Module.Free ℂ⟦X⟧ (EntryCoend Λ B α) := free_entryCoend
  have := S.free
  have hne : ∀ h ∈ l, h ≠ j := fun h hh e => hj (e ▸ hh)
  refine ⟨{
    M := EntryCoend Λ B α ⊗[ℂ⟦X⟧] S.M
    free := inferInstance
    op := chainOp S.op (S.braid (vert j)) (side j) j
    braid := chainBraid hβ S.braid side vert j
    eval := chainEval ev j S.eval
    vac := EntryCoend.incl (trivial Λ B α)
      ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧] S.vac
    indep := fun v w => chainBraid_independent hβ S.braid S.indep
    natural := ?_, mul := ?_, map_trivial := ?_, push_same := ?_, push_ne := ?_,
    commute := pairwise_commute_chainOp hj S,
    exchange := pairwise_exchange_chainOp hj S, eval_op := ?_, eval_vac := ?_ }⟩
  · intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [chainOp_self]
      exact isEntryNatural_newOp _ _
    · rw [chainOp_ne _ _ _ (hne h hh)]
      exact fun W W' g φ v =>
        congrArg (LinearMap.lTensorHom (EntryCoend Λ B α)) (S.natural h hh W W' g φ v)
  · intro h hh W W' z z'
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [chainOp_self]
      exact newOp_mul hβ _ _ z z'
    · rw [chainOp_ne _ _ _ (hne h hh)]
      exact ((LinearMap.lTensor_comp _ _ _).symm).trans
        (congrArg (LinearMap.lTensorHom (EntryCoend Λ B α)) (S.mul h hh W W' z z'))
  · intro h hh φ v
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [chainOp_self]
      exact newOp_trivial _ _ φ v
    · rw [chainOp_ne _ _ _ (hne h hh)]
      refine (congrArg (LinearMap.lTensorHom (EntryCoend Λ B α))
        (S.map_trivial h hh φ v)).trans ?_
      rw [map_smul]
      exact congrArg (φ v • ·) (LinearMap.lTensor_id _ _)
  · intro h hh W Y i z
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [chainOp_self, chainBraid_self]
      exact newOp_push hβ _ _ i Y z
    · rw [chainOp_ne _ _ _ (hne h hh)]
      exact chainBraid_push_old hβ S.braid (S.push_same h hh W Y i) z
  · intro h hh v hv W Y i z
    rcases List.mem_cons.1 hh with rfl | hh
    · rw [chainOp_self, chainBraid_ne hβ S.braid hv.symm, front_id]
      exact newOp_push_last _ (S.indep v _ hv.symm) i Y z
    · rw [chainOp_ne _ _ _ (hne h hh)]
      exact chainBraid_push_old hβ S.braid (S.push_ne h hh v hv W Y i) z
  · intro h hh W z m g
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, Pi.add_apply, mul_add, ha, hc]
    | tmul c m =>
      exact chainEval_of_eq hβ hev (P := S.braid (vert j)) (b := side j) (A := S.op h)
        ((List.mem_cons.1 hh).elim
          (fun e => .inl ⟨e, by subst e; exact chainOp_self S.op _ _ _⟩)
          fun hl => .inr ⟨chainOp_ne S.op _ _ (hne h hl), S.eval_op h hl⟩) z c m g
  · funext g
    change ev _ (g j) * S.eval S.vac g = 1
    rw [hev.map_trivial, S.eval_vac, Pi.one_apply, Pi.one_apply, one_mul]

omit hβ in
/-- The order at the vertices of a ciliated graph is transitive and irreflexive. -/
theorem exists_rank_lt {V H : Type*} [Finite V] [Finite H]
    (Γ : Combinatorics.CiliatedGraph V H) :
    ∃ r : H → ℕ, ∀ a c, Γ.Before a c → r a < r c := by
  classical
  have := Fintype.ofFinite H
  refine ⟨fun c => (Finset.univ.filter fun x => Γ.Before x c).card, fun a c hac => ?_⟩
  obtain ⟨hv, hlt⟩ := hac
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, ?_, ?_⟩)
  · intro x hx
    obtain ⟨hxa, hxlt⟩ := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, hxa.trans hv, ?_⟩
    let := Γ.order (Γ.vert c)
    have key : ∀ v (hv' : Γ.vert a = v) (e : Γ.vert x = v),
        (Γ.order v).lt ⟨x, e⟩ ⟨a, hv'⟩ := by
      rintro v rfl e
      exact hxlt
    exact lt_trans (key _ hv (hxa.trans hv)) hlt
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ a, hv, hlt⟩
  · intro hmem
    obtain ⟨e, he⟩ := (Finset.mem_filter.1 hmem).2
    let := Γ.order (Γ.vert a)
    exact lt_irrefl _ he

/-- **A system of legs on a free module with a vacuum and an evaluation exists.** -/
theorem exists_isLegSystem (hev : IsEvaluation ev) {V H : Type*} [Finite V] [Finite H]
    (Γ : Combinatorics.CiliatedGraph V H) (side : H → Bool) :
    ∃ (N : Type u) (_ : AddCommGroup N) (_ : Module ℂ⟦X⟧ N)
      (op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N)
      (θ : N →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ((H → G) → ℂ)) (u : N),
      Module.Free ℂ⟦X⟧ N ∧ IsLegSystem Γ.vert side Γ.Before op ∧
      (∀ h (W : HadicWeightRep Λ B α) (z : EntryPair W) (m : N) (g : H → G),
        θ (op h W z m) g = ev (EntryCoend.incl W z) (g h) * θ m g) ∧ θ u = 1 := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨r, hr⟩ := exists_rank_lt Γ
  let l := (Finset.univ : Finset H).toList.mergeSort fun a b => decide (r b ≤ r a)
  have hnd : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ h, h ∈ l := fun h => List.mem_mergeSort.2 (Finset.mem_toList.2 (Finset.mem_univ h))
  have hsort : l.Pairwise fun a b => r b ≤ r a := by
    refine (List.pairwise_mergeSort (le := fun a b => decide (r b ≤ r a)) (fun a b c h h' => ?_)
      (fun a b => ?_) _).imp fun h => of_decide_eq_true h
    · simp only [decide_eq_true_eq] at h h' ⊢
      exact h'.trans h
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  have key : ∀ l : List H, l.Nodup → Nonempty (LegStage Γ.vert side ev l) := by
    intro l hl
    induction l with
    | nil => exact exists_legStage_nil
    | cons j t ih =>
      obtain ⟨hj, ht⟩ := List.nodup_cons.1 hl
      exact exists_legStage_cons hβ hev hj (ih ht).some
  obtain ⟨S⟩ := key l hnd
  refine ⟨S.M, S.addCommGroup, S.module, S.op, S.eval, S.vac, S.free,
    ⟨fun h => S.natural h (hmem h), fun h => S.mul h (hmem h),
      fun h => S.map_trivial h (hmem h), fun h h' hne W W' z z' => ?_,
      fun a c hac W W' i i' u => ?_⟩, fun h => S.eval_op h (hmem h), S.eval_vac⟩
  · have := List.Pairwise.forall_of_forall_of_flip (R := fun c a : H => Γ.vert c ≠ Γ.vert a →
      ∀ (W W' : HadicWeightRep Λ B α) (z : EntryPair W) (z' : EntryPair W'),
        Commute (S.op c W z) (S.op a W' z')) (fun x _ h => absurd rfl h) S.commute
      (S.commute.imp fun {c a} h hne W W' z z' => (h hne.symm W' W z' z).symm)
    exact this (hmem h) (hmem h') hne W W' z z'
  · have hlt := hr a c hac
    have hp := List.Pairwise.and hsort S.exchange
    obtain ⟨ia, hia, ea⟩ := List.getElem_of_mem (hmem a)
    obtain ⟨ic, hic, ec⟩ := List.getElem_of_mem (hmem c)
    rcases lt_trichotomy ia ic with h | h | h
    · have := (List.pairwise_iff_getElem.1 hp ia ic hia hic h).1
      rw [ea, ec] at this
      omega
    · subst h
      rw [ea] at ec
      subst ec
      omega
    · have := (List.pairwise_iff_getElem.1 hp ic ia hic hia h).2
      rw [ea, ec] at this
      exact this hac.1.symm W W' i i' u

end DefectTQFT.FockRosly
