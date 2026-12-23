/-
The action of the graph algebra through the holonomies of a system of legs.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.LegMoves
import Canon.FockRosly.GraphAlgebra
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The graph algebra acts

For a system of legs the operators of the entries of the holonomies of an oriented graph satisfy
the four relations of the graph algebra, hence give an action of it.

## Main results

* `DefectTQFT.FockRosly.exists_algHom_holonomyOp`: the action on the entries is by `holonomyOp`.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph

noncomputable section

namespace DefectTQFT.FockRosly

section Linear

variable {R : Type*} [CommRing R] {X X' Y Y' M M' A N : Type*}
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X'] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Y'] [Module R Y'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup N] [Module R N]

/-- The sum over a basis of the coordinates with the images is that over a basis of the target of
the pulled back coordinates with the elements. -/
theorem sum_coord_apply {J J' : Type*} [Fintype J] [Fintype J'] (b : Module.Basis J R M)
    (c : Module.Basis J' R M') (g : M →ₗ[R] M') (L : Module.Dual R M →ₗ[R] M' →ₗ[R] A) :
    ∑ k, L (b.coord k) (g (b k)) = ∑ l, L (LinearMap.dualMap g (c.coord l)) (c l) := by
  have h : ∀ l, LinearMap.dualMap g (c.coord l) = ∑ k, c.coord l (g (b k)) • b.coord k :=
    fun l => by
      refine b.ext fun i => ?_
      classical
      simp [LinearMap.sum_apply, Finsupp.single_apply]
  simp only [h, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [← c.sum_repr (g (b k))]
  simp only [map_sum, map_smul, Module.Basis.coord_apply]

/-- A product of families after maps is the product of the composites. -/
theorem mulMap_map_apply (f : X →ₗ[R] Module.End R N) (g : X' →ₗ[R] Module.End R N)
    (p : Y →ₗ[R] X) (q : Y' →ₗ[R] X') (u : Y ⊗[R] Y') :
    mulMap f g (TensorProduct.map p q u) = mulMap (f ∘ₗ p) (g ∘ₗ q) u :=
  LinearMap.congr_fun (f := mulMap f g ∘ₗ TensorProduct.map p q)
    (g := mulMap (f ∘ₗ p) (g ∘ₗ q)) (TensorProduct.ext' fun _ _ => rfl) u

/-- A product of sums of families. -/
theorem mulMap_sum_sum {J J' : Type*} [Fintype J] [Fintype J'] (f : J → X →ₗ[R] Module.End R N)
    (g : J' → X' →ₗ[R] Module.End R N) :
    mulMap (∑ k, f k) (∑ l, g l) = ∑ k, ∑ l, mulMap (f k) (g l) :=
  TensorProduct.ext' fun x x' => by
    simp only [mulMap_tmul, LinearMap.sum_apply]
    exact Finset.sum_mul_sum _ _ _ _

end Linear

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {V H : Type*} [Finite V] [Finite H] {Γ : CiliatedGraph V H}
  {N : Type*} [AddCommGroup N] [Module ℂ⟦X⟧ N]
  {op : H → ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N}

variable (op) in
/-- **The holonomy on the factors of the legs in their order.** -/
theorem holonomyOp_comp_edgePair {e : H} {a : Bool} (ha : firstSide Γ e = a)
    (W : HadicWeightRep Λ B α) {J : Type*} [Fintype J] (b : Module.Basis J ℂ⟦X⟧ W.M) :
    holonomyOp Γ op e W ∘ₗ edgePair a W =
      ∑ k, mulMap (legOp (op (Γ.edgeEnd e a)) a W (basisInner b k a))
        (legOp (op (Γ.edgeEnd e (!a))) (!a) W (basisInner b k (!a))) := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.sum_apply]
  subst ha
  by_cases h : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true)
  · have hf : firstSide Γ e = false := if_pos h
    revert x y
    rw [hf]
    intro x y
    refine (holonomyOp_tmul Γ op e W b y x).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [if_pos h]
    rfl
  · have hf : firstSide Γ e = true := if_neg h
    revert x y
    rw [hf]
    intro x y
    refine (holonomyOp_tmul Γ op e W b x y).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [if_neg h]
    rfl

variable (op) in
/-- The product of two holonomies on the factors of the legs in their order. -/
theorem mulMap_holonomyOp_edgePair {e f : H} {a b : Bool} (ha : firstSide Γ e = a)
    (hb : firstSide Γ f = b) {W W' : HadicWeightRep Λ B α} {J J' : Type*} [Fintype J] [Fintype J']
    (bW : Module.Basis J ℂ⟦X⟧ W.M) (bW' : Module.Basis J' ℂ⟦X⟧ W'.M)
    (w : ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
      ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M)) :
    mulMap (holonomyOp Γ op e W) (holonomyOp Γ op f W')
        (TensorProduct.map (edgePair a W) (edgePair b W') w) = ∑ k, ∑ l,
      mulMap
        (mulMap (legOp (op (Γ.edgeEnd e a)) a W (basisInner bW k a))
          (legOp (op (Γ.edgeEnd e (!a))) (!a) W (basisInner bW k (!a))))
        (mulMap (legOp (op (Γ.edgeEnd f b)) b W' (basisInner bW' l b))
          (legOp (op (Γ.edgeEnd f (!b))) (!b) W' (basisInner bW' l (!b)))) w :=
  (mulMap_map_apply _ _ _ _ w).trans ((LinearMap.congr_fun ((congrArg₂ mulMap
    (holonomyOp_comp_edgePair op ha W bW) (holonomyOp_comp_edgePair op hb W' bW')).trans
      (mulMap_sum_sum _ _)) w).trans (by simp only [LinearMap.sum_apply]))

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The plain product of two entries on the factors in their order. -/
theorem pairMul_false_edgePair (a : Bool) (W W' : HadicWeightRep Λ B α) :
    pairMul false W W' ∘ₗ TensorProduct.map (edgePair a W) (edgePair a W') =
      edgePair a (W ⊗ W') ∘ₗ TensorProduct.map (extPlain a W W') (extPlain (!a) W W') ∘ₗ
        (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ (legExt a W).M (legExt (!a) W).M
          (legExt a W').M (legExt (!a) W').M).toLinearMap := by
  cases a <;> exact TensorProduct.ext_fourfold' fun _ _ _ _ => rfl

omit [BraidedCategory (HadicWeightRep Λ B α)] in
/-- The plain product of inner factors of bases is that of the product basis. -/
theorem intPlain_basisInner {W W' : HadicWeightRep Λ B α} {J J' : Type*}
    (b : Module.Basis J ℂ⟦X⟧ W.M) (b' : Module.Basis J' ℂ⟦X⟧ W'.M) (k : J) (l : J') :
    ∀ a, intPlain a W W' (basisInner b k a ⊗ₜ[ℂ⟦X⟧] basisInner b' l a) =
      basisInner (W := W ⊗ W') (b.tensorProduct b') (k, l) a
  | false => (b.tensorProduct b').ext fun i => by
      classical
      change TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (b.coord k ⊗ₜ b'.coord l)
        (b.tensorProduct b' i) = (b.tensorProduct b').coord (k, l) (b.tensorProduct b' i)
      rw [Module.Basis.coord_apply (b.tensorProduct b'), Module.Basis.repr_self,
        Module.Basis.tensorProduct_apply']
      simp [Finsupp.single_apply, Prod.ext_iff]
      split_ifs <;> simp_all
  | true => (Module.Basis.tensorProduct_apply b b' k l).symm

/-- For two different edges a crossing is just the order of the ends. -/
theorem crosses_iff_before {S : Set H} (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f)
    (a b : Bool) : Crosses Γ e.1 f.1 a b ↔ Γ.Before (Γ.edgeEnd f.1 b) (Γ.edgeEnd e.1 a) :=
  ⟨fun h => h.resolve_right fun h' => hne (edgeEnd_injective Γ hS h'.2).1.symm, Or.inl⟩

/-- Two crossings in a row that would put a second leg before the first do not both occur. -/
theorem crossIf_or {p q : Prop} (h : p → q → False) (X Y X' Y' : HadicWeightRep Λ B α) :
    slotFlip (crossIf p X Y) = LinearMap.id ∨ crossIf q X' Y' = LinearMap.id := by
  by_cases hp : p
  · exact Or.inr (crossIf_neg (h hp) X' Y')
  · exact Or.inl (by rw [crossIf_neg hp, slotFlip_id])

variable {side : H → Bool} (hop : IsLegSystem Γ.vert side Γ.Before op) {S : Set H}
  (hS : Γ.IsOrientation S) (hside : ∀ (e : S) a, side (Γ.edgeEnd e.1 a) = a)

include hop in
/-- Naturality of the operators of a holonomy. -/
theorem isEntryNatural_holonomyOp (e : H) : IsEntryNatural (holonomyOp Γ op e) := by
  intro W W' g φ v
  classical
  let b := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let c := Module.Free.chooseBasis ℂ⟦X⟧ W'.M
  rw [holonomyOp_tmul Γ op e W b, holonomyOp_tmul Γ op e W' c]
  let F : Module.Dual ℂ⟦X⟧ W.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N :=
    op (Γ.edgeEnd e false) W ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W.M) W.M).flip v
  let G : W'.M →ₗ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N :=
    op (Γ.edgeEnd e true) W' ∘ₗ TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ W'.M) W'.M φ
  by_cases h : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true)
  · simp only [if_pos h]
    calc _ = ∑ k, ((LinearMap.mul ℂ⟦X⟧ _).compl₁₂ F G) (b.coord k) (g.hom (b k)) :=
          Finset.sum_congr rfl fun k _ =>
            congrArg (_ * ·) (hop.natural _ W W' g φ (b k))
      _ = _ := by
          rw [sum_coord_apply b c g.hom]
          exact Finset.sum_congr rfl fun l _ =>
            congrArg (· * _) (hop.natural _ W W' g (c.coord l) v)
  · simp only [if_neg h]
    calc _ = ∑ k, ((LinearMap.mul ℂ⟦X⟧ _).compl₁₂ G F).flip (b.coord k) (g.hom (b k)) :=
          Finset.sum_congr rfl fun k _ =>
            congrArg (· * _) (hop.natural _ W W' g φ (b k))
      _ = _ := by
          rw [sum_coord_apply b c g.hom]
          exact Finset.sum_congr rfl fun l _ =>
            congrArg (_ * ·) (hop.natural _ W W' g (c.coord l) v)

include hop in
/-- The holonomy in the trivial representation. -/
theorem holonomyOp_trivial (e : H) (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M)
    (v : (trivial Λ B α).M) :
    holonomyOp Γ op e (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = algebraMap ℂ⟦X⟧ _ (φ v) := by
  refine (holonomyOp_tmul Γ op e _ (Module.Basis.singleton Unit ℂ⟦X⟧) φ v).trans ?_
  rw [Fintype.sum_unique]
  erw [hop.map_trivial, hop.map_trivial]
  have hφ : ∀ (ψ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (w : ℂ⟦X⟧), ψ w = ψ 1 * w := fun ψ w => by
    rw [mul_comm, ← smul_eq_mul w, ← map_smul, smul_eq_mul, mul_one]
  have hb : (Module.Basis.singleton Unit ℂ⟦X⟧).coord default v = v :=
    Module.Basis.singleton_repr _ _ _ _
  have h1 : Module.Basis.singleton Unit ℂ⟦X⟧ default = (1 : ℂ⟦X⟧) :=
    Module.Basis.singleton_apply _ _ _
  refine LinearMap.ext fun x => ?_
  split_ifs <;>
    simp only [Module.algebraMap_end_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_smul] <;>
    first
    | exact congrArg (· • x) ((congrArg₂ (· * ·) (congrArg φ h1) hb).trans (hφ φ v).symm)
    | exact congrArg (· • x)
        ((mul_comm _ _).trans ((congrArg₂ (· * ·) (congrArg φ h1) hb).trans (hφ φ v).symm))

include hop hS hside in
/-- **The exchange relation of two edges holds.** -/
theorem holonomyOp_exchange {e f : S} (hne : e ≠ f) (W W' : HadicWeightRep Λ B α)
    (z : EntrySpace W) (z' : EntrySpace W') :
    mulMap (holonomyOp Γ op e.1 W) (holonomyOp Γ op f.1 W')
        (Γ.reorder e.1 f.1 W W' (z ⊗ₜ[ℂ⟦X⟧] z')) =
      mulMap (holonomyOp Γ op f.1 W') (holonomyOp Γ op e.1 W)
        (Γ.reorder f.1 e.1 W' W (z' ⊗ₜ[ℂ⟦X⟧] z)) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, firstSide Γ e.1 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, firstSide Γ f.1 = b := ⟨_, rfl⟩
  obtain ⟨u, rfl⟩ := edgePair_surjective a W z
  obtain ⟨u', rfl⟩ := edgePair_surjective b W' z'
  let bW := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let bW' := Module.Free.chooseBasis ℂ⟦X⟧ W'.M
  have e₁ := LinearMap.congr_fun (reorder_edgePair W W' a b Γ (e := e.1) (f := f.1) ha hb)
    (u ⊗ₜ[ℂ⟦X⟧] u')
  have e₂ := LinearMap.congr_fun (reorder_edgePair W' W b a Γ (e := f.1) (f := e.1) hb ha)
    (u' ⊗ₜ[ℂ⟦X⟧] u)
  simp only [LinearMap.comp_apply, map_tmul] at e₁ e₂
  refine (congrArg _ e₁).trans ((mulMap_holonomyOp_edgePair op ha hb bW bW' _).trans
    (Eq.trans ?_ ((congrArg _ e₂).trans
      (mulMap_holonomyOp_edgePair op hb ha bW' bW _)).symm))
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hea : ¬Γ.Before (Γ.edgeEnd e.1 !a) (Γ.edgeEnd e.1 a) := ha ▸ not_before_firstSide Γ e.1
  have hfb : ¬Γ.Before (Γ.edgeEnd f.1 !b) (Γ.edgeEnd f.1 b) := hb ▸ not_before_firstSide Γ f.1
  have mv : ∀ x y, Γ.edgeEnd e.1 x ≠ Γ.edgeEnd f.1 y := fun x y h =>
    hne (edgeEnd_injective Γ hS h).1
  have E := mulMap_pairs_exchange
    (leg_move hop (mv (!a) b) (hside e _) (hside f _) (basisInner bW k (!a)) (basisInner bW' l b))
    (leg_move hop (mv a b) (hside e _) (hside f _) (basisInner bW k a) (basisInner bW' l b))
    (leg_move hop (mv (!a) (!b)) (hside e _) (hside f _) (basisInner bW k (!a))
      (basisInner bW' l (!b)))
    (leg_move hop (mv a (!b)) (hside e _) (hside f _) (basisInner bW k a) (basisInner bW' l (!b)))
    (crossIf_or (fun p q => hea (before_trans Γ p q)) _ _ _ _)
    (crossIf_or (fun p q => hfb (before_trans Γ q p)) _ _ _ _)
    (crossIf_or (fun p q => hfb (before_trans Γ q p)) _ _ _ _)
    (crossIf_or (fun p q => hea (before_trans Γ p q)) _ _ _ _)
  have hk : ∀ x y, Crosses Γ e.1 f.1 x y = Γ.Before (Γ.edgeEnd f.1 y) (Γ.edgeEnd e.1 x) :=
    fun x y => propext (crosses_iff_before hS hne x y)
  have hd : ∀ x y, Crosses Γ f.1 e.1 y x = Γ.Before (Γ.edgeEnd e.1 x) (Γ.edgeEnd f.1 y) :=
    fun x y => propext (crosses_iff_before hS hne.symm y x)
  rw [hk, hk, hk, hk, hd, hd, hd, hd]
  have hE := LinearMap.congr_fun E (u ⊗ₜ[ℂ⟦X⟧] u')
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hE
  rw [hE]
  refine congrArg _ ?_
  have hc := LinearMap.congr_fun (comm_comp_slots
    (crossIf (Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 !b)) (legExt a W) (legExt (!b) W'))
    (crossIf (Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)) (legExt a W) (legExt b W'))
    (crossIf (Γ.Before (Γ.edgeEnd e.1 !a) (Γ.edgeEnd f.1 !b)) (legExt (!a) W) (legExt (!b) W'))
    (crossIf (Γ.Before (Γ.edgeEnd e.1 !a) (Γ.edgeEnd f.1 b)) (legExt (!a) W) (legExt b W')))
    (u ⊗ₜ[ℂ⟦X⟧] u')
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at hc
  convert hc using 1

include hop hS hside in
/-- **The product relation of one edge holds.** -/
theorem holonomyOp_mul (e : S) (W W' : HadicWeightRep Λ B α) (z : EntrySpace W)
    (z' : EntrySpace W') :
    mulMap (holonomyOp Γ op e.1 W) (holonomyOp Γ op e.1 W')
        (Γ.reorder e.1 e.1 W W' (z ⊗ₜ[ℂ⟦X⟧] z')) =
      holonomyOp Γ op e.1 (W ⊗ W') (pairMul false W W' (z ⊗ₜ[ℂ⟦X⟧] z')) := by
  classical
  let a := firstSide Γ e.1
  obtain ⟨u, rfl⟩ := edgePair_surjective a W z
  obtain ⟨u', rfl⟩ := edgePair_surjective a W' z'
  let bW := Module.Free.chooseBasis ℂ⟦X⟧ W.M
  let bW' := Module.Free.chooseBasis ℂ⟦X⟧ W'.M
  have e₁ := LinearMap.congr_fun (reorder_edgePair W W' a a Γ (e := e.1) (f := e.1) rfl rfl)
    (u ⊗ₜ[ℂ⟦X⟧] u')
  have e₂ := LinearMap.congr_fun (pairMul_false_edgePair a W W') (u ⊗ₜ[ℂ⟦X⟧] u')
  simp only [LinearMap.comp_apply, map_tmul] at e₁ e₂
  refine (congrArg _ e₁).trans ((mulMap_holonomyOp_edgePair op rfl rfl bW bW' _).trans
    (Eq.trans ?_ ((congrArg _ e₂).trans (LinearMap.congr_fun (holonomyOp_comp_edgePair op rfl
      (W ⊗ W') (bW.tensorProduct bW')) _)).symm))
  refine Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hne : Γ.edgeEnd e.1 (!a) ≠ Γ.edgeEnd e.1 a := fun h =>
    Bool.not_ne_self a (edgeEnd_injective Γ hS h).2
  have hP : ¬(Crosses Γ e.1 e.1 a (!a)) := by
    rintro (h | ⟨-, h⟩)
    exacts [not_before_firstSide Γ _ h, hne h]
  have h₂₁ : Crosses Γ e.1 e.1 (!a) a ↔ Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 (!a)) :=
    ⟨fun h => h.resolve_right fun h' => hne h'.2.symm, Or.inl⟩
  have hx : ∀ x, Crosses Γ e.1 e.1 x x ↔ x = true := fun x =>
    ⟨fun h => (h.resolve_left fun h' => before_ne Γ h' rfl).1, fun h => Or.inr ⟨h, rfl⟩⟩
  rw [crossIf_neg hP, slot12_id, mul_one]
  simp only [h₂₁, hx]
  have hm := leg_move hop hne (hside e _) (hside e _) (basisInner bW k (!a)) (basisInner bW' l a)
  rw [crossIf_neg (not_before_firstSide Γ e.1 : ¬Γ.Before (Γ.edgeEnd e.1 !a) (Γ.edgeEnd e.1 a)),
    slotFlip_id, LinearMap.comp_id] at hm
  refine (LinearMap.congr_fun (mulMap_pairs_merge hm
    (leg_merge hop (hside e _) (basisInner bW k a) (basisInner bW' l a))
    (leg_merge hop (hside e _) (basisInner bW k (!a)) (basisInner bW' l (!a)))) _).trans ?_
  rw [intPlain_basisInner, intPlain_basisInner]
  rfl

include hop hS hside in
/-- **The graph algebra acts through the holonomies.** -/
theorem exists_algHom_holonomyOp :
    ∃ Φ : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ N,
      ∀ (e : S) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Φ (RelationAlgebra.mk Γ S (freeEntry S e W z)) = holonomyOp Γ op e.1 W z := by
  let _ := Classical.decEq (S × HadicWeightRep Λ B α)
  let Ψ := TensorAlgebra.lift ℂ⟦X⟧
    (DirectSum.toModule ℂ⟦X⟧ (S × HadicWeightRep Λ B α) (Module.End ℂ⟦X⟧ N)
      (M := fun p => EntrySpace p.2) fun p => holonomyOp Γ op p.1.1 p.2)
  have hΨ : ∀ (e : S) W z, Ψ (freeEntry S e W z) = holonomyOp Γ op e.1 W z := fun e W z => by
    simp only [Ψ, freeEntry, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
    exact DirectSum.toModule_lof ℂ⟦X⟧ (M := fun p : S × HadicWeightRep Λ B α => EntrySpace p.2)
      (φ := fun p => holonomyOp Γ op p.1.1 p.2) (e, W) z
  have hP : ∀ (e f : S) W W' u, Ψ (freeProduct S e f W W' u) =
      mulMap (holonomyOp Γ op e.1 W) (holonomyOp Γ op f.1 W') u := fun e f W W' u =>
    LinearMap.congr_fun (f := Ψ.toLinearMap ∘ₗ freeProduct S e f W W')
      (g := mulMap (holonomyOp Γ op e.1 W) (holonomyOp Γ op f.1 W'))
      (TensorProduct.ext' fun x y =>
        (map_mul Ψ _ _).trans (congrArg₂ (· * ·) (hΨ e W x) (hΨ f W' y))) u
  refine ⟨RingQuot.liftAlgHom ℂ⟦X⟧ ⟨Ψ, ?_⟩, fun e W z =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ⟦X⟧ Ψ _ _).trans (hΨ e W z)⟩
  rintro x y (⟨e, W, W', g, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
    ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨e, f, hne, W, W', z, z', rfl, rfl⟩)
  · rw [hΨ, hΨ]; exact isEntryNatural_holonomyOp hop e.1 W W' g φ v
  · rw [hΨ, AlgHom.commutes]; exact holonomyOp_trivial hop e.1 φ v
  · rw [hP, hΨ]; exact holonomyOp_mul hop hS hside e W W' (φ ⊗ₜ v) (ψ ⊗ₜ w)
  · rw [hP, hP]; exact holonomyOp_exchange hop hS hside hne W W' z z'

end DefectTQFT.FockRosly
