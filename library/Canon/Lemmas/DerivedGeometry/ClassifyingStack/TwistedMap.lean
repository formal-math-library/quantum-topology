import Canon.DerivedGeometry.Representation.Equivariant
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Extension
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# Multilinear maps twisted by a map of algebras and a point

A multilinear map `μ` of complexes of comodules, a map of algebras `f : R → S` and a point `g` of
the group over `S` give the map of extensions of scalars over `f` that is `g · μ` on the elements
`1 ⊗ x`.  When `μ` is equivariant these maps carry the action of a point over `R` to the action
of the product of the points.

## Main results

* `DerivedGeometry.ComoduleComplex.twistMap`, with `twistMap_apply`.
* `DerivedGeometry.ComoduleComplex.twistMap_twistTuple`: equivariance.
-/

universe u

open CategoryTheory DerivedGeometry.Koszul
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {R S : CommAlgCat.{u} k} {p : ℕ} {φ : (groundAlgebra k).obj ⟶ (groundAlgebra k).obj}
  {M : Fin p → ComoduleComplex k H} {T : Finset (Fin p)} {N : ComoduleComplex k H}

/-- The action of a point is linear over the ground field, read on the extension. -/
theorem twist_smul (g : H →ₐ[k] S) (c : k) (v : N.toComod.carrier) :
    N.twist g (c • v) = algebraMap k S c • N.twist g v := by
  rw [map_smul, algebraMap_smul]

/-- A multilinear map of complexes followed by the action of a point. -/
def twistValue (g : H →ₐ[k] S)
    (μ : MultilinearMap φ (fun a => (M a).toDGModule) T N.toDGModule) :
    MultilinearMap (unitMap S) (fun a => (M a).toDGModule) T (N.extension S) where
  toFun x := N.twist g (μ.toFun x)
  mem' x := N.twist_mem g (μ.mem' x)
  congr' h := congrArg (N.twist g) (μ.congr' h)
  map_add' ha x _ u v hu hv :=
    (congrArg (N.twist g) (μ.map_add' ha x u v hu hv)).trans (map_add (N.twist g) _ _)
  map_smul' {a} ha x e r hr := by
    refine (congrArg (N.twist g) (μ.map_smul' ha x r hr)).trans ((map_zsmul (N.twist g) _ _).trans
      ?_)
    refine congrArg (fun w : (Σ n, N.IndexIn n) →₀ S =>
      ((e * before T a fun b => (x b).degree).negOnePow : ℤ) • w) ?_
    refine (congrArg (fun c : k => N.twist g (c • μ.toFun x))
      (show φ.toAlgHom r = r from φ.toAlgHom.commutes r)).trans ?_
    rw [show (unitMap S).toAlgHom r = algebraMap k S r from (unitMap S).toAlgHom.commutes r]
    exact twist_smul g r _
  d_apply' x := by
    refine ((N.twist_diff g (μ.toFun x)).symm.trans (congrArg (N.twist g) (μ.d_apply' x))).trans ?_
    exact (map_sum (N.twist g) _ _).trans (Finset.sum_congr rfl fun c _ => map_zsmul _ _ _)

/-- The map of extensions of scalars over `f` given by a multilinear map and a point. -/
def twistMap (f : R ⟶ S) (g : H →ₐ[k] S)
    (μ : MultilinearMap φ (fun a => (M a).toDGModule) T N.toDGModule) :
    MultilinearMap (CommDGAlgCat.ofAlgebraMap f.hom).hom (fun a => (M a).extension R) T
      (N.extension S) :=
  extend _ (twistValue g μ)

theorem twistMap_apply (f : R ⟶ S) (g : H →ₐ[k] S)
    (μ : MultilinearMap φ (fun a => (M a).toDGModule) T N.toDGModule)
    (x : ∀ a, (M a).toDGModule.Homog) :
    (twistMap f g μ).toFun (extensionTuple R x) = N.twist g (μ.toFun x) :=
  extend_apply _ x

/-- The action of a point on a tuple of elements. -/
def twistTuple (g : H →ₐ[k] R) (x : ∀ a, (M a).toDGModule.Homog) (a : Fin p) :
    ((M a).extension R).Homog :=
  ⟨(x a).degree, (M a).twist g (x a).val, (M a).twist_mem g (x a).mem⟩

/-- An expansion at a position of `T`, evaluated at a point, in its degree. -/
def evalPart (g : H →ₐ[k] R) (x : ∀ a, (M a).toDGModule.Homog)
    (E : ∀ a : {a // a ∈ T}, Expansion (M a) (x a).degree) (a : Fin p) :
    ((M a).extension R).deg (x a).degree :=
  if h : a ∈ T then
    ⟨(M a).evalTensor g (((M a).deg (x a).degree).subtype.rTensor H (E ⟨a, h⟩).toTensor),
      (M a).evalTensor_mem g _⟩
  else ⟨(M a).toExtension R (x a).val, (M a).toExtension_mem R (x a).mem⟩

/-- Expansions at the positions of `T`, evaluated at a point. -/
def evalTuple (g : H →ₐ[k] R) (x : ∀ a, (M a).toDGModule.Homog)
    (E : ∀ a : {a // a ∈ T}, Expansion (M a) (x a).degree) (a : Fin p) :
    ((M a).extension R).Homog :=
  ⟨(x a).degree, (evalPart g x E a).1, (evalPart g x E a).2⟩

theorem evalTuple_val (g : H →ₐ[k] R) (x : ∀ a, (M a).toDGModule.Homog)
    (E : ∀ a : {a // a ∈ T}, Expansion (M a) (x a).degree) (a : {a // a ∈ T}) :
    (evalTuple g x E a.1).val =
      (M a.1).evalTensor g (((M a.1).deg (x a.1).degree).subtype.rTensor H (E a).toTensor) :=
  congrArg Subtype.val (dif_pos a.2)

/-- An expansion with one term and coefficient one. -/
theorem toTensor_single (x : ∀ a, (M a).toDGModule.Homog) (a : {a // a ∈ T})
    (y : (M a.1).deg (x a.1).degree) (h : H) :
    Expansion.toTensor (M := M a.1) ⟨1, fun _ => (y, h)⟩ = y ⊗ₜ[k] h :=
  Fin.sum_univ_one _

variable (f : R ⟶ S) (g : H →ₐ[k] R) (g' : H →ₐ[k] S)
  (μ : MultilinearMap φ (fun a => (M a).toDGModule) T N.toDGModule)

/-- The twist of a value, times the image of a coefficient. -/
def pushTensor : N.toComod.carrier ⊗[k] H →ₗ[k] ((Σ n, N.IndexIn n) →₀ S) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun w h => f.hom (g h) • N.twist g' w)
    (fun w w' h => by rw [map_add, smul_add])
    (fun c w h => by rw [map_smul, smul_comm])
    (fun w h h' => by rw [map_add, map_add, add_smul])
    (fun c w h => by rw [map_smul, map_smul, smul_assoc]))

theorem pushTensor_tmul (w : N.toComod.carrier) (h : H) :
    pushTensor f g g' (w ⊗ₜ[k] h) = f.hom (g h) • N.twist g' w :=
  rfl

theorem pushTensor_valueAt_tmul {a : {a // a ∈ T}} (x : ∀ b, (M b).toDGModule.Homog)
    (E : ∀ b : {b // b ≠ a}, Expansion (M b.1) (x b.1).degree) (y : (M a.1).deg (x a.1).degree)
    (h : H) :
    pushTensor f g g' (valueAt μ (a := a) x E (y ⊗ₜ[k] h)) =
      f.hom (g h) • pushTensor f g g' (valueAt μ (a := a) x E (y ⊗ₜ[k] 1)) := by
  rw [valueAt, TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    LinearMap.mk₂_apply, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pushTensor_tmul, pushTensor_tmul, one_mul, map_mul, map_mul, mul_smul]

/-- A map twisted by a point takes evaluated expansions to the value on expansions, pushed. -/
theorem twistMap_evalTuple (x : ∀ a, (M a).toDGModule.Homog)
    (E : ∀ a : {a // a ∈ T}, Expansion (M a) (x a).degree) :
    (twistMap f g' μ).toFun (evalTuple g x E) =
      pushTensor f g g' (valueOnExpansions μ x E) := by
  classical
  suffices key : ∀ U : Finset {a // a ∈ T},
      ∀ E : ∀ a : {a // a ∈ T}, Expansion (M a) (x a).degree,
      (∀ a, a ∉ U → ∃ y, (E a).toTensor = y ⊗ₜ[k] (1 : H)) →
        (twistMap f g' μ).toFun (evalTuple g x E) =
          pushTensor f g g' (valueOnExpansions μ x E) from
    key Finset.univ E fun a ha => absurd (Finset.mem_univ a) ha
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro E hE
    choose y hy using fun a => hE a (Finset.notMem_empty a)
    let x' : ∀ a, (M a).toDGModule.Homog := fun a =>
      { degree := (x a).degree
        val := if h : a ∈ T then (y ⟨a, h⟩).1 else (x a).val
        mem := by
          by_cases h : a ∈ T
          · rw [dif_pos h]
            exact (y ⟨a, h⟩).2
          · rw [dif_neg h]
            exact (x a).mem }
    have hx' : ∀ a : {a // a ∈ T}, (⟨(x' a.1).val, (x' a.1).mem⟩ : (M a.1).deg (x a.1).degree) =
        y a := fun a => Subtype.ext (dif_pos a.2)
    have hl : (twistMap f g' μ).toFun (evalTuple g x E) =
        (twistMap f g' μ).toFun (extensionTuple R x') := by
      refine (twistMap f g' μ).congr' fun a ha => DGModule.Homog.ext rfl ?_
      refine (evalTuple_val g x E ⟨a, ha⟩).trans ?_
      rw [hy, LinearMap.rTensor_tmul, evalTensor_tmul, map_one, one_smul]
      exact congrArg ((M a).toExtension R) (congrArg Subtype.val (hx' ⟨a, ha⟩)).symm
    have hr : valueOnExpansions μ x E = μ.toFun x' ⊗ₜ[k] (1 : H) := by
      refine (valueOnExpansions_congr μ x E (oneTerm x' fun _ => 1) fun a => ?_).trans ?_
      · rw [hy]
        refine Eq.trans ?_ (toTensor_oneTerm x' (fun _ => 1) a).symm
        exact congrArg (fun w : (M a.1).deg (x a.1).degree => w ⊗ₜ[k] (1 : H)) (hx' a).symm
      · refine Eq.trans ?_ ((valueOnExpansions_oneTerm μ x' fun _ => 1).trans
          (by rw [Finset.prod_const_one]))
        refine Finset.sum_congr rfl fun c _ => ?_
        refine congrArg (fun w => w ⊗ₜ[k] _) (μ.congr' fun a ha => ?_)
        rw [replaceAt_of_mem _ _ ha, replaceAt_of_mem _ _ ha]
    rw [hl, hr, twistMap_apply, pushTensor_tmul, map_one, map_one, one_smul]
  | insert a U haU ih =>
    intro E hE
    let E' : ∀ b : {b // b ≠ a}, Expansion (M b.1) (x b.1).degree := fun b => E b.1
    let v : (M a.1).deg (x a.1).degree ⊗[k] H → ((M a.1).extension R).Homog := fun t =>
      ⟨(x a.1).degree, (M a.1).evalTensor g (((M a.1).deg (x a.1).degree).subtype.rTensor H t),
        (M a.1).evalTensor_mem g t⟩
    suffices step : ∀ t, (twistMap f g' μ).toFun (DGModule.slot (evalTuple g x E) a.1 (v t)) =
        pushTensor f g g' (valueAt μ (a := a) x E' t) by
      rw [valueOnExpansions_eq_valueAt μ (a := a) x E, ← step]
      refine (twistMap f g' μ).congr' fun b hb => ?_
      rcases eq_or_ne b a.1 with rfl | hne
      · rw [DGModule.slot, Function.update_self]
        exact DGModule.Homog.ext rfl (evalTuple_val g x E a)
      · rw [DGModule.slot, Function.update_of_ne hne]
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      refine Eq.trans (congrArg (twistMap f g' μ).toFun ?_)
        ((twistMap f g' μ).inSlot a.2 (evalTuple g x E) (x a.1).degree).map_zero
      exact congrArg (DGModule.slot _ a.1) (DGModule.Homog.ext rfl (by simp [v]; rfl))
    | add t t' ht ht' =>
      rw [map_add, map_add, ← ht, ← ht']
      refine Eq.trans (congrArg (twistMap f g' μ).toFun ?_)
        ((twistMap f g' μ).map_add' a.2 (evalTuple g x E) (v t).val (v t').val (v t).mem (v t').mem)
      exact congrArg (DGModule.slot _ a.1) (DGModule.Homog.ext rfl (by simp [v]; rfl))
    | tmul y h =>
      rw [pushTensor_valueAt_tmul]
      let E₁ := Function.update E a ⟨1, fun _ => (y, 1)⟩
      have h₁ : (twistMap f g' μ).toFun (DGModule.slot (evalTuple g x E) a.1 (v (y ⊗ₜ 1))) =
          pushTensor f g g' (valueAt μ (a := a) x E' (y ⊗ₜ[k] 1)) := by
        have hne : ∀ b : {b // b ≠ a}, E₁ b.1 = E' b := fun b =>
          Function.update_of_ne b.2 _ _
        have hself : (E₁ a).toTensor = y ⊗ₜ[k] (1 : H) := by
          rw [show E₁ a = ⟨1, fun _ => (y, 1)⟩ from Function.update_self _ _ _]
          exact toTensor_single x a y 1
        have hU : ∀ b, b ∉ U → ∃ z, (E₁ b).toTensor = z ⊗ₜ[k] (1 : H) := by
          intro b hb
          by_cases hba : b = a
          · subst hba
            exact ⟨y, hself⟩
          · rw [show E₁ b = E b from Function.update_of_ne hba _ _]
            exact hE b (by simp [hba, hb])
        have := ih E₁ hU
        rw [valueOnExpansions_eq_valueAt μ (a := a) x E₁, hself, funext hne] at this
        refine Eq.trans ?_ this
        refine (twistMap f g' μ).congr' fun b hb => ?_
        rcases eq_or_ne b a.1 with rfl | hba
        · rw [DGModule.slot, Function.update_self]
          refine DGModule.Homog.ext rfl ?_
          rw [evalTuple_val g x E₁ a, hself]
        · rw [DGModule.slot, Function.update_of_ne hba]
          refine DGModule.Homog.ext rfl ?_
          rw [evalTuple_val g x E ⟨b, hb⟩, evalTuple_val g x E₁ ⟨b, hb⟩,
            show E₁ ⟨b, hb⟩ = E ⟨b, hb⟩ from
              Function.update_of_ne (fun e => hba (congrArg Subtype.val e)) _ _]
      rw [← h₁]
      let z := DGModule.slot (evalTuple g x E) a.1 (v (y ⊗ₜ 1))
      have hz : z a.1 = v (y ⊗ₜ 1) := Function.update_self _ _ _
      refine Eq.trans (congrArg (twistMap f g' μ).toFun ?_)
        (((twistMap f g' μ).map_smul' a.2 z (g h) (scalar_mem (g h))).trans ?_)
      · rw [hz, DGModule.slot, DGModule.slot,
          show z = Function.update (evalTuple g x E) a.1 (v (y ⊗ₜ 1)) from rfl,
          Function.update_idem]
        refine congrArg _ (DGModule.Homog.ext (zero_add _).symm ?_)
        change (M a.1).evalTensor g ((M a.1).deg (x a.1).degree |>.subtype.rTensor H (y ⊗ₜ h)) =
          g h • (M a.1).evalTensor g ((M a.1).deg (x a.1).degree |>.subtype.rTensor H (y ⊗ₜ 1))
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, evalTensor_tmul, evalTensor_tmul,
          map_one, one_smul]
      · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
        rfl

/-- A map twisted by a point takes the action of a point to that of the product, when the map is
equivariant. -/
theorem twistMap_twistTuple (hμ : IsEquivariant (M := M) μ)
    (x : ∀ a, (M a).toDGModule.Homog) :
    (twistMap f g' μ).toFun (twistTuple g x) =
      N.twist (WithConv.ofConv (WithConv.toConv g' * WithConv.toConv (f.hom.comp g)))
        (μ.toFun x) := by
  choose E hE using fun a : {a // a ∈ T} => exists_expands (M a.1) (x a.1).mem
  rw [← N.evalTensor_twist (f.hom.comp g) g' (pushTensor f g g') fun _ _ => rfl,
    hμ x E hE, ← twistMap_evalTuple]
  refine (twistMap f g' μ).congr' fun a ha => DGModule.Homog.ext rfl ?_
  rw [evalTuple_val g x E ⟨a, ha⟩]
  exact congrArg ((M a).evalTensor g) (hE ⟨a, ha⟩)

end DerivedGeometry.ComoduleComplex
