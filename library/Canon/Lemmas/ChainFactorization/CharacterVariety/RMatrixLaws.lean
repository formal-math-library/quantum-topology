import Canon.Lemmas.ChainFactorization.CharacterVariety.Twist
import Canon.QuantumGroup.LusztigRepDual

/-!
# Laws of a family of R-matrices of `Rep_q^fd(G)`

A family of invertible endomorphisms `R U V` of the products `U ⊗ V` is an R-matrix family when
it is natural, trivial next to the unit object, satisfies the two hexagons, and its composite with
the exchange of the factors is an isomorphism `U ⊗ V ≅ V ⊗ U`.  Its two crossings, `R` and the
inverse of `R₂₁`, are R-matrix families and satisfy the Yang–Baxter equations with each other,
and twisting by an R-matrix is bijective.

## Main definitions and results

* `ChainFactorization.IsRMatrixFamily`: the laws.
* `ChainFactorization.crossing`: the two crossings.
* `ChainFactorization.IsRMatrixFamily.braid_left`, `braid_right`: the Yang–Baxter equations.
* `ChainFactorization.IsRMatrixFamily.twist_untwist`: twisting is bijective.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

universe u

noncomputable section

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- A family of invertible endomorphisms of the tensor products of two objects. -/
abbrev RFamily (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) :=
  ∀ U V : FreeLusztigRep G k q, (Module.End k (U.obj.V ⊗[k] V.obj.V))ˣ

/-- The laws of an R-matrix. -/
structure IsRMatrixFamily (R : RFamily G k q) : Prop where
  natural : ∀ {U U' V V' : FreeLusztigRep G k q} (f : U ⟶ U') (g : V ⟶ V'),
    TensorProduct.map f.hom.1 g.hom.1 ∘ₗ (R U V).1 =
      (R U' V').1 ∘ₗ TensorProduct.map f.hom.1 g.hom.1
  unit_left : ∀ V : FreeLusztigRep G k q, R (𝟙_ _) V = 1
  unit_right : ∀ U : FreeLusztigRep G k q, R U (𝟙_ _) = 1
  tensor_left : ∀ (U V W : FreeLusztigRep G k q) (x : (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V),
      (R (U ⊗ V) W).1 x =
    Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1
      (Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W).1 x)
  tensor_right : ∀ (U V W : FreeLusztigRep G k q) (x : (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V),
    (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V).symm
      ((R U (V ⊗ W)).1 (TensorProduct.assoc k U.obj.V V.obj.V W.obj.V x)) =
    Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1
      (Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 x)
  exists_iso : ∀ U V : FreeLusztigRep G k q, ∃ c : U ⊗ V ≅ V ⊗ U, c.hom.hom.1 =
    (TensorProduct.comm k U.obj.V V.obj.V).toLinearMap ∘ₗ (R U V).1

/-- The family `R₂₁`. -/
def flipFamily (R : RFamily G k q) : RFamily G k q := fun U V =>
  Units.map ((TensorProduct.comm k V.obj.V U.obj.V).conjAlgEquiv k).toAlgHom.toMonoidHom (R V U)

/-- The crossings of a family: `R` and the inverse of `R₂₁`. -/
def crossing (R : RFamily G k q) : Bool → RFamily G k q
  | true => R
  | false => fun U V => (flipFamily R U V)⁻¹

/-- A unit applied to the value of its inverse. -/
theorem inv_apply_eq {M : Type*} [AddCommGroup M] [Module k M] (a : (Module.End k M)ˣ) {x y : M}
    (h : a.1 y = x) : a⁻¹.1 x = y := by
  rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- An image of a unit applied to the image of its inverse. -/
theorem map_apply_inv {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (p : Module.End k M →ₐ[k] Module.End k N) (a : (Module.End k M)ˣ) (x : N) :
    p a.1 (p a⁻¹.1 x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]

namespace IsRMatrixFamily

variable {R : RFamily G k q} (hR : IsRMatrixFamily R)

include hR

theorem natural_inv {U U' V V' : FreeLusztigRep G k q} (f : U ⟶ U') (g : V ⟶ V') :
    TensorProduct.map f.hom.1 g.hom.1 ∘ₗ (R U V)⁻¹.1 =
      (R U' V')⁻¹.1 ∘ₗ TensorProduct.map f.hom.1 g.hom.1 :=
  calc _ = ((R U' V')⁻¹.1 * (R U' V').1) ∘ₗ TensorProduct.map f.hom.1 g.hom.1 ∘ₗ (R U V)⁻¹.1 := by
        rw [Units.inv_mul]; rfl
    _ = (R U' V')⁻¹.1 ∘ₗ (TensorProduct.map f.hom.1 g.hom.1 ∘ₗ (R U V).1) ∘ₗ (R U V)⁻¹.1 := by
        rw [hR.natural f g]; rfl
    _ = (R U' V')⁻¹.1 ∘ₗ TensorProduct.map f.hom.1 g.hom.1 ∘ₗ ((R U V).1 * (R U V)⁻¹.1) := rfl
    _ = _ := by rw [Units.mul_inv]; rfl

/-- The inverse of `R₂₁` is an R-matrix family. -/
theorem flip_inv : IsRMatrixFamily fun U V => (flipFamily R U V)⁻¹ where
  natural {U U' V V'} f g := by
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun (hR.natural_inv g f)
      (TensorProduct.comm k U.obj.V V.obj.V x)
    have hc : ∀ y : V.obj.V ⊗[k] U.obj.V, TensorProduct.map f.hom.1 g.hom.1
        (TensorProduct.comm k _ _ y) =
          TensorProduct.comm k _ _ (TensorProduct.map g.hom.1 f.hom.1 y) := fun y => by
      rw [TensorProduct.map_comm]
    change TensorProduct.map f.hom.1 g.hom.1 (TensorProduct.comm k _ _
        ((R V U)⁻¹.1 (TensorProduct.comm k _ _ x))) =
      TensorProduct.comm k _ _ ((R V' U')⁻¹.1
        (TensorProduct.comm k _ _ (TensorProduct.map f.hom.1 g.hom.1 x)))
    rw [hc, ← TensorProduct.map_comm g.hom.1 f.hom.1 x]
    exact congrArg _ h
  unit_left V := by simp [flipFamily, hR.unit_right]
  unit_right U := by simp [flipFamily, hR.unit_left]
  tensor_left U V W x := by
    let e := Slot.rotate k U.obj.V V.obj.V W.obj.V
    refine inv_apply_eq _ ?_
    have h : ∀ y, (flipFamily R (U ⊗ V) W).1 y =
        Slot.p23 k U.obj.V V.obj.V W.obj.V (flipFamily R V W).1
          (Slot.p13 k U.obj.V V.obj.V W.obj.V (flipFamily R U W).1 y) := fun y => by
      refine e.injective ?_
      have ht := hR.tensor_right W U V (e y)
      have h0 : TensorProduct.assoc k W.obj.V U.obj.V V.obj.V (e y) =
          TensorProduct.comm k _ W.obj.V y := LinearEquiv.apply_symm_apply _ _
      rw [h0] at ht
      refine Eq.trans (congrArg (TensorProduct.assoc k W.obj.V U.obj.V V.obj.V).symm
        (TensorProduct.comm_comm _ _ _ _)) (ht.trans ?_)
      refine (congrArg _ (LinearMap.congr_fun (Slot.p12_comp_rotate (R W U).1) y)).trans ?_
      exact LinearMap.congr_fun (Slot.p13_comp_rotate (R W V).1) _
    exact (h _).trans ((congrArg _
      (map_apply_inv (Slot.p13 k U.obj.V V.obj.V W.obj.V) _ _)).trans
      (map_apply_inv (Slot.p23 k U.obj.V V.obj.V W.obj.V) _ _))
  tensor_right U V W x := by
    let e := Slot.rotate' k U.obj.V V.obj.V W.obj.V
    let a := TensorProduct.assoc k U.obj.V V.obj.V W.obj.V
    refine a.injective ((a.apply_symm_apply _).trans (inv_apply_eq _ ?_))
    have h : ∀ y, (flipFamily R U (V ⊗ W)).1 (a y) =
        a (Slot.p12 k U.obj.V V.obj.V W.obj.V (flipFamily R U V).1
          (Slot.p13 k U.obj.V V.obj.V W.obj.V (flipFamily R U W).1 y)) := fun y => by
      refine (TensorProduct.comm k U.obj.V _).injective ?_
      have ht := hR.tensor_left V W U (e y)
      refine Eq.trans (TensorProduct.comm_comm _ _ _ _) (ht.trans ?_)
      refine (congrArg _ (LinearMap.congr_fun (Slot.p23_comp_rotate' (R W U).1) y)).trans ?_
      exact LinearMap.congr_fun (Slot.p13_comp_rotate' (R V U).1) _
    exact (h _).trans (congrArg a ((congrArg _
      (map_apply_inv (Slot.p13 k U.obj.V V.obj.V W.obj.V) _ _)).trans
      (map_apply_inv (Slot.p12 k U.obj.V V.obj.V W.obj.V) _ _)))
  exists_iso U V := by
    obtain ⟨c, hc⟩ := hR.exists_iso V U
    refine ⟨c.symm, LinearMap.ext fun x => ?_⟩
    have h := LinearMap.congr_fun (congrArg (fun f => f.hom.1) c.hom_inv_id)
      ((R V U)⁻¹.1 (TensorProduct.comm k U.obj.V V.obj.V x))
    change c.inv.hom.1 (c.hom.hom.1 _) = _ at h
    rw [hc] at h
    change c.inv.hom.1 (TensorProduct.comm k _ _ (((R V U).1 * (R V U)⁻¹.1) _)) = _ at h
    rw [Units.mul_inv] at h
    refine Eq.trans ?_ (h.trans ?_)
    · exact (congrArg c.inv.hom.1 ((TensorProduct.comm k _ _).apply_symm_apply x)).symm
    · exact ((TensorProduct.comm k _ _).apply_symm_apply _).symm

theorem isRMatrixFamily_crossing : ∀ b, IsRMatrixFamily (crossing R b)
  | true => hR
  | false => hR.flip_inv

variable {T : RFamily G k q} (hT : IsRMatrixFamily T)

include hT

/-- **The Yang–Baxter equation**, from naturality in the left argument. -/
theorem braid_left (U V W : FreeLusztigRep G k q) :
    Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V) * Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W) =
      Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W) * Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W) *
        Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V) := by
  obtain ⟨c, hc⟩ := hT.exists_iso U V
  let e := Slot.exchangeFirst k U.obj.V V.obj.V W.obj.V
  have hn := hR.natural c.hom (𝟙 W)
  have hm : ∀ x : (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V,
      TensorProduct.map c.hom.hom.1 (𝟙 W : W ⟶ W).hom.1 x =
        e (Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V).1 x) := fun x => by
    rw [hc]
    exact LinearMap.congr_fun (LinearMap.rTensor_comp _ _ _) x
  refine LinearMap.ext fun x => e.injective ?_
  refine Eq.trans ?_ ((LinearMap.congr_fun hn x).trans ?_)
  · exact ((congrArg (TensorProduct.map c.hom.hom.1 (𝟙 W : W ⟶ W).hom.1)
      (hR.tensor_left U V W x)).trans (hm _)).symm
  refine (hR.tensor_left V U W _).trans ?_
  rw [hm]
  refine (congrArg _ (LinearMap.congr_fun (Slot.exchangeFirst_comp_p13 (R U W).1) _).symm).trans
    ?_
  exact (LinearMap.congr_fun (Slot.exchangeFirst_comp_p23 (R V W).1) _).symm

/-- **The Yang–Baxter equation**, from naturality in the right argument. -/
theorem braid_right (U V W : FreeLusztigRep G k q) :
    Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W) * Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W) *
        Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V) =
      Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V) * Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W) *
        Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W) := by
  obtain ⟨c, hc⟩ := hT.exists_iso V W
  let e := (Slot.exchangeLast k U.obj.V V.obj.V W.obj.V).symm
  let a := TensorProduct.assoc k U.obj.V W.obj.V V.obj.V
  let b := TensorProduct.assoc k U.obj.V V.obj.V W.obj.V
  let S := Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W).1
  have hm : ∀ x : (U.obj.V ⊗[k] V.obj.V) ⊗[k] W.obj.V,
      ((TensorProduct.comm k V.obj.V W.obj.V).toLinearMap ∘ₗ (T V W).1).lTensor U.obj.V (b x) =
        a (e (S x)) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul y w =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]
      | tmul u v =>
        change u ⊗ₜ TensorProduct.comm k _ _ ((T V W).1 (v ⊗ₜ w)) =
          a (e (b.symm (u ⊗ₜ (T V W).1 (v ⊗ₜ w))))
        generalize (T V W).1 (v ⊗ₜ w) = z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul v w => rfl
        | add y z hy hz => simp [TensorProduct.tmul_add, hy, hz]
  refine LinearMap.ext fun x => e.injective ?_
  change e (S (Slot.p13 k _ _ _ (R U W).1 (Slot.p12 k _ _ _ (R U V).1 x))) = _
  refine Eq.trans ?_ (LinearMap.congr_fun (Slot.exchangeLast_symm_comp_p12 (R U V).1) _).symm
  refine Eq.trans ?_ (congrArg (Slot.p13 k U.obj.V W.obj.V V.obj.V (R U V).1)
    (LinearMap.congr_fun (Slot.exchangeLast_symm_comp_p13 (R U W).1) (S x))).symm
  refine Eq.trans ?_ (hR.tensor_right U W V (e (S x)))
  refine a.injective (Eq.trans ?_ (a.apply_symm_apply _).symm)
  let f : U.obj.V ⊗[k] (V.obj.V ⊗[k] W.obj.V) →ₗ[k] U.obj.V ⊗[k] (W.obj.V ⊗[k] V.obj.V) :=
    ((TensorProduct.comm k V.obj.V W.obj.V).toLinearMap ∘ₗ (T V W).1).lTensor U.obj.V
  have hf : ∀ y, TensorProduct.map (𝟙 U : U ⟶ U).hom.1 c.hom.hom.1 y = f y := fun y => by
    rw [hc]
    rfl
  have hn := LinearMap.congr_fun (hR.natural (𝟙 U) c.hom) (b x)
  refine ((congrArg (fun y => a (e (S y))) (hR.tensor_right U V W x).symm).trans (hm _).symm).trans
    ?_
  refine (congrArg f (b.apply_symm_apply _)).trans (((hf _).symm.trans hn).trans ?_)
  exact congrArg (R U (W ⊗ V)).1 ((hf _).trans (hm x))

omit hT

variable (U W : FreeLusztigRep G k q)

/-- The element of `R`, as a tensor of endomorphisms. -/
abbrev element (R : RFamily G k q) (U W : FreeLusztigRep G k q) :
    Module.End k U.obj.V ⊗[k] Module.End k W.obj.V :=
  (endTensor k U.obj.V W.obj.V).symm (R U W).1

/-- The element by which twisting inverts twisting by `R`. -/
abbrev dualElement (R : RFamily G k q) (U W : FreeLusztigRep G k q) :
    Module.End k U.obj.V ⊗[k] Module.End k W.obj.V :=
  TensorProduct.map LinearMap.id (untranspose k W.obj.V)
    ((endTensor k U.obj.V (Module.Dual k W.obj.V)).symm
      (R U ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩).1)

theorem twistMul_dualElement : twistMul (element R U W) (dualElement R U W) = 1 := by
  refine twistMul_eq_one_of_coevaluation _ _ fun u => ?_
  let W' : FreeLusztigRep G k q := ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩
  let η : 𝟙_ (FreeLusztigRep G k q) ⟶ W ⊗ W' := ObjectProperty.homMk W.obj.coevaluation
  have hn := LinearMap.congr_fun (hR.natural (𝟙 U) η) (u ⊗ₜ (1 : k))
  rw [hR.unit_right] at hn
  have ht := hR.tensor_right U W W'
    ((TensorProduct.assoc k U.obj.V W.obj.V W'.obj.V).symm
      (u ⊗ₜ Module.projectiveCoevaluationElement k W.obj.V))
  refine ht.symm.trans ?_
  refine congrArg (TensorProduct.assoc k U.obj.V W.obj.V W'.obj.V).symm ?_
  refine (congrArg _ ((TensorProduct.assoc k U.obj.V W.obj.V W'.obj.V).apply_symm_apply _)).trans ?_
  have h1 : η.hom.1 (1 : k) = Module.projectiveCoevaluationElement k W.obj.V :=
    Module.projectiveCoevaluation_apply_one k W.obj.V
  rw [← h1]
  exact hn.symm

theorem twist_untwist : twist (element R U W) * twist (dualElement R U W) = 1 ∧
    twist (dualElement R U W) * twist (element R U W) = 1 :=
  twist_mul_twist_eq_one (hR.twistMul_dualElement U W)

theorem intertwines_dualElement {U U' : FreeLusztigRep G k q} (f : U ⟶ U') :
    EndIntertwines f.hom.1 (dualElement R U W) (dualElement R U' W) := by
  let W' : FreeLusztigRep G k q := ⟨W.obj.dual, Module.dual_finite, Module.dual_free⟩
  let P := Module.Dual k W.obj.V
  let μ := homTensorHomEquiv k U.obj.V P U'.obj.V P
  have hn := hR.natural f (𝟙 W')
  have h₁ : ∀ x, μ (afterMap (Module.End k P) f.hom.1 x) =
      f.hom.1.rTensor P ∘ₗ endTensor k U.obj.V P x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, ha, hb]
  have h₂ : ∀ x, μ (beforeMap (Module.End k P) f.hom.1 x) =
      endTensor k U'.obj.V P x ∘ₗ f.hom.1.rTensor P := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
    | add a b ha hb => simp only [map_add, LinearMap.add_comp, ha, hb]
  have h : afterMap (Module.End k P) f.hom.1 ((endTensor k _ _).symm (R U W').1) =
      beforeMap (Module.End k P) f.hom.1 ((endTensor k _ _).symm (R U' W').1) :=
    μ.injective (by
      rw [h₁, h₂]
      refine (congrArg (f.hom.1.rTensor P ∘ₗ ·) (LinearEquiv.apply_symm_apply _ _)).trans
        (hn.trans ?_)
      exact (congrArg (· ∘ₗ f.hom.1.rTensor P) (LinearEquiv.apply_symm_apply _ _)).symm)
  have hc : ∀ {P : Type u} [AddCommGroup P] [Module k P] (g : U.obj.V →ₗ[k] U'.obj.V)
      (x : Module.End k U.obj.V ⊗[k] Module.End k P) (y : Module.End k U'.obj.V ⊗[k] Module.End k P)
      (L : Module.End k P →ₗ[k] Module.End k W.obj.V),
      afterMap (Module.End k P) g x = beforeMap (Module.End k P) g y →
        afterMap (Module.End k W.obj.V) g (L.lTensor _ x) =
          beforeMap (Module.End k W.obj.V) g (L.lTensor _ y) := fun g x y L hxy => by
    have e := congrArg (L.lTensor (U.obj.V →ₗ[k] U'.obj.V)) hxy
    simpa [afterMap, beforeMap, LinearMap.lTensor, ← TensorProduct.map_map,
      ← LinearMap.comp_apply, ← TensorProduct.map_comp] using e
  exact hc f.hom.1 _ _ (untranspose k W.obj.V) h

end IsRMatrixFamily

end ChainFactorization

end
