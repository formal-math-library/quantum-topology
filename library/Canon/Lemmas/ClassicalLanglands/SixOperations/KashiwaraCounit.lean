import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitFrame

/-!
# Kashiwara's counit for a presented bimodule

In the situation of Kashiwara's unit let `N` be a sheaf of modules over the left ring on whose
germs the presenting sections are locally nilpotent. Then the evaluation `T ⊗ Hom(T, N) ⟶ N` is an
isomorphism: both sides are spanned freely by the derivations over the germs killed by the
sections.

## Main results

* `WeylAction.IsTorsionX.bijective_of_bijOn_kernelX`
* `SheafRightQuotient.stalk_counit_tmul`: the counit at the generator.
* `SheafRightQuotient.bijective_counit_stalk`, `isIso_sheafTensorAdjunction_counit`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace WeylAction

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {M M' : Type*} [AddCommGroup M] [Module k M]
  [AddCommGroup M'] [Module k M'] {W : WeylAction k n M} {W' : WeylAction k n M'}

/-- A map of torsion modules commuting with the derivations and bijective on the common kernels
is bijective. -/
theorem IsTorsionX.bijective_of_bijOn_kernelX (h : W.IsTorsionX) (h' : W'.IsTorsionX)
    (φ : M →ₗ[k] M') (hφ : ∀ i m, φ (W.D i m) = W'.D i (φ m))
    (hK : Set.BijOn φ W.kernelX W'.kernelX) : Function.Bijective φ := by
  let E : W.kernelX ≃ₗ[k] W'.kernelX := LinearEquiv.ofBijective
    (φ.restrict fun _ hm => hK.mapsTo hm)
    ⟨fun a b e => Subtype.ext (hK.injOn a.2 b.2 (congrArg Subtype.val e)), fun b => by
      obtain ⟨a, ha, e⟩ := hK.surjOn b.2
      exact ⟨⟨a, ha⟩, Subtype.ext e⟩⟩
  let ψ : M' →ₗ[k] M := h'.extend E.symm.toLinearMap
  have hψ : ∀ i m, ψ (W'.D i m) = W.D i (ψ m) := h'.extend_D _
  have h₁ : ψ ∘ₗ φ = LinearMap.id := by
    refine h.intertwiner_ext (W' := W) (fun i m => ?_) (fun _ _ => rfl) fun m hm => ?_
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ, hψ]
    · exact (h'.extend_apply_kernelX E.symm.toLinearMap (E ⟨m, hm⟩)).trans
        (congrArg Subtype.val (E.symm_apply_apply ⟨m, hm⟩))
  have h₂ : φ ∘ₗ ψ = LinearMap.id := by
    refine h'.intertwiner_ext (W' := W') (fun i m => ?_) (fun _ _ => rfl) fun m hm => ?_
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ, hφ]
    · exact (congrArg φ (h'.extend_apply_kernelX E.symm.toLinearMap ⟨m, hm⟩)).trans
        (congrArg Subtype.val (E.apply_symm_apply ⟨m, hm⟩))
  exact ⟨Function.LeftInverse.injective (g := ψ) fun m => LinearMap.congr_fun h₁ m,
    Function.RightInverse.surjective (g := ψ) fun m => LinearMap.congr_fun h₂ m⟩

end WeylAction

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient
open DerivedTensor (ringStalk stalkObj)

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} (T : RelativeBimodule (𝟙 X) R.obj R'.obj) {e : T.carrier.obj (op U)}
  {a : Fin d → R.obj.obj (op U)} {x : X} (hx : x ∈ U) (N : SheafOfModules.{u} R)

/-- The counit on the stalk, read on the tensor product of stalks. -/
def counitStalk : T.StalkTensorObj x (stalkObj (T.sheafHom.obj N).val ((𝟙 X : X ⟶ X) x)) →+
    (SheafOfModules.stalkAb R x).obj N :=
  ((SheafOfModules.stalkAb R x).map (T.sheafTensorAdjunction.counit.app N)).hom.comp
    (T.sheafTensorStalkEquiv x (T.sheafHom.obj N).val).symm.toAddMonoidHom

/-- **The counit at the generator** is evaluation at it. -/
theorem stalk_counit_tmul (t : (SheafOfModules.stalkAb R' x).obj (T.sheafHom.obj N)) :
    counitStalk T N (T.stalkTmul (N := stalkObj (T.sheafHom.obj N).val ((𝟙 X : X ⟶ X) x))
        (T.rightGerm U x hx e) t) = homEvalGerm T e hx N t := by
  rw [← T.sheafTensorStalkEquiv_homEvalGerm_unit hx e (T.sheafHom.obj N) t]
  refine (congrArg _ (AddEquiv.symm_apply_apply _ _)).trans ?_
  refine (homEvalGerm_natural e hx _ (T.sheafTensorAdjunction.counit.app N) _).symm.trans ?_
  refine congrArg (homEvalGerm T e hx N) ?_
  refine (ConcreteCategory.congr_hom (((SheafOfModules.stalkAb R' x).map_comp _ _).symm.trans
    (congrArg (SheafOfModules.stalkAb R' x).map
      (T.sheafTensorAdjunction.right_triangle_components N))) t).trans ?_
  exact ConcreteCategory.congr_hom ((SheafOfModules.stalkAb R' x).map_id _) t

/-- The counit commutes with sections of the left ring. -/
theorem counitStalk_mapLeft {m : ℕ} (b : Fin m → R.obj.obj (op U)) (l : Fin m)
    (z : T.StalkTensorObj x (stalkObj (T.sheafHom.obj N).val ((𝟙 X : X ⟶ X) x))) :
    counitStalk T N (BalancedTensorProduct.mapLeft _ (T.leftSMul hx (b l)) z) =
      stalkSMul R b hx N l (counitStalk T N z) := by
  obtain ⟨s, rfl⟩ := (T.sheafTensorStalkEquiv x (T.sheafHom.obj N).val).surjective z
  rw [← T.sheafTensorStalkEquiv_stalkSMul hx (T.sheafHom.obj N).val b l s]
  refine ((congrArg _ (AddEquiv.symm_apply_apply _ _)).trans ?_).trans
    (congrArg (stalkSMul R b hx N l) (congrArg _ (AddEquiv.symm_apply_apply _ s)).symm)
  exact stalkMap_stalkSMul R b hx _ (T.sheafTensorAdjunction.counit.app N) l s

/-- **Kashiwara's counit on stalks**, when the sections are locally nilpotent on the germs of
`N`. -/
theorem bijective_counit_stalk (hT : IsPresentedBy T e a) (ι : ℚ →+* R.obj.obj (op U))
    (D : Fin d → R.obj.obj (op U)) (hc : ∀ i j, Commute (a i) (a j))
    (hD : ∀ i j, Commute (D i) (D j))
    (hDa : ∀ i j, D i * a j - a j * D i = if i = j then 1 else 0)
    (htorsion : ∀ (t : T.RightStalk x) l, ∃ p : ℕ, T.leftSMul hx (a l ^ p) t = 0)
    (hspans : ∀ t, (∀ l, T.leftSMul hx (a l) t = 0) →
      ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x), MulOpposite.op c • T.rightGerm U x hx e = t)
    (hfree : ∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
      MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0)
    (hN : ∀ (t : (SheafOfModules.stalkAb R x).obj N) l, ∃ p : ℕ,
      (stalkSMul R a hx N l)^[p] t = 0) :
    Function.Bijective ((SheafOfModules.stalkAb R x).map
      (T.sheafTensorAdjunction.counit.app N)) := by
  obtain ⟨_, W, hW, hWD⟩ :=
    exists_isKashiwaraAt_D T hx hT ι D hc hD hDa htorsion hspans hfree
  let g := (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U x hx).hom
  let S := ↑(TopCat.Presheaf.stalk N.val.presheaf x)
  let : Module ℚ S := Module.compHom _ (g.comp ι)
  let φ : R.obj.obj (op U) →+* Module.End ℚ S :=
    { toFun := fun r => (DistribSMul.toAddMonoidHom S (g r)).toRatLinearMap
      map_one' := LinearMap.ext fun t => (congrArg (· • t) (map_one g)).trans (one_smul _ t)
      map_mul' := fun r r' => LinearMap.ext fun t =>
        (congrArg (· • t) (map_mul g r r')).trans (mul_smul _ _ t)
      map_zero' := LinearMap.ext fun t => (congrArg (· • t) (map_zero g)).trans (zero_smul _ t)
      map_add' := fun r r' => LinearMap.ext fun t =>
        (congrArg (· • t) (map_add g r r')).trans (add_smul _ _ t) }
  let WN : WeylAction ℚ d S :=
    { X := fun l => φ (a l)
      D := fun l => φ (D l)
      commute_X := fun i j => (hc i j).map φ
      commute_D := fun i j => (hD i j).map φ
      commutator := fun i j => by
        rw [← map_mul, ← map_mul, ← map_sub, hDa i j]
        split
        · exact map_one φ
        · exact map_zero φ }
  let H := stalkObj (T.sheafHom.obj N).val ((𝟙 X : X ⟶ X) x)
  let WQ := W.rTensor H hW.X_smul hW.D_smul
  let ψ : BalancedTensorProduct _ (T.RightStalk x) H →ₗ[ℚ] S :=
    AddMonoidHom.toRatLinearMap (M₂ := S) (counitStalk T N)
  have hXQ : ∀ l z, WQ.X l z = BalancedTensorProduct.mapLeft H (T.leftSMul hx (a l)) z :=
    fun l z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
      (φ := (WQ.X l).toAddMonoidHom)
      (ψ := BalancedTensorProduct.mapLeft H (T.leftSMul hx (a l))) fun p n =>
        congrArg (fun q => BalancedTensorProduct.tmul _ q n) (hW.X_eq l p)) z
  have hDQ : ∀ l z, WQ.D l z = BalancedTensorProduct.mapLeft H (T.leftSMul hx (D l)) z :=
    fun l z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
      (φ := (WQ.D l).toAddMonoidHom)
      (ψ := BalancedTensorProduct.mapLeft H (T.leftSMul hx (D l))) fun p n =>
        congrArg (fun q => BalancedTensorProduct.tmul _ q n) (hWD l p)) z
  have hψX : ∀ l z, ψ (WQ.X l z) = WN.X l (ψ z) := fun l z =>
    (congrArg (counitStalk T N) (hXQ l z)).trans (counitStalk_mapLeft T hx N a l z)
  have hψD : ∀ l z, ψ (WQ.D l z) = WN.D l (ψ z) := fun l z =>
    (congrArg (counitStalk T N) (hDQ l z)).trans (counitStalk_mapLeft T hx N D l z)
  have hWN : WN.IsTorsionX := fun t l => by
    obtain ⟨p, hp⟩ := hN t l
    refine ⟨p, ?_⟩
    rw [Module.End.pow_apply]
    exact hp
  have hker : ∀ s : S, s ∈ WN.kernelX ↔
      (show (SheafOfModules.stalkAb R x).obj N from s) ∈ killedStalk R a hx N d := fun s =>
    WN.mem_kernelX.trans ⟨fun h => (mem_killedStalk R a hx N).2 fun l _ => h l,
      fun h l => (mem_killedStalk R a hx N).1 h l l.2⟩
  have hbij : Function.Bijective ψ := by
    refine (W.isTorsionX_rTensor H hW.X_smul hW.D_smul hW.torsion).bijective_of_bijOn_kernelX
      hWN ψ hψD ⟨fun z hz => WN.mem_kernelX.2 fun l => ?_, fun z hz z' hz' hzz => ?_,
        fun s hs => ?_⟩
    · rw [← hψX, WQ.mem_kernelX.1 hz l, map_zero]
    · obtain ⟨n, rfl⟩ := W.exists_tmul_eq H hW.X_smul hW.D_smul hW.torsion hW.killed hW.spans z
        (WQ.mem_kernelX.1 hz)
      obtain ⟨n', rfl⟩ := W.exists_tmul_eq H hW.X_smul hW.D_smul hW.torsion hW.killed hW.spans z'
        (WQ.mem_kernelX.1 hz')
      exact congrArg (BalancedTensorProduct.tmul _ (T.rightGerm U x hx e))
        (hT.injective_homEvalGerm hx N ((stalk_counit_tmul T hx N n).symm.trans
          (hzz.trans (stalk_counit_tmul T hx N n'))))
    · obtain ⟨n, hn⟩ := hT.exists_homEvalGerm_eq hx N ((hker s).1 hs)
      refine ⟨T.stalkTmul (N := H) (T.rightGerm U x hx e) n, WQ.mem_kernelX.2 fun l => ?_,
        (stalk_counit_tmul T hx N n).trans hn⟩
      exact (congrArg (fun q => BalancedTensorProduct.tmul _ q (show ↑H from n))
        (hW.killed l)).trans
          (DFunLike.congr_fun ((BalancedTensorProduct.tmulHom _ _ H).map_zero) (show ↑H from n))
  exact ((T.sheafTensorStalkEquiv x (T.sheafHom.obj N).val).symm.bijective.of_comp_iff _).1 hbij

/-- **Kashiwara's counit**: `T ⊗ Hom(T, N) ⟶ N` is an isomorphism when near every point `T` is
presented by sections which are locally nilpotent on the germs of `N`. -/
theorem isIso_sheafTensorAdjunction_counit
    (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U) (e : T.carrier.obj (op U)) (d : ℕ)
      (a D : Fin d → R.obj.obj (op U)) (_ : ℚ →+* R.obj.obj (op U)),
      IsPresentedBy T e a ∧ (∀ i j, Commute (a i) (a j)) ∧ (∀ i j, Commute (D i) (D j)) ∧
      (∀ i j, D i * a j - a j * D i = if i = j then 1 else 0) ∧
      (∀ (t : T.RightStalk x) l, ∃ p : ℕ, T.leftSMul hx (a l ^ p) t = 0) ∧
      (∀ t, (∀ l, T.leftSMul hx (a l) t = 0) → ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
        MulOpposite.op c • T.rightGerm U x hx e = t) ∧
      (∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
        MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0) ∧
      ∀ (t : (SheafOfModules.stalkAb R x).obj N) l, ∃ p : ℕ, (stalkSMul R a hx N l)^[p] t = 0) :
    IsIso (T.sheafTensorAdjunction.counit.app N) :=
  SheafOfModules.isIso_of_stalkAb _ fun x => by
    obtain ⟨U, hx, e, d, a, D, ι, hT, hc, hD, hDa, htor, hsp, hfree, hN⟩ := h x
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_counit_stalk T hx N hT ι D hc hD hDa htor hsp hfree hN

end ClassicalLanglands.SixOperations.SheafRightQuotient

end
