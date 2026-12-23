import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkFlat
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjectionFlatTensor
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorAffine
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Inverse image along a flat morphism is exact on all modules

The inverse image of modules is the tensor product with the structure sheaf as a relative
bimodule, both being left adjoint to direct image. Its stalks are base changes along the maps
of local rings, so it is exact if these are flat.

## Main results

* `ClassicalLanglands.pullbackSheafTensorIso`: inverse image as a relative tensor product.
* `ClassicalLanglands.preservesHomology_pullback`: exactness for flat morphisms.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

namespace BalancedTensorProduct

/-- Over a commutative ring, a flat module acting from the right keeps injective maps. -/
theorem KeepsInjective.of_flat {A : Type*} [CommRing A] {B : Type u} [AddCommGroup B]
    [Module A B] [Module Aᵐᵒᵖ B] [IsCentralScalar A B] [Module.Flat A B] :
    KeepsInjective.{u} A B := by
  intro N N' _ _ _ _ g hg
  let toT (L : Type u) [AddCommGroup L] [Module A L] :
      BalancedTensorProduct A B L →+ TensorProduct A B L :=
    lift (AddMonoidHom.mk' (fun b => (TensorProduct.mk A B L b).toAddMonoidHom)
      fun b b' => AddMonoidHom.ext fun l => TensorProduct.add_tmul b b' l) fun b r l => by
        change TensorProduct.tmul A (MulOpposite.op r • b) l = TensorProduct.tmul A b (r • l)
        rw [op_smul_eq_smul, TensorProduct.smul_tmul]
  have hinj : Function.Injective (toT N) := by
    let back : TensorProduct A B N →+ BalancedTensorProduct A B N :=
      TensorProduct.liftAddHom (tmulHom A B N) fun r b l => by
        rw [← op_smul_eq_smul, tmulHom_balanced]
    exact Function.LeftInverse.injective (g := back) fun z =>
      DFunLike.congr_fun (addHom_ext (φ := back.comp (toT N)) (ψ := AddMonoidHom.id _)
        fun m n => by simp [back, toT]) z
  refine Function.Injective.of_comp (f := toT N') ?_
  convert (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp hinj using 1
  exact funext fun z => DFunLike.congr_fun (addHom_ext
    (φ := (toT N').comp (map LinearMap.id g))
    (ψ := (LinearMap.lTensor B g).toAddMonoidHom.comp (toT N)) fun m n => by simp [toT]) z

end BalancedTensorProduct

namespace ClassicalLanglands

open DerivedTensor (ringStalk ringGerm stalkDesc exists_ringGerm_eq)

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)

/-- The structure sheaf as a bimodule relative to the morphism. -/
abbrev structureBimodule :
    RelativeBimodule p.left.base Z.left.ringCatSheaf.obj X.left.ringCatSheaf.obj :=
  moduleBimodule p (SheafOfModules.unit Z.left.ringCatSheaf)

section Adjoint

variable (N : Z.left.Modules)

/-- A homomorphism out of the functions is given by its value on `1`. -/
def sheafHomToPushforward :
    (structureBimodule p).sheafHom.obj N ⟶ (Scheme.Modules.pushforward p.left).obj N where
  val := PresheafOfModules.homMk
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun φ : (structureBimodule p).homSections N.val V.unop =>
          φ.1 ⟨p.left ⁻¹ᵁ V.unop, le_rfl⟩ (1 : Γ(Z.left, p.left ⁻¹ᵁ V.unop)))
        fun _ _ => rfl)
      naturality := fun V V' j => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun φ =>
        (congrArg ((φ : (structureBimodule p).homSections N.val V.unop).1 _)
            (map_one (Z.left.presheaf.map ((Opens.map p.left.base).map j.unop).op).hom).symm).trans
          ((φ : (structureBimodule p).homSections N.val V.unop).2 ⟨p.left ⁻¹ᵁ V.unop, le_rfl⟩
            ⟨p.left ⁻¹ᵁ V'.unop, ((Opens.map p.left.base).map j.unop).le⟩
            ((Opens.map p.left.base).map j.unop) (1 : Γ(Z.left, p.left ⁻¹ᵁ V.unop)))) }
    fun V (r : Γ(X.left, V.unop)) (φ : (structureBimodule p).homSections N.val V.unop) => by
      change φ.1 ⟨p.left ⁻¹ᵁ V.unop, le_rfl⟩
          (pullSection p (le_refl (p.left ⁻¹ᵁ V.unop)) r • (1 : Γ(Z.left, p.left ⁻¹ᵁ V.unop))) =
        (show Γ(Z.left, p.left ⁻¹ᵁ V.unop) from p.left.app V.unop r) •
          (show Γ(N, p.left ⁻¹ᵁ V.unop) from
            φ.1 ⟨p.left ⁻¹ᵁ V.unop, le_rfl⟩ (1 : Γ(Z.left, p.left ⁻¹ᵁ V.unop)))
      rw [← Scheme.Hom.appLE_eq_app]
      exact LinearMap.map_smul _ _ _

/-- A section of the direct image as a homomorphism out of the functions. -/
def sectionHom {V : X.left.Opens} (n : Γ(N, p.left ⁻¹ᵁ V)) :
    (structureBimodule p).homSections N.val V :=
  ⟨fun U => LinearMap.toSpanSingleton Γ(Z.left, U.1) Γ(N, U.1) (N.res U.2 n),
    fun U U' i t => by
      change (show Γ(Z.left, U'.1) from Z.left.presheaf.map i.op t) • N.res U'.2 n =
        N.presheaf.map i.op ((show Γ(Z.left, U.1) from t) • N.res U.2 n)
      rw [Scheme.Modules.map_smul]
      exact congrArg ((show Γ(Z.left, U'.1) from Z.left.presheaf.map i.op t) • ·)
        (Scheme.Modules.res_res U.2 i.le n).symm⟩

/-- Homomorphisms out of the functions are the direct image. -/
theorem isIso_sheafHomToPushforward : IsIso (sheafHomToPushforward p N) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun φ ψ h => RelativeBimodule.homSections_ext _ fun U t => ?_, fun n => ⟨sectionHom p N n, ?_⟩⟩
  · have e (φ : (structureBimodule p).homSections N.val V) :
        φ.1 U t = (show Γ(Z.left, U.1) from t) • N.res U.2
          (φ.1 ⟨p.left ⁻¹ᵁ V, le_rfl⟩ (1 : Γ(Z.left, p.left ⁻¹ᵁ V))) := by
      refine Eq.trans ?_ ((LinearMap.map_smul (φ.1 U) (show Γ(Z.left, U.1) from t)
        (1 : Γ(Z.left, U.1))).trans (congrArg
          (fun z : Γ(N, U.1) => (show Γ(Z.left, U.1) from t) • z) ?_))
      · exact congrArg (φ.1 U) (mul_one (show Γ(Z.left, U.1) from t)).symm
      · exact (congrArg (φ.1 U) (map_one (Z.left.presheaf.map (homOfLE U.2).op).hom).symm).trans
          (φ.2 ⟨p.left ⁻¹ᵁ V, le_rfl⟩ U (homOfLE U.2) (1 : Γ(Z.left, p.left ⁻¹ᵁ V)))
    exact (e φ).trans ((congrArg (fun z => (show Γ(Z.left, U.1) from t) • N.res U.2 z) h).trans (e ψ).symm)
  · exact (one_smul Γ(Z.left, p.left ⁻¹ᵁ V) (N.res le_rfl n : Γ(N, p.left ⁻¹ᵁ V))).trans
      (Scheme.Modules.res_self n)

end Adjoint

/-- Homomorphisms out of the structure sheaf are direct image, naturally. -/
def sheafHomPushforwardIso :
    (structureBimodule p).sheafHom ≅ Scheme.Modules.pushforward p.left :=
  NatIso.ofComponents
    (fun N => haveI := isIso_sheafHomToPushforward p N; asIso (sheafHomToPushforward p N))
    fun {N N'} g => Scheme.Modules.hom_ext _ _ fun V => by
      ext φ
      rfl

/-- Inverse image is the tensor product with the structure sheaf. -/
def pullbackSheafTensorIso :
    (structureBimodule p).sheafTensorOnSheaves ≅ Scheme.Modules.pullback p.left :=
  ((structureBimodule p).sheafTensorAdjunction.ofNatIsoRight
    (sheafHomPushforwardIso p)).leftAdjointUniq
      (Scheme.Modules.pullbackPushforwardAdjunction p.left)

section Stalk

/-- The stalk of the functions as a presheaf of rings is the local ring. -/
theorem exists_ringStalk_equiv (Y : Scheme.{u}) (y : Y) :
    ∃ e : ringStalk Y.ringCatSheaf.obj y ≃+* Y.presheaf.stalk y,
      ∀ (V : Y.Opens) (hV : y ∈ V) (r : Γ(Y, V)),
        e (ringGerm Y.ringCatSheaf.obj y V hV r) = Y.presheaf.germ V y hV r := by
  let ρ : ringStalk Y.ringCatSheaf.obj y →+* Y.presheaf.stalk y :=
    (colimit.desc ((OpenNhds.inclusion y).op ⋙ Y.ringCatSheaf.obj)
      { pt := RingCat.of (Y.presheaf.stalk y)
        ι :=
          { app := fun W => RingCat.ofHom (Y.presheaf.germ W.unop.1 y W.unop.2).hom
            naturality := fun W W' i => RingCat.hom_ext (RingHom.ext fun r =>
              TopCat.Presheaf.germ_res_apply Y.presheaf
                ((OpenNhds.inclusion y).map i.unop) y W'.unop.2 r) } }).hom
  have hρ : ∀ (V : Y.Opens) (hV : y ∈ V) (r : Γ(Y, V)),
      ρ (ringGerm Y.ringCatSheaf.obj y V hV r) = Y.presheaf.germ V y hV r := fun V hV r =>
    ConcreteCategory.congr_hom
      (colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ Y.ringCatSheaf.obj) _ (op ⟨V, hV⟩)) r
  refine ⟨RingEquiv.ofBijective ρ ⟨fun a b h => ?_, fun c => ?_⟩, hρ⟩
  · obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq a
    obtain ⟨W, hW, s, rfl⟩ := exists_ringGerm_eq b
    obtain ⟨O, hO, i, j, e⟩ := TopCat.Presheaf.germ_eq Y.presheaf y hV hW r s
      ((hρ V hV r).symm.trans (h.trans (hρ W hW s)))
    exact (DerivedTensor.ringGerm_res (R := Y.ringCatSheaf.obj) i.le hO r).symm.trans
      ((congrArg (ringGerm Y.ringCatSheaf.obj y O hO) e).trans
        (DerivedTensor.ringGerm_res (R := Y.ringCatSheaf.obj) j.le hO s))
  · obtain ⟨V, hV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf c
    exact ⟨_, hρ V hV r⟩

/-- The stalk of the structure sheaf as a module is the local ring. -/
theorem exists_rightStalk_equiv (x : Z.left) :
    ∃ e : (structureBimodule p).RightStalk x ≃+ Z.left.presheaf.stalk x,
      ∀ (U : Z.left.Opens) (hx : x ∈ U) (t : Γ(Z.left, U)),
        e ((structureBimodule p).rightGerm U x hx t) = Z.left.presheaf.germ U x hx t := by
  let θ : (structureBimodule p).RightStalk x →+ Z.left.presheaf.stalk x :=
    stalkDesc (P := (structureBimodule p).carrier.presheaf)
      (fun U hx => (Z.left.presheaf.germ U x hx).hom.toAddMonoidHom)
      fun U U' _ hx' h t => TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE h) x hx' t
  have hθ : ∀ (U : Z.left.Opens) (hx : x ∈ U) (t : Γ(Z.left, U)),
      θ ((structureBimodule p).rightGerm U x hx t) = Z.left.presheaf.germ U x hx t :=
    fun U hx t => DerivedTensor.stalkDesc_germ (P := (structureBimodule p).carrier.presheaf)
      _ _ U hx t
  refine ⟨AddEquiv.ofBijective θ ⟨fun a b h => ?_, fun c => ?_⟩, hθ⟩
  · obtain ⟨V, hV, r, rfl⟩ := RelativeBimodule.exists_rightGerm_eq _ a
    obtain ⟨W, hW, s, rfl⟩ := RelativeBimodule.exists_rightGerm_eq _ b
    obtain ⟨O, hO, i, j, e⟩ := TopCat.Presheaf.germ_eq Z.left.presheaf x hV hW r s
      ((hθ V hV r).symm.trans (h.trans (hθ W hW s)))
    exact ((structureBimodule p).rightGerm_res i hO r).symm.trans
      ((congrArg ((structureBimodule p).rightGerm O x hO) e).trans
        ((structureBimodule p).rightGerm_res j hO s))
  · obtain ⟨V, hV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z.left.presheaf c
    exact ⟨_, hθ V hV r⟩

/-- For a flat morphism the structure sheaf is flat on stalks over the base. -/
theorem isStalkFlat_structureBimodule [Flat p.left] : (structureBimodule p).IsStalkFlat := by
  intro x N N' g hg
  let A := X.left.presheaf.stalk (p.left x)
  let B := Z.left.presheaf.stalk x
  let := (p.left.stalkMap x).hom.toAlgebra
  let : Module (↑A)ᵐᵒᵖ B := Module.compHom B ((RingHom.id A).fromOpposite mul_comm)
  have : IsCentralScalar A B := ⟨fun _ _ => rfl⟩
  have : Module.Flat A B := Flat.stalkMap p.left x
  obtain ⟨e, he⟩ := exists_ringStalk_equiv X.left (p.left x)
  obtain ⟨ε, hε⟩ := exists_rightStalk_equiv p x
  have hlin : ∀ (a : ringStalk X.left.ringCatSheaf.obj (p.left x))
      (t : (structureBimodule p).RightStalk x), ε (MulOpposite.op a • t) = MulOpposite.op (e a) • ε t := by
    intro a t
    obtain ⟨V, hV, r, rfl⟩ := exists_ringGerm_eq a
    obtain ⟨U, hU, s, rfl⟩ := RelativeBimodule.exists_rightGerm_eq _ t
    have hx : x ∈ U ⊓ p.left ⁻¹ᵁ V := ⟨hU, hV⟩
    rw [← (structureBimodule p).rightGerm_res (homOfLE inf_le_left) hx s]
    refine (congrArg ε ((structureBimodule p).op_ringGerm_smul hV r
      (U := U ⊓ p.left ⁻¹ᵁ V) inf_le_right hx _)).trans ?_
    refine (hε _ hx _).trans (Eq.trans ?_
      (congrArg₂ (fun (a : A) (b : B) => MulOpposite.op a • b) (he V hV r) (hε _ hx _)).symm)
    refine (map_mul (Z.left.presheaf.germ _ x hx).hom _ _).trans
      (congrArg (· * _) ?_)
    exact (TopCat.Presheaf.germ_res_apply Z.left.presheaf (homOfLE inf_le_right) x hx
      (p.left.app V r)).trans (p.left.germ_stalkMap_apply V x hV r).symm
  have hkeep : BalancedTensorProduct.KeepsInjective.{u}
      (ringStalk X.left.ringCatSheaf.obj (p.left x)) ((structureBimodule p).RightStalk x) :=
    (BalancedTensorProduct.KeepsInjective.of_flat (A := A) (B := B)).of_equiv e.symm ε.symm
      fun P m => ε.injective (by rw [hlin]; simp)
  intro a b hab
  have hmap (z : (structureBimodule p).StalkTensorObj x N) :
      ((structureBimodule p).stalkTensor x).map g z =
        BalancedTensorProduct.map LinearMap.id g.hom z :=
    DFunLike.congr_fun ((structureBimodule p).stalkTensor_ext
      (φ := ((structureBimodule p).stalkTensor x).map g |>.hom)
      (ψ := BalancedTensorProduct.map LinearMap.id g.hom) fun t n => by simp; rfl) z
  exact hkeep g.hom hg ((hmap a).symm.trans (hab.trans (hmap b)))

/-- Inverse image along a flat morphism is exact on all modules. -/
theorem preservesHomology_pullback [Flat p.left] :
    haveI : (Scheme.Modules.pullback p.left).Additive :=
      (Scheme.Modules.pullbackPushforwardAdjunction p.left).left_adjoint_additive
    (Scheme.Modules.pullback p.left).PreservesHomology := by
  have : (Scheme.Modules.pullback p.left).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction p.left).left_adjoint_additive
  have := (isStalkFlat_structureBimodule p).preservesFiniteLimits_sheafTensorOnSheaves
  have : PreservesFiniteLimits (Scheme.Modules.pullback p.left) :=
    ⟨fun J _ _ => @preservesLimitsOfShape_of_natIso _ _ _ _ _ _ _ _ (pullbackSheafTensorIso p)
      (this.preservesFiniteLimits J)⟩
  have : PreservesFiniteColimits (Scheme.Modules.pullback p.left) :=
    have : PreservesColimitsOfSize.{0, 0} (Scheme.Modules.pullback p.left) :=
      (Scheme.Modules.pullbackPushforwardAdjunction p.left).leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits _
  infer_instance

end Stalk

end ClassicalLanglands

end
