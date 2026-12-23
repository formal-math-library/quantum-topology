import Canon.AlgebraicGeometry.EtaleCohomology.CupProduct
import Canon.AlgebraicTopology.Spectrum.AndersonDual.Twisted
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.CategoryTheory.Sites.LocallyBijective

universe w u

open CategoryTheory Limits Opposite MonoidalCategory Abelian
open scoped TensorProduct DirectSum Manifold

noncomputable section

namespace AlgebraicGeometry.Scheme.CupProductSanity

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

theorem subsingleton_tensor {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton N] : Subsingleton (M ⊗[R] N) := by
  have h (x : M ⊗[R] N) : x = 0 :=
    x.induction_on rfl (fun m k => by rw [Subsingleton.elim k 0, TensorProduct.tmul_zero])
      (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
  exact ⟨fun a b => (h a).trans (h b).symm⟩

theorem subsingleton_rootsOfUnityPresheaf_one (U : X.Etaleᵒᵖ) :
    Subsingleton ((X.rootsOfUnityPresheaf Λ 1).obj U) := by
  change Subsingleton (Λ ⊗[ℤ] Additive (rootsOfUnity 1 _))
  exact subsingleton_tensor

theorem etaleTateTwist_zero (n : ℕ) : X.etaleTateTwist Λ n 0 = 𝟙_ _ :=
  rfl

theorem nonempty_etaleTateTwist_one_iso (n : ℕ) :
    Nonempty (X.etaleTateTwist Λ n 1 ≅
      (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (X.rootsOfUnityPresheaf Λ n)) :=
  ⟨λ_ _⟩

theorem nontrivial_zmod_two_tensor {B : Type*} [AddCommGroup B] (f : B →+ ZMod 2) (b : B)
    (hb : f b = 1) : Nontrivial (ZMod 2 ⊗[ℤ] B) := by
  let g : ZMod 2 ⊗[ℤ] B →ₗ[ℤ] ZMod 2 :=
    TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₂ f.toIntLinearMap)
  refine nontrivial_of_ne ((1 : ZMod 2) ⊗ₜ b) 0 fun h => ?_
  have h' : g ((1 : ZMod 2) ⊗ₜ b) = g 0 := congrArg g h
  rw [map_zero] at h'
  change 1 * f b = 0 at h'
  rw [hb, one_mul] at h'
  exact one_ne_zero h'

theorem nontrivial_rootsOfUnityPresheaf_spec_rat_two :
    Nontrivial ((Scheme.rootsOfUnityPresheaf (Spec (.of ℚ)) (ZMod 2) 2).obj
      (op (Scheme.Etale.mk (𝟙 (Spec (.of ℚ)))))) := by
  change Nontrivial (ZMod 2 ⊗[ℤ] Additive (rootsOfUnity 2 Γ(Spec (.of ℚ), ⊤)))
  let σ : Γ(Spec (.of ℚ), ⊤) ≃+* ℚ := (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv
  let e : Additive (rootsOfUnity 2 Γ(Spec (.of ℚ), ⊤)) ≃+ Additive (rootsOfUnity 2 ℚ) :=
    (MulEquiv.restrictRootsOfUnity σ.toMulEquiv 2).toAdditive
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have hcard : Nat.card (Additive (rootsOfUnity 2 ℚ)) = 2 := hζ.card_rootsOfUnity
  let c : ZMod 2 ≃+ Additive (rootsOfUnity 2 ℚ) :=
    (ZMod.ringEquivCongr hcard.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv inferInstance)
  exact nontrivial_zmod_two_tensor (e.trans c.symm).toAddMonoidHom (e.symm (c 1)) (by simp)

theorem nonempty_etaleTwist_zero_iso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (n : ℕ) : Nonempty (etaleTwist F n 0 ≅ F) :=
  ⟨ρ_ F⟩

theorem nonempty_etaleTwist_one_iso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (n : ℕ) : Nonempty (etaleTwist F n 1 ≅
      F ⊗ (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
        (X.rootsOfUnityPresheaf Λ n)) :=
  ⟨whiskerLeftIso F (λ_ _)⟩

theorem etaleTateTwistTensorIso_zero (n r : ℕ) :
    (X.etaleTateTwistTensorIso Λ n r 0).hom = (ρ_ _).hom :=
  rfl

theorem rescaledCupCoeff_zero_eq_one (s : ℕ) :
    rescaledCupCoeff 0 s = 1 ∧ rescaledCupCoeff s 0 = 1 :=
  ⟨by simp only [rescaledCupCoeff, true_or, ↓reduceIte],
    by simp only [rescaledCupCoeff, or_true, ↓reduceIte]⟩

section Generic

variable {β : ℕ → Type*} [∀ i, AddCommGroup (β i)]

theorem toAddMonoid_flip_of_of (m : ∀ r s, β r →+ β s →+ β (r + s)) (r s : ℕ) (a : β r)
    (b : β s) :
    DirectSum.toAddMonoid (fun r => (DirectSum.toAddMonoid fun s =>
      ((m r s).compr₂ (DirectSum.of β (r + s))).flip).flip) (DirectSum.of β r a)
        (DirectSum.of β s b) = DirectSum.of β (r + s) (m r s a b) := by
  simp only [DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.compr₂_apply]

theorem compr₂_comp_evalAddMonoidHom_apply {A : Type*} [AddCommGroup A]
    (mul : (⨁ i, β i) →+ (⨁ i, β i) →+ ⨁ i, β i) (d : ℕ) (tr : β d ≃+ A)
    (x y : ⨁ i, β i) :
    mul.compr₂ (tr.toAddMonoidHom.comp (DFinsupp.evalAddMonoidHom (β := β) d)) x y =
      tr (mul x y d) :=
  rfl

theorem of_apply_of_eq (i j : ℕ) (h : i = j) (z : β i) : DirectSum.of β i z j = h ▸ z := by
  subst h
  exact DirectSum.of_eq_same _ _

instance tensorLeft_unit_additive :
    (tensorLeft (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))).Additive :=
  Functor.additive_of_iso (leftUnitorNatIso _).symm

instance tensorLeft_unit_preservesFiniteLimits :
    PreservesFiniteLimits (tensorLeft (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))) :=
  preservesFiniteLimits_of_natIso (leftUnitorNatIso _).symm

instance tensorLeft_unit_preservesFiniteColimits :
    PreservesFiniteColimits (tensorLeft (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))) :=
  preservesFiniteColimits_of_natIso (leftUnitorNatIso _).symm

end Generic

section Ext

variable [HasExt.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

theorem cupProduct_mk₀_mk₀ (M N : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    [(tensorLeft M).Additive] [PreservesFiniteLimits (tensorLeft M)]
    [PreservesFiniteColimits (tensorLeft M)] (f : 𝟙_ _ ⟶ M) (g : 𝟙_ _ ⟶ N) :
    cupProduct M N 0 0 (Ext.mk₀ f) (Ext.mk₀ g) = Ext.mk₀ (f ≫ (ρ_ M).inv ≫ M ◁ g) := by
  have h : (tensorLeft M).mapExtAddHom (𝟙_ _) N 0 (Ext.mk₀ g) = Ext.mk₀ (M ◁ g) :=
    Ext.mapExactFunctor_mk₀ (F := tensorLeft M) g
  simp only [cupProduct, Ext.precomp, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    Ext.bilinearComp_apply_apply]
  rw [h, Ext.mk₀_comp_mk₀]
  exact Ext.mk₀_comp_mk₀ _ _

theorem cupProduct_one_right (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    [(tensorLeft M).Additive] [PreservesFiniteLimits (tensorLeft M)]
    [PreservesFiniteColimits (tensorLeft M)] (r : ℕ) (a : Ext.{w} (𝟙_ _) M r) :
    cupProduct M (𝟙_ _) r 0 a (Ext.mk₀ (𝟙 _)) = a.comp (Ext.mk₀ (ρ_ M).inv) (add_zero r) := by
  have h : (tensorLeft M).mapExtAddHom (𝟙_ _) (𝟙_ _) 0 (Ext.mk₀ (𝟙 _)) =
      Ext.mk₀ (M ◁ 𝟙 (𝟙_ _)) :=
    Ext.mapExactFunctor_mk₀ (F := tensorLeft M) (𝟙 _)
  simp only [cupProduct, Ext.precomp, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    Ext.bilinearComp_apply_apply]
  rw [h, Ext.mk₀_comp_mk₀, MonoidalCategory.whiskerLeft_id, Category.comp_id]

section Pairing

variable (n : ℕ)

theorem mulOfPairing_of_of
    (m : ∀ r s, Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r) →+
      Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s) →+
        Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n (r + s)) (2 * (r + s)))
    (r s : ℕ) (a : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r))
    (b : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s)) :
    GradedEtaleCohomology.mulOfPairing n m (DirectSum.of _ r a) (DirectSum.of _ s b) =
      DirectSum.of _ (r + s) (m r s a b) :=
  toAddMonoid_flip_of_of m r s a b

theorem mulOfPairing_of_eq_toAddMonoid
    (m : ∀ r s, Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r) →+
      Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s) →+
        Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n (r + s)) (2 * (r + s)))
    (r : ℕ) (a : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r)) :
    GradedEtaleCohomology.mulOfPairing n m (DirectSum.of _ r a) =
      DirectSum.toAddMonoid fun s =>
        (DirectSum.of (fun r => Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r)) (r + s)).comp
          (m r s a) := by
  refine DirectSum.addHom_ext fun s b => ?_
  rw [mulOfPairing_of_of, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]

end Pairing

section Graded

variable (n : ℕ) [∀ r, (tensorLeft (X.etaleTateTwist Λ n r)).Additive]
  [∀ r, PreservesFiniteLimits (tensorLeft (X.etaleTateTwist Λ n r))]
  [∀ r, PreservesFiniteColimits (tensorLeft (X.etaleTateTwist Λ n r))]

theorem gradedCupPairing_zero_zero
    (f g : 𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⟶ 𝟙_ _) :
    gradedCupPairing (X := X) (Λ := Λ) n 0 0 (Ext.mk₀ f) (Ext.mk₀ g) =
      Ext.mk₀ (f ≫ g) := by
  simp only [gradedCupPairing, Ext.postcomp, AddMonoidHom.compr₂_apply,
    AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply]
  erw [cupProduct_mk₀_mk₀]
  refine (Ext.mk₀_comp_mk₀ _ _).trans (congrArg Ext.mk₀ ?_)
  change (f ≫ (ρ_ (𝟙_ _)).inv ≫ 𝟙_ _ ◁ g) ≫ (ρ_ (𝟙_ _)).hom = f ≫ g
  rw [Category.assoc, Category.assoc, ← unitors_equal, leftUnitor_naturality,
    ← unitors_inv_equal, Iso.inv_hom_id_assoc]

theorem gradedEtaleCohomologyMul_of_of (r s : ℕ)
    (a : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r))
    (b : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s)) :
    gradedEtaleCohomologyMul n (DirectSum.of _ r a) (DirectSum.of _ s b) =
      DirectSum.of _ (r + s) (gradedCupPairing n r s a b) :=
  mulOfPairing_of_of n _ r s a b

theorem rescaledMul_of_of (r s : ℕ) (a : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n r) (2 * r))
    (b : Ext.{w} (𝟙_ _) (X.etaleTateTwist Λ n s) (2 * s)) :
    gradedEtaleCohomologyRescaledMul n (DirectSum.of _ r a) (DirectSum.of _ s b) =
      rescaledCupCoeff r s • DirectSum.of _ (r + s) (gradedCupPairing n r s a b) := by
  rw [gradedEtaleCohomologyRescaledMul, mulOfPairing_of_of, ← map_zsmul]
  rfl

end Graded

theorem poincarePairing_of_of_of_ne (d : ℕ)
    (tr : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) (2 * d) ≃+ Λ)
    (r s : ℕ) (h : r + s ≠ 2 * d)
    (a : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) r)
    (b : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) s) :
    poincarePairing d tr (DirectSum.of _ r a) (DirectSum.of _ s b) = 0 := by
  rw [poincarePairing, compr₂_comp_evalAddMonoidHom_apply]
  simp only [DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.compr₂_apply]
  rw [DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero]

theorem poincarePairing_of_of_add (d : ℕ)
    (tr : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) (2 * d) ≃+ Λ)
    (r s : ℕ) (h : r + s = 2 * d)
    (a : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) r)
    (b : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) s) :
    poincarePairing d tr (DirectSum.of _ r a) (DirectSum.of _ s b) =
      tr (h ▸ (cupProduct (𝟙_ _) (𝟙_ _) r s a b).comp (Ext.mk₀ (λ_ _).hom) (add_zero _)) := by
  rw [poincarePairing, compr₂_comp_evalAddMonoidHom_apply]
  simp only [DirectSum.toAddMonoid_of, AddMonoidHom.flip_apply, AddMonoidHom.compr₂_apply]
  rw [of_apply_of_eq _ _ h]
  rfl

theorem poincarePairing_of_one (d : ℕ)
    (tr : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) (2 * d) ≃+ Λ)
    (x : Ext.{w} (𝟙_ _) (𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) (2 * d)) :
    poincarePairing d tr (DirectSum.of _ (2 * d) x) (DirectSum.of _ 0 (Ext.mk₀ (𝟙 _))) =
      tr x := by
  rw [poincarePairing_of_of_add d tr (2 * d) 0 (add_zero _) x (Ext.mk₀ (𝟙 _))]
  congr 1
  change (cupProduct (𝟙_ _) (𝟙_ _) (2 * d) 0 x (Ext.mk₀ (𝟙 _))).comp
    (Ext.mk₀ (λ_ _).hom) (add_zero _) = x
  rw [cupProduct_one_right, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← unitors_inv_equal, Iso.inv_hom_id, Ext.comp_mk₀_id]

end Ext

end AlgebraicGeometry.Scheme.CupProductSanity

namespace CupProductSanity

theorem two_pi_I_mem_tateTwistOne : 2 * Real.pi * Complex.I ∈ Complex.tateTwistOne :=
  Complex.exp_two_pi_mul_I

theorem one_not_mem_tateTwistOne : (1 : ℂ) ∉ Complex.tateTwistOne := fun h => by
  have h' := congrArg (‖·‖) (h : Complex.exp 1 = 1)
  simp only [Complex.norm_exp, Complex.one_re, norm_one, Real.exp_eq_one_iff,
    one_ne_zero] at h'

theorem tateTwistOne_eq_zmultiples :
    Complex.tateTwistOne = AddSubgroup.zmultiples (2 * Real.pi * Complex.I) := by
  ext z
  change Complex.exp z = 1 ↔ _
  rw [Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun k => by rw [zsmul_eq_mul, eq_comm]

theorem tateTwistOne_eq_tateTwist : Complex.tateTwistOne = Complex.tateTwist :=
  tateTwistOne_eq_zmultiples

theorem nonempty_tateTwistPow_zero : Nonempty (Complex.TateTwistPow 0 ≃ₗ[ℤ] ℤ) :=
  ⟨PiTensorProduct.isEmptyEquiv (ι := Fin 0)⟩

theorem nonempty_tateTwistPow_one :
    Nonempty (Complex.TateTwistPow 1 ≃ₗ[ℤ] Complex.tateTwistOne) :=
  ⟨PiTensorProduct.subsingletonEquiv (ι := Fin 1) 0⟩

theorem orientationSign_model (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    orientationSign (𝓡 n) (EuclideanSpace ℝ (Fin n)) x y = 1 := by
  have h : tangentCoordChange (𝓡 n) y x y = tangentCoordChange (𝓡 n) y y y := rfl
  have h₂ : tangentCoordChange (𝓡 n) y y y = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (I := 𝓡 n)
      (M := EuclideanSpace ℝ (Fin n)) (mem_extChartAt_source y)
  rw [orientationSign, h, h₂]
  change ((SignType.sign (LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) :
    ℤ)) = 1
  rw [LinearMap.det_id, sign_one, SignType.coe_one]

theorem const_one_mem_orientationSections {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
    (fun _ => 1 : U → ℤ) ∈ orientationSections (𝓡 n) ℤ U := by
  intro x
  refine Filter.Eventually.of_forall fun y _ => ?_
  rw [orientationSign_model, one_smul]

theorem sheafOrientation_point_hom_ne_zero
    (φ : Manifold.SheafOrientation (n := 0) (EuclideanSpace ℝ (Fin 0))) :
    (sheafToPresheaf _ _).map φ.hom ≠ 0 := by
  intro h
  have hF : IsZero ((sheafToPresheaf _ _).obj
      (orientationSheaf (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ℤ)) := by
    rw [IsZero.iff_id_eq_zero, ← ((sheafToPresheaf _ _).mapIso φ).hom_inv_id]
    change (sheafToPresheaf _ _).map φ.hom ≫ _ = 0
    rw [h, zero_comp]
  have hU := ModuleCat.subsingleton_of_isZero (hF.obj (op ⊤))
  have h₁ := congrArg (fun s => (s : orientationSections (𝓡 0) ℤ
      (⊤ : TopologicalSpace.Opens (TopCat.of (EuclideanSpace ℝ (Fin 0))))).1 ⟨0, trivial⟩)
    (hU.elim ⟨fun _ => 1, const_one_mem_orientationSections ⊤⟩ 0)
  exact one_ne_zero h₁

def constToOrientationSheaf (n : ℕ) :
    (Functor.const (TopologicalSpace.Opens (TopCat.of (EuclideanSpace ℝ (Fin n))))ᵒᵖ).obj
      (ModuleCat.of ℤ ℤ) ⟶
      (orientationSheaf (𝓡 n) (EuclideanSpace ℝ (Fin n)) ℤ).obj where
  app U := ModuleCat.ofHom
    { toFun := fun k => ⟨fun _ => k, fun _ => Filter.Eventually.of_forall fun y _ => by
        rw [orientationSign_model, one_smul]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

theorem isLocallyInjective_constToOrientationSheaf (n : ℕ) :
    Presheaf.IsLocallyInjective
      (Opens.grothendieckTopology (TopCat.of (EuclideanSpace ℝ (Fin n))))
      (constToOrientationSheaf n) where
  equalizerSieve_mem {U} a b h := by
    intro x hx
    refine ⟨U.unop, 𝟙 _, ?_, hx⟩
    have h' := congrArg (fun s => (s : orientationSections (𝓡 n) ℤ U.unop).1 ⟨x, hx⟩) h
    exact h'

theorem isLocallySurjective_constToOrientationSheaf (n : ℕ) :
    Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology (TopCat.of (EuclideanSpace ℝ (Fin n))))
      (constToOrientationSheaf n) where
  imageSieve_mem {U} s := by
    intro x hx
    obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (s.2 ⟨x, hx⟩)
    refine ⟨⟨V, hVo⟩ ⊓ U, homOfLE inf_le_right, ⟨s.1 ⟨x, hx⟩, ?_⟩, ⟨hxV, hx⟩⟩
    apply Subtype.ext
    funext y
    have := hVs y.2.1 y.2.2
    rw [orientationSign_model, one_smul] at this
    exact this.symm

theorem nonempty_sheafOrientation_euclidean (n : ℕ) :
    Nonempty (Manifold.SheafOrientation (n := n) (EuclideanSpace ℝ (Fin n))) := by
  have := isLocallyInjective_constToOrientationSheaf n
  have := isLocallySurjective_constToOrientationSheaf n
  have hW : (Opens.grothendieckTopology (TopCat.of (EuclideanSpace ℝ (Fin n)))).W
      (constToOrientationSheaf n) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  have := (GrothendieckTopology.W_iff _ (constToOrientationSheaf n)).1 hW
  exact ⟨sheafificationIso _ ≪≫
    (asIso ((presheafToSheaf _ _).map (constToOrientationSheaf n))).symm⟩

theorem nonempty_sheafOrientation_point :
    Nonempty (Manifold.SheafOrientation (n := 0) (EuclideanSpace ℝ (Fin 0))) :=
  nonempty_sheafOrientation_euclidean 0

theorem nonempty_sheafOrientation_of_isEmpty {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] [IsEmpty M] :
    Nonempty (Manifold.SheafOrientation (n := n) M) := by
  unfold Manifold.SheafOrientation
  have h : ∀ U : TopologicalSpace.Opens (TopCat.of M), U = ⊥ := fun U =>
    SetLike.ext fun x => isEmptyElim x
  refine ⟨(fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun U => (TopCat.Sheaf.isTerminalOfEqEmpty _ (h U.unop)).uniqueUpToIso
      (TopCat.Sheaf.isTerminalOfEqEmpty _ (h U.unop))) ?_)⟩
  intro U V f
  exact (TopCat.Sheaf.isTerminalOfEqEmpty _ (h V.unop)).hom_ext _ _

end CupProductSanity

namespace AlgebraicGeometry.Scheme.CupProductSanity

theorem factorial_mul_factorial_dvd_factorial_add_succ (r s : ℕ) :
    r.factorial * s.factorial ∣ (r + s + 1).factorial :=
  (Nat.factorial_mul_factorial_dvd_factorial_add r s).trans
    (Nat.factorial_dvd_factorial (Nat.le_succ _))

theorem rescaledCupCoeff_succ_succ (r s : ℕ) :
    rescaledCupCoeff (r + 1) (s + 1) =
      -(((r + s + 1).factorial / (r.factorial * s.factorial) : ℕ) : ℤ) := by
  have h : r + 1 + (s + 1) - 1 = r + s + 1 := by omega
  rw [rescaledCupCoeff, if_neg (by omega), h, Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem rescaledCupCoeff_normaliser (r s : ℕ) :
    rescaledCupCoeff (r + 1) (s + 1) * ((-1) ^ r * (r.factorial : ℤ)) *
      ((-1) ^ s * (s.factorial : ℤ)) = (-1) ^ (r + s + 1) * ((r + s + 1).factorial : ℤ) := by
  obtain ⟨k, hk⟩ := factorial_mul_factorial_dvd_factorial_add_succ r s
  have hpos : 0 < r.factorial * s.factorial := Nat.mul_pos r.factorial_pos s.factorial_pos
  rw [rescaledCupCoeff_succ_succ, hk, Nat.mul_div_cancel_left k hpos, pow_succ, pow_add]
  push_cast
  ring

theorem rescaledCupCoeff_values_neg :
    rescaledCupCoeff 1 1 = -1 ∧ rescaledCupCoeff 2 1 = -2 ∧ rescaledCupCoeff 2 2 = -6 ∧
      rescaledCupCoeff 3 2 = -12 ∧ rescaledCupCoeff 0 5 = 1 := by
  decide

end AlgebraicGeometry.Scheme.CupProductSanity
