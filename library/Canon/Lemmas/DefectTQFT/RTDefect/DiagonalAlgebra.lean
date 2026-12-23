import Canon.Lemmas.DefectTQFT.RTDefect.EtaleFrobenius
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Condensable
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Unit
import Canon.TensorCat.ProdTwist

/-!
# The diagonal algebra of a modular category

In a Deligne product `P` of a ribbon fusion category `C` with the reverse braiding and `C`, the
sum `L` of the `i* ⊠ i` over the simple classes is a connected étale algebra on which the product
twist is trivial, and morphisms `1 ⊠ X ⟶ (1 ⊠ a) ⊗ L` are the morphisms `X ⟶ a`: the label of
the invisible wall, from which the algebra `a` of a ribbonised wall `(1 ⊠ a) ⊗ L` is recovered.

* `DefectTQFT.bijective_unit_comp_whiskerLeft_one`.
* `DefectTQFT.exists_diagonalAlgebra`, `DefectTQFT.exists_diagonalFrobenius`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Pivotal
open CategoryTheory.Semisimple
open scoped TensorProduct

universe w v u u'

namespace DefectTQFT

open TensorCat TensorCat.CanonicalAlgebra

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  {P : Type u'} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P] {T : RevBraided C × C ⥤ P} [T.Monoidal]

omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] [RightRigidCategory C] [BraidedCategory P]
  [IsFusion k P] [MonoidalCategory P] [T.Monoidal] in
/-- In a Deligne product, `f ↦ 1 ⊠ f` is bijective on morphisms. -/
theorem bijective_map_id_prod (hT : IsDeligneProduct k T) (X a : C) :
    Function.Bijective fun f : X ⟶ a =>
      T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ (RevBraided C)) (𝟙_ (RevBraided C)) X a
  let l : k ≃ₗ[k] (𝟙_ (RevBraided C) ⟶ 𝟙_ (RevBraided C)) :=
    LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (𝟙 (𝟙_ (RevBraided C)))) <| by
      have h := IsTensor.unit_end (k := k) (C := C)
      exact ⟨fun r s hrs => smul_left_injective k (id_ne_zero_of_bijective_algebraMap h) hrs,
        fun f => exists_smul_id_eq h f⟩
  let m : (X ⟶ a) ≃ₗ[k] (T.obj (𝟙_ (RevBraided C), X) ⟶ T.obj (𝟙_ (RevBraided C), a)) :=
    ((TensorProduct.lid k (X ⟶ a)).symm ≪≫ₗ TensorProduct.congr l (LinearEquiv.refl k _)) ≪≫ₗ e
  have hm : ∀ f, m f = T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) := fun f => by
    have h1 : l 1 = 𝟙 (𝟙_ (RevBraided C)) := one_smul k _
    change e (l 1 ⊗ₜ[k] f) = _
    rw [h1, he]
  exact (funext hm : (m : (X ⟶ a) → _) = _) ▸ m.bijective

omit [IsAlgClosed k] [CharZero k] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [IsFusion k C] [MonoidalCategory P] [BraidedCategory P] [IsFusion k P] [T.Monoidal] in
/-- A scalar may be moved between the two factors of a Deligne product. -/
theorem map_eq_id_of_smul_eq (hT : IsDeligneProduct k T) {A : RevBraided C} {B : C} (t : k)
    (f : A ⟶ A) (h : t • f = 𝟙 A) : T.map (Prod.mkHom f (t • 𝟙 B)) = 𝟙 (T.obj (A, B)) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv A A B B
  rw [← he, ← TensorProduct.smul_tmul, h, he]
  exact T.map_id (A, B)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive P] [MonoidalLinear k P]

variable (T) in
/-- The functor of two variables of the canonical algebra, for the identity embeddings. -/
abbrev diagonalPair : C × C ⥤ P := pairFunctor (𝟭 C) (𝟭 C) T

omit [IsAlgClosed k] [CharZero k] [BraidedCategory C] [BraidedCategory P] [IsFusion k P]
  [MonoidalLinear k P] in
/-- Morphisms into a free module on a second-factor object over the coend are the morphisms in
the category: composition with the unit of the coend is bijective. -/
theorem bijective_unit_comp_whiskerLeft_one [Fintype (SimpleClass C)]
    [HasBiproduct (summand (diagonalPair T) (fun c : SimpleClass C => c.out) fun c => (c.outᘁ : C))]
    (hT : IsDeligneProduct k T)
    (hss : CenterInduction.IsSplitSemisimple k (fun c : SimpleClass C => c.out)) (X a : C) :
    Function.Bijective fun f : X ⟶ a =>
      T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) ≫
        (ρ_ (T.obj (𝟙_ (RevBraided C), a))).inv ≫ T.obj (𝟙_ (RevBraided C), a) ◁
          CanonicalAlgebra.one (diagonalPair T) (fun c : SimpleClass C => (c.outᘁ : C)) hss := by
  classical
  have hE : IsBilinear (diagonalPair T) k := isBilinear_pairFunctor (𝟭 C) (𝟭 C) hT
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hr := one_comp_unitRetraction (E := diagonalPair T)
    (fun c : SimpleClass C => (c.outᘁ : C)) hE hss (SimpleClass.unit k C) e
  have hb := bijective_map_id_prod k hT X a
  refine ⟨fun f g h => hb.1 ?_, fun φ => ?_⟩
  · simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun t => t ≫ T.obj (𝟙_ (RevBraided C), a) ◁ unitRetraction (diagonalPair T)
        (fun c : SimpleClass C => (c.outᘁ : C)) (SimpleClass.unit k C) e ≫
        (ρ_ (T.obj (𝟙_ (RevBraided C), a))).hom) h
  obtain ⟨f, hf⟩ := hb.2
    (φ ≫ T.obj (𝟙_ (RevBraided C), a) ◁ unitRetraction (diagonalPair T)
      (fun c : SimpleClass C => (c.outᘁ : C)) (SimpleClass.unit k C) e ≫
      (ρ_ (T.obj (𝟙_ (RevBraided C), a))).hom)
  refine ⟨f, ?_⟩
  dsimp only at hf ⊢
  rw [hf]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine comp_whiskerLeft_unitRetraction_comp_one (E := diagonalPair T)
    (fun c : SimpleClass C => (c.outᘁ : C)) hE hss _ e φ
    fun i hi => ?_
  have : Simple ((i.outᘁ : C)) := IsMultitensor.simple_of_exactPairing k (i.out) ((i.outᘁ : C))
  have h' : Subsingleton (𝟙_ C ⟶ 𝟙_ C ⊗ (i.outᘁ : C)) := by
    refine ⟨fun f g => ?_⟩
    by_contra hfg
    have h0 : (f : 𝟙_ C ⟶ 𝟙_ C ⊗ (i.outᘁ : C)) ≫ (λ_ ((i.outᘁ : C))).hom - g ≫
      (λ_ ((i.outᘁ : C))).hom ≠ 0 :=
      fun h => hfg ((cancel_mono (λ_ ((i.outᘁ : C))).hom).1 (sub_eq_zero.1 h))
    have := IsLocallyFinite.hasKernels k C
    have := IsFusion.simple_unit k C
    have := isIso_of_hom_simple h0
    let i1 : ((i.outᘁ : C)) ≅ 𝟙_ C :=
      (asIso ((f : 𝟙_ C ⟶ 𝟙_ C ⊗ (i.outᘁ : C)) ≫ (λ_ ((i.outᘁ : C))).hom -
      g ≫ (λ_ ((i.outᘁ : C))).hom)).symm
    exact hi (SimpleClass.eq_of_nonempty_out_iso
      ⟨@leftDualIso C _ _ i.out (𝟙_ C) (𝟙_ C)
        (@CategoryTheory.exactPairingCongrRight C _ _ i.out (𝟙_ C) (i.outᘁ : C) _ i1.symm)
        inferInstance ≪≫ e.symm⟩)
  have : Subsingleton (𝟙_ (RevBraided C) ⟶ (𝟙_ (RevBraided C) ⊗ (i.outᘁ : C) : RevBraided C)) := h'
  obtain ⟨d, -⟩ := hT.exists_homEquiv (𝟙_ (RevBraided C))
    (𝟙_ (RevBraided C) ⊗ (i.outᘁ : C) : RevBraided C) X (a ⊗ i.out)
  have h0 : ∀ t : T.obj (𝟙_ (RevBraided C), X) ⟶
      T.obj ((𝟙_ (RevBraided C) ⊗ (i.outᘁ : C) : RevBraided C), a ⊗ i.out), t = 0 := fun t => by
    obtain ⟨s, rfl⟩ := d.surjective t
    rw [Subsingleton.elim s 0, map_zero]
  exact (cancel_mono (Functor.Monoidal.μIso T (𝟙_ (RevBraided C), a) ((i.outᘁ : C), i.out)).hom).1
    ((h0 _).trans zero_comp.symm)

omit [IsFusion k P] in
/-- **The diagonal algebra.** For a ribbon fusion category `C`, a braided Deligne product `T` of
`C` with the reverse braiding and `C`, and the product twist, there is a connected étale algebra
with trivial twist such that composition with its unit identifies the morphisms `X ⟶ a` with the
morphisms `1 ⊠ X ⟶ (1 ⊠ a) ⊗ A`. -/
theorem exists_diagonalAlgebra {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {θP : 𝟭 P ≅ 𝟭 P}
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (ht : IsProdTwist T (RevBraided.twist θ) θ θP) :
    ∃ (A : P) (_ : MonObj A), IsCondensable k A ∧ θP.hom.app A = 𝟙 A ∧
      ∀ X a : C, Function.Bijective fun f : X ⟶ a =>
        T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) ≫
          (ρ_ (T.obj (𝟙_ (RevBraided C), a))).inv ≫ T.obj (𝟙_ (RevBraided C), a) ◁ η[A] := by
  classical
  have := hT.hasFiniteBiproducts
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let Y : SimpleClass C → C := fun c => c.out
  let Y' : SimpleClass C → C := fun c => (c.outᘁ : C)
  have hE := isBilinear_pairFunctor (𝟭 C) (𝟭 C) hT
  have hss := isSplitSemisimple_out k (C := C) inferInstance
  let L : P := coendObj (diagonalPair T) Y Y'
  let _ : MonObj L := monObj (diagonalPair T) Y' hE hss
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hbij := bijective_unit_comp_whiskerLeft_one k hT hss
  have hcomm : IsCommMonObj L := isCommMonObj Y' hE hss
    fun a a' b b' => μ_pairFunctor_comp_emap_braiding (𝟭 C) (𝟭 C) hb a a' b b'
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hsep : IsSeparableAlgebra L := by
    let ψ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
      (nonempty_iso_rightDual_rightDual k a.out).some
    refine isSeparableAlgebra Y' hE hss
      ⟨SimpleClass.mk (𝟙_ C), SimpleClass.nonempty_out_mk_iso (𝟙_ C)⟩
      (fun i => SimpleClass.id_out_ne_zero i) _ _
      (fun i => (endScalar_smul_id_eq hunit _).symm) (fun i => (endScalar_smul_id_eq hunit _).symm)
      fun h0 => sum_endScalar_quantumTrace_mul_ne_zero k ψ ?_
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    let _ : ExactPairing (Y' a) (Y a) := BraidedCategory.exactPairing_swap (Y a) (Y' a)
    rw [endScalar_quantumTrace_mul_eq_trace_mul k (Iso.refl a.out) (ψ a) (Y₂ := Y' a), mul_comm]
    congr 2
    · rw [leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact Category.assoc _ _ _
    · rw [rightTrace, id_whiskerRight, Category.id_comp]
      rfl
  have hconn : Module.finrank k (𝟙_ P ⟶ L) = 1 := by
    let i1 : T.obj (𝟙_ (RevBraided C), 𝟙_ C) ≅ 𝟙_ P := (Functor.Monoidal.εIso T).symm
    let l : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] (𝟙_ P ⟶ L) :=
      { toFun := fun f => i1.inv ≫ (T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) ≫
          (ρ_ (T.obj (𝟙_ (RevBraided C), 𝟙_ C))).inv ≫
            T.obj (𝟙_ (RevBraided C), 𝟙_ C) ◁ η[L]) ≫ i1.hom ▷ L ≫ (λ_ L).hom
        map_add' := fun f g => by
          obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ (RevBraided C)) (𝟙_ (RevBraided C)) (𝟙_ C) (𝟙_ C)
          simp only [← he, TensorProduct.tmul_add, map_add, Preadditive.add_comp,
            Preadditive.comp_add]
        map_smul' := fun r f => by
          obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ (RevBraided C)) (𝟙_ (RevBraided C)) (𝟙_ C) (𝟙_ C)
          simp only [← he, TensorProduct.tmul_smul, map_smul, Linear.smul_comp, Linear.comp_smul,
            RingHom.id_apply] }
    have hl : Function.Bijective l :=
      (Iso.homCongr i1 (whiskerRightIso i1 L ≪≫ λ_ L)).bijective.comp (hbij (𝟙_ C) (𝟙_ C))
    have := IsLocallyFinite.hasKernels k C
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    rw [← (LinearEquiv.ofBijective l hl).finrank_eq, finrank_endomorphism_simple_eq_one k (𝟙_ C)]
  refine ⟨L, inferInstance, ⟨hcomm, hsep, hconn⟩, ?_, hbij⟩
  refine biproduct.hom_ext' _ _ fun c => ?_
  have hn := θP.hom.naturality (inj (diagonalPair T) Y Y' c)
  dsimp only [Functor.id_obj, Functor.id_map] at hn ⊢
  change _ ≫ _ = _ ≫ 𝟙 _
  rw [hn, Category.comp_id]
  have hc : θP.hom.app ((diagonalPair T).obj (Y' c, Y c)) = 𝟙 _ := by
    have h := ht (Y' c) (Y c)
    refine h.trans ?_
    change T.map (Prod.mkHom ((RevBraided.twist θ).hom.app (Y' c)) (θ.hom.app (Y c))) = _
    have := IsLocallyFinite.hasKernels k C
    obtain ⟨t, ht1⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (Y c))
      (θ.hom.app (Y c) : Y c ⟶ Y c)
    have ht2 : t • 𝟙 (Y' c) = θ.hom.app (Y' c) := by
      have h2 : (θ.hom.app (Y c) : Y c ⟶ Y c)ᘁ = θ.hom.app (Y' c) := hθ.2 (Y c)
      rw [← h2, ← ht1]
      rw [← rightAdjointMate_id]
      simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul]
      rfl
    have h3 : t • θ.inv.app (Y' c) = 𝟙 (Y' c) := by
      have h4 := θ.hom_inv_id_app (Y' c)
      rw [← ht2] at h4
      simpa only [Linear.smul_comp, Category.id_comp, Functor.id_obj] using h4
    have h5 := map_eq_id_of_smul_eq k hT (A := (Y' c : RevBraided C)) (B := Y c) t
      (θ.inv.app (Y' c)) h3
    rw [ht1] at h5
    exact h5
  exact (congrArg (· ≫ inj (diagonalPair T) Y Y' c) hc).trans (Category.id_comp _)

variable [RightRigidCategory P]

/-- The diagonal algebra as a Δ-separable symmetric Frobenius algebra, for the pivotal structure
of a ribbon structure that is the product twist. -/
theorem exists_diagonalFrobenius {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {θP : 𝟭 P ≅ 𝟭 P}
    (hθP : IsRibbon θP) (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (ht : IsProdTwist T (RevBraided.twist θ) θ θP) :
    ∃ (A : P) (_ : FrobeniusObj A),
      (letI := twistPivotal θP hθP.1; IsDeltaSeparableSymmetric A) ∧ IsCondensable k A ∧
        θP.hom.app A = 𝟙 A ∧
        ∀ X a : C, Function.Bijective fun f : X ⟶ a =>
          T.map (Prod.mkHom (𝟙 (𝟙_ (RevBraided C))) f) ≫
            (ρ_ (T.obj (𝟙_ (RevBraided C), a))).inv ≫ T.obj (𝟙_ (RevBraided C), a) ◁ η[A] := by
  obtain ⟨A, hM, hc, hA, hbij⟩ := exists_diagonalAlgebra k hθ hT hb ht
  obtain ⟨F, hF, hd, -⟩ := exists_deltaSeparableSymmetric_of_isCondensable hθP hc hA
  subst hF
  exact ⟨A, F, hd, hc, hA, hbij⟩

end DefectTQFT
