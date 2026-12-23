/-
Witt equivalence of modular categories is transitive.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.DefectTQFT.Walls.WittPair
import Canon.Lemmas.DefectTQFT.Walls.WittTrivialisation
import Canon.Lemmas.DeligneProduct.RibbonExtension

/-!
# Witt equivalence is transitive

If `C ⊠ Dʳᵉᵛ` and `D ⊠ Kʳᵉᵛ` are centres of spherical fusion categories, then `C` and `K` are the
local modules of two algebras of `C ⊠ Dʳᵉᵛ ⊠ K`, so they are Witt equivalent.

## Main results

* `DefectTQFT.Walls.isRibbonWittEquivalent_of_areLocalModulePair`: categories of local modules in
  one modular category are Witt equivalent.
* `DefectTQFT.Walls.isRibbonWittEquivalent_trans`: Witt equivalence is transitive.
-/

universe v u u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

namespace DefectTQFT.Walls

section Reverse

variable {k : Type*} [Field k] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalCategory M] [BraidedCategory M]

/-- A condensable algebra for the reverse braiding is one for the braiding. -/
theorem exists_isCondensable_of_revBraided (A : RevBraided M) [i : MonObj A]
    (h : IsCondensable k A) : ∃ (B : M) (_ : MonObj B), IsCondensable k B ∧ B = A := by
  let _ : MonObj (C := M) A := i
  refine ⟨A, i, ⟨⟨?_⟩, h.2.1, h.2.2⟩, rfl⟩
  exact ((Iso.inv_comp_eq (BraidedCategory.braiding (C := M) A A)).1 h.1.mul_comm).symm

end Reverse

section Pair

variable {M : Type max u 1} [Category.{0} M] [Preadditive M] [Linear ℂ M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [BraidedCategory M]
  [RightRigidCategory M] [IsFusion ℂ M] [HasCoequalizers M]
  [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {θ : 𝟭 M ≅ 𝟭 M}
  {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θC : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] {θD : 𝟭 D ≅ 𝟭 D}

/-- Two modular categories that centralise two condensable algebras with trivial twist of a third
one, and are as large as possible, are its local modules. -/
theorem areLocalModulePair_of_centralize (hM : IsModular ℂ θ) (hC : IsModular ℂ θC)
    (hD : IsModular ℂ θD) {A B : M} [MonObj A] [MonObj B] (hA : IsCondensable ℂ A)
    (hB : IsCondensable ℂ B) (hθA : θ.hom.app A = 𝟙 A) (hθB : θ.hom.app B = 𝟙 B)
    (F : C ⥤ M) [F.Braided] [F.Additive] [F.Linear ℂ] (hFA : ∀ x, Centralize (F.obj x) A)
    (hF : ∀ x, F.map (θC.hom.app x) = θ.hom.app (F.obj x))
    (hdA : FPdimCat ℂ C * FPdim A ^ 2 = FPdimCat ℂ M)
    (G : D ⥤ M) [G.Braided] [G.Additive] [G.Linear ℂ] (hGB : ∀ x, Centralize (G.obj x) B)
    (hG : ∀ x, G.map (θD.hom.app x) = θ.hom.app (G.obj x))
    (hdB : FPdimCat ℂ D * FPdim B ^ 2 = FPdimCat ℂ M) : AreLocalModulePair ℂ θC θD := by
  have := hA.1
  have := hB.1
  obtain ⟨rA⟩ := nonempty_rightRigid_localMod hM hA
  obtain ⟨rB⟩ := nonempty_rightRigid_localMod hM hB
  have eA := isRibbonEquivalent_twistIso_of_centralize hC hM hA hθA F hFA hF hdA
  have eB := isRibbonEquivalent_twistIso_of_centralize hD hM hB hθB G hGB hG hdB
  obtain ⟨FA, cA, rA', hA', eA'⟩ := exists_phaseAlgebra hM hA hθA eA
  obtain ⟨FB, cB, rB', hB', eB'⟩ := exists_phaseAlgebra hM hB hθB eB
  refine ⟨M, _, _, _, _, inferInstance, inferInstance, _, _, inferInstance, inferInstance,
    inferInstance, θ, hM, A, B, FA, FB, cA, cB, rA', rB', _, _, hA', hB', ?_, ?_, eA', eB'⟩
  · exact fun _ => rfl
  · exact fun _ => rfl

end Pair


/-- A functor that respects automorphisms of the identities respects their inverses. -/
theorem map_inv_app {C : Type u₁} [Category.{v} C] {M : Type u₂} [Category.{v} M] {F : C ⥤ M}
    {α : 𝟭 C ≅ 𝟭 C} {β : 𝟭 M ≅ 𝟭 M} (h : ∀ x, F.map (α.hom.app x) = β.hom.app (F.obj x)) (x : C) :
    F.map (α.inv.app x) = β.inv.app (F.obj x) := by
  rw [← cancel_epi (β.hom.app (F.obj x)), Iso.hom_inv_id_app, ← h, ← F.map_comp,
    Iso.hom_inv_id_app]
  exact F.map_id x

section Product

attribute [local instance] matCompletionLinear

variable {Z₁ : Type u} [Category.{0} Z₁] [Preadditive Z₁] [Linear ℂ Z₁] [MonoidalCategory Z₁]
  [BraidedCategory Z₁] [RightRigidCategory Z₁] [IsFusion ℂ Z₁] {θ₁ : 𝟭 Z₁ ≅ 𝟭 Z₁}
  {Z₂ : Type u} [Category.{0} Z₂] [Preadditive Z₂] [Linear ℂ Z₂] [MonoidalCategory Z₂]
  [BraidedCategory Z₂] [RightRigidCategory Z₂] [IsFusion ℂ Z₂] {θ₂ : 𝟭 Z₂ ≅ 𝟭 Z₂}
  {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θC : 𝟭 C ≅ 𝟭 C}
  {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] {θD : 𝟭 D ≅ 𝟭 D}
  {K : Type u} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K] [RightRigidCategory K] [IsFusion ℂ K] {θK : 𝟭 K ≅ 𝟭 K}

set_option maxHeartbeats 1000000 in
-- the product category and its instances are built inside the proof
/-- If `C ⊠ Dʳᵉᵛ` and `D ⊠ Kʳᵉᵛ` have Lagrangian algebras of trivial twist, then `C` and `K` are
categories of local modules in `C ⊠ Dʳᵉᵛ ⊠ K`. -/
theorem areLocalModulePair_of_products (h₁ : IsModular ℂ θ₁) (h₂ : IsModular ℂ θ₂)
    (hC : IsModular ℂ θC) (hD : IsModular ℂ θD) (hK : IsModular ℂ θK)
    (G₁ : C × RevBraided D ⥤ Z₁) [G₁.Monoidal] (hG₁ : IsDeligneProduct ℂ G₁)
    (hb₁ : IsProdBraided G₁) (ht₁ : IsProdTwist G₁ θC (RevBraided.twist θD) θ₁)
    (G₂ : D × RevBraided K ⥤ Z₂) [G₂.Monoidal] (hG₂ : IsDeligneProduct ℂ G₂)
    (hb₂ : IsProdBraided G₂) (ht₂ : IsProdTwist G₂ θD (RevBraided.twist θK) θ₂)
    {L₁ : Z₁} [MonObj L₁] (hL₁ : IsCondensable ℂ L₁) (hθ₁ : θ₁.hom.app L₁ = 𝟙 L₁)
    (hd₁ : FPdim L₁ ^ 2 = FPdimCat ℂ Z₁)
    {L₂ : Z₂} [MonObj L₂] (hL₂ : IsCondensable ℂ L₂) (hθ₂ : θ₂.hom.app L₂ = 𝟙 L₂)
    (hd₂ : FPdim L₂ ^ 2 = FPdimCat ℂ Z₂) : AreLocalModulePair ℂ θC θK := by
  have hD' : IsModular ℂ (RevBraided.twist θD) := isModular_of_hasTrivialMugerCenter
    (RevBraided.isRibbon_twist_iff.2 hD.1.2)
    (RevBraided.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_of_isModular hD))
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Z₁)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Z₁)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Z₂)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Z₂)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := K)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := K)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Z₁
  have := IsLocallyFinite.hasFiniteBiproducts ℂ K
  let M := DeligneProduct ℂ Z₁ K
  let T : Z₁ × K ⥤ M := DeligneProduct.box ℂ Z₁ K
  let _ : T.Monoidal := DeligneProduct.boxMonoidal ℂ Z₁ K
  have hT : IsDeligneProduct ℂ T := DeligneProduct.isDeligneProduct_box ℂ Z₁ K
  have hb : IsProdBraided T := DeligneProduct.isProdBraided_box ℂ Z₁ K
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have : Fact (IsProdBraided G₁) := ⟨hb₁⟩
  have hMF : IsFusion ℂ M := hT.isFusion
  let _ : RigidCategory M :=
    (letI : RigidCategory Z₁ := IsMultitensor.rigidCategory ℂ Z₁
     letI : RigidCategory K := IsMultitensor.rigidCategory ℂ K
     hT.nonempty_rigidCategory).some
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := hT.hasFiniteBiproducts
  have := IsMultitensor.hasCoequalizers (k := ℂ) (C := M)
  have := IsMultitensor.preservesColimits_tensorLeft (k := ℂ) (C := M)
  have := IsMultitensor.preservesColimits_tensorRight (k := ℂ) (C := M)
  obtain ⟨θ, hθ⟩ := exists_prodTwist hT θ₁ θK
  have hM : IsModular ℂ θ := isModular_of_isDeligneProduct h₁ hK hT hb hθ
  have hdM : FPdimCat ℂ M = FPdimCat ℂ Z₁ * FPdimCat ℂ K := hT.FPdimCat_eq_mul
  have hdZ : FPdimCat ℂ Z₁ = FPdimCat ℂ C * FPdimCat ℂ D := hG₁.FPdimCat_eq_mul
  have hdZ' : FPdimCat ℂ Z₂ = FPdimCat ℂ D * FPdimCat ℂ K := hG₂.FPdimCat_eq_mul
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  have := hG₁.additive_fstFunctor
  have := hG₁.linear_fstFunctor
  have := hG₁.additive_sndFunctor
  have := hG₁.linear_sndFunctor
  let P : Z₁ ⥤ M := fstFunctor T
  have hP : ∀ x, P.map (θ₁.hom.app x) = θ.hom.app (P.obj x) := fun x => by
    refine Eq.trans ?_ (hθ x (𝟙_ K)).symm
    exact congrArg T.map (Prod.ext rfl hK.1.2.1.app_unit.symm)
  let Q : K ⥤ M := sndFunctor T
  have hQ : ∀ x, Q.map (θK.hom.app x) = θ.hom.app (Q.obj x) := fun x => by
    refine Eq.trans ?_ (hθ (𝟙_ Z₁) x).symm
    exact congrArg T.map (Prod.ext h₁.1.2.1.app_unit.symm rfl)
  -- the first copy of `D` and `K`, for the reverse braiding
  let U : D ⥤ RevBraided (RevBraided D) := 𝟭 D
  let _ : U.Braided := (inferInstance : (𝟭 D).Braided)
  have : U.Additive := inferInstanceAs (𝟭 D).Additive
  have : U.Linear ℂ := inferInstanceAs ((𝟭 D).Linear ℂ)
  let FD : D ⥤ RevBraided M := U ⋙ RevBraided.map (sndFunctor G₁ ⋙ P)
  let FK : RevBraided K ⥤ RevBraided M := RevBraided.map Q
  have hFD : ∀ y, FD.map (θD.hom.app y) = (RevBraided.twist θ).hom.app (FD.obj y) := by
    refine map_inv_app (F := sndFunctor G₁ ⋙ P) (α := RevBraided.twist θD) (β := θ) fun y => ?_
    refine Eq.trans (congrArg P.map ?_) (hP _)
    refine Eq.trans ?_ (ht₁ (𝟙_ C) y).symm
    exact congrArg G₁.map (Prod.ext hC.1.2.1.app_unit.symm rfl)
  have hFK : ∀ y, FK.map ((RevBraided.twist θK).hom.app y) =
      (RevBraided.twist θ).hom.app (FK.obj y) :=
    map_inv_app (F := Q) (α := θK) (β := θ) hQ
  have hPQ : ∀ x y, Centralize (P.obj x) (Q.obj y) := fun x y =>
    IsProdBraided.centralize_map_prod hb (centralize_unit_left x).symm (centralize_unit_left y)
  have : HasFiniteBiproducts (RevBraided M) := inferInstanceAs (HasFiniteBiproducts M)
  obtain ⟨Φ, _, _, _, hΦθ, hΦ⟩ := hG₂.exists_ribbon_extension hb₂ ht₂
    (RevBraided.isRibbon_twist_iff.2 hM.1.2).1 FD hFD FK hFK fun x y =>
      (RevBraided.centralize_iff _ _).2 (hPQ _ _)
  have : Φ.Full := full_of_hasTrivialMugerCenter ℂ Φ (hasTrivialMugerCenter_of_isModular h₂)
    (IsTensor.unit_end (k := ℂ) (C := M)).2
  have : Φ.Faithful := faithful_of_monoidal ℂ Φ fun h => by
    have := IsFusion.simple_unit ℂ M
    exact id_nonzero (𝟙_ M) h
  -- the two algebras
  obtain ⟨A, _, hA, hAΦ⟩ := exists_isCondensable_of_revBraided (Φ.obj L₂)
    (isCondensable_map L₂ ℂ Φ hL₂)
  have hθA : θ.hom.app A = 𝟙 A := by
    have h1 : θ.inv.app A = 𝟙 A := by
      subst hAΦ
      refine (hΦθ L₂).symm.trans ?_
      rw [hθ₂]
      exact Φ.map_id L₂
    have h2 := θ.hom_inv_id_app A
    rw [h1] at h2
    exact (Category.comp_id _).symm.trans h2
  have hFA : FPdim A = FPdim L₂ := by
    let _ := IsLocallyFinite.toAbelian ℂ Z₂
    let _ := IsLocallyFinite.toAbelian ℂ (RevBraided M)
    have := preservesFiniteLimits_of_isSemisimple ℂ Φ
    have := preservesFiniteColimits_of_isSemisimple ℂ Φ
    subst hAΦ
    exact FrobeniusPerron.FPdim_map_obj ℂ ℂ Φ L₂
  let F : C ⥤ M := fstFunctor G₁ ⋙ P
  have hF : ∀ x, F.map (θC.hom.app x) = θ.hom.app (F.obj x) := fun x => by
    refine Eq.trans (congrArg P.map ?_) (hP _)
    refine Eq.trans ?_ (ht₁ x (𝟙_ (RevBraided D))).symm
    exact congrArg G₁.map (Prod.ext rfl hD'.1.2.1.app_unit.symm)
  have hcA : ∀ x, Centralize (F.obj x) A := by
    subst hAΦ
    intro x
    refine (RevBraided.centralize_iff _ _).1 (Centralize.symm ?_)
    obtain ⟨n, X, Y, b, ⟨hbl⟩, ⟨e⟩⟩ := hG₂.exists_biproduct L₂
    refine Centralize.of_iso_left (Φ.mapIso e) ?_
    refine Centralize.of_isBilimit (isBilimitOfPreserves Φ hbl) fun j => ?_
    obtain ⟨e'⟩ := hΦ (X j) (Y j)
    refine Centralize.of_iso_left e'.symm (Centralize.tensor_left ?_ ?_)
    · refine (RevBraided.centralize_iff _ _).2 (Centralize.map P ?_)
      exact IsProdBraided.centralize_map_prod hb₁ (centralize_unit_left x)
        (centralize_unit_left _).symm
    · exact (RevBraided.centralize_iff _ _).2 (hPQ _ _).symm
  let B : M := P.obj L₁
  have hcB : ∀ y, Centralize (Q.obj y) B := fun y => (hPQ L₁ y).symm
  have : P.Faithful := faithful_of_monoidal ℂ P fun h => by
    have := IsFusion.simple_unit ℂ M
    exact id_nonzero (𝟙_ M) h
  have : P.Full := full_of_hasTrivialMugerCenter ℂ P (hasTrivialMugerCenter_of_isModular h₁)
    (IsTensor.unit_end (k := ℂ) (C := M)).2
  have hB : IsCondensable ℂ (P.obj L₁) := isCondensable_map L₁ ℂ P hL₁
  have hθB : θ.hom.app (P.obj L₁) = 𝟙 (P.obj L₁) := by
    rw [← hP, hθ₁]
    exact P.map_id L₁
  have hFB : FPdim (P.obj L₁) = FPdim L₁ := by
    let _ := IsLocallyFinite.toAbelian ℂ Z₁
    let _ := IsLocallyFinite.toAbelian ℂ M
    have := preservesFiniteLimits_of_isSemisimple ℂ P
    have := preservesFiniteColimits_of_isSemisimple ℂ P
    exact FrobeniusPerron.FPdim_map_obj ℂ ℂ P L₁
  exact areLocalModulePair_of_centralize hM hC hK hA hB hθA hθB F hcA hF
    (by rw [hFA, hd₂, hdZ', hdM, hdZ, _root_.mul_assoc]) Q hcB hQ
    (by rw [hFB, hd₁, hdM, mul_comm])

end Product

section Transitive

variable {C : Type (u + 1)} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θC : 𝟭 C ≅ 𝟭 C}
  {D : Type (u + 1)} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
  {K : Type (u + 1)} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K] [RightRigidCategory K] {θK : 𝟭 K ≅ 𝟭 K}

/-- Modular categories that are categories of local modules in one modular category are Witt
equivalent. -/
theorem isRibbonWittEquivalent_of_areLocalModulePair (hC : IsModular ℂ θC) (hD : IsModular ℂ θD)
    (h : AreLocalModulePair ℂ θC θD) : IsRibbonWittEquivalent ℂ θC θD := by
  refine ⟨hC, hD, ?_⟩
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, θE, hE, A, B, _, _, _, _, _, _, θA, θB, hA, hB, hθA,
    hθB, ⟨-, -, F, _, hF, _, hFθ⟩, ⟨-, -, F', _, hF', _, hFθ'⟩⟩ := h
  have := hE.1.1
  have : IsIdempotentComplete E := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite ℂ
  let _ : PivotalCategoryB E := twistPivotal _ hE.1.2.1
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit hA.2.comul_mul hB.2.comul_mul ℂ
    (hasTrivialMugerCenter_of_isModular hE) hA.1 hB.1
  obtain ⟨rW, pW, -, hS, P, L, G, _, hI, hG, hb, ht⟩ :=
    exists_isRibbonWittTrivialisation hE hA hB hθA hθB hA.2.comul_mul hB.2.comul_mul R hU
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, rW, pW, hS, P, L,
    F.prod F' ⋙ G, inferInstance, hI, ?_, ?_, fun X Y => ?_⟩
  · have := hF.1
    have := hF.2.1
    have := hF'.1
    have := hF'.2.1
    exact hG.prod_comp ℂ F F'
  · have hrev : ∀ Y Y', Functor.LaxMonoidal.μ F' Y Y' ≫ F'.map (β_ Y' Y).inv =
        (β_ (F'.obj Y') (F'.obj Y)).inv ≫ Functor.LaxMonoidal.μ F' Y' Y := fun Y Y' => by
      rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← F'.map_comp, Iso.hom_inv_id,
        F'.map_id, Category.comp_id]
    let _ := reverseBraiding D
    let _ := reverseBraiding (LocalMod B)
    let _ : F'.Braided := { braided := hrev }
    exact BraidedDualizability.isProdBraided_prod_comp hb F F'
  · refine (ht (F.obj X) (F'.obj Y)).trans (congrArg G.map (Prod.hom_ext (hFθ X).symm ?_))
    exact (map_inv_app hFθ' Y).symm

/-- **Witt equivalence of modular categories is transitive.** -/
theorem isRibbonWittEquivalent_trans (h : IsRibbonWittEquivalent ℂ θC θD)
    (h' : IsRibbonWittEquivalent ℂ θD θK) : IsRibbonWittEquivalent ℂ θC θK := by
  refine isRibbonWittEquivalent_of_areLocalModulePair h.1 h'.2.1 ?_
  obtain ⟨hC, hD, S, _, _, _, _, _, _, hS, pZ, lZ, G, hG, hI, hDP, hB, hT⟩ := h
  obtain ⟨-, hK, S', _, _, _, _, _, _, hS', pZ', lZ', G', hG', hI', hDP', hB', hT'⟩ := h'
  have := hC.1.1
  have := hD.1.1
  have := hK.1.1
  have := hS.toIsFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := S)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := S)
  have := hS'.toIsFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := S')
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := S')
  obtain rfl := DrinfeldCenter.IsInherited.preadditive_eq hI
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq hI
  obtain rfl := DrinfeldCenter.IsInherited.preadditive_eq hI'
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq hI'
  let F : C × RevBraided D ⥤ DrinfeldCenter S := G
  let _ : F.Monoidal := hG
  let F' : D × RevBraided K ⥤ DrinfeldCenter S' := G'
  let _ : F'.Monoidal := hG'
  have hrev : ∀ {M : Type (u + 1)} [Category.{0} M] [Preadditive M] [Linear ℂ M]
      [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] {θ : 𝟭 M ≅ 𝟭 M},
      IsModular ℂ θ → IsModular ℂ (RevBraided.twist θ) := fun h =>
    have := h.1.1
    isModular_of_hasTrivialMugerCenter (RevBraided.isRibbon_twist_iff.2 h.1.2)
      (RevBraided.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_of_isModular h))
  have h₁ := isModular_of_isDeligneProduct (T := F) hC (hrev hD) hDP hB hT
  have h₂ := isModular_of_isDeligneProduct (T := F') hD (hrev hK) hDP' hB' hT'
  have := h₁.1.1
  have := h₂.1.1
  obtain ⟨L, _, hL, hθL, hLd⟩ := exists_lagrangian_pivotalTwist_eq_id (k := ℂ) (C := S)
  obtain ⟨L', _, hL', hθL', hLd'⟩ := exists_lagrangian_pivotalTwist_eq_id (k := ℂ) (C := S')
  exact areLocalModulePair_of_products h₁ h₂ hC hD hK F hDP hB hT F' hDP' hB' hT' hL hθL hLd hL'
    hθL' hLd'

end Transitive

end DefectTQFT.Walls
