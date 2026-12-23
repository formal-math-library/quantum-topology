import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.DefectTQFT.RTDefect.EtaleFrobenius
import Canon.Lemmas.DefectTQFT.Walls.CenterTwist
import Canon.Lemmas.DefectTQFT.Walls.LocalRibbonEquivalence
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension

/-!
# Two modular categories as local modules in one

Let `Z` be a modular category with a Lagrangian algebra of trivial twist and with centralising
ribbon functors from modular categories `C` and `Dʳᵉᵛ` whose dimensions multiply to that of `Z`,
as for `Z` the centre of a spherical category trivialising `C ⊠ Dʳᵉᵛ`.  In `E = Z ⊠ D` the
Lagrangian algebra on the first factor has local modules `D`, and the canonical algebra of the
two copies of `D` has local modules `C`.

* `DefectTQFT.Walls.exists_prodTwist`: product twists on a Deligne product.
* `DefectTQFT.Walls.twist_app_canonicalAlgebra`: the canonical algebra has trivial twist.
* `DefectTQFT.Walls.exists_localModulePair`: the two phase algebras.
* `DefectTQFT.Walls.exists_localModulePair_of_center`: for `Z` the centre of a spherical category.
-/

universe v u u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj TensorCat
open TensorCat.CanonicalAlgebra
open scoped CategoryTheory.Obj

namespace DefectTQFT.Walls

/-- A Deligne product has the product twist of any two automorphisms of the identity. -/
theorem exists_prodTwist {k : Type*} [Field k] {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] {E : Type u₃}
    [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E} (hT : IsDeligneProduct k T)
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) : ∃ θE : 𝟭 E ≅ 𝟭 E, IsProdTwist T θ θ' θE := by
  let e : ∀ p : C × D, T.obj p ≅ T.obj p := fun p =>
    T.mapIso (Iso.prod (θ.app p.1) (θ'.app p.2))
  have he : ∀ {p q : C × D} (f : p ⟶ q), T.map f ≫ (e q).hom = (e p).hom ≫ T.map f := by
    intro p q f
    change T.map f ≫ T.map _ = T.map _ ≫ T.map f
    rw [← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Prod.ext (θ.hom.naturality f.1) (θ'.hom.naturality f.2))
  exact ⟨hT.extendIso (𝟭 E) (𝟭 E) e he, fun X Y =>
    hT.extend_app_obj (𝟭 E) (𝟭 E) (fun p => (e p).hom) he (X, Y)⟩

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

section Canonical

variable {D : Type u₁} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RightRigidCategory D]
  [IsFusion ℂ D]
  {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (j : D ⥤ N) [j.Braided] [j.Additive] [j.Linear ℂ] (T : RevBraided N × D ⥤ P) [T.Monoidal]
  {θD : 𝟭 D ≅ 𝟭 D} {θN : 𝟭 N ≅ 𝟭 N} {θP : 𝟭 P ≅ 𝟭 P}

omit [MonoidalCategory N] [BraidedCategory N] [MonoidalCategory P] [BraidedCategory P]
  [MonoidalPreadditive P] [j.Braided] [j.Additive] [T.Monoidal] in
/-- The twist is trivial on the canonical algebra of two copies of a ribbon category. -/
theorem twist_app_canonicalAlgebra (hT : IsDeligneProduct ℂ T) (hθD : IsRibbon θD)
    (hj : ∀ y, j.map (θD.hom.app y) = θN.hom.app (j.obj y))
    (hP : IsProdTwist T (RevBraided.twist θN) θD θP) :
    θP.hom.app (canonicalAlgebra j (𝟭 D) T) = 𝟙 (canonicalAlgebra j (𝟭 D) T) := by
  apply biproduct.hom_ext'
  intro c
  have hnat := θP.hom.naturality (biproduct.ι (summand (pairFunctor j (𝟭 D) T)
    (fun c : TensorCat.SimpleClass D => c.out) (fun c : TensorCat.SimpleClass D => (c.out)ᘁ)) c)
  refine (hnat.trans ?_).trans (Category.comp_id _).symm
  obtain ⟨t, ht⟩ := exists_smul_id_eq
    (IsLocallyFinite.bijective_algebraMap_end ℂ c.out) (θD.hom.app c.out)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact id_nonzero c.out
      ((θD.hom_inv_id_app c.out).symm.trans ((congrArg (· ≫ _) ht.symm).trans zero_comp))
  have hdual : θD.hom.app (c.outᘁ : D) = t • 𝟙 (c.outᘁ : D) := by
    rw [← hθD.2 c.out, ← ht]
    exact rightAdjointMate_smul_id ℂ _ c.out
  have hN : (RevBraided.twist θN).hom.app ((RevBraided.toRev j).obj (c.outᘁ : D)) =
      t⁻¹ • 𝟙 ((RevBraided.toRev j).obj (c.outᘁ : D)) := by
    have h3 : θN.hom.app (j.obj (c.outᘁ : D)) = t • 𝟙 (j.obj (c.outᘁ : D)) := by
      rw [← hj, hdual, Functor.map_smul]
      exact congrArg _ (j.map_id _)
    have h4 : θN.inv.app (j.obj (c.outᘁ : D)) ≫ θN.hom.app (j.obj (c.outᘁ : D)) = 𝟙 _ :=
      θN.inv_hom_id_app _
    rw [h3, Linear.comp_smul] at h4
    have h4' : t • θN.inv.app (j.obj (c.outᘁ : D)) = 𝟙 (j.obj (c.outᘁ : D)) :=
      ((congrArg _ (Category.comp_id _)).symm).trans h4
    change θN.inv.app (j.obj (c.outᘁ : D)) = t⁻¹ • 𝟙 (j.obj (c.outᘁ : D))
    rw [← h4', smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have h5 := hP ((RevBraided.toRev j).obj (c.outᘁ : D)) c.out
  rw [hN, ← ht, hT.map_smul_id_smul_id, inv_mul_cancel₀ ht0, one_smul] at h5
  refine Eq.trans (congrArg (· ≫ _) h5) ?_
  exact Category.id_comp _

variable [IsFusion ℂ N]

omit [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory P] [MonoidalPreadditive P]
  [j.Linear ℂ] in
/-- The canonical algebra has the dimension of the category. -/
theorem FPdim_canonicalAlgebra [j.Full] [j.Faithful] [IsFusion ℂ P]
    (hT : IsDeligneProduct ℂ T) :
    FPdim (canonicalAlgebra j (𝟭 D) T) = FPdimCat ℂ D := by
  classical
  let e := Fintype.equivFin (TensorCat.SimpleClass D)
  let S : Fin (Fintype.card (TensorCat.SimpleClass D)) → P := fun i =>
    summand (pairFunctor j (𝟭 D) T) (fun c : TensorCat.SimpleClass D => c.out)
      (fun c : TensorCat.SimpleClass D => (c.out)ᘁ) (e.symm i)
  let φ : ⨁ S ≅ canonicalAlgebra j (𝟭 D) T :=
    biproduct.whiskerEquiv e.symm fun i => Iso.refl (S i)
  rw [← FrobeniusPerron.FPdim_eq_of_iso φ]
  refine (FPdim_bicone ℂ (biproduct.bicone S) (biproduct.isBilimit S)).trans ?_
  rw [FPdimCat, finsum_eq_sum_of_fintype, ← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  let _ := IsLocallyFinite.toAbelian ℂ D
  let _ := IsLocallyFinite.toAbelian ℂ (RevBraided N)
  have := preservesFiniteLimits_of_isSemisimple ℂ (RevBraided.toRev j)
  have := preservesFiniteColimits_of_isSemisimple ℂ (RevBraided.toRev j)
  change FPdim (T.obj ((RevBraided.toRev j).obj ((e.symm i).out)ᘁ, (e.symm i).out)) = _
  rw [hT.FPdim_map_prod, FrobeniusPerron.FPdim_map_obj ℂ ℂ (RevBraided.toRev j),
    show FPdim (((e.symm i).out)ᘁ : D) = FPdim (e.symm i).out from
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (e.symm i).out
        (((e.symm i).out)ᘁ : D), sq]

end Canonical

section Pair

attribute [local instance] matCompletionLinear

/-- A condensable algebra with trivial twist is the algebra of a phase algebra, with the same
local modules. -/
theorem exists_phaseAlgebra {E : Type u} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [BraidedCategory E]
    [RightRigidCategory E] [HasCoequalizers E]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {θ : 𝟭 E ≅ 𝟭 E}
    (hE : IsModular ℂ θ) {A : E} [i : MonObj A] [c : IsCommMonObj A] (hA : IsCondensable ℂ A)
    (hθA : θ.hom.app A = 𝟙 A) [r : RightRigidCategory (LocalMod A)]
    {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θC : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbonEquivalent ℂ θC (LocalMod.twistIso (A := A) hE.1.2.1 hθA)) :
    ∃ F : FrobeniusObj A, letI : MonObj A := F.toMonObj
      ∃ (_ : IsCommMonObj A) (_ : RightRigidCategory (LocalMod A)),
      (letI := F
       letI := twistPivotal θ hE.1.2.1
       Module.finrank ℂ (𝟙_ E ⟶ A) = 1 ∧ IsDeltaSeparableSymmetric A) ∧
      IsRibbonEquivalent ℂ θC (LocalMod.twistIso (A := A) hE.1.2.1 hθA) := by
  have := hE.1.1
  obtain ⟨F, hF, hs, -⟩ := exists_deltaSeparableSymmetric_of_isCondensable hE.1.2 hA hθA
  subst hF
  exact ⟨F, c, r, ⟨hA.2.2, hs⟩, h⟩

variable {Z : Type u} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [RightRigidCategory Z] [IsFusion ℂ Z] {θZ : 𝟭 Z ≅ 𝟭 Z}
  {C : Type u₁} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θC : 𝟭 C ≅ 𝟭 C}
  {D : Type u₂} [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D] {θD : 𝟭 D ≅ 𝟭 D}

set_option maxHeartbeats 1000000 in
-- the product category and its instances are built inside the proof
/-- **Two phase algebras from a trivialisation.**  Centralising ribbon functors `C → Z` and
`Dʳᵉᵛ → Z` whose dimensions multiply to that of a modular category `Z` with a Lagrangian algebra
of trivial twist exhibit `C` and `D` as local modules in one modular category. -/
theorem exists_localModulePair (hZ : IsModular ℂ θZ) (hC : IsModular ℂ θC) (hD : IsModular ℂ θD)
    {L : Z} [MonObj L] (hL : IsCondensable ℂ L) (hθL : θZ.hom.app L = 𝟙 L)
    (hLd : FPdim L ^ 2 = FPdimCat ℂ Z)
    (i : C ⥤ Z) [i.Braided] [i.Additive] [i.Linear ℂ]
    (hi : ∀ x, i.map (θC.hom.app x) = θZ.hom.app (i.obj x))
    (j : D ⥤ RevBraided Z) [j.Braided] [j.Additive] [j.Linear ℂ]
    (hj : ∀ y, j.map (θD.hom.app y) = (RevBraided.twist θZ).hom.app (j.obj y))
    (hij : ∀ x y, Centralize (C := Z) (i.obj x) (j.obj y))
    (hd : FPdimCat ℂ Z = FPdimCat ℂ C * FPdimCat ℂ D) :
    ∃ (E : Type max 1 u u₂) (_ : Category.{0} E) (_ : Preadditive E) (_ : Linear ℂ E)
      (_ : MonoidalCategory E) (_ : MonoidalPreadditive E) (_ : MonoidalLinear ℂ E)
      (_ : BraidedCategory E) (_ : RightRigidCategory E) (_ : HasCoequalizers E)
      (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (θ : 𝟭 E ≅ 𝟭 E) (hE : IsModular ℂ θ)
      (A B : E) (_ : FrobeniusObj A) (_ : FrobeniusObj B) (_ : IsCommMonObj A)
      (_ : IsCommMonObj B) (_ : RightRigidCategory (LocalMod A))
      (_ : RightRigidCategory (LocalMod B)) (hA : θ.hom.app A = 𝟙 A) (hB : θ.hom.app B = 𝟙 B),
      (letI := twistPivotal θ hE.1.2.1
       Module.finrank ℂ (𝟙_ E ⟶ A) = 1 ∧ IsDeltaSeparableSymmetric A ∧
        Module.finrank ℂ (𝟙_ E ⟶ B) = 1 ∧ IsDeltaSeparableSymmetric B) ∧
      IsRibbonEquivalent ℂ θC (LocalMod.twistIso (A := A) hE.1.2.1 hA) ∧
      IsRibbonEquivalent ℂ θD (LocalMod.twistIso (A := B) hE.1.2.1 hB) := by
  let N := RevBraided Z
  let Z' := RevBraided N
  have hM := hasTrivialMugerCenter_of_isModular hZ
  have hM' : HasTrivialMugerCenter Z' :=
    RevBraided.hasTrivialMugerCenter_iff.2 (RevBraided.hasTrivialMugerCenter_iff.2 hM)
  let θZ' : 𝟭 Z' ≅ 𝟭 Z' := RevBraided.twist (RevBraided.twist θZ)
  have hZ' : IsModular ℂ θZ' := isModular_of_hasTrivialMugerCenter
    (RevBraided.isRibbon_twist_iff.2 (RevBraided.isRibbon_twist_iff.2 hZ.1.2)) hM'
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Z')
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Z')
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := N)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := N)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Z'
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  let E := DeligneProduct ℂ Z' D
  let T : Z' × D ⥤ E := DeligneProduct.box ℂ Z' D
  let _ : T.Monoidal := DeligneProduct.boxMonoidal ℂ Z' D
  have hT : IsDeligneProduct ℂ T := DeligneProduct.isDeligneProduct_box ℂ Z' D
  have hb : IsProdBraided T := DeligneProduct.isProdBraided_box ℂ Z' D
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have hEF : IsFusion ℂ E := hT.isFusion
  let _ : RigidCategory E :=
    (letI : RigidCategory Z' := IsMultitensor.rigidCategory ℂ Z'
     letI : RigidCategory D := IsMultitensor.rigidCategory ℂ D
     hT.nonempty_rigidCategory).some
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  have := hT.hasFiniteBiproducts
  have := IsMultitensor.hasCoequalizers (k := ℂ) (C := E)
  have := IsMultitensor.preservesColimits_tensorLeft (k := ℂ) (C := E)
  have := IsMultitensor.preservesColimits_tensorRight (k := ℂ) (C := E)
  obtain ⟨θ, hθ⟩ := exists_prodTwist hT θZ' θD
  have hE : IsModular ℂ θ := isModular_of_isDeligneProduct hZ' hD hT hb hθ
  have hdE : FPdimCat ℂ E = FPdimCat ℂ Z * FPdimCat ℂ D := hT.FPdimCat_eq_mul
  -- the functors
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  let U : Z ⥤ Z' := 𝟭 Z
  let _ : U.Braided := (inferInstance : (𝟭 Z).Braided)
  have : U.Additive := inferInstanceAs (𝟭 Z).Additive
  have : U.Linear ℂ := inferInstanceAs ((𝟭 Z).Linear ℂ)
  let G : Z ⥤ E := U ⋙ fstFunctor T
  have hG : ∀ x, G.map (θZ.hom.app x) = θ.hom.app (G.obj x) := fun x => by
    refine Eq.trans ?_ (hθ (U.obj x) (𝟙_ D)).symm
    exact congrArg T.map (Prod.ext rfl hD.1.2.1.app_unit.symm)
  -- the Lagrangian algebra
  have := hL.1
  have hGu : Function.Bijective (algebraMap ℂ (End (𝟙_ E))) := IsTensor.unit_end
  have : G.Faithful := faithful_of_monoidal ℂ G fun h => by
    have := IsFusion.simple_unit ℂ E
    exact id_nonzero (𝟙_ E) h
  have : G.Full := full_of_hasTrivialMugerCenter ℂ G hM hGu.2
  let B : E := G.obj L
  let _ : MonObj B := inferInstanceAs (MonObj (G.obj L))
  have hB : IsCondensable ℂ B := isCondensable_map L ℂ G hL
  have := hB.1
  have hθB : θ.hom.app B = 𝟙 B := by
    rw [← hG, hθL]
    exact G.map_id L
  have hFB : FPdim B = FPdim L := by
    let _ := IsLocallyFinite.toAbelian ℂ Z
    let _ := IsLocallyFinite.toAbelian ℂ E
    have := preservesFiniteLimits_of_isSemisimple ℂ G
    have := preservesFiniteColimits_of_isSemisimple ℂ G
    exact FrobeniusPerron.FPdim_map_obj ℂ ℂ G L
  -- the canonical algebra
  have : j.Full := full_of_hasTrivialMugerCenter ℂ j (hasTrivialMugerCenter_of_isModular hD)
    (IsTensor.unit_end (k := ℂ) (C := Z)).2
  have : j.Faithful := faithful_of_monoidal ℂ j fun h => by
    have := IsFusion.simple_unit ℂ Z
    exact id_nonzero (𝟙_ Z) h
  let A : E := canonicalAlgebra j (𝟭 D) T
  have hA : IsCondensable ℂ A := canonicalAlgebra.isCondensable j (𝟭 D) T
  have hθA : θ.hom.app A = 𝟙 A := twist_app_canonicalAlgebra j T hT hD.1.2 hj hθ
  have hFA : FPdim A = FPdimCat ℂ D := FPdim_canonicalAlgebra j T hT
  have hcA : ∀ x, Centralize ((i ⋙ G).obj x) A := fun x =>
    Centralize.symm (Centralize.of_isBilimit (biproduct.isBilimit _) fun c =>
      (IsProdBraided.centralize_map_prod hb (hij x _) (centralize_unit_left _)).symm)
  have hcB : ∀ y, Centralize ((sndFunctor T).obj y) B := fun y =>
    IsProdBraided.centralize_map_prod hb (centralize_unit_left _)
      (centralize_unit_left y).symm
  -- assemble
  obtain ⟨rA⟩ := nonempty_rightRigid_localMod hE hA
  obtain ⟨rB⟩ := nonempty_rightRigid_localMod hE hB
  have eA := isRibbonEquivalent_twistIso_of_centralize hC hE hA hθA (i ⋙ G) hcA
    (fun x => by
      change G.map (i.map (θC.hom.app x)) = θ.hom.app (G.obj (i.obj x))
      rw [hi, hG])
    (by rw [hFA, hdE, hd, sq, _root_.mul_assoc])
  have eB := isRibbonEquivalent_twistIso_of_centralize hD hE hB hθB (sndFunctor T) hcB
    (fun y => by
      refine Eq.trans ?_ (hθ (𝟙_ Z') y).symm
      exact congrArg T.map (Prod.ext hZ'.1.2.1.app_unit.symm rfl))
    (by rw [hFB, hLd, hdE, mul_comm])
  obtain ⟨FA, cA, rA', ⟨h1A, hA'⟩, eA'⟩ := exists_phaseAlgebra hE hA hθA eA
  obtain ⟨FB, cB, rB', ⟨h1B, hB'⟩, eB'⟩ := exists_phaseAlgebra hE hB hθB eB
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    θ, hE, A, B, FA, FB, cA, cB, rA', rB', hθA, hθB, ⟨h1A, hA', h1B, hB'⟩, eA', eB'⟩

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

omit [IsFusion ℂ C] [IsFusion ℂ D] in
/-- **Ribbon Witt equivalent categories are local modules in one modular category.**  If the
centre of a spherical fusion category is `C ⊠ Dʳᵉᵛ` as ribbon categories, then `C` and `D` are
the local modules of two phase algebras of one modular category. -/
theorem exists_localModulePair_of_center {S : Type u} [Category.{0} S] [Preadditive S]
    [Linear ℂ S] [MonoidalCategory S] [MonoidalPreadditive S] [MonoidalLinear ℂ S]
    [RigidCategory S] [PivotalCategoryB S] [IsSphericalFusion ℂ S]
    (hC : IsModular ℂ θC) (hD : IsModular ℂ θD)
    (G : C × RevBraided D ⥤ DrinfeldCenter S) [G.Monoidal] (hG : IsDeligneProduct ℂ G)
    (hGb : IsProdBraided G)
    (hGθ : IsProdTwist G θC (RevBraided.twist θD)
      (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality)) :
    ∃ (E : Type max 1 u u₂) (_ : Category.{0} E) (_ : Preadditive E) (_ : Linear ℂ E)
      (_ : MonoidalCategory E) (_ : MonoidalPreadditive E) (_ : MonoidalLinear ℂ E)
      (_ : BraidedCategory E) (_ : RightRigidCategory E) (_ : HasCoequalizers E)
      (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
      (_ : ∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X))
      (θ : 𝟭 E ≅ 𝟭 E) (hE : IsModular ℂ θ)
      (A B : E) (_ : FrobeniusObj A) (_ : FrobeniusObj B) (_ : IsCommMonObj A)
      (_ : IsCommMonObj B) (_ : RightRigidCategory (LocalMod A))
      (_ : RightRigidCategory (LocalMod B)) (hA : θ.hom.app A = 𝟙 A) (hB : θ.hom.app B = 𝟙 B),
      (letI := twistPivotal θ hE.1.2.1
       Module.finrank ℂ (𝟙_ E ⟶ A) = 1 ∧ IsDeltaSeparableSymmetric A ∧
        Module.finrank ℂ (𝟙_ E ⟶ B) = 1 ∧ IsDeltaSeparableSymmetric B) ∧
      IsRibbonEquivalent ℂ θC (LocalMod.twistIso (A := A) hE.1.2.1 hA) ∧
      IsRibbonEquivalent ℂ θD (LocalMod.twistIso (A := B) hE.1.2.1 hB) := by
  have := hC.1.1
  have := hD.1.1
  have hD' : IsModular ℂ (RevBraided.twist θD) := isModular_of_hasTrivialMugerCenter
    (RevBraided.isRibbon_twist_iff.2 hD.1.2)
    (RevBraided.hasTrivialMugerCenter_iff.2 (hasTrivialMugerCenter_of_isModular hD))
  have hZ := isModular_of_isDeligneProduct hC hD' hG hGb hGθ
  have := hZ.1.1
  obtain ⟨L, _, hL, hθL, hLd⟩ := exists_lagrangian_pivotalTwist_eq_id (k := ℂ) (C := S)
  have : Fact (IsProdBraided G) := ⟨hGb⟩
  have := hG.additive_fstFunctor
  have := hG.linear_fstFunctor
  have := hG.additive_sndFunctor
  have := hG.linear_sndFunctor
  let U : D ⥤ RevBraided (RevBraided D) := 𝟭 D
  let _ : U.Braided := (inferInstance : (𝟭 D).Braided)
  have : U.Additive := inferInstanceAs (𝟭 D).Additive
  have : U.Linear ℂ := inferInstanceAs ((𝟭 D).Linear ℂ)
  refine exists_localModulePair hZ hC hD hL hθL hLd (fstFunctor G) (fun x => ?_)
    (U ⋙ RevBraided.map (sndFunctor G)) (fun y => ?_) (fun x y => ?_) ?_
  · refine Eq.trans ?_ (hGθ x (𝟙_ (RevBraided D))).symm
    exact congrArg G.map (Prod.ext rfl hD'.1.2.1.app_unit.symm)
  · have h : G.map (Prod.mkHom (𝟙 (𝟙_ C)) ((RevBraided.twist θD).inv.app (U.obj y))) =
        (pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality).inv.app
          (G.obj (𝟙_ C, U.obj y)) := by
      let θZ := pivotalTwist (DrinfeldCenter S) pivotalIso pivotalIso_naturality
      let e := G.mapIso (Iso.prod (θC.app (𝟙_ C)) ((RevBraided.twist θD).app (U.obj y)))
      have he : θZ.app (G.obj (𝟙_ C, U.obj y)) = e := Iso.ext (hGθ (𝟙_ C) (U.obj y))
      refine Eq.trans ?_ (congrArg Iso.inv he).symm
      refine congrArg G.map (Prod.ext ?_ rfl)
      have h1 := θC.hom_inv_id_app (𝟙_ C)
      rw [hC.1.2.1.app_unit] at h1
      exact h1.symm.trans (Category.id_comp _)
    exact h
  · exact IsProdBraided.centralize_map_prod hGb (centralize_unit_left x).symm
      (centralize_unit_left _)
  · exact hG.FPdimCat_eq_mul

end Pair

end DefectTQFT.Walls
