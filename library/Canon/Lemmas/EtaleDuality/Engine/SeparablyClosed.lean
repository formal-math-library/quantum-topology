import Canon.Lemmas.Algebra.Homology.DerivedCategory.SplitClassification
import Canon.Lemmas.ComplementaryLemmas.EtalePoint.LocalSite
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.EtaleDuality.Engine.Criterion
import Canon.Lemmas.EtaleDuality.Noetherian.VanishingLocus

/-!
# Étale sheaves on a separably closed point

The étale sheaves of modules on the spectrum of a separably closed field are the constant sheaves.
So all sheaves of vector spaces there are injective, and every one is a retract of a coproduct of
copies of any nonzero one.

## Main results

* `EtaleDuality.isEquivalence_constantSheaf`: étale sheaves on the point are modules.
* `EtaleDuality.injective_of_isSepClosed`: they are injective over a field.
* `EtaleDuality.exists_retract_sigma_of_isSepClosed`: retracts of coproducts of copies of a sheaf.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme GrothendieckTopology

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

instance : (Spec (.of Ω)).smallEtaleTopology.IsLocalSite :=
  ComplementaryLemmas.EtalePoint.isLocalSite (Iso.refl _)

section Ring

variable {R : Type u} [Ring R]

/-- Global sections detect isomorphisms of étale sheaves on a separably closed point. -/
instance : (Sheaf.Γ (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)).ReflectsIsomorphisms where
  reflects {F G} φ h := by
    let T : (Spec (.of Ω)).Etale := Etale.mk (𝟙 _)
    have hφ : IsIso (φ.hom.app (op T)) := (NatIso.isIso_map_iff
      (Sheaf.ΓNatIsoSheafSections _ _ (ComplementaryLemmas.EtalePoint.isTerminal _)) φ).1 h
    have hT' (U : (Spec (.of Ω)).Etale) (u : U.left) : ∃ l : T ⟶ U, u ∈ Set.range l.left := by
      obtain ⟨l, hl, rfl⟩ := exists_fac_of_etale_of_isSepClosed U.hom (𝟙 _) u
        (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)
      exact ⟨MorphismProperty.Over.homMk l hl, (default : Spec (.of Ω)), rfl⟩
    have : Mono φ := Preadditive.mono_of_cancel_zero _ fun {K} g hg ↦
      Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦
        eq_zero_of_forall_mem fun u ↦ by
          obtain ⟨l, hl⟩ := hT' _ u
          refine ⟨T, l, ?_, hl⟩
          have : Mono (φ.hom.app (op T)) := inferInstance
          refine (ModuleCat.mono_iff_injective _).1 this ?_
          rw [NatTrans.naturality_apply, map_zero]
          exact (congrArg _ congr(($hg).hom.app U t)).trans (map_zero _))))
    have : Epi φ := (Sheaf.isLocallySurjective_iff_epi' _ φ).1 ⟨fun {U} s ↦
      (ComplementaryLemmas.mem_smallEtaleTopology_iff _).2 fun u ↦ by
        obtain ⟨l, hl⟩ := hT' _ u
        have : Epi (φ.hom.app (op T)) := inferInstance
        exact ⟨T, l, (ModuleCat.epi_iff_surjective _).1 this _, hl⟩⟩
    exact isIso_of_mono_of_epi φ

variable (Ω R) in
/-- The étale sheaves of modules on a separably closed point are the constant sheaves. -/
instance isEquivalence_constantSheaf :
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)).IsEquivalence where
  essSurj.mem_essImage F := by
    let adj := constantSheafΓAdj (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} R)
    have h := adj.right_triangle_components F
    have : IsIso (adj.unit.app ((Sheaf.Γ _ _).obj F) ≫ (Sheaf.Γ _ _).map (adj.counit.app F)) :=
      h ▸ inferInstance
    have : IsIso ((Sheaf.Γ _ _).map (adj.counit.app F)) :=
      .of_isIso_comp_left (adj.unit.app ((Sheaf.Γ _ _).obj F)) _
    have := isIso_of_reflects_iso (adj.counit.app F) (Sheaf.Γ _ _)
    exact ⟨_, ⟨asIso (adj.counit.app F)⟩⟩

/-- Global sections identify the étale sheaves on a separably closed point with the modules. -/
instance : (ComplementaryLemmas.EtalePoint.sections (Spec (.of Ω)) R).IsEquivalence :=
  have := (constantSheafΓAdj (Spec (.of Ω)).smallEtaleTopology
    (ModuleCat.{u} R)).isEquivalence_right_of_isEquivalence_left
  Functor.isEquivalence_of_iso
    (Sheaf.ΓNatIsoSheafSections _ _ (ComplementaryLemmas.EtalePoint.isTerminal _))

end Ring

variable {κ : Type u} [Field κ]

/-- On a separably closed point all étale sheaves of vector spaces are injective. -/
instance injective_of_isSepClosed (F : EtaleSheaf κ (Spec (.of Ω))) : Injective F :=
  have := ModuleCat.splitMonoCategory.{u} κ
  have := splitMonoCategory_of_fullyFaithful
    (constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} κ)).inv
  injective_of_splitMonoCategory F

/-- A vector space is a retract of a coproduct of copies of any nonzero vector space. -/
theorem exists_retract_sigma_moduleCat (V W : ModuleCat.{u} κ) [Nontrivial V] :
    ∃ J : Type u, Nonempty (Retract W (∐ fun _ : J ↦ V)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one κ hv
  let b := Module.Free.chooseBasis κ W
  let r : (∐ fun _ ↦ V) ⟶ W := Sigma.desc fun j ↦ ModuleCat.ofHom (f.smulRight (b j))
  have hr (j) : r (Sigma.ι (fun _ ↦ V) j v) = b j := by
    have : Sigma.ι (fun _ ↦ V) j ≫ r = ModuleCat.ofHom (f.smulRight (b j)) := Sigma.ι_desc _ _
    rw [← ModuleCat.comp_apply, this]
    simp [hf]
  exact ⟨_, ⟨ModuleCat.ofHom (b.constr κ fun j ↦ Sigma.ι (fun _ ↦ V) j v), r,
    ModuleCat.hom_ext (b.ext fun j ↦ by simpa using hr j)⟩⟩

/-- On a separably closed point every étale sheaf is a retract of a coproduct of copies of any
nonzero sheaf. -/
theorem exists_retract_sigma_of_isSepClosed {M : EtaleSheaf κ (Spec (.of Ω))} (hM : ¬ IsZero M)
    (F : EtaleSheaf κ (Spec (.of Ω))) : ∃ J : Type u, Nonempty (Retract F (∐ fun _ : J ↦ M)) := by
  let C := constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} κ)
  have : Nontrivial (C.objPreimage M) := not_subsingleton_iff_nontrivial.1 fun _ ↦
    hM ((C.map_isZero (ModuleCat.isZero_of_subsingleton _)).of_iso (C.objObjPreimageIso M).symm)
  obtain ⟨J, ⟨r⟩⟩ := exists_retract_sigma_moduleCat (C.objPreimage M) (C.objPreimage F)
  exact ⟨J, ⟨(Retract.ofIso (C.objObjPreimageIso F).symm).trans ((r.map C).trans (Retract.ofIso
    (PreservesCoproduct.iso C _ ≪≫ Sigma.mapIso fun _ ↦ C.objObjPreimageIso M)))⟩⟩

end EtaleDuality
