/-
Torsor algebras and torsors on affine schemes.
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Gluing
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra

/-!
# Torsor algebras are torsors on affine schemes

For a finitely presented Hopf algebra `H` a torsor algebra over `B` is a torsor on `Spec B` under
`Spec H`, every torsor on `Spec B` is of this form, and maps of torsor algebras over `φ : B → B'`
are the same as equivariant maps of torsors over `Spec φ`.

## Main definitions

* `HopfAlgebra.AffineTorsor.torsor`: the torsor of a torsor algebra.

## Main results

* `HopfAlgebra.AffineTorsor.exists_torsor_iso`: every torsor comes from an algebra.
* `HopfAlgebra.AffineTorsor.Hom.isBaseChange`,
  `HopfAlgebra.AffineTorsor.existsUnique_hom`: maps of algebras and of torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k H A A' : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing A'] [Algebra k A'] {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)
  {ρ' : RightComodule k H A'} (hρ' : ρ'.IsAlgebraCoaction)

/-- A map of comodule algebras intertwines the coaction with that of the source exactly when the
map of spectra intertwines the actions. -/
theorem isEquivariant_iff_specAct (f : A →ₐ[k] A') :
    ρ.IsEquivariant ρ' f.toLinearMap ↔
      specAct hρ' ≫ algHomEquivSpec f =
        lift (fst _ _ ≫ algHomEquivSpec f) (snd _ _) ≫ specAct hρ := by
  have h : specAct hρ' ≫ algHomEquivSpec f =
      lift (fst _ _ ≫ algHomEquivSpec f) (snd _ _) ≫ specAct hρ ↔
      hρ'.algHom.comp f = hρ.act
        ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H).comp f)
        (toConv Algebra.TensorProduct.includeRight) := by
    rw [← cancel_epi (specTensorIso A' H).hom, specAct, Category.assoc, Iso.hom_inv_id_assoc,
      ← algHomEquivSpec_comp, comp_lift_assoc, specTensorIso_hom_fst_assoc, specTensorIso_hom_snd,
      ← algHomEquivSpec_comp]
    have e := lift_specAct hρ ((Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H).comp f)
      (toConv Algebra.TensorProduct.includeRight)
    exact ⟨fun he ↦ algHomEquivSpec.injective (he.trans e),
      fun he ↦ (congrArg _ he).trans e.symm⟩
  rw [h]
  refine ⟨fun hf ↦ ?_, fun hf ↦ LinearMap.ext fun a ↦ Eq.trans ?_ (DFunLike.congr_fun hf a).symm⟩
  · rw [← hρ.act_comp_of_isEquivariant hρ' hf, ← RightComodule.IsAlgebraCoaction.algHom_eq_act]
  · rw [RightComodule.IsAlgebraCoaction.act_apply]
    show f.toLinearMap.rTensor H (ρ.coact a) = _
    induction ρ.coact a using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp
    | add u v hu hv => simp only [map_add, hu, hv]

end AlgebraicGeometry.SchemeTorsor

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The torsor on `Spec B` of a torsor algebra. -/
def torsor (T : AffineTorsor k H B) :
    SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of B)).asOver (Spec (.of k))) :=
  haveI := T.isTorsor.finitePresentation
  SchemeTorsor.ofAlgebra T.isAlgebraCoaction T.isTorsor

/-- Every torsor on an affine scheme is the torsor of an algebra. -/
theorem exists_torsor_iso (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of B)).asOver (Spec (.of k)))) :
    ∃ T : AffineTorsor k H B, Nonempty (T.torsor ≅ P) := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, he⟩ := SchemeTorsor.exists_isModel P
  let T : AffineTorsor k H B :=
    { A := A, coaction := ρ, isAlgebraCoaction := hρ, isTorsor := he.isTorsor }
  have := he.isTorsor.finitePresentation
  exact ⟨T, ⟨(SchemeTorsor.isModel_ofAlgebra hρ he.isTorsor).isoOfEquivariant he AlgEquiv.refl
    (fun _ ↦ rfl) ((LinearMap.ext fun x ↦ by simp))⟩⟩

variable {φ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- The map of torsors of a map of torsor algebras. -/
def Hom.specMap (f : Hom φ T T') : T'.torsor.tot ⟶ T.torsor.tot :=
  algHomEquivSpec f.toAlgHom

/-- A map of torsor algebras is determined by the map of torsors. -/
theorem Hom.specMap_injective : Function.Injective (Hom.specMap : Hom φ T T' → _) :=
  fun _ _ h ↦ Hom.ext (algHomEquivSpec.injective h)

/-- A square of maps of torsor algebras commutes when that of the torsors does. -/
theorem Hom.specMap_comm_iff {B₁ B₂ : Type u} [CommRing B₁] [Algebra k B₁] [CommRing B₂]
    [Algebra k B₂] {T₁ : AffineTorsor k H B₁} {T₂ : AffineTorsor k H B₂} {φ₁ : B →ₐ[k] B₁}
    {ψ₁ : B₁ →ₐ[k] B'} {φ₂ : B →ₐ[k] B₂} {ψ₂ : B₂ →ₐ[k] B'} (f₁ : Hom φ₁ T T₁)
    (g₁ : Hom ψ₁ T₁ T') (f₂ : Hom φ₂ T T₂) (g₂ : Hom ψ₂ T₂ T') :
    g₁.toAlgHom.comp f₁.toAlgHom = g₂.toAlgHom.comp f₂.toAlgHom ↔
      g₁.specMap ≫ f₁.specMap = g₂.specMap ≫ f₂.specMap :=
  ⟨fun h ↦ ((algHomEquivSpec_comp _ _).symm.trans (congrArg _ h)).trans (algHomEquivSpec_comp _ _),
    fun h ↦ algHomEquivSpec.injective
      (((algHomEquivSpec_comp _ _).trans h).trans (algHomEquivSpec_comp _ _).symm)⟩

/-- A map of torsor algebras is a base change of torsors. -/
theorem Hom.isBaseChange (f : Hom φ T T') :
    IsBaseChange T'.torsor T.torsor (algHomEquivSpec φ) f.specMap := by
  have hw : algHomEquivSpec f.toAlgHom ≫ algHomEquivSpec (IsScalarTower.toAlgHom k B T) =
      algHomEquivSpec (IsScalarTower.toAlgHom k B' T') ≫ algHomEquivSpec φ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg _ (AlgHom.ext f.map_algebraMap)
  have ha := (SchemeTorsor.isEquivariant_iff_specAct T.isAlgebraCoaction T'.isAlgebraCoaction
    f.toAlgHom).1 f.isEquivariant
  exact ⟨SchemeTorsor.isPullback_of_equivariant (P := T.torsor) (Q := T'.torsor) _ hw ha, ha⟩

/-- An equivariant map of torsors over a map of affine bases comes from a unique map of algebras. -/
theorem existsUnique_hom (q : T'.torsor.tot ⟶ T.torsor.tot)
    (hw : q ≫ T.torsor.proj = T'.torsor.proj ≫ algHomEquivSpec φ)
    (ha : T'.torsor.act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ T.torsor.act) :
    ∃! f : Hom φ T T', f.specMap = q := by
  obtain ⟨g, rfl⟩ : ∃ g : T →ₐ[k] T', algHomEquivSpec g = q :=
    ⟨algHomEquivSpec.symm q, Equiv.apply_symm_apply _ _⟩
  have hmap : g.comp (IsScalarTower.toAlgHom k B T) =
      (IsScalarTower.toAlgHom k B' T').comp φ := by
    refine algHomEquivSpec.injective ?_
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp]
    exact hw
  exact ⟨⟨g,
      (SchemeTorsor.isEquivariant_iff_specAct T.isAlgebraCoaction T'.isAlgebraCoaction g).2 ha,
      DFunLike.congr_fun hmap⟩,
    rfl, fun f hf ↦ Hom.ext (algHomEquivSpec.injective hf)⟩

end HopfAlgebra.AffineTorsor
