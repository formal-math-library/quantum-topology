/-
The torsor of a comodule algebra.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra

/-!
# The torsor of a torsor algebra

A comodule algebra that is a finitely presented torsor over `S` gives a torsor on `Spec S`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ofAlgebra`: the torsor.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isModel_ofAlgebra`: the algebra is its model.
* `AlgebraicGeometry.SchemeTorsor.IsModel.isoOfEquivariant`: equivariant isomorphisms of models
  are isomorphisms of torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)

/-- The action morphism of a comodule algebra. -/
def specAct : (Spec (.of A)).asOver (Spec (.of k)) ⊗ (Spec (.of H)).asOver (Spec (.of k)) ⟶
    (Spec (.of A)).asOver (Spec (.of k)) :=
  (specTensorIso A H).inv ≫ algHomEquivSpec hρ.algHom

omit [Algebra S A] [IsScalarTower k S A] in
/-- The action of a comodule algebra on affine points. -/
theorem lift_specAct {T : Type u} [CommRing T] [Algebra k T] (x : A →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) :
    lift (algHomEquivSpec x) (algHomEquivSpec g.ofConv) ≫ specAct hρ =
      algHomEquivSpec (hρ.act x g) := by
  rw [specAct, ← algHomEquivSpec_lift_comp_specTensorIso, Category.assoc, Iso.hom_inv_id_assoc,
    ← algHomEquivSpec_comp]
  rfl

omit [Algebra S A] [IsScalarTower k S A] in
/-- The unit law on all points. -/
theorem specAct_one {T : Over (Spec (.of k))} (x : T ⟶ (Spec (.of A)).asOver (Spec (.of k))) :
    lift x 1 ≫ specAct hρ = x := by
  have h : lift (𝟙 _) 1 ≫ specAct hρ = 𝟙 ((Spec (.of A)).asOver (Spec (.of k))) := by
    rw [← algHomEquivSpec_id, ← algHomEquivSpec_one, lift_specAct, hρ.act_one]
  calc lift x 1 ≫ specAct hρ = x ≫ lift (𝟙 _) 1 ≫ specAct hρ := by
        rw [comp_lift_assoc, Category.comp_id, MonObj.comp_one]
    _ = x := by rw [h, Category.comp_id]

omit [Algebra S A] [IsScalarTower k S A] in
/-- Associativity on all points. -/
theorem specAct_mul {T : Over (Spec (.of k))} (x : T ⟶ (Spec (.of A)).asOver (Spec (.of k)))
    (g h : T ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    lift x (g * h) ≫ specAct hρ = lift (lift x g ≫ specAct hρ) h ≫ specAct hρ := by
  let i : (A ⊗[k] H) →ₐ[k] (A ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeLeft
  let x₀ : A →ₐ[k] (A ⊗[k] H) ⊗[k] H := i.comp Algebra.TensorProduct.includeLeft
  let g₀ : WithConv (H →ₐ[k] (A ⊗[k] H) ⊗[k] H) :=
    toConv (i.comp Algebra.TensorProduct.includeRight)
  let h₀ : WithConv (H →ₐ[k] (A ⊗[k] H) ⊗[k] H) := toConv Algebra.TensorProduct.includeRight
  let w := lift (lift x g ≫ (specTensorIso A H).inv) h ≫ (specTensorIso (A ⊗[k] H) H).inv
  have hw₁ : w ≫ algHomEquivSpec i = lift x g ≫ (specTensorIso A H).inv := by
    simp [w, i]
  have hx : w ≫ algHomEquivSpec x₀ = x := by
    rw [algHomEquivSpec_comp, ← Category.assoc, hw₁]
    simp
  have hg : w ≫ algHomEquivSpec g₀.ofConv = g := by
    rw [show g₀.ofConv = i.comp Algebra.TensorProduct.includeRight from rfl, algHomEquivSpec_comp,
      ← Category.assoc, hw₁]
    simp
  have hh : w ≫ algHomEquivSpec h₀.ofConv = h := by
    rw [show h₀.ofConv = Algebra.TensorProduct.includeRight from rfl]
    simp [w]
  have key : lift (algHomEquivSpec x₀) (algHomEquivSpec g₀.ofConv * algHomEquivSpec h₀.ofConv) ≫
      specAct hρ = lift (lift (algHomEquivSpec x₀) (algHomEquivSpec g₀.ofConv) ≫ specAct hρ)
        (algHomEquivSpec h₀.ofConv) ≫ specAct hρ := by
    rw [← algHomEquivSpec_mul, lift_specAct, lift_specAct, lift_specAct, hρ.act_act]
  have key' := congrArg (w ≫ ·) key
  simp only [comp_lift_assoc, MonObj.comp_mul, hx, hg, hh] at key'
  exact key'

/-- The action of the group on the spectrum of a comodule algebra. -/
def specAction : GrpObj.RightAction ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of A)).asOver (Spec (.of k))) :=
  .ofPoints (specAct hρ) (specAct_one hρ) (specAct_mul hρ)

/-- The action preserves the map to the base. -/
theorem specAct_proj (hinv : ρ.IsInvariantOver S) :
    specAct hρ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S A) =
      fst _ _ ≫ algHomEquivSpec (IsScalarTower.toAlgHom k S A) := by
  rw [← cancel_epi (specTensorIso A H).hom, specAct, Category.assoc, Iso.hom_inv_id_assoc,
    specTensorIso_hom_fst_assoc, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  congr 1
  exact AlgHom.ext fun s ↦ RightComodule.mem_invariants.mp (hinv s)

/-- The spectrum of the shear map exhibits the fibred square. -/
theorem isPullback_specAct (h : hρ.IsTorsor S) :
    IsPullback (specAct hρ) (fst _ _) (algHomEquivSpec (IsScalarTower.toAlgHom k S A))
      (algHomEquivSpec (IsScalarTower.toAlgHom k S A)) := by
  let σ := AlgEquiv.ofBijective _ h.bijective_relShear
  let φ : CommRingCat.of (A ⊗[S] A) ≅ CommRingCat.of (A ⊗[k] H) :=
    σ.toRingEquiv.toCommRingCatIso
  have hpush := CommRingCat.isPushout_tensorProduct S A A
  have hsq := isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  have hφl : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[S] A) ≫
      φ.hom = CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).toRingHom := by
    ext a
    exact (hρ.relShear_tmul h.isInvariantOver a 1).trans
      (by rw [hρ.coact_one, mul_one]; rfl)
  have hφr : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := S) (A := A) (B := A)).toRingHom ≫ φ.hom =
        CommRingCat.ofHom hρ.algHom.toRingHom := by
    ext a
    exact (hρ.relShear_tmul h.isInvariantOver 1 a).trans
      (by rw [← Algebra.TensorProduct.one_def, one_mul]; rfl)
  refine IsPullback.of_map (Over.forget _) (by rw [specAct_proj hρ h.isInvariantOver]) ?_
  let iT : Spec (.of (A ⊗[k] H)) ≅
      ((Spec (.of A)).asOver (Spec (.of k)) ⊗ (Spec (.of H)).asOver (Spec (.of k))).left :=
    (Over.forget _).mapIso (specTensorIso A H)
  refine hsq.flip.of_iso ((Scheme.Spec.mapIso φ.op).symm ≪≫ iT) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ?_ ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ (congrArg ((Scheme.Spec.mapIso φ.op).symm.hom ≫ ·)
      (show Spec.map (CommRingCat.ofHom hρ.algHom.toRingHom) = iT.hom ≫ (specAct hρ).left from
        (congrArg (·.left) (show algHomEquivSpec hρ.algHom = (specTensorIso A H).hom ≫ specAct hρ
          by simp [specAct]))))
    rw [← hφr, Spec.map_comp]
    exact ((Scheme.Spec.mapIso φ.op).inv_hom_id_assoc _).symm
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ (congrArg ((Scheme.Spec.mapIso φ.op).symm.hom ≫ ·)
      (show Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
          A →ₐ[k] A ⊗[k] H).toRingHom) = iT.hom ≫ (fst ((Spec (.of A)).asOver (Spec (.of k)))
            ((Spec (.of H)).asOver (Spec (.of k)))).left from
        (congrArg (·.left) (specTensorIso_hom_fst (k := k) (A := A) (B := H)).symm)))
    rw [← hφl, Spec.map_comp]
    exact ((Scheme.Spec.mapIso φ.op).inv_hom_id_assoc _).symm

/-- The torsor on `Spec S` of a finitely presented torsor algebra. -/
def ofAlgebra (h : hρ.IsTorsor S) [Algebra.FinitePresentation S A] :
    SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k))) :=
  { tot := (Spec (.of A)).asOver (Spec (.of k))
    action := specAction hρ
    proj := algHomEquivSpec (IsScalarTower.toAlgHom k S A)
    act_proj := specAct_proj hρ h.isInvariantOver
    isPullback := isPullback_specAct hρ h
    flat := ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
      (IsScalarTower.toAlgHom k S A).toRingHom)).mpr
        (RingHom.faithfullyFlat_algebraMap_iff.mpr h.faithfullyFlat)).1
    surjective := ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
      (IsScalarTower.toAlgHom k S A).toRingHom)).mpr
        (RingHom.faithfullyFlat_algebraMap_iff.mpr h.faithfullyFlat)).2
    locallyOfFinitePresentation :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance) }

/-- The algebra is the model of its torsor. -/
theorem isModel_ofAlgebra (h : hρ.IsTorsor S) [Algebra.FinitePresentation S A] :
    IsModel (ofAlgebra hρ h) hρ (Iso.refl _) where
  isTorsor := h
  inv_proj := Category.id_comp _
  act_eq := by
    show _ ≫ lift (fst _ _ ≫ 𝟙 _) (snd _ _) ≫ specAct hρ = _ ≫ 𝟙 _
    simp [specAct]

namespace IsModel

variable {hρ} {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra S A'] [IsScalarTower k S A']
  {ρ' : RightComodule k H A'} {hρ' : ρ'.IsAlgebraCoaction}
  {P Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of S)).asOver (Spec (.of k)))}
  {e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))}
  {e' : Q.tot ≅ (Spec (.of A')).asOver (Spec (.of k))}

/-- An equivariant algebra map commutes with the actions. -/
theorem act_comp_algHomEquivSpec (h : IsModel P hρ e) (h' : IsModel Q hρ' e') (f : A' →ₐ[k] A)
    (hf : ρ'.IsEquivariant ρ f.toLinearMap) :
    P.act ≫ e.hom ≫ algHomEquivSpec f ≫ e'.inv =
      lift (fst _ _ ≫ e.hom ≫ algHomEquivSpec f ≫ e'.inv) (snd _ _) ≫ Q.act := by
  have : IsIso (lift (fst ((Spec (.of A)).asOver (Spec (.of k)))
      ((Spec (.of H)).asOver (Spec (.of k))) ≫ e.inv) (snd _ _)) :=
    ⟨lift (fst _ _ ≫ e.hom) (snd _ _),
      by apply CartesianMonoidalCategory.hom_ext <;> simp,
      by apply CartesianMonoidalCategory.hom_ext <;> simp⟩
  rw [← cancel_epi ((specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _))]
  rw [← Category.assoc _ P.act, Category.assoc (specTensorIso A H).hom
    (lift (fst _ _ ≫ e.inv) (snd _ _)) P.act, h.act_eq]
  simp only [Category.assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
    specTensorIso_hom_fst_assoc, Iso.inv_hom_id_assoc, specTensorIso_hom_snd]
  rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
  refine Eq.trans ?_ (h'.lift_act
    ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).comp f)
    (toConv Algebra.TensorProduct.includeRight)).symm
  rw [← hρ'.act_comp_of_isEquivariant hρ hf, ← RightComodule.IsAlgebraCoaction.algHom_eq_act]

/-- An isomorphism of algebras as one of spectra. -/
def specIsoOfAlgEquiv (f : A' ≃ₐ[k] A) :
    (Spec (.of A)).asOver (Spec (.of k)) ≅ (Spec (.of A')).asOver (Spec (.of k)) where
  hom := algHomEquivSpec f.toAlgHom
  inv := algHomEquivSpec f.symm.toAlgHom
  hom_inv_id := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    congr 1
    ext a
    exact f.apply_symm_apply a
  inv_hom_id := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    congr 1
    ext a
    exact f.symm_apply_apply a

/-- An equivariant isomorphism of models over the base is an isomorphism of torsors. -/
def isoOfEquivariant (h : IsModel P hρ e) (h' : IsModel Q hρ' e') (f : A' ≃ₐ[k] A)
    (hS : ∀ s : S, f (algebraMap S A' s) = algebraMap S A s)
    (hf : ρ'.IsEquivariant ρ f.toAlgHom.toLinearMap) : P ≅ Q :=
  isoMk (e ≪≫ specIsoOfAlgEquiv f ≪≫ e'.symm)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, specIsoOfAlgEquiv]
      rw [h'.inv_proj, ← algHomEquivSpec_comp, show f.toAlgHom.comp (IsScalarTower.toAlgHom k S A') =
        IsScalarTower.toAlgHom k S A from AlgHom.ext hS, ← h.inv_proj, Iso.hom_inv_id_assoc])
    (h.act_comp_algHomEquivSpec h' f.toAlgHom hf)

end IsModel

end AlgebraicGeometry.SchemeTorsor
