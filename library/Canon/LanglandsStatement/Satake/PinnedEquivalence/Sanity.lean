import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.Comodule.GradedEquivalence.Monoidal
import Canon.Lemmas.LanglandsStatement.Satake.PinnedEquivalenceExamples
import Canon.Lemmas.TensorCat.Functor

/-!
# Tests for pinned equivalences

* Example: the finite-dimensional graded vector spaces, with their parts and the operator that
  multiplies degree `l` by `f l`, for the torus with these degrees as characters and the tangent
  vector `f`; none for the zero operator and a non-zero `f`.
* Example: for any affine group, torus and element `e`, the identity of the category of
  representations is a pinned equivalence for the weight spaces and the action of `e`.
* Non-examples: it is none for the zero subspaces, none for minus the identity, and, for the
  multiplicative group, none for the zero endomorphism with the standard tangent vector and none
  given by the forgetful functor, which is no equivalence.
* A pinned equivalence gives the trivial representation the one weight zero and makes the
  endomorphism vanish on it.
-/

noncomputable section

namespace LanglandsStatement.PinnedEquivalenceSanity

open CategoryTheory MonoidalCategory

universe u v w z x

section General

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A] {Λ : Type x}
  [AddCommMonoid Λ] (φ : A →ₐc[k] AddMonoidAlgebra k Λ)

/-- Example: the identity of the representations, with the weight spaces and the action of `e`. -/
theorem isPinnedEquivalence_id (e : HopfAlgebra.PointDerivation k A) :
    IsPinnedEquivalence (FDComod.forgetModule (k := k) (A := A))
      (fun V l => FDComod.weightSpace φ V l) (FDComod.differentialMap e) φ e
      (𝟭 (FDComod k A)) (Functor.leftUnitor FDComod.forgetModule) where
  isEquivalence := inferInstance
  additive := inferInstance
  linear := inferInstance
  isMonoidal := inferInstance
  map_weight V l := Submodule.map_id _
  map_endomorphism V := rfl

/-- Non-example: the weight spaces cannot be replaced by zero. -/
theorem not_isPinnedEquivalence_bot (e : HopfAlgebra.PointDerivation k A) :
    ¬ IsPinnedEquivalence (FDComod.forgetModule (k := k) (A := A))
      (fun _ (_ : Λ) => ⊥) (FDComod.differentialMap e) φ e
      (𝟭 (FDComod k A)) (Functor.leftUnitor FDComod.forgetModule) := by
  intro h
  have h0 := h.map_weight (FDComod.unitObj k A) 0
  rw [Submodule.map_bot] at h0
  have h1 : (1 : k) ∈ FDComod.weightSpace φ (FDComod.unitObj k A) 0 := by
    rw [FDComod.mem_weightSpace]
    show φ.toCoalgHom.toLinearMap.lTensor k ((1 : k) ⊗ₜ[k] (1 : A)) =
      (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single 0 1
    rw [LinearMap.lTensor_tmul]
    exact congrArg ((1 : k) ⊗ₜ[k] ·) ((map_one φ).trans AddMonoidAlgebra.one_def)
  rw [← h0] at h1
  exact (one_ne_zero (α := k)) ((Submodule.mem_bot _).1 h1)

end General

section Properties

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A] {Λ : Type x}
  [AddCommMonoid Λ] {φ : A →ₐc[k] AddMonoidAlgebra k Λ} {e : HopfAlgebra.PointDerivation k A}
  {C : Type w} [Category.{z} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear k C] {ω : C ⥤ ModuleCat.{u} k} [ω.Monoidal] {W : ∀ Y : C, Λ → Submodule k (ω.obj Y)}
  {c : ω ⟶ ω} {S : FDComod k A ⥤ C} [S.Braided] {β : S ⋙ ω ≅ FDComod.forgetModule}

/-- The trivial representation has weight zero only. -/
theorem part_unit_eq_top (h : IsPinnedEquivalence ω W c φ e S β) :
    W (S.obj (FDComod.unitObj k A)) 0 = ⊤ := by
  have h0 := h.map_weight (FDComod.unitObj k A) 0
  have ht : FDComod.weightSpace φ (FDComod.unitObj k A) 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [FDComod.mem_weightSpace]
    show φ.toCoalgHom.toLinearMap.lTensor k (v ⊗ₜ[k] (1 : A)) =
      v ⊗ₜ[k] AddMonoidAlgebra.single 0 1
    rw [LinearMap.lTensor_tmul]
    exact congrArg (v ⊗ₜ[k] ·) ((map_one φ).trans AddMonoidAlgebra.one_def)
  rw [ht] at h0
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := h0.ge (Submodule.mem_top (x := (β.hom.app _).hom x))
  have : y = x := (β.app (FDComod.unitObj k A)).toLinearEquiv.injective hyx
  exact this ▸ hy

/-- The endomorphism vanishes on the trivial representation. -/
theorem app_unit_eq_zero (h : IsPinnedEquivalence ω W c φ e S β) :
    c.app (S.obj (FDComod.unitObj k A)) = 0 := by
  refine (cancel_mono (β.hom.app (FDComod.unitObj k A))).1 ?_
  rw [h.map_endomorphism, Limits.zero_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact LinearMap.congr_fun (AffineGroup.infinitesimalAction_unitObj
    (HopfAlgebra.PointDerivation.toLieAlgebra e)) _

end Properties

/-- Non-example: the standard tangent vector of the multiplicative group does not act as zero. -/
theorem not_isPinnedEquivalence_zero (k : Type u) [Field k] :
    ¬ IsPinnedEquivalence (FDComod.forgetModule (k := k) (A := AddMonoidAlgebra k ℤ))
      (fun V l => FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k ℤ)) V l) 0
      (BialgHom.id k (AddMonoidAlgebra k ℤ)) (HopfAlgebra.unitTangent k)
      (𝟭 (FDComod k (AddMonoidAlgebra k ℤ))) (Functor.leftUnitor FDComod.forgetModule) := by
  intro h
  have h0 := h.map_endomorphism (FDComod.standardLine k)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) (1 : k)
  exact zero_ne_one (α := k)
    (h1.trans (HopfAlgebra.differential_standardLine_unitTangent k (1 : k)))

/-- Non-example: minus the identity is not monoidal. -/
theorem not_isPinnedEquivalence_neg :
    ¬ IsPinnedEquivalence (FDComod.forgetModule (k := ℚ) (A := AddMonoidAlgebra ℚ ℤ))
      (fun V l => FDComod.weightSpace (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) V l)
      (FDComod.differentialMap (HopfAlgebra.unitTangent ℚ))
      (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) (HopfAlgebra.unitTangent ℚ)
      (𝟭 (FDComod ℚ (AddMonoidAlgebra ℚ ℤ)))
      (Functor.leftUnitor FDComod.forgetModule ≪≫ FDComod.negForget) := by
  intro h
  have h1 : (-1 : ℚ) = 1 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.isMonoidal.unit) (1 : ℚ)
  norm_num at h1

/-- Non-example: the forgetful functor to vector spaces is no equivalence. -/
theorem not_isPinnedEquivalence_forget :
    ¬ IsPinnedEquivalence (𝟭 (ModuleCat.{0} ℚ)) (fun _ (_ : PUnit.{1}) => ⊤) 0
      (FDComod.trivialTorus ℚ (AddMonoidAlgebra ℚ ℤ)) 0
      (FDComod.forgetModule (k := ℚ) (A := AddMonoidAlgebra ℚ ℤ))
      (Functor.rightUnitor _) := by
  intro h
  have := h.isEquivalence
  obtain ⟨f, hf⟩ := (FDComod.forgetModule (k := ℚ) (A := AddMonoidAlgebra ℚ ℤ)).map_surjective
    (X := FDComod.unitObj ℚ (AddMonoidAlgebra ℚ ℤ)) (Y := FDComod.standardLine ℚ)
    (ModuleCat.ofHom LinearMap.id)
  have hl : FDComod.Hom.toLinearMap f = LinearMap.id := congrArg ModuleCat.Hom.hom hf
  have h1 := FDComod.Hom.comm_apply f (1 : ℚ)
  rw [hl] at h1
  have h2 : (1 : ℚ) ⊗ₜ[ℚ] AddMonoidAlgebra.single (R := ℚ) (1 : ℤ) (1 : ℚ) =
      (1 : ℚ) ⊗ₜ[ℚ] (1 : AddMonoidAlgebra ℚ ℤ) := h1
  have h3 := congrArg (TensorProduct.lid ℚ (AddMonoidAlgebra ℚ ℤ)) h2
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul,
    AddMonoidAlgebra.one_def] at h3
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h3)

section Graded

open DirectSum HopfAlgebra
open LanglandsStatement (IsFiniteFamily)

attribute [local instance] Classical.propDecidable

variable (k : Type u) [Field k] (X : Type u) [AddCommGroup X]

/-- Componentwise sums of maps of families. -/
@[instance_reducible]
def familiesPreadditive : Preadditive (GradedObject X (ModuleCat.{u} k)) where
  homGroup A B := inferInstanceAs (AddCommGroup (∀ i, A i ⟶ B i))
  add_comp _ _ _ f f' g := GradedObject.hom_ext _ _ fun i =>
    Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := GradedObject.hom_ext _ _ fun i =>
    Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

attribute [local instance] familiesPreadditive

/-- Componentwise multiples of maps of families. -/
@[instance_reducible]
def familiesLinear : Linear k (GradedObject X (ModuleCat.{u} k)) where
  homModule A B := inferInstanceAs (Module k (∀ i, A i ⟶ B i))
  smul_comp _ _ _ r f g := GradedObject.hom_ext _ _ fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := GradedObject.hom_ext _ _ fun i => Linear.comp_smul _ _ _ (f i) r (g i)

attribute [local instance] familiesLinear

/-- The total space of a graded vector space. -/
abbrev totalSpace : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory ⥤ ModuleCat.{u} k :=
  FDComod.ofFamily k X ⋙ FDComod.forgetModule

/-- The part of one degree in the total space. -/
def gradedPart (A : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) (l : X) :
    Submodule k ((totalSpace k X).obj A) :=
  LinearMap.range (lof k X (fun χ => A.obj χ) l)

/-- Multiplication by `f l` in degree `l`. -/
def degreeOperator (f : X →+ k) : totalSpace k X ⟶ totalSpace k X where
  app A := ModuleCat.ofHom (toModule k X (⨁ χ, A.obj χ) fun l => f l • lof k X (fun χ => A.obj χ) l)
  naturality A B g := ModuleCat.hom_ext <| linearMap_ext k fun l => LinearMap.ext fun a => by
    show toModule k X _ (fun l => f l • lof k X (fun χ => B.obj χ) l)
        (FDComod.familyMap g.hom (lof k X (fun χ => A.obj χ) l a)) =
      FDComod.familyMap g.hom (toModule k X _ (fun l => f l • lof k X (fun χ => A.obj χ) l)
        (lof k X (fun χ => A.obj χ) l a))
    rw [FDComod.familyMap_lof, toModule_lof, toModule_lof, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, FDComod.familyMap_lof]

/-- The weight spaces of the representation of a graded vector space are its parts. -/
theorem weightSpace_ofFamily (A : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) (l : X) :
    FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) ((FDComod.ofFamily k X).obj A) l =
      gradedPart k X A l := by
  have h1 : ∀ v : ⨁ χ, A.obj χ,
      FDComod.familyCoact A.obj v = v ⊗ₜ[k] AddMonoidAlgebra.single l 1 →
        v ∈ LinearMap.range (lof k X (fun χ => A.obj χ) l) := fun v hv => by
    have h := FDComod.rid_coefficientForm_familyCoact A.obj l v
    rw [hv, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h
    refine ⟨component k X (fun χ => A.obj χ) l v, h.symm.trans ?_⟩
    simp [FDComod.coefficientForm]
  refine Submodule.ext fun v => ⟨fun hv => h1 v ?_, ?_⟩
  · exact FDComod.coact_weightSumEquiv ((FDComod.ofFamily k X).obj A) l ⟨v, hv⟩
  · rintro ⟨a, rfl⟩
    refine (FDComod.mem_weightSpace (M := (FDComod.ofFamily k X).obj A)).2 ?_
    refine (congrArg _ (FDComod.familyCoact_lof A.obj l a)).trans ?_
    rfl

local instance additive_ofFamily : (FDComod.ofFamily k X).Additive where
  map_add {A B f g} := FDComod.hom_ext <| linearMap_ext k fun l => LinearMap.ext fun a => by
    show FDComod.familyMap (f.hom + g.hom) (lof k X _ l a) =
      FDComod.familyMap f.hom (lof k X _ l a) + FDComod.familyMap g.hom (lof k X _ l a)
    rw [FDComod.familyMap_lof, FDComod.familyMap_lof, FDComod.familyMap_lof]
    exact map_add _ _ _

local instance linear_ofFamily : (FDComod.ofFamily k X).Linear k where
  map_smul {A B} f r := FDComod.hom_ext <| linearMap_ext k fun l => LinearMap.ext fun a => by
    show FDComod.familyMap (r • f).hom (lof k X (fun χ => A.obj χ) l a) =
      r • FDComod.familyMap f.hom (lof k X (fun χ => A.obj χ) l a)
    rw [FDComod.familyMap_lof, FDComod.familyMap_lof]
    exact (lof k X (fun χ => B.obj χ) l).map_smul r (f.hom l a)

/-- The representations of graded vector spaces, with the exchange of tensor factors. -/
@[instance_reducible]
def ofFamilyBraided : (FDComod.ofFamily k X).Braided :=
  { toMonoidal := FDComod.ofFamily.monoidal
    braided := fun A B => FDComod.ofFamily_map_braiding A B }

/-- The degree operator is the action of the tangent vector with the same values. -/
theorem degreeOperator_app (f : X →+ k) (A : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    (degreeOperator k X f).app A = (FDComod.differentialMap
      (HopfAlgebra.torusLie (BialgHom.id k (AddMonoidAlgebra k X)) f)).app
        ((FDComod.ofFamily k X).obj A) :=
  ModuleCat.hom_ext <| linearMap_ext k fun l => LinearMap.ext fun a => by
    show toModule k X (⨁ χ, A.obj χ) (fun l => f l • lof k X (fun χ => A.obj χ) l)
      (lof k X (fun χ => A.obj χ) l a) = TensorProduct.rid k (⨁ χ, A.obj χ)
        ((PointDerivation.toForm k _ (torusLie (BialgHom.id k (AddMonoidAlgebra k X)) f)).lTensor
          (⨁ χ, A.obj χ) (FDComod.familyCoact A.obj (lof k X (fun χ => A.obj χ) l a)))
    rw [toModule_lof, FDComod.familyCoact_lof, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      toForm_torusLie]
    simp [characterForm_single]

/-- An isomorphism of representations carries weight spaces onto weight spaces. -/
theorem map_weightSpace_iso {V V' : FDComod k (AddMonoidAlgebra k X)} (g : V ≅ V') (l : X) :
    (FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) V l).map
        (FDComod.Hom.toLinearMap g.hom) =
      FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) V' l := by
  have key : ∀ {P Q : FDComod k (AddMonoidAlgebra k X)} (h : P ⟶ Q) (v : P),
      v ∈ FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) P l →
        FDComod.Hom.toLinearMap h v ∈
          FDComod.weightSpace (BialgHom.id k (AddMonoidAlgebra k X)) Q l := fun h v hv => by
    rw [FDComod.mem_weightSpace, FDComod.Hom.comm_apply h, ← LinearMap.comp_apply,
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
      FDComod.mem_weightSpace.1 hv, LinearMap.rTensor_tmul]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => key g.hom v hv) fun v hv => ?_
  exact ⟨FDComod.Hom.toLinearMap g.inv v, key g.inv v hv,
    LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap g.inv_hom_id) v⟩

/-- Example: graded vector spaces, their parts and the degree operator, with the representations
of the torus, its weights and its tangent vector. -/
theorem exists_isPinnedEquivalence_graded (f : X →+ k) :
    ∃ (S : FDComod k (AddMonoidAlgebra k X) ⥤ (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory)
      (_ : S.Braided) (β : S ⋙ totalSpace k X ≅ FDComod.forgetModule),
      IsPinnedEquivalence (totalSpace k X) (gradedPart k X) (degreeOperator k X f)
        (BialgHom.id k (AddMonoidAlgebra k X))
        (HopfAlgebra.torusLie (BialgHom.id k (AddMonoidAlgebra k X)) f) S β := by
  have := FDComod.ofFamily.isEquivalence k X
  let e := (FDComod.ofFamily k X).asEquivalence
  let : e.functor.Braided := ofFamilyBraided k X
  let := TensorCat.inverseBraided e
  have := TensorCat.isMonoidal_inverseMonoidal e
  have : e.functor.Additive := inferInstanceAs (FDComod.ofFamily k X).Additive
  have : e.functor.Linear k := inferInstanceAs ((FDComod.ofFamily k X).Linear k)
  let β : e.inverse ⋙ totalSpace k X ≅ FDComod.forgetModule :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _
  refine ⟨e.inverse, inferInstance, β, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · have h1 : NatTrans.IsMonoidal e.counitIso.hom :=
      inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
    have h2 : NatTrans.IsMonoidal
        (e.inverse.associator e.functor FDComod.forgetModule).inv := inferInstance
    have h3 : NatTrans.IsMonoidal
        (Functor.whiskerRight e.counitIso.hom (FDComod.forgetModule (k := k))) := inferInstance
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2
      (@NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3 inferInstance)
  · intro V l
    have hβ : (β.hom.app V).hom = FDComod.Hom.toLinearMap (e.counitIso.app V).hom :=
      LinearMap.ext fun _ => rfl
    rw [hβ, ← weightSpace_ofFamily]
    exact map_weightSpace_iso k X (e.counitIso.app V) l
  · intro V
    have hβ : β.hom.app V = FDComod.forgetModule.map (e.counitIso.hom.app V) :=
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    rw [hβ, degreeOperator_app]
    exact ((FDComod.differentialMap _).naturality (e.counitIso.hom.app V)).symm

/-- The zero operator does not match a non-zero tangent vector, whatever the functor and the
comparison. -/
theorem not_isPinnedEquivalence_graded_zero (f : X →+ k) (l : X) (hl : f l ≠ 0)
    (S : FDComod k (AddMonoidAlgebra k X) ⥤ (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory)
    [S.Braided] (β : S ⋙ totalSpace k X ≅ FDComod.forgetModule) :
    ¬ IsPinnedEquivalence (totalSpace k X) (gradedPart k X) 0
        (BialgHom.id k (AddMonoidAlgebra k X)) (torusLie (BialgHom.id k (AddMonoidAlgebra k X)) f)
        S β := by
  intro h
  let L : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory := FinGradedVec.character l
  let V := (FDComod.ofFamily k X).obj L
  let a : L.obj l := (GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))).inv (1 : k)
  have ha : a ≠ 0 := fun ha => one_ne_zero (α := k)
    ((GradedObject.singleObjApplyIso l (𝟙_ (ModuleCat.{u} k))).toLinearEquiv.symm.map_eq_zero_iff.1
      ha)
  have h0 := h.map_endomorphism V
  rw [show (0 : totalSpace k X ⟶ totalSpace k X).app (S.obj V) = 0 from rfl,
    Limits.zero_comp] at h0
  obtain ⟨y, hy⟩ := (β.app V).toLinearEquiv.surjective (lof k X (fun χ => L.obj χ) l a)
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0.symm) y
  have h2 : (degreeOperator k X f).app L (lof k X (fun χ => L.obj χ) l a) = 0 := by
    rw [degreeOperator_app]
    exact (congrArg (PointDerivation.differential V
      (torusLie (BialgHom.id k (AddMonoidAlgebra k X)) f)) hy).symm.trans h1
  have h3 : f l • lof k X (fun χ => L.obj χ) l a = 0 :=
    (toModule_lof k (φ := fun l => f l • lof k X (fun χ => L.obj χ) l) l a).symm.trans h2
  have h4 := congrArg (component k X (fun χ => L.obj χ) l) h3
  rw [map_smul, component.lof_self, map_zero, smul_eq_zero] at h4
  exact h4.elim hl ha

end Graded

end LanglandsStatement.PinnedEquivalenceSanity

end
