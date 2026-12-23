/-
The algebra of functions of a torsor over an affine base.
-/
import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AlgebraicGeometry.AffineDescent
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# Torsors over affine schemes are affine torsors

A torsor on `Spec S` under an affine group `Spec H` is affine, and its functions are a comodule
algebra that is a torsor over `S`.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsModel`: a comodule algebra describes a torsor.

## Main results

* `AlgebraicGeometry.SchemeTorsor.isAffineHom_proj`: torsors under affine groups are affine.
* `AlgebraicGeometry.SchemeTorsor.exists_isModel`: every torsor on an affine scheme has a model.
* `AlgebraicGeometry.SchemeTorsor.IsModel.lift_act`: the action on affine points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open scoped MonObj TensorProduct

namespace AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency.types false in
/-- **A torsor under a group affine over the base is affine over its base.** -/
theorem isAffineHom_proj {B : Scheme.{u}} {G : Over B} [GrpObj G] [IsAffineHom G.hom] {Y : Over B}
    (P : SchemeTorsor G Y) : IsAffineHom P.proj.left := by
  have h : IsAffineHom (fst P.tot G).left := by
    rw [Over.fst_left]
    exact MorphismProperty.pullback_fst _ _ inferInstance
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (P.isPullback.map (Over.forget B)).flip
    ⟨⟨P.surjective, P.flat⟩, P.locallyOfFinitePresentation⟩ h

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  {S : Type u} [CommRing S] [Algebra k S]

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]

/-- A comodule algebra `A` over `S` is the **model** of a torsor on `Spec S` through an isomorphism
of the total space with `Spec A`: it is a torsor over `S`, and the isomorphism carries projection
and action to those of the algebra. -/
structure IsModel (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of S)).asOver (Spec (.of k))))
    {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)
    (e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))) : Prop where
  /-- The algebra is a torsor. -/
  isTorsor : hρ.IsTorsor S
  /-- The projection is the structure map. -/
  inv_proj : e.inv ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S A)
  /-- The action is the coaction. -/
  act_eq : (specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act =
    algHomEquivSpec hρ.algHom ≫ e.inv

variable {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of S)).asOver (Spec (.of k)))}
  {e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))} {T : Type u} [CommRing T] [Algebra k T]

omit [Algebra S A] [IsScalarTower k S A] in
/-- A pair of affine points evaluated on a map out of the tensor product. -/
theorem lift_act_eq (ρ : A →ₐ[k] A ⊗[k] H)
    (hact : (specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act =
      algHomEquivSpec ρ ≫ e.inv)
    (x : A →ₐ[k] T) (g : H →ₐ[k] T) :
    lift (algHomEquivSpec x ≫ e.inv) (algHomEquivSpec g) ≫ P.act =
      algHomEquivSpec ((Algebra.TensorProduct.lift x g fun _ _ ↦ Commute.all _ _).comp ρ) ≫
        e.inv := by
  rw [algHomEquivSpec_comp, Category.assoc, ← hact, ← Category.assoc,
    algHomEquivSpec_lift_comp_specTensorIso, ← Category.assoc, comp_lift]
  simp

/-- The action of a model on affine points. -/
theorem IsModel.lift_act {ρ : RightComodule k H A} {hρ : ρ.IsAlgebraCoaction}
    (h : IsModel P hρ e) (x : A →ₐ[k] T) (g : WithConv (H →ₐ[k] T)) :
    lift (algHomEquivSpec x ≫ e.inv) (algHomEquivSpec g.ofConv) ≫ P.act =
      algHomEquivSpec (hρ.act x g) ≫ e.inv :=
  lift_act_eq hρ.algHom h.act_eq x g.ofConv

omit [Algebra S A] [IsScalarTower k S A] in
/-- Algebra maps are determined by their affine points in a total space. -/
theorem algHomEquivSpec_inv_injective {x y : A →ₐ[k] T}
    (h : algHomEquivSpec x ≫ e.inv = algHomEquivSpec y ≫ e.inv) : x = y :=
  algHomEquivSpec.injective ((cancel_mono e.inv).1 h)

omit [Algebra S A] [IsScalarTower k S A] in
/-- The action read on the functions is coassociative and counital. -/
theorem comodule_laws (ρ : A →ₐ[k] A ⊗[k] H)
    (hact : (specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act =
      algHomEquivSpec ρ ≫ e.inv) :
    TensorProduct.assoc k A H H ∘ₗ ρ.toLinearMap.rTensor H ∘ₗ ρ.toLinearMap =
      (Coalgebra.comul (R := k) (A := H)).lTensor A ∘ₗ ρ.toLinearMap ∧
    TensorProduct.rid k A ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ ρ.toLinearMap =
      LinearMap.id := by
  constructor
  · let i₀ : A →ₐ[k] A ⊗[k] (H ⊗[k] H) := Algebra.TensorProduct.includeLeft
    let g₁ : H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
    let g₂ : H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
    have h := P.action.act_mul (algHomEquivSpec i₀ ≫ e.inv) (algHomEquivSpec g₁)
      (algHomEquivSpec g₂)
    rw [← algHomEquivSpec_mul (toConv g₁) (toConv g₂), lift_act_eq ρ hact, lift_act_eq ρ hact,
      lift_act_eq ρ hact] at h
    have h' := algHomEquivSpec_inv_injective h
    have hprod : (toConv g₁ * toConv g₂).ofConv =
        Algebra.TensorProduct.includeRight.comp (Bialgebra.comulAlgHom k H) := by
      ext c
      rw [AlgHom.convMul_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
      induction Coalgebra.comul (R := k) c using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [g₁, g₂]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine LinearMap.ext fun a ↦ ?_
    have ha : Algebra.TensorProduct.lift i₀ (toConv g₁ * toConv g₂).ofConv
          (fun _ _ ↦ Commute.all _ _) (ρ a) =
        Algebra.TensorProduct.lift ((Algebra.TensorProduct.lift i₀ g₁
          fun _ _ ↦ Commute.all _ _).comp ρ) g₂ (fun _ _ ↦ Commute.all _ _) (ρ a) :=
      DFunLike.congr_fun h' a
    refine Eq.trans ?_ (ha.symm.trans ?_)
    · change (TensorProduct.assoc k A H H) (ρ.toLinearMap.rTensor H (ρ a)) = _
      induction ρ a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c =>
        rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
        change (TensorProduct.assoc k A H H) (ρ b ⊗ₜ c) = _
        induction ρ b using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, add_mul, TensorProduct.add_tmul, hu, hv]
        | tmul d f => simp [i₀, g₁, g₂]
    · change _ = (Coalgebra.comul (R := k) (A := H)).lTensor A (ρ a)
      induction ρ a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul b c => simp [i₀, hprod]
  · have h := P.action.act_one_point (algHomEquivSpec (AlgHom.id k A) ≫ e.inv)
    rw [← algHomEquivSpec_one, lift_act_eq ρ hact] at h
    have h' := algHomEquivSpec_inv_injective h
    refine LinearMap.ext fun a ↦ Eq.trans ?_ (DFunLike.congr_fun h' a)
    change (TensorProduct.rid k A) ((Coalgebra.counit (R := k) (A := H)).lTensor A (ρ a)) = _
    rw [AlgHom.comp_apply]
    induction ρ a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [Algebra.smul_def, mul_comm]

omit [Algebra S A] [IsScalarTower k S A] in
/-- Points of the product with the same translate and the same first factor are equal. -/
theorem pair_ext {x : A →ₐ[k] T} {g g' : H →ₐ[k] T}
    (h : lift (algHomEquivSpec x ≫ e.inv) (algHomEquivSpec g) ≫ P.act =
      lift (algHomEquivSpec x ≫ e.inv) (algHomEquivSpec g') ≫ P.act) : g = g' := by
  have := P.isPullback.hom_ext h (by simp)
  exact algHomEquivSpec.injective (by simpa using congrArg (· ≫ snd _ _) this)

/-- The shear map of the functions of a torsor is bijective. -/
theorem bijective_relShear_of_act_eq {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)
    (hinv : ρ.IsInvariantOver S)
    (hproj : e.inv ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S A))
    (hact : (specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act =
      algHomEquivSpec hρ.algHom ≫ e.inv) :
    Function.Bijective (hρ.relShear hinv) := by
  let φ : A ⊗[S] A →ₐ[k] A ⊗[k] H := (hρ.relShear hinv).restrictScalars k
  let x : A →ₐ[k] A ⊗[S] A := (Algebra.TensorProduct.includeLeft (S := S)).restrictScalars k
  let y : A →ₐ[k] A ⊗[S] A :=
    (Algebra.TensorProduct.includeRight (R := S) (A := A)).restrictScalars k
  have hxy : y.comp (IsScalarTower.toAlgHom k S A) = x.comp (IsScalarTower.toAlgHom k S A) :=
    AlgHom.ext fun s ↦ by simp [x, y, Algebra.TensorProduct.algebraMap_apply]
  have w : (algHomEquivSpec y ≫ e.inv) ≫ P.proj = (algHomEquivSpec x ≫ e.inv) ≫ P.proj := by
    rw [Category.assoc, Category.assoc, hproj, ← algHomEquivSpec_comp, ← algHomEquivSpec_comp,
      hxy]
  let z := P.isPullback.lift (algHomEquivSpec y ≫ e.inv) (algHomEquivSpec x ≫ e.inv) w
  let g : H →ₐ[k] A ⊗[S] A := algHomEquivSpec.symm (z ≫ snd _ _)
  have hz : z = lift (algHomEquivSpec x ≫ e.inv) (algHomEquivSpec g) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact P.isPullback.lift_snd _ _ _
    · rw [lift_snd, Equiv.apply_symm_apply]
  let ψ : A ⊗[k] H →ₐ[k] A ⊗[S] A := Algebra.TensorProduct.lift x g fun _ _ ↦ Commute.all _ _
  have hψρ : ψ.comp hρ.algHom = y := algHomEquivSpec_inv_injective (e := e) <| by
    rw [← lift_act_eq hρ.algHom hact, ← hz]
    exact P.isPullback.lift_fst _ _ _
  have hψφ : ψ.comp φ = AlgHom.id k _ := by
    refine RightComodule.IsAlgebraCoaction.algHom_relTensor_ext (fun a ↦ ?_) fun a ↦ ?_
    · simp [ψ, φ, x, hρ.coact_one]
    · have := DFunLike.congr_fun hψρ a
      simp only [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.algHom_apply] at this
      simp [φ, ← Algebra.TensorProduct.one_def, this, y]
  have hφψ : φ.comp ψ = AlgHom.id k _ := by
    have hφx : φ.comp x = Algebra.TensorProduct.includeLeft :=
      AlgHom.ext fun a ↦ by simp [φ, x, hρ.coact_one]
    have hφg : φ.comp g = Algebra.TensorProduct.includeRight := by
      refine pair_ext (P := P) (e := e) (x := Algebra.TensorProduct.includeLeft) ?_
      rw [lift_act_eq hρ.algHom hact, lift_act_eq hρ.algHom hact]
      congr 2
      refine Eq.trans ?_ (Eq.trans (show φ.comp (ψ.comp hρ.algHom) = φ.comp y by rw [hψρ]) ?_)
      · rw [← AlgHom.comp_assoc]
        refine congrArg (AlgHom.comp · hρ.algHom) (Algebra.TensorProduct.ext' fun a c ↦ ?_)
        simp [ψ, ← hφx]
      · refine AlgHom.ext fun a ↦ ?_
        have hid : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft :
            A →ₐ[k] A ⊗[k] H) Algebra.TensorProduct.includeRight (fun _ _ ↦ Commute.all _ _) =
            AlgHom.id k _ := Algebra.TensorProduct.ext' fun a c ↦ by simp
        rw [hid]
        simp [φ, y, ← Algebra.TensorProduct.one_def]
    refine Algebra.TensorProduct.ext' fun a c ↦ ?_
    have h₁ := DFunLike.congr_fun hφx a
    have h₂ := DFunLike.congr_fun hφg c
    simp only [AlgHom.comp_apply] at h₁ h₂
    simp [ψ, h₁, h₂]
  exact ⟨Function.LeftInverse.injective (g := ψ) (DFunLike.congr_fun hψφ),
    Function.RightInverse.surjective (g := ψ) (DFunLike.congr_fun hφψ)⟩

/-- An action that preserves the projection fixes the functions on the base. -/
theorem isInvariantOver_of_act_eq {ρ : RightComodule k H A} (hρ : ρ.IsAlgebraCoaction)
    (hproj : e.inv ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S A))
    (hact : (specTensorIso A H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act =
      algHomEquivSpec hρ.algHom ≫ e.inv) :
    ρ.IsInvariantOver S := by
  intro s
  refine RightComodule.mem_invariants.mpr ?_
  have h : (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H).comp
      (IsScalarTower.toAlgHom k S A) = hρ.algHom.comp (IsScalarTower.toAlgHom k S A) := by
    apply algHomEquivSpec.injective
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, ← hproj, ← Category.assoc, ← Category.assoc,
      ← hact, Category.assoc, Category.assoc, Category.assoc, P.act_proj, lift_fst_assoc,
      Category.assoc, specTensorIso_hom_fst_assoc]
  exact (DFunLike.congr_fun h s).symm

/-- The functions of a torsor are faithfully flat over the base. -/
theorem faithfullyFlat_of_proj_eq
    (hproj : e.inv ≫ P.proj = algHomEquivSpec (IsScalarTower.toAlgHom k S A)) :
    Module.FaithfullyFlat S A := by
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have := P.flat
  have := P.surjective
  have h : (@Flat ⊓ @Surjective : MorphismProperty Scheme.{u}) (e.inv.left ≫ P.proj.left) :=
    ⟨inferInstanceAs (Flat (e.inv.left ≫ P.proj.left)),
      inferInstanceAs (Surjective (e.inv.left ≫ P.proj.left))⟩
  rw [show e.inv.left ≫ P.proj.left = _ from congrArg (·.left) hproj] at h
  exact RingHom.faithfullyFlat_algebraMap_iff.mp
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
      (IsScalarTower.toAlgHom k S A).toRingHom)).mp h)

omit [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A] in
/-- **Every torsor on an affine scheme under an affine group has a model.** -/
theorem exists_isModel (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of S)).asOver (Spec (.of k)))) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra S A)
      (_ : IsScalarTower k S A) (ρ : RightComodule k H A) (hρ : ρ.IsAlgebraCoaction)
      (e : P.tot ≅ (Spec (.of A)).asOver (Spec (.of k))), IsModel P hρ e := by
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have : IsAffineHom P.proj.left := P.isAffineHom_proj
  have : IsAffine ((Spec (.of S)).asOver (Spec (.of k))).left :=
    inferInstanceAs (IsAffine (Spec (.of S)))
  have : IsAffine P.tot.left := isAffine_of_isAffineHom P.proj.left
  let f : P.tot.left ⟶ Spec (.of S) := P.proj.left
  let π : CommRingCat.of S ⟶ Γ(P.tot.left, ⊤) := (Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop
  let _ : Algebra S Γ(P.tot.left, ⊤) := π.hom.toAlgebra
  let _ : Algebra k Γ(P.tot.left, ⊤) := (π.hom.comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S Γ(P.tot.left, ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have hπ : P.tot.left.isoSpec.inv ≫ f = Spec.map π :=
    (Scheme.isoSpec_inv_naturality f).symm.trans
      ((congrArg (Spec.map f.appTop ≫ ·) (Scheme.isoSpec_Spec_inv _)).trans
        (Spec.map_comp _ _).symm)
  have hstr : P.tot.left.isoSpec.inv ≫ P.tot.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(P.tot.left, ⊤))) :=
    (congrArg (P.tot.left.isoSpec.inv ≫ ·) (Over.w P.proj).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap k S))) hπ).trans
          (Spec.map_comp (CommRingCat.ofHom (algebraMap k S)) π).symm))
  let e : P.tot ≅ (Spec (.of Γ(P.tot.left, ⊤))).asOver (Spec (.of k)) :=
    Over.isoMk P.tot.left.isoSpec ((Iso.inv_comp_eq _).1 hstr).symm
  have hproj : e.inv ≫ P.proj =
      algHomEquivSpec (IsScalarTower.toAlgHom k S Γ(P.tot.left, ⊤)) :=
    Over.OverMorphism.ext hπ
  let ρ₀ : Γ(P.tot.left, ⊤) →ₐ[k] Γ(P.tot.left, ⊤) ⊗[k] H := algHomEquivSpec.symm
    ((specTensorIso Γ(P.tot.left, ⊤) H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫ P.act ≫ e.hom)
  have hact : (specTensorIso Γ(P.tot.left, ⊤) H).hom ≫ lift (fst _ _ ≫ e.inv) (snd _ _) ≫
      P.act = algHomEquivSpec ρ₀ ≫ e.inv := by
    simp [ρ₀]
  obtain ⟨hassoc, hcounit⟩ := comodule_laws ρ₀ hact
  let ρ := RightComodule.ofAlgHom ρ₀ hassoc hcounit
  have hρ : ρ.IsAlgebraCoaction := RightComodule.isAlgebraCoaction_ofAlgHom hassoc hcounit
  have hinv : ρ.IsInvariantOver S := isInvariantOver_of_act_eq hρ hproj hact
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hρ, e,
    ⟨hinv, faithfullyFlat_of_proj_eq hproj, bijective_relShear_of_act_eq hρ hinv hproj hact⟩,
    hproj, hact⟩

end AlgebraicGeometry.SchemeTorsor
