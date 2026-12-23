import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorEquivalence
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationSections
import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.TwistedVariables

/-!
# Inverse images generate along an affine torsor

Let `π : S ⟶ B` be flat and affine, `p₁, p₂` the projections of `S ×_B S`, and `δ` functions on
`S ×_B S` which vanish on the diagonal and present it as an affine space over the second factor,
as for a torsor under a vector group. The Koszul complex of the `δ i` on `π^* π_* M = p₁_* p₂^* M`
resolves every complex `M` of quasi-coherent modules, so inverse images generate the derived
category of `S` as a triangulated category.

## Main results

* `Scheme.Modules.triangulatedGenerates_qcPullback`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Multiplication by zero. -/
theorem scale_zero (M : Y.Modules) : scale M 0 = 0 := by
  refine hom_ext _ _ fun U => ?_
  ext m
  show (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom 0 • m = 0
  rw [map_zero, zero_smul]

/-- The direct image of multiplication by the pullback of a function. -/
theorem pushforward_map_scale (f : X ⟶ Y) (M : X.Modules) (c : Γ(Y, ⊤)) :
    (pushforward f).map (scale M (f.appTop c)) = scale ((pushforward f).obj M) c := by
  refine hom_ext _ _ fun U => ?_
  ext (m : Γ(M, f ⁻¹ᵁ U))
  exact congrArg (· • m) (ConcreteCategory.congr_hom
    (f.naturality (homOfLE (le_top : U ≤ ⊤)).op) c).symm

variable {S B P : Scheme.{u}} {π : S ⟶ B} {p₁ p₂ : P ⟶ S} {Δ : S ⟶ P} {n : ℕ}
  [IsAffineHom p₁]

omit [IsAffineHom p₁] in
/-- Restriction to the image of a section of `p₁`. -/
def restrictSection (h₁ : Δ ≫ p₁ = 𝟙 S) : pushforward p₁ ⟶ pullback Δ where
  app N := (pushforward p₁).map ((pullbackPushforwardAdjunction Δ).unit.app N) ≫
    (pushforwardComp Δ p₁).hom.app _ ≫ (pushforwardCongr h₁).hom.app _ ≫
      (pushforwardId S).hom.app _
  naturality N N' ψ := by
    have hu : ψ ≫ (pullbackPushforwardAdjunction Δ).unit.app N' =
        (pullbackPushforwardAdjunction Δ).unit.app N ≫
          (pushforward Δ).map ((pullback Δ).map ψ) :=
      (pullbackPushforwardAdjunction Δ).unit.naturality ψ
    have h₂ := (pushforwardComp Δ p₁).hom.naturality ((pullback Δ).map ψ)
    have h₃ := (pushforwardCongr h₁).hom.naturality ((pullback Δ).map ψ)
    have h₄ := (pushforwardId S).hom.naturality ((pullback Δ).map ψ)
    rw [Functor.comp_map] at h₂
    rw [Functor.id_map] at h₄
    simp only [Category.assoc]
    rw [← (pushforward p₁).map_comp_assoc, hu, (pushforward p₁).map_comp_assoc, reassoc_of% h₂,
      reassoc_of% h₃, h₄]

/-- The identification `Δ^* p₂^* M = M`. -/
def restrictPullbackIso (h₂ : Δ ≫ p₂ = 𝟙 S) : pullback p₂ ⋙ pullback Δ ≅ 𝟭 S.Modules :=
  pullbackComp Δ p₂ ≪≫ pullbackCongr h₂ ≪≫ pullbackId S

/-- Restriction of `p₁_* p₂^* M` to the diagonal. -/
def diagonalHom (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) (M : S.Modules) :
    (pushforward p₁).obj ((pullback p₂).obj M) ⟶ M :=
  (restrictSection h₁).app ((pullback p₂).obj M) ≫ (restrictPullbackIso h₂).hom.app M

omit [IsAffineHom p₁] in
/-- Restriction to the diagonal is natural. -/
theorem diagonalHom_naturality (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) {M N : S.Modules}
    (φ : M ⟶ N) :
    (pushforward p₁).map ((pullback p₂).map φ) ≫ diagonalHom h₁ h₂ N =
      diagonalHom h₁ h₂ M ≫ φ := by
  rw [diagonalHom, diagonalHom, (restrictSection h₁).naturality_assoc, Category.assoc]
  exact congrArg ((restrictSection h₁).app _ ≫ ·) ((restrictPullbackIso h₂).hom.naturality φ)

/-- Restriction to the diagonal, naturally in the quasi-coherent module. -/
def diagonalNat (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) :
    qcPullback p₂ ⋙ qcPushforward p₁ ⟶ 𝟭 (qcProp S).FullSubcategory where
  app M := (qcProp S).homMk (diagonalHom h₁ h₂ M.obj)
  naturality _ _ φ := InducedCategory.hom_ext (diagonalHom_naturality h₁ h₂ φ.hom)

/-- Multiplication of `p₁_* p₂^* M` by a function on the fibre product. -/
def variableNat (c : Γ(P, ⊤)) :
    qcPullback p₂ ⋙ qcPushforward p₁ ⟶ qcPullback p₂ ⋙ qcPushforward p₁ where
  app M := (qcProp S).homMk ((pushforward p₁).map (scale ((pullback p₂).obj M.obj) c))
  naturality M N φ := InducedCategory.hom_ext <| by
    change (pushforward p₁).map ((pullback p₂).map φ.hom) ≫
        (pushforward p₁).map (scale ((pullback p₂).obj N.obj) c) =
      (pushforward p₁).map (scale ((pullback p₂).obj M.obj) c) ≫
        (pushforward p₁).map ((pullback p₂).map φ.hom)
    rw [← Functor.map_comp, ← Functor.map_comp, scale_naturality]

/-- Multiplications commute. -/
theorem variableNat_comm (c c' : Γ(P, ⊤)) (M : (qcProp S).FullSubcategory) :
    (variableNat (p₁ := p₁) (p₂ := p₂) c).app M ≫ (variableNat c').app M =
      (variableNat c').app M ≫ (variableNat c).app M :=
  InducedCategory.hom_ext <| by
    change (pushforward p₁).map (scale ((pullback p₂).obj M.obj) c) ≫
        (pushforward p₁).map (scale ((pullback p₂).obj M.obj) c') =
      (pushforward p₁).map (scale ((pullback p₂).obj M.obj) c') ≫
        (pushforward p₁).map (scale ((pullback p₂).obj M.obj) c)
    rw [← Functor.map_comp, ← Functor.map_comp, scale_comp_scale, scale_comp_scale, mul_comm]

/-- A function vanishing on the diagonal multiplies to zero on it. -/
theorem variableNat_diagonalNat (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) {c : Γ(P, ⊤)}
    (hc : Δ.appTop c = 0) (M : (qcProp S).FullSubcategory) :
    (variableNat c).app M ≫ (diagonalNat h₁ h₂).app M = 0 :=
  InducedCategory.hom_ext <| by
    change (pushforward p₁).map (scale _ c) ≫ diagonalHom h₁ h₂ M.obj = 0
    have h : scale ((pullback p₂).obj M.obj) c ≫
        (pullbackPushforwardAdjunction Δ).unit.app ((pullback p₂).obj M.obj) = 0 := by
      rw [scale_naturality]
      erw [← pushforward_map_scale Δ]
      rw [hc, scale_zero, Functor.map_zero, comp_zero]
    rw [diagonalHom, restrictSection]
    simp only [Category.assoc]
    rw [← (pushforward p₁).map_comp_assoc, h, Functor.map_zero, zero_comp]

variable (w : p₁ ≫ π = p₂ ≫ π) (δ : Fin n → Γ(P, ⊤))

omit [IsAffineHom p₁] in
/-- The section of a monomial. -/
theorem monomialSection_apply (M : S.Modules) (U : B.Opens) (a : Fin n → ℕ)
    (m : Γ(M, π ⁻¹ᵁ U)) :
    monomialSection w δ M U a m = ((P.presheaf.map (homOfLE le_top).op).hom (monomial δ a) :
      Γ(P, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U))) • pullbackSectionHom p₂ M (preimage_le_preimage w U) m :=
  rfl

omit [IsAffineHom p₁] in
/-- A variable raises the exponent of a monomial. -/
theorem monomialSection_scale (M : S.Modules) (U : B.Opens) (a : Fin n → ℕ) (i : Fin n)
    (m : Γ(M, π ⁻¹ᵁ U)) :
    (scale ((pullback p₂).obj M) (δ i)).app (p₁ ⁻¹ᵁ (π ⁻¹ᵁ U)) (monomialSection w δ M U a m) =
      monomialSection w δ M U (a + Pi.single i 1) m := by
  rw [monomialSection_apply, monomialSection_apply, scale_app, ← mul_smul, ← map_mul]
  congr 2
  simp [monomial, pow_add, Finset.prod_mul_distrib, mul_comm,
    Fintype.prod_eq_single i (f := fun x => δ x ^ (Pi.single i 1 : Fin n → ℕ) x)
      (fun x hx => by simp [hx])]

omit [IsAffineHom p₁] in
/-- Restriction to the diagonal is the pullback of sections. -/
private theorem restrictSection_app_apply (h₁ : Δ ≫ p₁ = 𝟙 S) (N : P.Modules) {V : S.Opens}
    (hV : V ≤ Δ ⁻¹ᵁ (p₁ ⁻¹ᵁ V)) (n : Γ(N, p₁ ⁻¹ᵁ V)) :
    ((restrictSection h₁).app N).app V n = pullbackSectionHom Δ N hV n := rfl

omit [IsAffineHom p₁] in
/-- Restriction to the diagonal as a composite of four maps. -/
private theorem diagonalHom_eq (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) (M : S.Modules) :
    diagonalHom h₁ h₂ M = CategoryStruct.comp
      (Y := (Modules.pullback Δ).obj ((Modules.pullback p₂).obj M))
      ((restrictSection h₁).app ((Modules.pullback p₂).obj M)) (CategoryStruct.comp
        (Y := (Modules.pullback (Δ ≫ p₂)).obj M) ((pullbackComp Δ p₂).hom.app M)
        (CategoryStruct.comp (Y := (Modules.pullback (𝟙 S)).obj M) (Z := M)
          ((pullbackCongr h₂).hom.app M) ((pullbackId S).hom.app M))) := rfl

/-- The values of a composite of four maps. -/
private theorem comp_app_apply {M N K L R : S.Modules} {f : M ⟶ N} {g : N ⟶ K} {h : K ⟶ L}
    {i : L ⟶ R} {V : S.Opens} {m : Γ(M, V)} {n : Γ(N, V)} {p : Γ(K, V)} {q : Γ(L, V)} {r : Γ(R, V)}
    (hf : f.app V m = n) (hg : g.app V n = p) (hh : h.app V p = q) (hi : i.app V q = r) :
    (f ≫ g ≫ h ≫ i).app V m = r := by
  subst hf hg hh hi
  rfl

omit [IsAffineHom p₁] in
/-- Restriction to the diagonal fixes the constants. -/
theorem diagonalHom_monomialSection_zero (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S)
    (M : S.Modules) (U : B.Opens) (m : Γ(M, π ⁻¹ᵁ U)) :
    (diagonalHom h₁ h₂ M).app (π ⁻¹ᵁ U) (monomialSection w δ M U 0 m) = m := by
  have hV : π ⁻¹ᵁ U ≤ Δ ⁻¹ᵁ (p₁ ⁻¹ᵁ (π ⁻¹ᵁ U)) := by
    rw [← Scheme.Hom.comp_preimage, h₁]
    exact le_rfl
  have hm : monomialSection w δ M U 0 m =
      pullbackSectionHom p₂ M (preimage_le_preimage w U) m := by
    simp [monomialSection_apply, monomial]
  rw [hm, diagonalHom_eq]
  exact comp_app_apply (restrictSection_app_apply h₁ _ hV _)
    (pullbackComp_hom_pullbackSection _ _ _ _ _ _) (pullbackCongr_hom_pullbackSection _ _ _ _ _)
    ((pullbackId_hom_pullbackSection _ _ _).trans (res_self _))

/-- Restriction to the diagonal at a module. -/
private theorem diagonalNat_app (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S)
    (M : (qcProp S).FullSubcategory) :
    (diagonalNat h₁ h₂).app M = (qcProp S).homMk (diagonalHom h₁ h₂ M.obj) := rfl

/-- Multiplication by a function at a module. -/
private theorem variableNat_app (c : Γ(P, ⊤)) (M : (qcProp S).FullSubcategory) :
    (variableNat (p₁ := p₁) (p₂ := p₂) c).app M = (qcProp S).homMk
      ((pushforward p₁).map (scale ((Modules.pullback p₂).obj M.obj) c)) := rfl

/-- A composite with a map of sections is determined on elements. -/
private theorem comp_baseSections_map {M N : (qcProp S).FullSubcategory} {ψ : N ⟶ M}
    {φ : N.obj ⟶ M.obj} (hψ : ψ = (qcProp S).homMk φ) {F : Discrete B.affineOpens ⥤ AddCommGrpCat}
    {ι : F ⟶ (baseSections π).obj N} {θ : F ⟶ (baseSections π).obj M}
    (h : ∀ (U : Discrete B.affineOpens) (m : F.obj U) (n), n = (ι.app U).hom m →
      φ.app (π ⁻¹ᵁ U.as.1) n = (θ.app U).hom m) :
    ι ≫ (baseSections π).map ψ = θ := by
  subst hψ
  exact NatTrans.ext <| funext fun U => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m =>
    h U m _ rfl

/-- The endomorphism of the complex `p₁_* p₂^* M` by a variable. -/
def variableMap (M : CochainComplex (qcProp S).FullSubcategory ℤ) (i : Fin n) :
    ((qcPullback p₂ ⋙ qcPushforward p₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
      ((qcPullback p₂ ⋙ qcPushforward p₁).mapHomologicalComplex _).obj M :=
  (NatTrans.mapHomologicalComplex (variableNat (δ i)) _).app M

/-- The map of the complex `p₁_* p₂^* M` to `M` by restriction to the diagonal. -/
def diagonalMap (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S)
    (M : CochainComplex (qcProp S).FullSubcategory ℤ) :
    ((qcPullback p₂ ⋙ qcPushforward p₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ M :=
  { f := fun p => (diagonalNat h₁ h₂).app (M.X p)
    comm' := fun p q _ => ((diagonalNat h₁ h₂).naturality (M.d p q)).symm }

variable [IsAffineHom π] (hfree : IsCoordinates p₂ δ)

attribute [local instance] CochainComplex.hasExponentCoproducts

include w hfree in
/-- A triangulated property that contains `p₁_* p₂^* M` contains `M`. -/
theorem prop_Q_of_variables [HasDerivedCategory.{w'} (qcProp S).FullSubcategory]
    (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) (h₀ : ∀ i, Δ.appTop (δ i) = 0)
    (Q : ObjectProperty (DerivedCategory (qcProp S).FullSubcategory)) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] (M : CochainComplex (qcProp S).FullSubcategory ℤ)
    (hM : Q (DerivedCategory.Q.obj
      (((qcPullback p₂ ⋙ qcPushforward p₁).mapHomologicalComplex _).obj M))) :
    Q (DerivedCategory.Q.obj M) :=
  SatakeTheory.RankOne.prop_Q_of_summands (baseSections π) (monomialInj w δ)
    (fun i => variableNat (δ i)) (diagonalNat h₁ h₂) (isColimitMonomialInj w hfree)
    (fun _ _ _ => variableNat_comm _ _ _) (fun i M => variableNat_diagonalNat h₁ h₂ (h₀ i) M)
    (fun i a M => comp_baseSections_map (variableNat_app (δ i) M) fun U m n hn => by
      have hn' : n = monomialSection w δ M.obj U.as.1 a m := hn
      subst hn'
      exact monomialSection_scale w δ M.obj U.as.1 a i m)
    (fun M => comp_baseSections_map (diagonalNat_app h₁ h₂ M) fun U m n hn => by
      have hn' : n = monomialSection w δ M.obj U.as.1 0 m := hn
      subst hn'
      exact diagonalHom_monomialSection_zero w δ h₁ h₂ M.obj U.as.1 m)
    Q M hM

include hfree in
/-- **Generation**: along an affine torsor under a vector group the inverse images generate the
derived category of quasi-coherent modules as a triangulated category. -/
theorem triangulatedGenerates_qcPullback [Flat π] (H : IsPullback p₁ p₂ π π)
    [HasDerivedCategory.{w'} (qcProp S).FullSubcategory]
    [HasDerivedCategory.{w} (qcProp B).FullSubcategory]
    (h₁ : Δ ≫ p₁ = 𝟙 S) (h₂ : Δ ≫ p₂ = 𝟙 S) (h₀ : ∀ i, Δ.appTop (δ i) = 0) :
    ObjectProperty.TriangulatedGenerates (qcPullback π).mapDerivedCategory.essImage := by
  intro Q _ _ hQ X
  let M := DerivedCategory.Q.objPreimage X
  refine Q.prop_of_iso (DerivedCategory.Q.objObjPreimageIso X)
    (prop_Q_of_variables H.w δ hfree h₁ h₂ h₀ Q M ?_)
  refine hQ _ ⟨DerivedCategory.Q.obj (((qcPushforward π).mapHomologicalComplex _).obj M), ⟨?_⟩⟩
  exact (qcPullback π).mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex (affineBaseChangeIso π H) (ComplexShape.up ℤ)).app M)

end AlgebraicGeometry.Scheme.Modules
