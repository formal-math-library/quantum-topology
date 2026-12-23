import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.RingTheory.BaseChangeMapPolynomial
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Sections over the preimages of affine opens

For an affine morphism `π : S ⟶ B` the sections over the preimages of the affine opens of `B`
form an exact conservative functor on quasi-coherent modules. If two projections `p₁, p₂ : P ⟶ S`
present `P` over these opens as an affine space over the second factor with coordinates `δ`, the
sections of `p₁_* p₂^* M` are the sums of copies of those of `M` indexed by the monomials in `δ`.

## Main results

* `Scheme.Modules.baseSections`: the functor of sections.
* `Scheme.Modules.isColimitMonomialInj`: the sections of `p₁_* p₂^* M`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {S B P : Scheme.{u}} (π : S ⟶ B)

/-- Sections over the preimages of the affine opens of the base. -/
def baseSections :
    (qcProp S).FullSubcategory ⥤ (Discrete B.affineOpens ⥤ AddCommGrpCat.{u}) :=
  (Discrete.functor fun U : B.affineOpens => affineSections (π ⁻¹ᵁ U.1)).flip

instance : (baseSections π).Additive where
  map_add {_ _ _ _} := NatTrans.ext (funext fun U => (affineSections (π ⁻¹ᵁ U.as.1)).map_add)

variable [IsAffineHom π]

instance : PreservesFiniteLimits (baseSections π) :=
  ⟨fun J _ _ => preservesLimitsOfShape_of_evaluation _ J fun U => by
    have := preservesHomology_affineSections (U.as.2.preimage π)
    have := Functor.preservesFiniteLimits_of_preservesHomology (affineSections (π ⁻¹ᵁ U.as.1))
    exact inferInstanceAs (PreservesLimitsOfShape J (affineSections (π ⁻¹ᵁ U.as.1)))⟩

instance : PreservesFiniteColimits (baseSections π) :=
  ⟨fun J _ _ => preservesColimitsOfShape_of_evaluation _ J fun U => by
    have := preservesHomology_affineSections (U.as.2.preimage π)
    have := Functor.preservesFiniteColimits_of_preservesHomology (affineSections (π ⁻¹ᵁ U.as.1))
    exact inferInstanceAs (PreservesColimitsOfShape J (affineSections (π ⁻¹ᵁ U.as.1)))⟩

instance : (baseSections π).ReflectsIsomorphisms where
  reflects {M N} φ _ := by
    let p : S.Opens → Prop := fun V => IsAffineOpen V ∧ ∃ U : B.affineOpens, V ≤ π ⁻¹ᵁ U.1
    have hp : ∀ x : S, ∀ V : S.Opens, x ∈ V → ∃ W : S.Opens, p W ∧ x ∈ W ∧ W ≤ V := by
      intro x V hx
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π x)) isOpen_univ
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ ((V ⊓ π ⁻¹ᵁ U : S.Opens) : Set S) from ⟨hx, hxU⟩) (V ⊓ π ⁻¹ᵁ U).isOpen
      exact ⟨W, ⟨hW, ⟨U, hU⟩, fun y hy => (hle hy).2⟩, hxW, fun y hy => (hle hy).1⟩
    have : IsIso ((qcProp S).ι.map φ) := isIso_of_bijective_app_affine φ.hom p hp fun V hV => by
      obtain ⟨hV, U, hVU⟩ := hV
      have hU : IsAffineOpen (π ⁻¹ᵁ U.1) := U.2.preimage π
      let a := ((baseSections π).map φ).app ⟨U⟩
      have ha : Function.Bijective (φ.hom.app (π ⁻¹ᵁ U.1)) :=
        ConcreteCategory.bijective_of_isIso a
      have hM := isBaseChangeMap_res M.obj hU hV hVU
      have hN := isBaseChangeMap_res N.obj hU hV hVU
      let l : Γ(M.obj, π ⁻¹ᵁ U.1) ≃+ Γ(N.obj, π ⁻¹ᵁ U.1) :=
        AddEquiv.ofBijective (φ.hom.app (π ⁻¹ᵁ U.1)).hom ha
      have hM' := hM.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) l
        (AddEquiv.refl Γ(M.obj, V)) (fun r x => Hom.app_smul φ.hom r x) (fun _ _ => rfl)
        (u' := (M.obj.presheaf.map (homOfLE hVU).op).hom.comp l.symm.toAddMonoidHom)
        fun x => congrArg (M.obj.presheaf.map (homOfLE hVU).op) (l.symm_apply_apply x)
      let b : Γ(M.obj, V) →ₗ[Γ(S, V)] Γ(N.obj, V) :=
        { toFun := φ.hom.app V, map_add' := map_add _, map_smul' := Hom.app_smul φ.hom }
      refine hM'.bijective_of_comp hN b fun y => ?_
      obtain ⟨x, rfl⟩ := l.surjective y
      change φ.hom.app V (M.obj.res hVU (l.symm (l x))) = N.obj.res hVU (φ.hom.app _ x)
      rw [l.symm_apply_apply]
      exact (ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality (homOfLE hVU).op) x)
    exact isIso_of_fully_faithful (qcProp S).ι φ

variable {π} {p₁ p₂ : P ⟶ S} (w : p₁ ≫ π = p₂ ≫ π) [IsAffineHom p₁] {n : ℕ}
  (δ : Fin n → Γ(P, ⊤))

/-- The product of powers of the coordinates. -/
def monomial (a : Fin n → ℕ) : Γ(P, ⊤) :=
  ∏ i, δ i ^ a i

omit [IsAffineHom π] [IsAffineHom p₁] in
include w in
/-- The preimages along the two projections of an open pulled back from the base agree. -/
theorem preimage_le_preimage (U : B.Opens) : p₁ ⁻¹ᵁ (π ⁻¹ᵁ U) ≤ p₂ ⁻¹ᵁ (π ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]

/-- The pullback of a section along `p₂`, times a monomial. -/
def monomialSection (M : S.Modules) (U : B.Opens) (a : Fin n → ℕ) :
    Γ(M, π ⁻¹ᵁ U) →+ Γ((pullback p₂).obj M, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U)) :=
  (DistribSMul.toAddMonoidHom Γ((pullback p₂).obj M, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U))
    ((P.presheaf.map (homOfLE le_top).op).hom (monomial δ a) : Γ(P, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U)))).comp
      (pullbackSectionHom p₂ M (preimage_le_preimage w U))

/-- The pullback of a section along `p₂`, times a monomial, as a natural transformation. -/
def monomialInj (a : Fin n → ℕ) :
    baseSections π ⟶ (qcPullback p₂ ⋙ qcPushforward p₁) ⋙ baseSections π where
  app M :=
    { app := fun U => AddCommGrpCat.ofHom (monomialSection w δ M.obj U.as.1 a)
      naturality := fun U V f => by
        obtain ⟨U⟩ := U
        obtain rfl : V = ⟨U⟩ := Discrete.ext (Discrete.eq_of_hom f).symm
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp }
  naturality M N φ := NatTrans.ext (funext fun U => AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun (m : Γ(M.obj, π ⁻¹ᵁ U.as.1)) => by
      change monomialSection w δ N.obj U.as.1 a (φ.hom.app _ m) =
        ((pullback p₂).map φ.hom).app _ (monomialSection w δ M.obj U.as.1 a m)
      refine Eq.trans ?_ (Hom.app_smul ((pullback p₂).map φ.hom) _ _).symm
      exact congrArg (fun z : Γ((pullback p₂).obj N.obj, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U.as.1)) =>
        ((P.presheaf.map (homOfLE le_top).op).hom (monomial δ a) :
          Γ(P, p₁ ⁻¹ᵁ (π ⁻¹ᵁ U.as.1))) • z)
        (pullbackSection_naturality φ.hom _ m).symm)

/-- The coordinates present the preimages of affine opens as affine spaces over the second
factor. -/
def IsCoordinates (p₂ : P ⟶ S) (δ : Fin n → Γ(P, ⊤)) : Prop :=
  ∀ W : S.Opens, IsAffineOpen W → Function.Bijective (MvPolynomial.eval₂Hom (p₂.app W).hom
    fun i => (P.presheaf.map (homOfLE (le_top : p₂ ⁻¹ᵁ W ≤ ⊤)).op).hom (δ i))

variable {δ} (hfree : IsCoordinates p₂ δ)

omit [IsAffineHom p₁] in
include w hfree in
/-- Over the preimage of an affine open of the base the second projection is a polynomial
extension in the coordinates. -/
theorem bijective_eval₂Hom_preimage {U : B.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (MvPolynomial.eval₂Hom
      (p₂.appLE (π ⁻¹ᵁ U) (p₁ ⁻¹ᵁ (π ⁻¹ᵁ U)) (preimage_le_preimage w U)).hom
      fun i => (P.presheaf.map (homOfLE (le_top : p₁ ⁻¹ᵁ (π ⁻¹ᵁ U) ≤ ⊤)).op).hom (δ i)) := by
  have key : ∀ (V : P.Opens) (h : V ≤ p₂ ⁻¹ᵁ (π ⁻¹ᵁ U)), V = p₂ ⁻¹ᵁ (π ⁻¹ᵁ U) →
      Function.Bijective (MvPolynomial.eval₂Hom (p₂.appLE (π ⁻¹ᵁ U) V h).hom
        fun i => (P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (δ i)) := by
    rintro V h rfl
    rw [Scheme.Hom.appLE_eq_app]
    exact hfree _ (hU.preimage π)
  exact key _ _ (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w])

include hfree in
/-- The sections of `p₁_* p₂^* M` are the sum of the copies of those of `M` indexed by the
monomials. -/
def isColimitMonomialInj (M : (qcProp S).FullSubcategory) :
    IsColimit (Cofan.mk ((baseSections π).obj ((qcPullback p₂ ⋙ qcPushforward p₁).obj M))
      fun a => (monomialInj w δ a).app M) :=
  evaluationJointlyReflectsColimits _ fun U =>
    (isColimitMapCoconeCofanMkEquiv _ _ _).symm <| by
      have hbc := isBaseChangeMap_pullbackSection p₂ M.obj (U.as.2.preimage π)
        ((U.as.2.preimage π).preimage p₁) (preimage_le_preimage w U.as.1)
      let b := AddEquiv.ofBijective
        (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
          monomialSection w δ M.obj U.as.1 (Finsupp.equivFunOnFinite α))
        (by
          convert hbc.bijective_sum_monomials _ (bijective_eval₂Hom_preimage w hfree U.as.2) using 1
          funext c
          refine Finsupp.sum_congr fun α _ => ?_
          simp [monomialSection, monomial, Finsupp.prod_fintype, map_prod, map_pow])
      have hb : ∀ α m, b (Finsupp.single α m) =
          ((monomialInj w δ (Finsupp.equivFunOnFinite α)).app M).app U m :=
        fun α m => Finsupp.liftAddHom_apply_single _ _ _
      exact Cofan.IsColimit.mk _
        (fun s => AddCommGrpCat.ofHom ((Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
          (s.inj (Finsupp.equivFunOnFinite α)).hom).comp b.symm.toAddMonoidHom))
        (fun s a => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun m => by
          obtain ⟨α, rfl⟩ := (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).surjective a
          exact (congrArg _ (b.symm_apply_eq.2 (hb α m).symm)).trans
            (Finsupp.liftAddHom_apply_single _ _ _))
        (fun s f hf => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
          obtain ⟨y, rfl⟩ := b.surjective x
          change f.hom (b y) = (Finsupp.liftAddHom fun α =>
            (s.inj (Finsupp.equivFunOnFinite α)).hom) (b.symm (b y))
          rw [b.symm_apply_apply]
          revert y
          refine DFunLike.congr_fun (Finsupp.addHom_ext
            (f := f.hom.comp b.toAddMonoidHom)
            (g := Finsupp.liftAddHom fun α => (s.inj (Finsupp.equivFunOnFinite α)).hom)
            fun α m => ?_)
          refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single _ _ _).symm
          rw [← hf (Finsupp.equivFunOnFinite α)]
          exact congrArg (fun t => f.hom t) (hb α m))

end AlgebraicGeometry.Scheme.Modules
