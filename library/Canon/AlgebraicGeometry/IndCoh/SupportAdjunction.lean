import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.InfinityCat.ExchangeMap
import Canon.Lemmas.ComplementaryLemmas.IndCoh.ProductAdjunction
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

universe w w₀ w' u' v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

set_option linter.checkUnivs false

namespace AlgebraicGeometry.SheafCategories.SingularSupport

variable {C : Type u} [Category.{v} C] {V : SSet.{u'}} {μ : V.MonoidalData}
  {S : SheafCategories.{w'} C V μ} (ss : S.SingularSupport) {X : Cᵒᵖ}

/-- `Ξ_Z^{Y₁,Y₂} : IndCoh_{Y₁}(Z) → IndCoh_{Y₂}(Z)` for `Y₁ ⊆ Y₂ ⊆ Sing(Z)`: the tautological
fully faithful inclusion of full simplicial subsets of `QC^!(Z)`, `Coh_{Y₁}` into `Coh_{Y₂}`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.4, unnumbered.
Catalogue: rt-con-adjoint-pair-between-support-subcategories. -/
def supportInclusion {Y₁ Y₂ : Set (ss.sing X)} (h : Y₁ ⊆ Y₂) :
    (ss.indCohWithSupport Y₁ : SSet.{u'}) ⟶ ss.indCohWithSupport Y₂ :=
  SSet.Subcomplex.homOfLE fun _ _ hx f =>
    show ss.singSupp _ ⊆ Y₂ from (show ss.singSupp _ ⊆ Y₁ from hx f).trans h

variable (X) in
/-- A `QCoh(Z)`-action on `QC^!(Z)` preserving every `IndCoh_Y(Z)`: the monoidal
structure `⊗` of `QCoh(Z)` and its left action on `IndCoh(Z)`, to first order and both continuous
in each variable (as `IndCohTheory.QCohAction`), such that `E ⊗ F` has singular support in `Y`
whenever `F` does.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.4, unnumbered.
Catalogue: rt-con-adjoint-pair-between-support-subcategories. -/
structure SupportAction extends SSet.MonoidalData (S.qc X).carrier where
  /-- The action `QCoh(Z) × IndCoh(Z) → IndCoh(Z)`. -/
  action : toMonoidalData.LeftAction (S.indCoh X).carrier
  /-- The tensor product `⊗` of `QCoh(Z)` is continuous (and exact) in each variable. -/
  continuous_tensor :
    (∀ b : (S.qc X).carrier _⦋0⦌, SSet.IsContinuousExact.{w'}
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const b) ≫ toMonoidalData.tensor)) ∧
    ∀ a : (S.qc X).carrier _⦋0⦌, SSet.IsContinuousExact.{w'}
      (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ toMonoidalData.tensor)
  /-- The action is continuous (and exact) in each variable. -/
  continuous_act :
    (∀ b : (S.indCoh X).carrier _⦋0⦌, SSet.IsContinuousExact.{w'}
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const b) ≫ action.act)) ∧
    ∀ a : (S.qc X).carrier _⦋0⦌, SSet.IsContinuousExact.{w'}
      (CartesianMonoidalCategory.lift (SSet.const a) (𝟙 _) ≫ action.act)
  /-- The action preserves `IndCoh_Y(Z)`. -/
  range_le (Y : Set (ss.sing X)) : SSet.Subcomplex.range
    ((S.qc X).carrier ◁ (ss.indCohWithSupport Y).ι ≫ action.act) ≤ ss.indCohWithSupport Y

/-- The action `QCoh(Z) × IndCoh_Y(Z) → IndCoh_Y(Z)` restricted from `IndCoh(Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.4, unnumbered.
Catalogue: rt-con-adjoint-pair-between-support-subcategories. -/
def SupportAction.actWithSupport {ss : S.SingularSupport} (A : ss.SupportAction X)
    (Y : Set (ss.sing X)) :
    (S.qc X).carrier ⊗ (ss.indCohWithSupport Y : SSet.{u'}) ⟶ ss.indCohWithSupport Y :=
  SSet.Subcomplex.lift _ (A.range_le Y)

/-- The adjoint pair `Ξ_Z^{Y₁,Y₂} : IndCoh_{Y₁}(Z) ⇄ IndCoh_{Y₂}(Z) : Ψ_Z^{Y₁,Y₂}` for
`Y₁ ⊆ Y₂`: the continuous right adjoint `Ψ_Z^{Y₁,Y₂}` of the fully faithful inclusion, which
exhibits `IndCoh_{Y₁}(Z)` as a colocalization of `IndCoh_{Y₂}(Z)`, with its compatibility with the
action `A` of `QCoh(Z)`. The inclusion commutes with the two actions on the nose, so its right
adjoint has natural maps `E ⊗ Ψ(F) → Ψ(E ⊗ F)`. They are the exchange map `psiLax` of the square of
the inclusions and the actions, which the adjunction determines up to homotopy.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.4, unnumbered.
Catalogue: rt-con-adjoint-pair-between-support-subcategories. -/
structure SupportColocalization {Y₁ Y₂ : Set (ss.sing X)} (h : Y₁ ⊆ Y₂)
    (A : ss.SupportAction X) where
  /-- `IndCoh_{Y₁}(Z)` is a quasi-category. -/
  quasicategory₁ : (ss.indCohWithSupport Y₁ : SSet.{u'}).Quasicategory
  /-- `IndCoh_{Y₂}(Z)` is a quasi-category. -/
  quasicategory₂ : (ss.indCohWithSupport Y₂ : SSet.{u'}).Quasicategory
  /-- `Ψ_Z^{Y₁,Y₂} : IndCoh_{Y₂}(Z) → IndCoh_{Y₁}(Z)`. -/
  psi : (ss.indCohWithSupport Y₂ : SSet.{u'}) ⟶ ss.indCohWithSupport Y₁
  /-- `Ψ_Z^{Y₁,Y₂}` is continuous. -/
  continuousExact_psi : SSet.IsContinuousExact.{w'} psi
  /-- `Ξ_Z^{Y₁,Y₂} ⊣ Ψ_Z^{Y₁,Y₂}`. -/
  adj : InfinityCat.Adjunction (ObjectProperty.homMk (ss.supportInclusion h) :
    (⟨_, quasicategory₁⟩ : SSet.QCat) ⟶ ⟨_, quasicategory₂⟩) (ObjectProperty.homMk psi)
  /-- The lax `QCoh(Z)`-linear structure `E ⊗ Ψ(F) → Ψ(E ⊗ F)` of `Ψ_Z^{Y₁,Y₂}`. -/
  psiLax : SSet.Homotopy ((S.qc X).carrier ◁ psi ≫ A.actWithSupport Y₁)
    (A.actWithSupport Y₂ ≫ psi)
  /-- The lax structure is the one that `Ψ_Z^{Y₁,Y₂}` acquires as the right adjoint of the
  `QCoh(Z)`-linear functor `Ξ_Z^{Y₁,Y₂}`. -/
  isExchangeMap_psiLax : InfinityCat.IsExchangeMap
    (ComplementaryLemmas.timesAdjunction ⟨(S.qc X).carrier, (S.qc X).isStable.1⟩ adj) adj
    (ObjectProperty.homMk (A.actWithSupport Y₁)) (ObjectProperty.homMk (A.actWithSupport Y₂))
    (CartesianMonoidalCategory.fst _ _ ≫ A.actWithSupport Y₁ ≫ ss.supportInclusion h) psiLax.h

/-- `Ξ_Z^{Y,all} : IndCoh_Y(Z) → IndCoh(Z)`: `Ξ_Z^{Y,Sing(Z)}` followed by the identification
`IndCoh_{Sing(Z)}(Z) = IndCoh(Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.6, unnumbered.
Catalogue: rt-con-adjoint-pair-indcoh-y-indcoh. -/
def supportInclusionAll (Y : Set (ss.sing X)) :
    (ss.indCohWithSupport Y : SSet.{u'}) ⟶ (S.indCoh X).carrier :=
  ss.supportInclusion (Set.subset_univ Y) ≫ (ss.indCohWithSupport Set.univ).ι

/-- The adjoint pair `Ξ_Z^{Y,all} : IndCoh_Y(Z) ⇄ IndCoh(Z) : Ψ_Z^{Y,all}`, the case
`Y₂ = Sing(Z)` of `SupportColocalization`, with the adjunction in `SSet.QCat`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.6, unnumbered.
Catalogue: rt-con-adjoint-pair-indcoh-y-indcoh. -/
structure AllSupportColocalization (Y : Set (ss.sing X)) where
  /-- `IndCoh_Y(Z)` is a quasi-category. -/
  quasicategory : (ss.indCohWithSupport Y : SSet.{u'}).Quasicategory
  /-- `Ψ_Z^{Y,all} : IndCoh(Z) → IndCoh_Y(Z)`. -/
  psi : (S.indCoh X).carrier ⟶ ss.indCohWithSupport Y
  /-- `Ξ_Z^{Y,all} ⊣ Ψ_Z^{Y,all}`. -/
  adj : Bicategory.Adjunction (ObjectProperty.homMk (ss.supportInclusionAll Y) :
    (⟨_, quasicategory⟩ : SSet.QCat) ⟶ ⟨_, (S.indCoh X).isStable.1⟩) (ObjectProperty.homMk psi)

/-- `Ξ_Z^Y : QCoh(Z) → IndCoh_Y(Z)` for `Y` containing the zero section: `Ξ_Z`, which lands in
`IndCoh_{0}(Z) ⊆ IndCoh_Y(Z)`; on compacts `QCoh(Z)^perf ↪ Coh_Y(Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.7, unnumbered.
Catalogue: rt-con-adjoint-pair-z-y-qcoh-indcoh-y-z-y. -/
def xiSupport {Y : Set (ss.sing X)} (hY : ss.zeroSection X ⊆ Y) :
    (S.qc X).carrier ⟶ ss.indCohWithSupport Y :=
  SSet.Subcomplex.lift (S.xi X) <| by
    rintro n _ ⟨σ, rfl⟩ f
    change ss.singSupp ((S.indCoh X).carrier.map f.op ((S.xi X).app n σ)) ⊆ Y
    rw [← types_comp_apply ((S.xi X).app n) ((S.indCoh X).carrier.map f.op),
      ← (S.xi X).naturality, types_comp_apply]
    exact (ss.singSupp_xi_subset _).trans hY

/-- `Ψ_Z^Y : IndCoh_Y(Z) → QCoh(Z)`: `Ψ_Z` restricted to `IndCoh_Y(Z)`, the ind-extension of
`Coh_Y(Z) ↪ Coh(Z) ↪ QCoh(Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §4.3.7, unnumbered.
Catalogue: rt-con-adjoint-pair-z-y-qcoh-indcoh-y-z-y. -/
def psiSupport (Y : Set (ss.sing X)) : (ss.indCohWithSupport Y : SSet.{u'}) ⟶ (S.qc X).carrier :=
  (ss.indCohWithSupport Y).ι ≫ S.psi X

end AlgebraicGeometry.SheafCategories.SingularSupport

namespace CategoryTheory

/-- Bezrukavnikov's `Ψ : D → Fun(Pᵒᵖ, Ab)` opposite to a full embedding `Φ : P → D` of the
perfect (⸢test⸣) objects: `F ↦ Hom_D(Φ(-), F)`, the additive Yoneda functor restricted along `Φ`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.2,
unnumbered, p. 12.
Catalogue: rt-con-functors-direction-opposite-perf. -/
def restrictedPreadditiveYoneda {P : Type u₁} [Category.{v} P] {D : Type u₂} [Category.{v} D]
    [Preadditive D] (Φ : P ⥤ D) : D ⥤ Pᵒᵖ ⥤ AddCommGrpCat.{v} :=
  preadditiveYoneda ⋙ (Functor.whiskeringLeft Pᵒᵖ Dᵒᵖ AddCommGrpCat.{v}).obj Φ.op

/-- The conjugate (fake-op) functor `F^fake-op = (F^R)^∨ : C₁^∨ → C₂^∨` of `F ⊣ F^R`, with
`C^∨` the continuous (colimit-preserving) functors `C ⥤ 𝒱`: precomposition `φ ↦ φ ∘ F^R`, for
`F^R` continuous.
See more: Gaitsgory et al., GLC II: Kac–Moody localization and the FLE, §§13.4.5–13.4.6, p. 165.
Catalogue: rt-con-conjugate-functor-canonical-comparison-map-duality-units. -/
def Adjunction.fakeOp {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
    {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} (_adj : F ⊣ G) [PreservesColimitsOfSize.{w, w₀} G]
    (𝒱 : Type u₃) [Category.{v₃} 𝒱] :
    ObjectProperty.FullSubcategory (fun H : C₁ ⥤ 𝒱 => PreservesColimitsOfSize.{w, w₀} H) ⥤
      ObjectProperty.FullSubcategory (fun H : C₂ ⥤ 𝒱 => PreservesColimitsOfSize.{w, w₀} H) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft C₂ C₁ 𝒱).obj G)
    fun H => by
      have := H.property
      exact inferInstanceAs (PreservesColimitsOfSize.{w, w₀} (G ⋙ H.obj))

end CategoryTheory
