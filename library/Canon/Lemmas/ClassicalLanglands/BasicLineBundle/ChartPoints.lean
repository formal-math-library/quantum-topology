/-
Trivialised torsors on a curve in families on two charts.
-/
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model

/-!
# Trivialisations over the first chart

A torsor on `X × S` with a trivialisation that is given at least over the first of two charts of the
curve `X` gives for every affine scheme over `S` a family of torsors on the two charts with a point
of the first torsor over the functions on the chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian ClassicalLanglands
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace Supplements

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- The section of a torsor on an affine scheme given by a point over the functions. -/
def pointSection {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (τ : P →ₐ[B] B) : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.torsor.tot :=
  algHomEquivSpec (τ.restrictScalars k)

/-- It is a section. -/
theorem pointSection_proj {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    (τ : P →ₐ[B] B) : pointSection τ ≫ P.torsor.proj = 𝟙 _ :=
  (algHomEquivSpec_comp _ _).symm.trans
    ((congrArg algHomEquivSpec (AlgHom.ext τ.commutes)).trans algHomEquivSpec_id)

variable [IsAlgClosed k] {X S U : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {j : U ⟶ X ⊗ S}
  (t : TrivialisedTorsor ((Spec (.of H)).asOver (Spec (.of k))) j)
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}

/-- The point `τ` of the first torsor of a family is the inverse image of the trivialisation. -/
def IsChartPoint (M : Model T) (u : M.obj ⟶ ⟨S, t.torsor⟩)
    (τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀) : Prop :=
  ∃ l : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ U,
    l ≫ j = C.chart₀ R ≫ X ◁ u.base ∧ pointSection τ ≫ M.q₀ ≫ u.map.hom = l ≫ t.triv

variable {t}

/-- The first torsor of a family is an inverse image. -/
theorem isBaseChange_comp (M : Model T) (u : M.obj ⟶ ⟨S, t.torsor⟩) :
    IsBaseChange T.P₀.torsor t.torsor (C.chart₀ R ≫ X ◁ u.base) (M.q₀ ≫ u.map.hom) :=
  M.isRealisation.isBaseChange₀.comp ⟨u.map.isPullback, u.map.act_hom⟩

/-- There is such a point if the trivialisation is given over the first chart. -/
theorem exists_isChartPoint (M : Model T) (u : M.obj ⟶ ⟨S, t.torsor⟩)
    {l : (Spec (.of (R ⊗[k] C.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶ U}
    (hl : l ≫ j = C.chart₀ R ≫ X ◁ u.base) : ∃ τ, IsChartPoint t M u τ := by
  have h := (isBaseChange_comp M u).isPullback
  have hw : (l ≫ t.triv) ≫ t.torsor.proj = 𝟙 _ ≫ C.chart₀ R ≫ X ◁ u.base := by
    rw [Category.assoc, t.triv_proj, hl, Category.id_comp]
  obtain ⟨σ, hσ⟩ := algHomEquivSpec.surjective
    (h.lift _ _ hw : _ ⟶ (Spec (.of T.P₀.A)).asOver (Spec (.of k)))
  have hσ' : σ.comp (IsScalarTower.toAlgHom k _ T.P₀.A) = AlgHom.id k _ := by
    refine algHomEquivSpec.injective ?_
    rw [algHomEquivSpec_comp, hσ, algHomEquivSpec_id]
    exact h.lift_snd _ _ hw
  refine ⟨{ σ with commutes' := DFunLike.congr_fun hσ' }, l, hl, ?_⟩
  exact (congrArg (· ≫ M.q₀ ≫ u.map.hom) hσ).trans (h.lift_fst _ _ hw)

/-- **The points are compatible with maps of families.** -/
theorem IsChartPoint.map_apply [Mono j] {M : Model T} {M' : Model T'} {φ : R →ₐ[k] R'}
    {h : TwoChartTorsor.Hom φ T T'} {u : M.obj ⟶ ⟨S, t.torsor⟩}
    {τ : T.P₀ →ₐ[R ⊗[k] C.toTwoChartCurve.A₀] R ⊗[k] C.toTwoChartCurve.A₀}
    (hτ : IsChartPoint t M u τ)
    {τ' : T'.P₀ →ₐ[R' ⊗[k] C.toTwoChartCurve.A₀] R' ⊗[k] C.toTwoChartCurve.A₀}
    (hτ' : IsChartPoint t M' (M.map M' h ≫ u) τ') (x : T.P₀) :
    τ' (h.map₀ x) = Algebra.TensorProduct.map φ (AlgHom.id k _) (τ x) := by
  obtain ⟨l, hl, e⟩ := hτ
  obtain ⟨l', hl', e'⟩ := hτ'
  let p := Algebra.TensorProduct.map φ (AlgHom.id k C.toTwoChartCurve.A₀)
  have hll : l' = algHomEquivSpec p ≫ l := by
    rw [← cancel_mono j, hl', Category.assoc, hl, ← Category.assoc (algHomEquivSpec p),
      C.map_chart₀ φ, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rfl
  have key : pointSection τ' ≫ h.hom₀.specMap = algHomEquivSpec p ≫ pointSection τ := by
    refine (isBaseChange_comp M u).isPullback.hom_ext ?_ ?_
    · have h₃ := reassoc_of% (M.map_spec M' h).2.1
      rw [Category.assoc, Category.assoc, e, ← h₃, ← Category.assoc (algHomEquivSpec p), ← hll]
      exact e'
    · refine (congrArg (· ≫ T.P₀.torsor.proj) (algHomEquivSpec_comp _ _)).symm.trans
        ((algHomEquivSpec_comp _ _).symm.trans
          ((congrArg algHomEquivSpec (AlgHom.ext fun b => ?_)).trans
          ((algHomEquivSpec_comp _ _).trans (congrArg (· ≫ T.P₀.torsor.proj)
            (algHomEquivSpec_comp p (τ.restrictScalars k))))))
      exact (congrArg τ' (h.map_algebraMap₀ b)).trans ((τ'.commutes _).trans
        (congrArg p (τ.commutes b)).symm)
  exact DFunLike.congr_fun (algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
    (key.trans (algHomEquivSpec_comp _ _).symm))) x

end Supplements
