/-
Bundles over affine test schemes as families on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Bundles over affine test schemes

For a two-chart cover of the curve every bundle over an affine test scheme is the bundle of a
family on the two charts, and the maps between such bundles are the maps of the families in the
other order.

## Main definitions

* `ClassicalLanglands.BunG.Model`: a torsor realising a family, as an object of the stack.
* `ClassicalLanglands.BunG.Model.map`: the map of bundles of a map of families.

## Main results

* `ClassicalLanglands.BunG.Model.exists_map`, `ClassicalLanglands.BunG.Model.map_injective`.
* `ClassicalLanglands.BunG.exists_model_iso`: all bundles over affine test schemes are of this form.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  [CommRing R''] [Algebra k R'']

/-- A torsor on `X × Spec R` realising a family over `R`. -/
structure Model (T : TwoChartTorsor H C.toTwoChartCurve R) where
  /-- The torsor. -/
  E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))
  /-- The restriction to the first chart. -/
  q₀ : T.P₀.torsor.tot ⟶ E.tot
  /-- The restriction to the second chart. -/
  q₁ : T.P₁.torsor.tot ⟶ E.tot
  /-- It realises the family. -/
  isRealisation : IsRealisation E T q₀ q₁

/-- Every family has a model. -/
theorem nonempty_model (T : TwoChartTorsor H C.toTwoChartCurve R) : Nonempty (Model T) := by
  obtain ⟨E, q₀, q₁, h⟩ := exists_isRealisation_torsor T
  exact ⟨⟨E, q₀, q₁, h⟩⟩

namespace Model

variable {T : TwoChartTorsor H C.toTwoChartCurve R}
  {T' : TwoChartTorsor H C.toTwoChartCurve R'} {T'' : TwoChartTorsor H C.toTwoChartCurve R''}

/-- The bundle of a model. -/
abbrev obj (M : Model T) : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
  ⟨(Spec (.of R)).asOver (Spec (.of k)), M.E⟩

/-- The map of bundles of a map of families. -/
def map (M : Model T) (M' : Model T') {f : R →ₐ[k] R'} (φ : TwoChartTorsor.Hom f T T') :
    M'.obj ⟶ M.obj where
  base := algHomEquivSpec f
  map :=
    have h := (M.isRealisation.existsUnique_map M'.isRealisation φ).choose_spec.1
    ⟨(M.isRealisation.existsUnique_map M'.isRealisation φ).choose, h.1.isPullback, h.1.act⟩

theorem map_base (M : Model T) (M' : Model T') {f : R →ₐ[k] R'}
    (φ : TwoChartTorsor.Hom f T T') : (M.map M' φ).base = algHomEquivSpec f :=
  rfl

theorem map_spec (M : Model T) (M' : Model T') {f : R →ₐ[k] R'}
    (φ : TwoChartTorsor.Hom f T T') :
    IsBaseChange M'.E M.E (X ◁ algHomEquivSpec f) (M.map M' φ).map.hom ∧
      M'.q₀ ≫ (M.map M' φ).map.hom = φ.hom₀.specMap ≫ M.q₀ ∧
        M'.q₁ ≫ (M.map M' φ).map.hom = φ.hom₁.specMap ≫ M.q₁ :=
  (M.isRealisation.existsUnique_map M'.isRealisation φ).choose_spec.1

/-- The map of a composite is the composite of the maps in the other order. -/
theorem map_comp (M : Model T) (M' : Model T') (M'' : Model T'') {f : R →ₐ[k] R'}
    {g : R' →ₐ[k] R''} (φ : TwoChartTorsor.Hom f T T') (ψ : TwoChartTorsor.Hom g T' T'') :
    M.map M'' (ψ.comp φ) = M'.map M'' ψ ≫ M.map M' φ := by
  obtain ⟨hψ, hψ₀, hψ₁⟩ := M'.map_spec M'' ψ
  obtain ⟨hφ, hφ₀, hφ₁⟩ := M.map_spec M' φ
  have hb : algHomEquivSpec (g.comp f) = algHomEquivSpec g ≫ algHomEquivSpec f :=
    algHomEquivSpec_comp g f
  refine Bun.Hom.ext' hb ((M.isRealisation.existsUnique_map M''.isRealisation (ψ.comp φ)).unique
    (M.map_spec M'' _) ⟨?_, ?_, ?_⟩)
  · rw [hb, MonoidalCategory.whiskerLeft_comp]
    exact hψ.comp hφ
  · rw [Bun.comp_hom, reassoc_of% hψ₀, hφ₀, ← Category.assoc]
    exact congrArg (· ≫ M.q₀) (algHomEquivSpec_comp _ _).symm
  · rw [Bun.comp_hom, reassoc_of% hψ₁, hφ₁, ← Category.assoc]
    exact congrArg (· ≫ M.q₁) (algHomEquivSpec_comp _ _).symm

/-- Every map of bundles of models comes from a map of families. -/
theorem exists_map (M : Model T) (M' : Model T') (u : M'.obj ⟶ M.obj) :
    ∃ (f : R →ₐ[k] R') (φ : TwoChartTorsor.Hom f T T'), M.map M' φ = u := by
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective u.base
  have hu : IsBaseChange M'.E M.E (X ◁ algHomEquivSpec f) u.map.hom := by
    rw [hf]
    exact ⟨u.map.isPullback, u.map.act_hom⟩
  obtain ⟨φ, ⟨h₀, h₁⟩, -⟩ := M.isRealisation.existsUnique_hom M'.isRealisation hu
  exact ⟨f, φ, Bun.Hom.ext' hf ((M.isRealisation.existsUnique_map M'.isRealisation φ).unique
    (M.map_spec M' φ) ⟨hu, h₀.symm, h₁.symm⟩)⟩

/-- Maps of families with the same map of bundles are equal. -/
theorem map_injective (M : Model T) (M' : Model T') {f f' : R →ₐ[k] R'}
    (φ : TwoChartTorsor.Hom f T T') (φ' : TwoChartTorsor.Hom f' T T')
    (h : M.map M' φ = M.map M' φ') :
    f = f' ∧ φ.map₀ = φ'.map₀ ∧ φ.map₁ = φ'.map₁ ∧ φ.map = φ'.map := by
  obtain rfl : f = f' := algHomEquivSpec.injective (congrArg Bun.Hom.base h)
  obtain ⟨hφ, hφ₀, hφ₁⟩ := M.map_spec M' φ
  obtain ⟨-, hφ'₀, hφ'₁⟩ := M.map_spec M' φ'
  rw [← h] at hφ'₀ hφ'₁
  obtain rfl := (M.isRealisation.existsUnique_hom M'.isRealisation hφ).unique
    ⟨hφ₀.symm, hφ₁.symm⟩ ⟨hφ'₀.symm, hφ'₁.symm⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

end Model

namespace Model

variable {T : TwoChartTorsor H C.toTwoChartCurve R} {T' : TwoChartTorsor H C.toTwoChartCurve R'}

/-- Agreeing maps of families have one map of bundles. -/
theorem map_congr (M : Model T) (M' : Model T') {f f' : R →ₐ[k] R'}
    {φ : TwoChartTorsor.Hom f T T'} {φ' : TwoChartTorsor.Hom f' T T'}
    (h : f = f' ∧ φ.map₀ = φ'.map₀ ∧ φ.map₁ = φ'.map₁ ∧ φ.map = φ'.map) :
    M.map M' φ = M.map M' φ' := by
  obtain ⟨rfl, h₀, h₁, h₂⟩ := h
  rw [TwoChartTorsor.Hom.ext h₀ h₁ h₂]

end Model

variable (C) in
/-- Bundles restrict to models along maps from affine schemes into their test schemes. -/
theorem exists_model_hom (z : Bun X ((Spec (.of H)).asOver (Spec (.of k))))
    (j : (Spec (.of R)).asOver (Spec (.of k)) ⟶ z.base) :
    ∃ (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T) (u : M.obj ⟶ z), u.base = j := by
  obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_family C (z.torsor.pullback (X ◁ j))
  exact ⟨T, ⟨_, q₀, q₁, h⟩, { base := j, map := .ofPullback _ _ }, rfl⟩

omit [IsAlgClosed k] in
/-- An algebra structure on the functions of an affine scheme over `k`, with its map. -/
theorem exists_algebra_hom {S : Over (Spec (CommRingCat.of k))} {A : Type u} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ S.left) :
    ∃ (_ : Algebra k A) (i : (Spec (.of A)).asOver (Spec (.of k)) ⟶ S), i.left = j := by
  let : Algebra k A := (Spec.preimage (j ≫ S.hom)).hom.toAlgebra
  exact ⟨this, Over.homMk j (Spec.map_preimage _).symm, rfl⟩

variable (C) in
/-- **Bundles over affine test schemes are bundles of models.** -/
theorem exists_model_iso (z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) [IsAffine z.base.left] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (T : TwoChartTorsor H C.toTwoChartCurve R) (M : Model T), Nonempty (M.obj ≅ z) := by
  obtain ⟨_, i, hi⟩ := exists_algebra_hom (S := z.base) z.base.left.isoSpec.inv
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C z i
  have : IsIso ((Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).map u) := by
    have : IsIso ((Over.forget _).map u.base) := by
      rw [hu, Over.forget_map, hi]
      exact Iso.isIso_inv z.base.left.isoSpec
    exact isIso_of_reflects_iso u.base (Over.forget _)
  have := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) u
  exact ⟨_, inferInstance, inferInstance, T, M, ⟨asIso u⟩⟩

end ClassicalLanglands.BunG
