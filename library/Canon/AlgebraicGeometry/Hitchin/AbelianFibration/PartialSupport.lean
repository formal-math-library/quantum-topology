import Canon.AlgebraicGeometry.Perfectoid.Diamond.HyperbolicLocalization

universe w u v u₂ v₂

open CategoryTheory Limits

/-- A function `a ∈ 𝒪(T)` is *topologically nilpotent*: its powers converge to `0`. The rings of `P`
carry no topology, so the limit is seen in a family: there are maps `sₙ : T ⟶ Z` that converge
pointwise to `s : T ⟶ Z`, and a function `Φ` on `Z` with `Φ ∘ sₙ = aⁿ` and `Φ ∘ s = 0`. On perfectoid
spaces this is the usual notion: for `aⁿ → 0` take `Z = T × (ℕ ∪ {∞})`, and conversely `|Φ|` is small
near `s(t)`, so `|a(t)|ⁿ = |Φ(sₙ(t))|` is small for large `n`.
See more: fargues-scholze-geometrization, Proposition IV.6.6 (pseudo-uniformizers). -/
def ComplementaryLemmas.IsTopologicallyNilpotent {C : Type u} [Category.{v} C]
    (P : AlgebraicGeometry.Perfectoid.PerfdData.{u, v, w} C) {T : Cᵒᵖ} (a : P.ring.obj T) : Prop :=
  ∃ (Z : C) (s' : ℕ → (T.unop ⟶ Z)) (s : T.unop ⟶ Z) (Φ : P.ring.obj (.op Z)),
    (∀ t, Filter.Tendsto (fun n ↦ P.space.map (s' n) t) .atTop (nhds (P.space.map s t))) ∧
      (∀ n, P.ring.map (s' n).op Φ = a ^ n) ∧ P.ring.map s.op Φ = 0

namespace AlgebraicGeometry.Perfectoid.PerfdData

variable {C : Type u} [Category.{v} C] (P : PerfdData.{u, v, w} C)

/-- The data that Proposition IV.6.6 extracts from `f : Y → S` with a `𝔾_m`-action, for `f`
partially proper through the maps `Spa(R, R°) → Spa(R, R⁺)` of `L` (a `TranslationDomain`):
* the `𝔾_m`-action on `Y` over `S`, and a pseudo-uniformizer `ϖ ∈ 𝔾_m(S)` (a topologically
  nilpotent unit) whose action is the automorphism `γ` of `Y` over `S`;
* the quasicompact open `W ⊆ Y`, the image of the closed annulus `{|ϖ| ≤ |x| ≤ 1} ×_S V`, whose
  translates `γ^m(W)`, `m ∈ ℤ`, cover `Y` v-locally and whose unions of translates
  `⋃_{m ≥ -n} γ^m(W)` (v-sheafified) are open.
`S` is any presheaf (the source's `S = Spa C` is not carried), and that `Y/𝔾_m` is qcqs is not
carried.
See more: fargues-scholze-geometrization, Remark IV.6.7.
Catalogue: nt-not-notation-r-c-y-a-for-partial-compactly-supported-cohomology. -/
structure GmPartialSupport (L : P.PowerBoundedLocus) {Y S : Cᵒᵖ ⥤ Type v} (f : Y ⟶ S)
    extends TranslationDomain P L f where
  /-- The action of `𝔾_m` on `Y` over `S`. -/
  action : GmAction P f
  /-- The unit `ϖ ∈ 𝔾_m(S)`: a unit of `𝒪(T)` for each `s ∈ S(T)`. -/
  varpi (T : Cᵒᵖ) : S.obj T → (P.ring.obj T)ˣ
  /-- `ϖ` is natural in `T` (a map `S → 𝔾_m`). -/
  map_varpi {T T' : Cᵒᵖ} (g : T ⟶ T') (s : S.obj T) :
    Units.map (P.ring.map g).hom.toMonoidHom (varpi T s) = varpi T' (S.map g s)
  /-- `ϖ` is topologically nilpotent. This tells the two ends of `Y` apart: `ϖ⁻¹` is not. -/
  isTopologicallyNilpotent_varpi (T : Cᵒᵖ) (s : S.obj T) :
    ComplementaryLemmas.IsTopologicallyNilpotent P (varpi T s : P.ring.obj T)
  /-- `γ` is the action of `ϖ`: `γ(y) = ϖ(f(y)) • y`. -/
  γ_hom_app (T : Cᵒᵖ) (y : Y.obj T) :
    γ.hom.app T y = (letI := action.act T; varpi T (f.app T y) • y)

namespace GmPartialSupport

variable {P} {L : P.PowerBoundedLocus} {Y S : Cᵒᵖ ⥤ Type v} {f : Y ⟶ S}
  (X : GmPartialSupport P L f)

/-- The exhaustion `V_n = ⋃_{m ≥ -n} γ^m(W)` (v-sheafified) of `Y` by opens, increasing in `n`:
the library's `TranslationDomain.exhaustion`. It is the image of `U_n ×_S V`,
`U_n = {|x| ≤ |ϖ|^{-n}} ⊆ 𝔾_m`. Each `V_n` contains the end `⋃_{m > 0} γ^m(W)` and is cut off
towards the end `⋃_{m < 0} γ^m(W)`.
See more: fargues-scholze-geometrization, Remark IV.6.7.
Catalogue: nt-not-notation-r-c-y-a-for-partial-compactly-supported-cohomology. -/
abbrev opens : ℕ ⥤ ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := Y)) :=
  X.toTranslationDomain.exhaustion

variable {sm : CohomologicalSmoothness C} {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂}
  [∀ X, Category.{v₂} (D X)] {T : P.SheafTheory sm D}

/-- Partial compactly supported cohomology `RΓc⁺(Y, A) := colim_n Rf_*(j_{n!} j_n^* A)` of
`A ∈ D(Y)`, in `D(S) = D(Λ)` at a geometric point `S = Spa C`: the value at `A` of the library's
`TranslationDomain.auxiliaryFunctor` (the functor of Proposition IV.6.6), where `j_{n!} j_n^*` is
`T.supported Y` at `V_n` and `RΓ(Y, -) = Rf_*` is `T.pushforward f`. The colimit is the one in stable
∞-categories, along the lift `E` of the functors `A ↦ Rf_*(j_!(A|_U))` to these. `RΓc⁺` is compactly
supported towards the end `⋃_{m < 0} γ^m(W)` of `Y`, and not towards the end `⋃_{m > 0} γ^m(W)`.
See more: fargues-scholze-geometrization, Remark IV.6.7.
Catalogue: nt-not-notation-r-c-y-a-for-partial-compactly-supported-cohomology. -/
noncomputable def cohomologyPlus.{w'} (E : ComplementaryLemmas.StableLift.{w'}
    (ComplementaryLemmas.pushforwardSupported T (Functor.whiskerRight f typeToCat)))
    (A : D (Y ⋙ typeToCat)) : D (S ⋙ typeToCat) :=
  (X.toTranslationDomain.auxiliaryFunctor E).obj A

@[inherit_doc cohomologyPlus]
scoped notation "RΓc⁺(" X ", " T ", " A ")" => GmPartialSupport.cohomologyPlus X T A

end GmPartialSupport

end AlgebraicGeometry.Perfectoid.PerfdData
