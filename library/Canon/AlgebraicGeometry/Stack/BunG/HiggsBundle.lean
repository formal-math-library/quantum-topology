import Canon.AlgebraicGeometry.DModule.LambdaModule
import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability.Higgs
import Mathlib.CategoryTheory.Abelian.Images

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

set_option hygiene false in
local notation "Coh" => SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)
set_option hygiene false in
local notation "𝒫" => _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)

/-- The twist `E ↦ E ⊗ Q` by a presheaf of `𝒪_X`-modules: sheafification of `U ↦ E(U) ⊗ Q(U)`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 14.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-higgs-sheaf. -/
def Modules.twist (Q : 𝒫) : X.Modules ⥤ X.Modules :=
  SheafOfModules.forget.{u} X.ringCatSheaf ⋙ MonoidalCategory.tensorRight (C := 𝒫) Q ⋙
    @PresheafOfModules.sheafification.{u} _ _ _ _ _ (𝟙 X.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
      (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _

/-- `ψ : E ⟶ E ⊗ Q` is integrable (`ψ ∧ ψ = 0`): `ψ²` is invariant under the swap `τ` of the `Q`
factors, i.e. `ψ² ≫ φ = ψ² ≫ φ'` whenever `φ = φ' ∘ τ` (tested through the units `j`).
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 14.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-higgs-sheaf. -/
def Modules.IsIntegrableOperator (Q : 𝒫) {E : X.Modules} (ψ : E ⟶ (Modules.twist Q).obj E) :
    Prop :=
  let η := (@PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _ (𝟙 X.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).unit
  let ι : X.Modules ⥤ 𝒫 :=
    SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)
  let E₀ : 𝒫 := (SheafOfModules.forget _).obj E
  let E₁ : 𝒫 := (SheafOfModules.forget _).obj ((Modules.twist Q).obj E)
  let η₁ : E₀ ⊗ Q ⟶ ι.obj ((Modules.twist Q).obj E) := η.app (E₀ ⊗ Q : 𝒫)
  let η₂ : E₁ ⊗ Q ⟶ ι.obj ((Modules.twist Q).obj ((Modules.twist Q).obj E)) :=
    η.app (E₁ ⊗ Q : 𝒫)
  let j : (E₀ ⊗ Q) ⊗ Q ⟶ ι.obj ((Modules.twist Q).obj ((Modules.twist Q).obj E)) :=
    (show (E₀ ⊗ Q) ⊗ Q ⟶ E₁ ⊗ Q from η₁ ▷ Q) ≫ η₂
  ∀ (G : X.Modules) (φ φ' : (Modules.twist Q).obj ((Modules.twist Q).obj E) ⟶ G),
    j ≫ ι.map φ = ((α_ E₀ Q Q).hom ≫ (E₀ ◁ (β_ Q Q).hom) ≫ (α_ E₀ Q Q).inv) ≫ j ≫ ι.map φ' →
    ψ ≫ (Modules.twist Q).map ψ ≫ φ = ψ ≫ (Modules.twist Q).map ψ ≫ φ'

/-- The Higgs field `θ : E → E ⊗ Ω¹` of a Higgs sheaf is integrable: `θ ∧ θ = 0`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 14.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-higgs-sheaf. -/
def HiggsSheaf.IsIntegrable {H : X.HilbertPolynomialData} (E : X.HiggsSheaf H) : Prop :=
  Modules.IsIntegrableOperator
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' H.baseFieldToPresheaf)
    (E := E.sheaf) E.field

/-- An `Ω¹`-valued quasi-coherent Higgs sheaf `(E, φ)`: `φ : E → E ⊗ Ω¹` with `φ ∧ φ = 0`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 14.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-higgs-sheaf. -/
structure QuasicoherentHiggsSheaf (X : Scheme.{u}) (H : X.HilbertPolynomialData)
    extends X.HiggsSheaf H where
  isQuasicoherent : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) sheaf
  integrable : toHiggsSheaf.IsIntegrable

/-- A Higgs bundle: `E` coherent and locally free, `θ : E → E ⊗ Ω¹_{X/k}` with `θ ∧ θ = 0`.
See more: donagi-pantev-langlands-hitchin, §2, unnumbered, p. 12.
Catalogue: rt-def-higgs-bundle. -/
structure HiggsBundle (X : Scheme.{u}) (H : X.HilbertPolynomialData) extends X.HiggsSheaf H where
  coherent : Coh sheaf
  isLocallyFree : SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) sheaf
  integrable : toHiggsSheaf.IsIntegrable

/-- `E^c = (E, -θ)`, the action of `ζ = -1 ∈ ℂ^*` on the Higgs field.
See more: simpson-1992-higgs-local-systems, §2 (Real representations), prose.
Catalogue: rt-def-higgs-bundle-e-c. -/
def HiggsSheaf.conj {H : X.HilbertPolynomialData} (E : X.HiggsSheaf H) : X.HiggsSheaf H :=
  ⟨E.sheaf, -E.field⟩

/-- A Hitchin pair (Λ_V-module) for `V`: a coherent `E` with `θ : E → E ⊗ V`, `θ ∧ θ = 0`.
See more: simpson-moduli-i, p. 86, prose (⸢Higgs bundles⸣).
Catalogue: rt-def-hitchin-pair. -/
structure Modules.HitchinPair (V : X.Modules) extends V.SheafWithOperator where
  coherent : Coh sheaf
  integrable : Modules.IsIntegrableOperator ((SheafOfModules.forget _).obj V) (E := sheaf) operator

namespace HiggsSheaf

variable {H : X.HilbertPolynomialData}

/-- `E ≅ F₀ ⊕ ⋯ ⊕ F_k` as Higgs sheaves (at least one summand), every `Fᵢ` satisfying `P`: the
inclusion of each summand commutes with the Higgs fields.
See more: simpson-1992-higgs-local-systems, p. 19, prose.
Catalogue: rt-def-polystable-higgs-bundle. -/
def IsDirectSumOf (P : X.HiggsSheaf H → Prop) (E : X.HiggsSheaf H) : Prop :=
  ∃ (k : ℕ) (F : Fin (k + 1) → X.HiggsSheaf H) (e : ∐ (fun i => (F i).sheaf) ≅ E.sheaf),
    ∀ i, P (F i) ∧ (F i).field ≫ H.kaehlerTwist.map (Sigma.ι (fun i => (F i).sheaf) i ≫ e.hom) =
      (Sigma.ι (fun i => (F i).sheaf) i ≫ e.hom) ≫ E.field

/-- `E` is polystable: a direct sum of stable Higgs sheaves of the slope of `E`.
See more: simpson-1992-higgs-local-systems, p. 19, prose.
Catalogue: rt-def-polystable-higgs-bundle. -/
def IsPolystable (E : X.HiggsSheaf H) : Prop :=
  E.IsDirectSumOf fun F => F.IsStable ∧ H.bundleSlope F.sheaf = H.bundleSlope E.sheaf

end HiggsSheaf

/-- A system of Hodge bundles: a Higgs bundle with `E = ⊕_{(p,q) ∈ s} E^{p,q}` (locally free
pieces, given by inclusions and projections) and `θ(E^{p,q}) ⊆ E^{p-1,q+1} ⊗ Ω¹`.
See more: simpson-1992-higgs-local-systems, §4, unnumbered.
See more: simpson-moduli-ii, p. 76, prose (in the proof of Lemma 11.9).
Catalogue: rt-def-system-hodge-bundles. -/
structure SystemOfHodgeBundles (X : Scheme.{u}) (H : X.HilbertPolynomialData)
    extends X.HiggsBundle H where
  /-- The bidegrees `(p, q)` that occur. -/
  support : Finset (ℤ × ℤ)
  /-- `E^{p,q}`, with `incl : E^{p,q} ↪ E` and `proj : E ↠ E^{p,q}`. -/
  piece : ℤ × ℤ → X.Modules
  incl : ∀ i, piece i ⟶ sheaf
  proj : ∀ i, sheaf ⟶ piece i
  incl_proj_self : ∀ i, incl i ≫ proj i = 𝟙 _
  incl_proj_ne : ∀ i j, i ≠ j → incl i ≫ proj j = 0
  sum_proj_incl : ∑ i ∈ support, proj i ≫ incl i = 𝟙 sheaf
  isLocallyFree_piece : ∀ i, SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) (piece i)
  field_piece : ∀ i j, j ≠ (i.1 - 1, i.2 + 1) → incl i ≫ field ≫ H.kaehlerTwist.map (proj j) = 0

end AlgebraicGeometry.Scheme
