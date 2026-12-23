import Canon.AlgebraicGeometry.Modules.CoherentSheaf.Stability

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

set_option hygiene false in
/-- Coherence (finite presentation) of an `𝒪_X`-module. -/
local notation "Coh" => SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)

/-- A Higgs sheaf `(E, θ)` on `X` over `k` (`H.structureMorphism : X ⟶ Spec k`): a sheaf `E` with
a Higgs field `θ : E → E ⊗ Ω¹_{X/k}` (`H.kaehlerTwist`).
No integrability condition `θ ∧ θ = 0` and no coherence of `E` is imposed. This is a sheaf with
an `Ω¹`-valued operator. Statements that need a Higgs sheaf in the full sense must add both
conditions. The stability predicates here add coherence, and integrability is added in
`Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle`.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
structure HiggsSheaf (X : Scheme.{u}) (H : X.HilbertPolynomialData) where
  /-- The underlying sheaf `E`. -/
  sheaf : X.Modules
  /-- The Higgs field `θ`. -/
  field : sheaf ⟶ H.kaehlerTwist.obj sheaf

namespace HiggsSheaf

variable {H : X.HilbertPolynomialData} (E : X.HiggsSheaf H)

/-- A subsheaf `F ⊂ E` is `θ`-invariant if `θ` maps `F` into `F ⊗ Ω¹_{X/k}`.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
def IsInvariant (F : Subobject E.sheaf) : Prop :=
  ∃ θF : (F : X.Modules) ⟶ H.kaehlerTwist.obj F,
    θF ≫ H.kaehlerTwist.map F.arrow = F.arrow ≫ E.field

/-- `(E, θ)` is semistable if `E` is coherent, pure of positive rank, and `μ(F) ≤ μ(E)` for the
bundle slope `μ = deg / rk` and every `θ`-invariant coherent subsheaf `F` of positive rank.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
def IsSemistable : Prop :=
  Coh E.sheaf ∧ E.sheaf.IsPure ∧ 0 < H.genericRank E.sheaf ∧ ∀ F : Subobject E.sheaf,
    E.IsInvariant F → Coh (F : X.Modules) → 0 < H.genericRank F →
      H.bundleSlope F ≤ H.bundleSlope E.sheaf

/-- `(E, θ)` is stable if it is semistable and `μ(F) < μ(E)` for every `θ`-invariant coherent
subsheaf `F` with `0 < rk F < rk E`.
See more: simpson-1992-higgs-local-systems, §0, p.6, prose.
Catalogue: rt-def-stability-condition. -/
def IsStable : Prop :=
  E.IsSemistable ∧ ∀ F : Subobject E.sheaf, E.IsInvariant F → Coh (F : X.Modules) →
    0 < H.genericRank F → H.genericRank F < H.genericRank E.sheaf →
      H.bundleSlope F < H.bundleSlope E.sheaf

end HiggsSheaf

end AlgebraicGeometry.Scheme
