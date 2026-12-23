import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf
import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf.RestrictedYoneda
import Canon.AlgebraicTopology.KTheory.Noncommutative.StableLocalization
import Canon.AlgebraicTopology.Quasicategory.Stable.Morita
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence


universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section
namespace SSet

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒞" => quasicategoryOfQuasicategories.{u + 1}

def quasicategoryOfQuasicategories.functorOfEdge {a c : 𝒞 _⦋0⦌} (f : Edge a c) :
    (a.obj ⟨⟨0⟩⟩).obj ⟶ (c.obj ⟨⟨0⟩⟩).obj :=
  eqToHom (congrArg (fun x : 𝒞 _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) f.src_eq.symm) ≫
    edgeFunctor f.edge ≫ eqToHom (congrArg (fun x : 𝒞 _⦋0⦌ => (x.obj ⟨⟨0⟩⟩).obj) f.tgt_eq)

open quasicategoryOfQuasicategories in
def IsSplitExactEdges {a c b : 𝒞 _⦋0⦌} (f : Edge a c) (g : Edge c b) (j : Edge b c) : Prop :=
  IsSplitExact.{u} Cardinal.aleph0 (functorOfEdge f) (functorOfEdge g) ∧
    ∃ adj : Bicategory.Adjunction (ObjectProperty.homMk (functorOfEdge g) :
      (⟨_, (c.obj ⟨⟨0⟩⟩).property⟩ : QCat.{u + 1}) ⟶ ⟨_, (b.obj ⟨⟨0⟩⟩).property⟩)
      (ObjectProperty.homMk (functorOfEdge j)), IsIso adj.counit

def catEx : (𝒞).Subcomplex where
  obj n := {σ | (∀ i : ⦋0⦌ ⟶ n.unop,
      CatEx.Obj.{u, u + 1} Cardinal.aleph0 ((((𝒞).map i.op σ).obj ⟨⟨0⟩⟩).obj)) ∧
    ∀ e : ⦋1⦌ ⟶ n.unop, PreservesCardinalSmallColimits.{u} Cardinal.aleph0
      (quasicategoryOfQuasicategories.edgeFunctor ((𝒞).map e.op σ))}
  map f σ hσ := by
    obtain ⟨h₀, h₁⟩ := hσ
    refine (show _ ∧ _ from ⟨fun i => ?_, fun e => ?_⟩)
    · have h := h₀ (i ≫ f.unop)
      rwa [show (i ≫ f.unop).op = f ≫ i.op from rfl, Functor.map_comp_apply] at h
    · have h := h₁ (e ≫ f.unop)
      rwa [show (e ≫ f.unop).op = f ≫ e.op from rfl, Functor.map_comp_apply] at h

def splitCofiberEdges {D : (catPerf.{u + 1} : SSet.{u + 2}).Subcomplex} {X : SSet.{u + 2}}
    (Φ : (D : SSet.{u + 2}) ⟶ X) (s : X _⦋1⦌) : Prop :=
  ∃ (a c b : (D : SSet.{u + 2}) _⦋0⦌) (f : Edge a c) (g : Edge c b) (j : Edge b c)
    (z y : X _⦋0⦌) (f'' : Edge (Φ.app _ a) z) (g₀ : Edge z y) (q : Edge (Φ.app _ c) y)
    (h : Edge (Φ.app _ a) y) (e : Edge y (Φ.app _ b)) (τ₁ : Edge.CompStruct f'' g₀ h)
    (τ₂ : Edge.CompStruct (f.map Φ) q h),
    IsSplitExactEdges (f.map (D.ι ≫ catPerf.ι)) (g.map (D.ι ≫ catPerf.ι))
      (j.map (D.ι ≫ catPerf.ι)) ∧ IsZeroVertex X z ∧ IsPushoutSquare τ₁ τ₂ ∧
      Nonempty (Edge.CompStruct q e (g.map Φ)) ∧ e.edge = s

/-- A *localization functor* from the infinity-category `X` to the subcategory `L`: a functor
`γ : X ⟶ L` that is left adjoint to the inclusion of `L`, where the counit of the adjunction is
invertible, that is, where the inclusion is fully faithful.

See more: lurie-htt p.383
Convention: the target is a subcategory of the source and the right adjoint is its inclusion; up to an equivalence of the target every localization is of this form. -/
structure LocalizationFunctor (X : SSet.{v}) (L : X.Subcomplex) where
  /-- The source is an infinity-category. -/
  quasicategory : X.Quasicategory
  /-- The target is an infinity-category. -/
  quasicategoryLocal : (L : SSet.{v}).Quasicategory
  /-- The functor. -/
  γ : X ⟶ L
  /-- The functor is left adjoint to the inclusion. -/
  adj : Bicategory.Adjunction (ObjectProperty.homMk γ : (⟨X, quasicategory⟩ : QCat.{v}) ⟶
    ⟨_, quasicategoryLocal⟩) (ObjectProperty.homMk L.ι)
  /-- The counit of the adjunction is invertible. -/
  counit_isIso : IsIso adj.counit

def unstableAdditiveMotives (φ : CompactPerfYoneda.{u + 1}) :
    (compactPerfPointedPresheaves.{u + 1}).Subcomplex :=
  localVertices _ (splitCofiberEdges (catPerfCompact.ι ≫ φ.toPointed))

def additiveMotives (φ : CompactPerfYoneda.{u + 1}) :
    ((ihom (nerve (ULift.{u + 2} (ℤ × ℤ)))).obj (unstableAdditiveMotives φ : SSet)).Subcomplex :=
  stabilization (unstableAdditiveMotives φ : SSet.{u + 2})

/-- The infinity-category of additive motives for the cardinal `κ`: the localization of the stable
infinity-category of presheaves of spectra on the `κ`-compact idempotent complete stable
infinity-categories at the maps from the cofibre of `ψ A ⟶ ψ C` to `ψ B`, for split-exact sequences
`A ⟶ C ⟶ B` of them.  It is taken among stable infinity-categories, so that a presheaf belongs to
it when all its shifts are local for these maps. -/
def cardinalAdditiveMotives (κ : Cardinal.{u + 1}) (ψ : CardinalPerfSpectralYoneda κ) :
    (spectralPresheaves (catPerfCardinalCompact κ : SSet.{u + 2})).Subcomplex :=
  ComplementaryLemmas.stableLocalSubcategory
    {s | splitCofiberEdges ((catPerfCardinalCompact κ).ι ≫ ψ.toSpectral) s}

def cardinalUniversalAdditiveInvariant {κ : Cardinal.{u + 1}} (ψ : CardinalPerfSpectralYoneda κ)
    (γ : LocalizationFunctor _ (cardinalAdditiveMotives κ ψ)) :
    (catPerf.{u + 1} : SSet.{u + 2}) ⟶ (cardinalAdditiveMotives κ ψ : SSet.{u + 2}) :=
  ψ.toSpectral ≫ γ.γ

end SSet
