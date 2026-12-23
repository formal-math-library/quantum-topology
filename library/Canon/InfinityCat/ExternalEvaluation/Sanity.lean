import Canon.InfinityCat.ExternalEvaluation
import Canon.InfinityCat.StableTensorProduct.Sanity
import Canon.InfinityCat.TensoredMappingObject.Sanity
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.InfinityCat.InterchangeExistence
import Canon.Lemmas.InfinityCat.InterchangeValues
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Canon.Lemmas.InfinityCat.SignBifunctor
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandCocones
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.InfinityCat.UniversalArrowEnds
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Contraction

/-!
# Tests for exterior products of evaluations

The evaluations of two mapping spectra have an exterior product, unique up to homotopy, for example
those of spectra and of complexes of modules over a ring.  This rests on two theorems about spectra,
their universal property, proved as `InfinityFoundations.isEquivalence_evalAt_spectra`, and
`InfinityFoundations.exists_isPresentable_spectra`.

The exterior product is adjoint to the canonical map: if the points `φ` and `ψ` of the mapping
spectra `Maps (x, x')` and `Maps (y, y')` name `f` and `g`, then `φ ⊗ ψ` names `f ⊠ g`.  So it is
null only if all `f ⊠ g` are.  A constant functor is no smash product, and no tensor product of two
infinity-categories unless that is zero.

Composites with an interchange are defined for any `U` with a unit.  For modules over a commutative
ring they are adjoint to the canonical map from `Hom (X, X') ⊗ Hom (Y, Y')` to
`Hom (X ⊗ Y, X' ⊗ Y')`, which is bijective for finite projective `X` and `Y`.  For the two signs
they are products.  For truth values an action that forgets the acting object has none.
-/

namespace InfinityCat.ExternalEvaluationSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ComposableArrows (mk₁)

universe w v u

/-! ### Spectra -/

/-- A point `φ : S ⟶ M` *names* `f : x ⟶ x'` by the evaluation `ev : M ⊗ x ⟶ x'` when acting by `φ`
on `x` and evaluating is the unit constraint of `x` followed by `f`. -/
def Names {U C : SSet.{u}} (a : U ⊗ C ⟶ C) (η : C ⊗ Δ[1] ⟶ C) {S M : U _⦋0⦌} {x x' : C _⦋0⦌}
    (ev : Edge (a.app (op ⦋0⦌) (M, x)) x') (φ : Edge S M) (f : Edge x x') : Prop :=
  ∃ σ τ : C _⦋2⦌, C.δ 2 σ = a.app (op ⦋1⦌) (φ.edge, C.σ 0 x) ∧ C.δ 0 σ = ev.edge ∧
    C.δ 2 τ = componentSimplex η x ∧ C.δ 0 τ = f.edge ∧ C.δ 1 σ = C.δ 1 τ

/-- The point `χ` of `M ⊗ N` is the tensor product of the points `φ` and `ψ`, by the unit
constraint `S ⊗ S ≃ S`. -/
def IsTensorPoint {U : SSet.{u}} (aU : U ⊗ U ⟶ U) (ηU : U ⊗ Δ[1] ⟶ U) {S M N : U _⦋0⦌}
    (φ : Edge S M) (ψ : Edge S N) (χ : Edge S (aU.app (op ⦋0⦌) (M, N))) : Prop :=
  ∃ ρ : U _⦋2⦌, U.δ 2 ρ = componentSimplex ηU S ∧ U.δ 0 ρ = χ.edge ∧
    U.δ 1 ρ = aU.app (op ⦋1⦌) (φ.edge, ψ.edge)

/-- The morphism `κ : M ⟶ L` is *adjoint* to `e : M ⊗ x ⟶ x'` by the evaluation `ev : L ⊗ x ⟶ x'`
when acting by `κ` on `x` and evaluating is `e`. -/
def IsAdjoint {U C : SSet.{u}} (a : U ⊗ C ⟶ C) {M L : U _⦋0⦌} {x x' : C _⦋0⦌}
    (ev : Edge (a.app (op ⦋0⦌) (L, x)) x') (κ : Edge M L) (e : Edge (a.app (op ⦋0⦌) (M, x)) x') :
    Prop :=
  ∃ σ : C _⦋2⦌, C.δ 2 σ = a.app (op ⦋1⦌) (κ.edge, C.σ 0 x) ∧ C.δ 0 σ = ev.edge ∧ C.δ 1 σ = e.edge

/-- An edge is *null* when it factors through a zero object. -/
def IsNull {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) : Prop :=
  ∃ (z : X _⦋0⦌) (p : Edge a z) (q : Edge z b), IsZeroVertex X z ∧ Nonempty (Edge.CompStruct p q e)

section Spectra

open InfinityFoundations TensoredMappingObjectSanity
open FurtherTheory.DerivedInfinityCategory (isStableCategory_derivedInfinityCategory)

/-- Functors `aU`, `aC`, `aD` and `aT` by which spectra may act on themselves, `C`, `D` and `T`,
with maps `ηU`, `ηC`, `ηD` and `ηT` for the unit constraints at `S`, and a functor
`P : C × D ⟶ T`. -/
structure Data where
  (C D T : SSet.{w + 1})
  (S : spectra.{w} _⦋0⦌)
  (aU : spectra.{w} ⊗ spectra.{w} ⟶ spectra.{w}) (ηU : spectra.{w} ⊗ Δ[1] ⟶ spectra.{w})
  (aC : spectra.{w} ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C)
  (aD : spectra.{w} ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D)
  (aT : spectra.{w} ⊗ T ⟶ T) (ηT : T ⊗ Δ[1] ⟶ T)
  (P : C ⊗ D ⟶ T)

namespace Data

variable (K : Data.{w})

/-- The value `M ⊗ N` of `aU`. -/
abbrev tensor (M N : spectra.{w} _⦋0⦌) : spectra.{w} _⦋0⦌ :=
  K.aU.app (op ⦋0⦌) (M, N)

/-- The value `x ⊠ y` of `P`. -/
abbrev prod (x : K.C _⦋0⦌) (y : K.D _⦋0⦌) : K.T _⦋0⦌ :=
  K.P.app (op ⦋0⦌) (x, y)

/-- Morphisms `M ⊗ x ⟶ x'` in `C`. -/
abbrev HomC (M : spectra.{w} _⦋0⦌) (x x' : K.C _⦋0⦌) : Type _ :=
  Edge (K.aC.app (op ⦋0⦌) (M, x)) x'

/-- Morphisms `N ⊗ y ⟶ y'` in `D`. -/
abbrev HomD (N : spectra.{w} _⦋0⦌) (y y' : K.D _⦋0⦌) : Type _ :=
  Edge (K.aD.app (op ⦋0⦌) (N, y)) y'

/-- Morphisms `L ⊗ t ⟶ t'` in `T`. -/
abbrev HomT (L : spectra.{w} _⦋0⦌) (t t' : K.T _⦋0⦌) : Type _ :=
  Edge (K.aT.app (op ⦋0⦌) (L, t)) t'

/-- Spectra act on themselves, `C`, `D` and `T` by the unitors with the unit `S`. -/
def IsUnital : Prop :=
  IsUnitor.{w} K.S K.aU K.ηU ∧ IsUnitor.{w} K.S K.aC K.ηC ∧ IsUnitor.{w} K.S K.aD K.ηD ∧
    IsUnitor.{w} K.S K.aT K.ηT

variable {K} {M N : spectra.{w} _⦋0⦌} {x x' : K.C _⦋0⦌} {y y' : K.D _⦋0⦌}

/-- The morphism `ε` is the exterior product of the evaluations `evC` and `evD`. -/
abbrev IsExterior (evC : K.HomC M x x') (evD : K.HomD N y y')
    (ε : K.HomT (K.tensor M N) (K.prod x y) (K.prod x' y')) : Prop :=
  IsExternalEvaluation K.S K.aU K.ηU K.aC K.ηC K.aD K.ηD K.aT K.ηT K.P evC evD ε

variable {evC : K.HomC M x x'} {evD : K.HomD N y y'}
  {ε ε' : K.HomT (K.tensor M N) (K.prod x y) (K.prod x' y')}

/-- **Existence.**  By the universal property of spectra the evaluations of two mapping spectra have
an exterior product. -/
theorem exists_isExterior (h : IsFreeOn K.S K.T) (hP : IsStableTensorProduct.{w} K.P)
    (hK : K.IsUnital) (hevC : IsMappingObject K.aC x evC) (hevD : IsMappingObject K.aD y evD) :
    ∃ ε, IsExterior evC evD ε := by
  obtain ⟨hU, hC, hD, hT⟩ := hK
  obtain ⟨qC, -⟩ := hC.2.2.2.1
  obtain ⟨qD, -⟩ := hD.2.2.2.1
  obtain ⟨qT, -⟩ := hT.2.2.2.1
  let U : QCat.{w + 1} := ⟨spectra.{w}, quasicategory_spectra⟩
  obtain ⟨ε, hε⟩ := exists_isComposite (U := U) (C := ⟨K.C, qC⟩) (D := ⟨K.D, qD⟩) (T := ⟨K.T, qT⟩)
    (exists_isInterchange (U := U) (C := ⟨K.C, qC⟩) (D := ⟨K.D, qD⟩) (T := ⟨K.T, qT⟩) h hU.1 hC.1
      hD.1 hT.1 hP.2.2.1 hU.2.1 hC.2.1 hD.2.1 hT.2.1) evC evD
  exact ⟨ε, hP, ⟨hU, hC, hD, hT⟩, ⟨hevC, hevD⟩, hε⟩

/-- **Uniqueness.**  Exterior products of the same evaluations are homotopic. -/
theorem nonempty_compStruct (h : IsFreeOn K.S K.T) (hε : IsExterior evC evD ε)
    (hε' : IsExterior evC evD ε') : Nonempty (Edge.CompStruct ε (Edge.id _) ε') := by
  obtain ⟨hP, ⟨hU, hC, hD, hT⟩, -, hε⟩ := hε
  obtain ⟨qC, -⟩ := hC.2.2.2.1
  obtain ⟨qD, -⟩ := hD.2.2.2.1
  obtain ⟨qT, -⟩ := hT.2.2.2.1
  refine (TwoCells.nonempty_compStruct_iff ε (Edge.id _) ε').2 ?_
  refine ((congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).trans ?_
  exact IsExternalEvaluation.IsComposite.homMk_eq (U := ⟨spectra.{w}, quasicategory_spectra⟩)
    (C := ⟨K.C, qC⟩) (D := ⟨K.D, qD⟩) (T := ⟨K.T, qT⟩) h hU.1 hC.1 hD.1 hT.1 hP.2.2.1 hC.2.1.2.2
    hD.2.1.2.2 hε hε'.2.2.2

/-- **Example.**  Spectra act on themselves by the smash product and on the derived
infinity-category of a ring, which is its own tensor product with spectra.  For spectra `x` and `x'`
and complexes `y` and `y'` the evaluations of the mapping spectra have an exterior product. -/
theorem exists_isExterior_derived (R : Type w) [Ring R] [Quasicategory spectra.{w}]
    (hSp : IsPresentable.{w} spectra.{w}) {S : spectra.{w} _⦋0⦌} (hS : IsSphereSpectrum S)
    (h : ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E →
      IsFreeOn S E) :
    ∃ K : Data.{w}, K.C = spectra.{w} ∧ K.D = derivedInfinityCategory (ModuleCat.{w} R) ∧
      K.T = K.D ∧ ∀ (x x' : K.C _⦋0⦌) (y y' : K.D _⦋0⦌), ∃ (M N : spectra.{w} _⦋0⦌)
        (evC : K.HomC M x x') (evD : K.HomD N y y') (ε : _), IsExterior evC evD ε := by
  have hR := isStableCategory_derivedInfinityCategory (ModuleCat.{w} R)
  have hRp := FurtherNotions.StableExample.isPresentable_derived R
  have := hR.quasicategory
  have hSs := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  obtain ⟨m, μ, hm⟩ := exists_isUnitor hSp hSs hS (h _ inferInstance hSp hSs)
  obtain ⟨a, η, ha⟩ := exists_isUnitor_derived R hS (h _ inferInstance hRp hR)
  refine ⟨⟨_, _, _, S, m, μ, m, μ, a, η, a, η, a⟩, rfl, rfl, rfl, fun x x' y y' => ?_⟩
  obtain ⟨M, evC, hevC⟩ := exists_isMappingObject hSp hm x x'
  obtain ⟨N, evD, hevD⟩ := exists_isMappingObject hSp ha y y'
  exact ⟨M, N, evC, evD, exists_isExterior (h _ inferInstance hRp hR) (isStableTensorProduct ha h)
    ⟨hm, hm, ha, ha⟩ hevC hevD⟩

/-- Every morphism is named by a point of the mapping spectrum. -/
theorem exists_names (hε : IsExterior evC evD ε) (f : Edge x x') :
    ∃ φ : Edge K.S M, Names K.aC K.ηC evC φ f := by
  obtain ⟨_, -⟩ := hε.2.1.2.1.2.2.2.1
  have := quasicategory_spectra.{w}
  exact IsMappingObject.exists_square hε.2.1.2.1.2.1 hε.2.2.1.1 f

/-- Every morphism is named by a point of the mapping spectrum, also in `D`. -/
theorem exists_names_right (hε : IsExterior evC evD ε) (g : Edge y y') :
    ∃ ψ : Edge K.S N, Names K.aD K.ηD evD ψ g := by
  obtain ⟨_, -⟩ := hε.2.1.2.2.1.2.2.2.1
  have := quasicategory_spectra.{w}
  exact IsMappingObject.exists_square hε.2.1.2.2.1.2.1 hε.2.2.1.2 g

/-- The tensor product of two points exists. -/
theorem exists_isTensorPoint (hU : IsUnitor.{w} K.S K.aU K.ηU) (φ : Edge K.S M) (ψ : Edge K.S N) :
    ∃ χ, IsTensorPoint K.aU K.ηU φ ψ χ := by
  have := quasicategory_spectra.{w}
  let u := hU.2.1.edge K.S
  have hu : IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class u).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (componentSimplex K.ηU K.S)) rfl (hU.2.1.2.2 K.S))
  let m := (LocalizationExistence.pairEdge φ ψ).map K.aU
  obtain ⟨χ, hχ⟩ := TwoCells.exists_homMk_eq (E := spectra.{w})
    (inv (Truncated.HomotopyCategory.homMk u.toTruncated) ≫
      Truncated.HomotopyCategory.homMk (Edge.toTruncated m))
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff u χ m).2
    ((congrArg (_ ≫ ·) hχ).trans (IsIso.hom_inv_id_assoc _ _))
  exact ⟨χ, t.simplex, t.d₂, t.d₀, t.d₁⟩

/-- **The canonical map.**  If the points `φ` and `ψ` of the mapping spectra name `f` and `g`, then
their tensor product names the image of `(f, g)` by the exterior product. -/
theorem names_exterior (hε : IsExterior evC evD ε) {φ : Edge K.S M} {ψ : Edge K.S N} {f : Edge x x'}
    {g : Edge y y'} (hf : Names K.aC K.ηC evC φ f) (hg : Names K.aD K.ηD evD ψ g)
    {χ : Edge K.S (K.tensor M N)} (hχ : IsTensorPoint K.aU K.ηU φ ψ χ) :
    Names K.aT K.ηT ε χ ((LocalizationExistence.pairEdge f g).map K.P) := by
  obtain ⟨-, ⟨hU, hC, hD, hT⟩, -, hε⟩ := hε
  obtain ⟨qC, -⟩ := hC.2.2.2.1
  obtain ⟨qD, -⟩ := hD.2.2.2.1
  obtain ⟨qT, -⟩ := hT.2.2.2.1
  exact hε.exists_square (U := ⟨spectra.{w}, quasicategory_spectra⟩) (C := ⟨K.C, qC⟩)
    (D := ⟨K.D, qD⟩) (T := ⟨K.T, qT⟩) hU.2.1 hC.2.1 hD.2.1 hT.2.1 hf hg hχ

/-- So the exterior product is adjoint to a map `κ : M ⊗ N ⟶ L` to the mapping spectrum `L` of
`x ⊠ y` and `x' ⊠ y'`. -/
theorem exists_isAdjoint (hε : IsExterior evC evD ε) {L : spectra.{w} _⦋0⦌}
    {ev : K.HomT L (K.prod x y) (K.prod x' y')} (hL : IsMappingObject K.aT (K.prod x y) ev) :
    ∃ κ : Edge (K.tensor M N) L, IsAdjoint K.aT ev κ ε := by
  have := hε.2.1.2.2.2.2.2.2.2.quasicategory
  have := quasicategory_spectra.{w}
  have : Quasicategory K.T.op := JoyalHorn.quasicategory_op
  have : Quasicategory spectra.{w}.op := JoyalHorn.quasicategory_op
  let p := K.prod x y
  obtain ⟨k, hk⟩ := IsUniversalArrow.exists_compStruct hL
    (y := opObjEquiv.symm (K.tensor M N)) (opEdge (tensorWithEdge K.aT p ε))
  obtain ⟨κ, rfl⟩ := exists_opEdge_eq k
  obtain ⟨t⟩ := (nonempty_compStruct_opEdge_iff (Edge.map κ (tensorWith K.aT p))
    (tensorWithEdge K.aT p ev) (tensorWithEdge K.aT p ε)).1 hk
  exact ⟨κ, t.simplex, t.d₂.trans (congrArg (fun s => K.aT.app (op ⦋1⦌) (κ.edge, s))
    (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => K.T.map k.op p) (Subsingleton.elim _ _))), t.d₀, t.d₁⟩

/-- This map carries a point that names a morphism by the exterior product, such as `φ ⊗ ψ` above,
to a point that names it by the evaluation of `L`. -/
theorem names_of_isAdjoint (hε : IsExterior evC evD ε) {L : spectra.{w} _⦋0⦌}
    {ev : K.HomT L (K.prod x y) (K.prod x' y')} {κ : Edge (K.tensor M N) L}
    (hκ : IsAdjoint K.aT ev κ ε) {χ : Edge K.S (K.tensor M N)} {ω : Edge K.S L}
    (hω : Edge.CompStruct χ κ ω) {e : Edge (K.prod x y) (K.prod x' y')}
    (he : Names K.aT K.ηT ε χ e) : Names K.aT K.ηT ev ω e := by
  have := hε.2.1.2.2.2.2.2.2.2.quasicategory
  obtain ⟨σ, s₂, s₀, s₁⟩ := hκ
  let w {A B : spectra.{w} _⦋0⦌} (k : Edge A B) :=
    (LocalizationExistence.pairEdge k (Edge.id (K.prod x y))).map K.aT
  let u := hε.2.1.2.2.2.2.1.edge (K.prod x y)
  have h₁ := (exists_square_iff_homMk (w χ) ε u e).1 he
  have h₂ := (TwoCells.nonempty_compStruct_iff (w κ) ev ε).1 ⟨Edge.CompStruct.mk σ s₂ s₀ s₁⟩
  have h₃ := (TwoCells.nonempty_compStruct_iff (w χ) (w κ) (w ω)).1
    ⟨(LocalizationExistence.pairCompStruct hω (Edge.CompStruct.idComp (Edge.id _))).map K.aT⟩
  exact (exists_square_iff_homMk (w ω) ev u e).2 ((congrArg (· ≫ _) h₃.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans h₁)))

/-- **Non-example.**  A null morphism is not the exterior product of the evaluations, unless the
images of all pairs of morphisms `x ⟶ x'` and `y ⟶ y'` are null. -/
theorem not_isExterior_of_isNull (hε : IsNull ε) {f : Edge x x'} {g : Edge y y'}
    (hfg : ¬ IsNull ((LocalizationExistence.pairEdge f g).map K.P)) :
    ¬ IsExterior evC evD ε := fun h => by
  obtain ⟨φ, hφ⟩ := exists_names h f
  obtain ⟨ψ, hψ⟩ := exists_names_right h g
  obtain ⟨χ, hχ⟩ := exists_isTensorPoint h.2.1.1 φ ψ
  have hT := h.2.1.2.2.2
  have := hT.2.2.2.2.quasicategory
  obtain ⟨z, a, b, hz, ⟨c⟩⟩ := hε
  let p := K.P.app (op ⦋0⦌) (x, y)
  let w := (LocalizationExistence.pairEdge χ (Edge.id p)).map K.aT
  let t := hT.2.1.edge p
  let r := (LocalizationExistence.pairEdge f g).map K.P
  have h₁ := (exists_square_iff_homMk w ε t r).1 (names_exterior h hφ hψ hχ)
  have h₂ := (TwoCells.nonempty_compStruct_iff a b ε).1 ⟨c⟩
  have ht : IsIso (Truncated.HomotopyCategory.homMk t.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class t).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (componentSimplex K.ηT p)) rfl (hT.2.1.2.2 p))
  obtain ⟨q, hq⟩ := TwoCells.exists_homMk_eq (inv (Truncated.HomotopyCategory.homMk t.toTruncated) ≫
    Truncated.HomotopyCategory.homMk w.toTruncated ≫ Truncated.HomotopyCategory.homMk a.toTruncated)
  refine hfg ⟨z, q, b, hz, (TwoCells.nonempty_compStruct_iff q b r).2 ?_⟩
  rw [hq, Category.assoc, Category.assoc, h₂, h₁, IsIso.inv_hom_id_assoc]

/-- **Non-example.**  No constant functor is a smash product, as the smash product with zero is
zero.  So there are no exterior products with it. -/
theorem not_isExterior_of_aU_eq_const {z : spectra.{w} _⦋0⦌} (h : K.aU = SSet.const z) :
    ¬ IsExterior evC evD ε := fun hε => by
  have hU := hε.2.1.1
  have := quasicategory_spectra.{w}
  rw [h] at hU
  obtain ⟨z₀, hz₀, -⟩ := exists_isZeroVertex_spectra.{w}
  exact not_isUnitor_const (SSet.const_app_vertex (Z := spectra.{w} ⊗ spectra.{w}) z (z₀, z₀) ▸
    isZeroVertex_app hU hz₀ z₀) (fun hS => not_isUnitor_of_isZeroVertex hS hU) hU

/-- **Non-example.**  A constant functor to `T` is no tensor product unless `T` is zero. -/
theorem not_isExterior_of_P_eq_const {z t : K.T _⦋0⦌} (h : K.P = SSet.const z)
    (ht : ¬ IsZeroVertex K.T t) : ¬ IsExterior evC evD ε := fun hε => by
  have hP := hε.1
  have hTs := hε.2.1.2.2.2.2.2.2.2
  have := hTs.quasicategory
  obtain ⟨c, hc⟩ := hε.2.1.2.1.2.2.2.2.exists_zero
  rw [h] at hP
  have hz := isHomInitial_app_of_preservesSmallColimits (hP.2.2.1.1 y) hc.1
  rw [comp_const, SSet.const_app_vertex] at hz
  refine ht (isZeroVertex_of_isStronglyInitial hTs.exists_zero (isStronglyInitial_of_isHomInitial
    (StableTensorProductSanity.isHomInitial_of_areNaturallyEquivalent (f := SSet.const z) (g := 𝟙 _)
      (StableTensorProductSanity.areNaturallyEquivalent_of_comp_eq hP
        (preservesSmallColimits_const_of_isHomInitial hz)
        (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) (by rw [comp_const, Category.comp_id]))
      ((congrArg (IsHomInitial K.T) (SSet.const_app_vertex z t)).mpr hz))))

/-- Mapping spectra into zero objects are zero. -/
theorem isZeroVertex_of_isExterior (hε : IsExterior evC evD ε) (hx' : IsZeroVertex K.C x') :
    IsZeroVertex spectra.{w} M := by
  have hC := hε.2.1.2.1
  have := hC.2.2.2.2.quasicategory
  have := quasicategory_spectra.{w}
  have : Quasicategory K.C.op := JoyalHorn.quasicategory_op
  have : Quasicategory spectra.{w}.op := JoyalHorn.quasicategory_op
  obtain ⟨z, hz, -⟩ := exists_isZeroVertex_spectra.{w}
  obtain ⟨ev, -⟩ := TwoCells.exists_homMk_eq
    (((FurtherTheory.isZeroVertex_iff_isZero hC.2.2.2.2).1 hx').from_
      (hoObj (K.aC.app (op ⦋0⦌) (z, x))))
  have h' : IsMappingObject K.aC x (M := z) (y := x') ev :=
    isUniversalArrow_of_isStronglyInitial_ends ((isHomTerminal_iff_isStronglyInitial_op x').1 hx'.2)
      ((isHomTerminal_iff_isStronglyInitial_op z).1 hz.2) _
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_isMappingObject hε.2.2.1.1 h'
  exact isZeroVertex_of_iso (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class g).1 hg)) hz

end Data

end Spectra

/-! ### Composites with an interchange -/

/-- A triangle in `T` shows `h` as a composite of a component of an interchange with `f ⊠ g`. -/
def IsInterchangeComposite {U C D T : SSet.{u}} (S : U _⦋0⦌) (aU : U ⊗ U ⟶ U) (ηU : U ⊗ Δ[1] ⟶ U)
    (aC : U ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C) (aD : U ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D) (aT : U ⊗ T ⟶ T)
    (ηT : T ⊗ Δ[1] ⟶ T) (P : C ⊗ D ⟶ T) {M N : U _⦋0⦌} {x x' : C _⦋0⦌} {y y' : D _⦋0⦌}
    (f : Edge (aC.app (op ⦋0⦌) (M, x)) x') (g : Edge (aD.app (op ⦋0⦌) (N, y)) y')
    (h : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))) : Prop :=
  ∃ θ, IsInterchange S aU ηU aC ηC aD ηD aT ηT P θ ∧
    ∃ σ : T _⦋2⦌, T.δ 2 σ = componentSimplex θ ((M, N), (x, y)) ∧
      T.δ 0 σ = P.app (op ⦋1⦌) (f.edge, g.edge) ∧ T.δ 1 σ = h.edge

/-- The examples below are about these composites. -/
theorem isComposite_eq : @IsExternalEvaluation.IsComposite.{u} = @IsInterchangeComposite.{u} :=
  rfl

/-! ### Monoidal categories -/

section Triangles

variable {V : Type u} [Category.{v} V]

/-- Triangles in a nerve are commutative triangles. -/
theorem exists_triangle_iff {a b c : V} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) :
    (∃ σ : (nerve V) _⦋2⦌, (nerve V).δ 2 σ = mk₁ f ∧ (nerve V).δ 0 σ = mk₁ g ∧
      (nerve V).δ 1 σ = mk₁ h) ↔ f ≫ g = h :=
  Iff.trans ⟨fun ⟨σ, h₂, h₀, h₁⟩ => ⟨.mk σ h₂ h₀ h₁⟩, fun ⟨c⟩ => ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩⟩
    (nerve.nonempty_compStruct_iff f g h)

/-- Pairs of triangles with a common long edge are commutative squares. -/
theorem exists_square_iff {a b b' c : V} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c) :
    (∃ σ τ : (nerve V) _⦋2⦌, (nerve V).δ 2 σ = mk₁ f ∧ (nerve V).δ 0 σ = mk₁ g ∧
      (nerve V).δ 2 τ = mk₁ f' ∧ (nerve V).δ 0 τ = mk₁ g' ∧ (nerve V).δ 1 σ = (nerve V).δ 1 τ) ↔
      f ≫ g = f' ≫ g' := by
  constructor
  · rintro ⟨σ, τ, h₂, h₀, h₂', h₀', h₁⟩
    obtain ⟨ρ, r₂, r₀, r₁⟩ := (exists_triangle_iff f g _).2 rfl
    have : σ = ρ := eq_of_δ_two_of_δ_zero (h₂.trans r₂.symm) (h₀.trans r₀.symm)
    exact ((exists_triangle_iff f' g' _).1 ⟨τ, h₂', h₀', h₁.symm.trans (this ▸ r₁)⟩).symm
  · intro h
    obtain ⟨σ, h₂, h₀, h₁⟩ := (exists_triangle_iff f g _).2 rfl
    obtain ⟨τ, h₂', h₀', h₁'⟩ := (exists_triangle_iff f' g' _).2 h.symm
    exact ⟨σ, τ, h₂, h₀, h₂', h₀', h₁.trans h₁'.symm⟩

end Triangles

section Monoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

variable (V) in
/-- The tensor product as a functor of two variables between nerves. -/
noncomputable def tensorNerve : nerve V ⊗ nerve V ⟶ nerve V :=
  nerveProdMap V V ≫ nerveMap (tensor V)

variable (V) in
/-- The left unit constraint. -/
noncomputable def unitNerve : nerve V ⊗ Δ[1] ⟶ nerve V :=
  nerveHomotopy (leftUnitorNatIso V).hom

/-- The morphism `h` is the exterior product of `f` and `g`, for a monoidal category that acts on
itself. -/
def IsTensorExternal {M N x x' y y' : V} (f : M ⊗ x ⟶ x') (g : N ⊗ y ⟶ y')
    (h : (M ⊗ N) ⊗ (x ⊗ y) ⟶ x' ⊗ y') : Prop :=
  IsExternalEvaluation.IsComposite (nerveEquiv.symm (𝟙_ V)) (tensorNerve V) (unitNerve V)
    (tensorNerve V) (unitNerve V) (tensorNerve V) (unitNerve V) (tensorNerve V) (unitNerve V)
    (tensorNerve V)
    (M := nerveEquiv.symm M) (N := nerveEquiv.symm N) (x := nerveEquiv.symm x)
    (x' := nerveEquiv.symm x') (y := nerveEquiv.symm y) (y' := nerveEquiv.symm y')
    (nerve.homEquiv.symm f) (nerve.homEquiv.symm g) (nerve.homEquiv.symm h)

theorem tensorNerve_vertices (x y : V) :
    (tensorNerve V).app (op ⦋0⦌) (nerveEquiv.symm x, nerveEquiv.symm y) = nerveEquiv.symm (x ⊗ y) :=
  ComposableArrows.ext₀ rfl

theorem tensorNerve_edges {a b c d : V} (f : a ⟶ b) (g : c ⟶ d) :
    (tensorNerve V).app (op ⦋1⦌) (mk₁ f, mk₁ g) = mk₁ (f ⊗ₘ g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem component_unitNerve (x : V) :
    componentSimplex (unitNerve V) (nerveEquiv.symm x) = mk₁ (λ_ x).hom :=
  component_nerveHomotopy _ _

variable (V) in
/-- Pairs of pairs of chains are chains of pairs of pairs. -/
noncomputable def pairs :
    (nerve V ⊗ nerve V) ⊗ (nerve V ⊗ nerve V) ⟶ nerve ((V × V) × (V × V)) :=
  (nerveProdMap V V ⊗ₘ nerveProdMap V V) ≫ nerveProdMap (V × V) (V × V)

variable (V) in
/-- The functor `(M ⊗ N) ⊗ (x ⊗ y)`. -/
def source : (V × V) × (V × V) ⥤ V := (tensor V).prod (tensor V) ⋙ tensor V

variable (V) in
/-- The functor `(M ⊗ x) ⊗ (N ⊗ y)`. -/
def target : (V × V) × (V × V) ⥤ V where
  obj v := (v.1.1 ⊗ v.2.1) ⊗ (v.1.2 ⊗ v.2.2)
  map f := (f.1.1 ⊗ₘ f.2.1) ⊗ₘ (f.1.2 ⊗ₘ f.2.2)

theorem component_pairs (α : source V ⟶ target V) (M N x y : V) :
    componentSimplex (pairs V ▷ Δ[1] ≫ nerveHomotopy α)
      ((nerveEquiv.symm M, nerveEquiv.symm N), (nerveEquiv.symm x, nerveEquiv.symm y)) =
      mk₁ (α.app ((M, N), (x, y))) := by
  refine (congrArg yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans ?_)).trans
    (component_nerveHomotopy α ((M, N), (x, y)))
  exact congrArg (fun v => lift v (𝟙 Δ[1]) ≫ nerveHomotopy α)
    ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl)))

/-- A natural isomorphism from `(M ⊗ N) ⊗ (x ⊗ y)` to `(M ⊗ x) ⊗ (N ⊗ y)` that is compatible with
the units. -/
def IsUnitalExchange (α : source V ⟶ target V) : Prop :=
  (∀ v, IsIso (α.app v)) ∧ ∀ x y : V, (λ_ (𝟙_ V)).hom ▷ (x ⊗ y) ≫ (λ_ (x ⊗ y)).hom =
    α.app ((𝟙_ V, 𝟙_ V), (x, y)) ≫ ((λ_ x).hom ⊗ₘ (λ_ y).hom)

theorem isInterchange_pairs_iff (α : source V ⟶ target V) :
    IsInterchange (nerveEquiv.symm (𝟙_ V)) (tensorNerve V) (unitNerve V) (tensorNerve V)
      (unitNerve V) (tensorNerve V) (unitNerve V) (tensorNerve V) (unitNerve V) (tensorNerve V)
      (pairs V ▷ Δ[1] ≫ nerveHomotopy α) ↔ IsUnitalExchange α := by
  have h₀ : ι₀ ≫ pairs V ▷ Δ[1] ≫ nerveHomotopy α =
      (tensorNerve V ⊗ₘ tensorNerve V) ≫ tensorNerve V :=
    (ι₀_comp_assoc _ _).trans ((congrArg (pairs V ≫ ·) (ι₀_nerveHomotopy α)).trans rfl)
  have h₁ : ι₁ ≫ pairs V ▷ Δ[1] ≫ nerveHomotopy α =
      tensorμ _ _ _ _ ≫ (tensorNerve V ⊗ₘ tensorNerve V) ≫ tensorNerve V :=
    (ι₁_comp_assoc _ _).trans ((congrArg (pairs V ≫ ·) (ι₁_nerveHomotopy α)).trans
      (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun v => rfl))
  have hi : IsInvertibleTransformation (pairs V ▷ Δ[1] ≫ nerveHomotopy α) ↔
      ∀ v, IsIso (α.app v) := by
    refine ⟨fun h v => ?_, fun h =>
      ((isInvertibleTransformation_nerveHomotopy_iff α).2 h).restrict (pairs V)⟩
    exact isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
      (component_pairs α v.1.1 v.1.2 v.2.1 v.2.2) (h _))
  have hu : (∀ x y : (nerve V) _⦋0⦌, ∃ σ τ : (nerve V) _⦋2⦌,
      (nerve V).δ 2 σ = (tensorNerve V).app (op ⦋1⦌) (componentSimplex (unitNerve V)
        (nerveEquiv.symm (𝟙_ V)), (nerve V).σ 0 ((tensorNerve V).app (op ⦋0⦌) (x, y))) ∧
      (nerve V).δ 0 σ = componentSimplex (unitNerve V) ((tensorNerve V).app (op ⦋0⦌) (x, y)) ∧
      (nerve V).δ 2 τ = componentSimplex (pairs V ▷ Δ[1] ≫ nerveHomotopy α)
        ((nerveEquiv.symm (𝟙_ V), nerveEquiv.symm (𝟙_ V)), (x, y)) ∧
      (nerve V).δ 0 τ = (tensorNerve V).app (op ⦋1⦌)
        (componentSimplex (unitNerve V) x, componentSimplex (unitNerve V) y) ∧
      (nerve V).δ 1 σ = (nerve V).δ 1 τ) ↔ ∀ x y : V,
      (λ_ (𝟙_ V)).hom ▷ (x ⊗ y) ≫ (λ_ (x ⊗ y)).hom =
        α.app ((𝟙_ V, 𝟙_ V), (x, y)) ≫ ((λ_ x).hom ⊗ₘ (λ_ y).hom) := by
    refine nerveEquiv.symm.surjective.forall.trans (forall_congr' fun x =>
      nerveEquiv.symm.surjective.forall.trans (forall_congr' fun y => ?_))
    have e₁ : (tensorNerve V).app (op ⦋1⦌) (componentSimplex (unitNerve V)
        (nerveEquiv.symm (𝟙_ V)), (nerve V).σ 0
          ((tensorNerve V).app (op ⦋0⦌) (nerveEquiv.symm x, nerveEquiv.symm y))) =
        mk₁ ((λ_ (𝟙_ V)).hom ▷ (x ⊗ y)) := by
      refine (congrArg₂ (fun s t => (tensorNerve V).app (op ⦋1⦌) (s, t)) (component_unitNerve _)
        ((congrArg ((nerve V).σ 0) (tensorNerve_vertices x y)).trans
          (nerve.σ_zero_nerveEquiv_symm _))).trans ?_
      exact (tensorNerve_edges _ _).trans (congrArg mk₁ (tensorHom_id _ _))
    have e₂ : componentSimplex (unitNerve V)
        ((tensorNerve V).app (op ⦋0⦌) (nerveEquiv.symm x, nerveEquiv.symm y)) =
        mk₁ (λ_ (x ⊗ y)).hom :=
      (congrArg (componentSimplex _) (tensorNerve_vertices x y)).trans (component_unitNerve _)
    have e₃ : (tensorNerve V).app (op ⦋1⦌) (componentSimplex (unitNerve V) (nerveEquiv.symm x),
        componentSimplex (unitNerve V) (nerveEquiv.symm y)) = mk₁ ((λ_ x).hom ⊗ₘ (λ_ y).hom) :=
      (congrArg₂ (fun s t => (tensorNerve V).app (op ⦋1⦌) (s, t)) (component_unitNerve _)
        (component_unitNerve _)).trans (tensorNerve_edges _ _)
    rw [e₁, e₂, e₃, component_pairs]
    exact exists_square_iff _ _ _ _
  exact ⟨fun h => ⟨hi.1 h.2.2.1, hu.1 h.2.2.2⟩, fun h => ⟨h₀, h₁, hi.2 h.1, hu.2 h.2⟩⟩

/-- For a monoidal category the interchanges are natural isomorphisms. -/
theorem isTensorExternal_iff {M N x x' y y' : V} (f : M ⊗ x ⟶ x') (g : N ⊗ y ⟶ y')
    (h : (M ⊗ N) ⊗ (x ⊗ y) ⟶ x' ⊗ y') :
    IsTensorExternal f g h ↔ ∃ α : source V ⟶ target V, IsUnitalExchange α ∧
      α.app ((M, N), (x, y)) ≫ (f ⊗ₘ g) = h := by
  have ht : ∀ α : source V ⟶ target V, (∃ σ : (nerve V) _⦋2⦌,
      (nerve V).δ 2 σ = componentSimplex (pairs V ▷ Δ[1] ≫ nerveHomotopy α)
        ((nerveEquiv.symm M, nerveEquiv.symm N), (nerveEquiv.symm x, nerveEquiv.symm y)) ∧
      (nerve V).δ 0 σ = (tensorNerve V).app (op ⦋1⦌) (mk₁ f, mk₁ g) ∧
      (nerve V).δ 1 σ = mk₁ h) ↔ α.app ((M, N), (x, y)) ≫ (f ⊗ₘ g) = h := fun α => by
    rw [component_pairs, tensorNerve_edges]
    exact exists_triangle_iff _ _ _
  constructor
  · rintro ⟨θ, hθ, h'⟩
    let u : nerve ((V × V) × (V × V)) ⟶ (nerve V ⊗ nerve V) ⊗ (nerve V ⊗ nerve V) :=
      lift (lift (nerveMap (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.fst _ _))
          (nerveMap (CategoryTheory.Prod.fst _ _ ⋙ CategoryTheory.Prod.snd _ _)))
        (lift (nerveMap (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _))
          (nerveMap (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _)))
    have hu : pairs V ≫ u = 𝟙 _ := SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun v => rfl
    have h₀ : ι₀ ≫ u ▷ Δ[1] ≫ θ = nerveMap (source V) :=
      (ι₀_comp_assoc _ _).trans ((congrArg (u ≫ ·) hθ.1).trans rfl)
    have h₁ : ι₁ ≫ u ▷ Δ[1] ≫ θ = nerveMap (target V) :=
      (ι₁_comp_assoc _ _).trans ((congrArg (u ≫ ·) hθ.2.1).trans
        (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun v => rfl))
    obtain ⟨α, rfl⟩ : ∃ α : source V ⟶ target V, θ = pairs V ▷ Δ[1] ≫ nerveHomotopy α := by
      refine ⟨homotopyTransformation _ h₀ h₁, ?_⟩
      rw [← eq_nerveHomotopy _ h₀ h₁, ← comp_whiskerRight_assoc, hu, id_whiskerRight,
        Category.id_comp]
    exact ⟨α, (isInterchange_pairs_iff α).1 hθ, (ht α).1 h'⟩
  · rintro ⟨α, hα, h'⟩
    exact ⟨_, (isInterchange_pairs_iff α).2 hα, (ht α).2 h'⟩

/-- In a braided category there is an interchange. -/
theorem exists_isUnitalExchange [BraidedCategory V] :
    ∃ α : source V ⟶ target V, IsUnitalExchange α := by
  refine ⟨{ app v := MonoidalCategory.tensorμ v.1.1 v.1.2 v.2.1 v.2.2
            naturality _ _ φ := MonoidalCategory.tensorμ_natural φ.1.1 φ.1.2 φ.2.1 φ.2.2 },
    fun v => ⟨MonoidalCategory.tensorδ v.1.1 v.1.2 v.2.1 v.2.2,
      MonoidalCategory.tensorμ_tensorδ _ _ _ _, MonoidalCategory.tensorδ_tensorμ _ _ _ _⟩,
      fun x y => ?_⟩
  rw [MonoidalCategory.tensor_left_unitality, hom_inv_whiskerRight_assoc]
  rfl

end Monoidal

/-! ### Modules -/

section Modules

open TensorProduct

variable {R : Type u} [CommRing R] {M N X X' Y Y' : ModuleCat.{u} R}

/-- For modules there is only one interchange. -/
theorem isUnitalExchange_apply {α : source (ModuleCat.{u} R) ⟶ target (ModuleCat.{u} R)}
    (hα : IsUnitalExchange α) (m : M) (n : N) (a : X) (b : Y) :
    α.app ((M, N), (X, Y)) ((m ⊗ₜ n) ⊗ₜ (a ⊗ₜ b)) = (m ⊗ₜ a) ⊗ₜ (n ⊗ₜ b) := by
  let I := 𝟙_ (ModuleCat.{u} R)
  have h₁ : α.app ((I, I), (X, Y)) (((1 : R) ⊗ₜ (1 : R)) ⊗ₜ (a ⊗ₜ b)) =
      ((1 : R) ⊗ₜ a) ⊗ₜ ((1 : R) ⊗ₜ b) := by
    refine (ConcreteCategory.bijective_of_isIso ((λ_ X).hom ⊗ₘ (λ_ Y).hom)).1 ?_
    have h := ConcreteCategory.congr_hom (hα.2 X Y) (((1 : R) ⊗ₜ (1 : R)) ⊗ₜ (a ⊗ₜ b))
    exact h.symm.trans (((congrArg (· • a ⊗ₜ[R] b) (one_smul R (1 : R))).trans
      (one_smul R _)).trans (congrArg₂ (· ⊗ₜ[R] ·) (one_smul R a) (one_smul R b)).symm)
  let p {L : ModuleCat.{u} R} (l : L) : I ⟶ L := ModuleCat.ofHom (LinearMap.toSpanSingleton R L l)
  have h := ConcreteCategory.congr_hom (α.naturality (X := ((I, I), (X, Y))) (Y := ((M, N), (X, Y)))
    ((p m, p n), (𝟙 X, 𝟙 Y))) (((1 : R) ⊗ₜ (1 : R)) ⊗ₜ (a ⊗ₜ b))
  have h₂ : (source (ModuleCat.{u} R)).map (X := ((I, I), (X, Y))) (Y := ((M, N), (X, Y)))
      ((p m, p n), (𝟙 X, 𝟙 Y)) (((1 : R) ⊗ₜ (1 : R)) ⊗ₜ (a ⊗ₜ b)) =
      ((m ⊗ₜ n) ⊗ₜ (a ⊗ₜ b) : ((M ⊗ N) ⊗ (X ⊗ Y) : ModuleCat.{u} R)) :=
    congrArg (· ⊗ₜ[R] (a ⊗ₜ[R] b)) (congrArg₂ (· ⊗ₜ[R] ·) (one_smul R m) (one_smul R n))
  have h₃ : (target (ModuleCat.{u} R)).map (X := ((I, I), (X, Y))) (Y := ((M, N), (X, Y)))
      ((p m, p n), (𝟙 X, 𝟙 Y)) (((1 : R) ⊗ₜ a) ⊗ₜ ((1 : R) ⊗ₜ b)) =
      ((m ⊗ₜ a) ⊗ₜ (n ⊗ₜ b) : ((M ⊗ X) ⊗ (N ⊗ Y) : ModuleCat.{u} R)) :=
    congrArg₂ (· ⊗ₜ[R] ·) (congrArg (· ⊗ₜ[R] a) (one_smul R m))
      (congrArg (· ⊗ₜ[R] b) (one_smul R n))
  exact (congrArg (α.app ((M, N), (X, Y))) h₂).symm.trans
    (h.trans ((congrArg ((target (ModuleCat.{u} R)).map _) h₁).trans h₃))

/-- **Example.**  For modules over a commutative ring the exterior product of `f` and `g` sends
`(m ⊗ n) ⊗ (a ⊗ b)` to `f (m ⊗ a) ⊗ g (n ⊗ b)`. -/
theorem isTensorExternal_module_iff (f : M ⊗ X ⟶ X') (g : N ⊗ Y ⟶ Y')
    (h : (M ⊗ N) ⊗ (X ⊗ Y) ⟶ X' ⊗ Y') :
    IsTensorExternal f g h ↔ ∀ (m : M) (n : N) (a : X) (b : Y),
      h ((m ⊗ₜ n) ⊗ₜ (a ⊗ₜ b)) = f (m ⊗ₜ a) ⊗ₜ g (n ⊗ₜ b) := by
  have key : ∀ {α : source (ModuleCat.{u} R) ⟶ target (ModuleCat.{u} R)}, IsUnitalExchange α →
      ∀ (m : M) (n : N) (a : X) (b : Y), (α.app ((M, N), (X, Y)) ≫ (f ⊗ₘ g))
        ((m ⊗ₜ n) ⊗ₜ (a ⊗ₜ b)) = f (m ⊗ₜ a) ⊗ₜ g (n ⊗ₜ b) := fun hα m n a b =>
    congrArg (f ⊗ₘ g) (isUnitalExchange_apply hα m n a b)
  refine (isTensorExternal_iff f g h).trans ⟨fun ⟨α, hα, e⟩ => e ▸ key hα, fun H => ?_⟩
  obtain ⟨α, hα⟩ := exists_isUnitalExchange (V := ModuleCat.{u} R)
  exact ⟨α, hα, ModuleCat.hom_ext (TensorProduct.ext_fourfold' fun m n a b =>
    (key hα m n a b).trans (H m n a b).symm)⟩

/-- The evaluation `Hom (X, X') ⊗ X ⟶ X'`. -/
noncomputable def evaluation (X X' : ModuleCat.{u} R) : ModuleCat.of R (X →ₗ[R] X') ⊗ X ⟶ X' :=
  ModuleCat.ofHom (TensorProduct.lift LinearMap.id)

/-- **The canonical map.**  The exterior product of the evaluations of `Hom (X, X')` and
`Hom (Y, Y')` is adjoint to the map from their tensor product to `Hom (X ⊗ Y, X' ⊗ Y')` that sends
`φ ⊗ ψ` to the tensor product of the two maps. -/
theorem isTensorExternal_evaluation_iff
    (h : (ModuleCat.of R (X →ₗ[R] X') ⊗ ModuleCat.of R (Y →ₗ[R] Y')) ⊗ (X ⊗ Y) ⟶ X' ⊗ Y') :
    IsTensorExternal (evaluation X X') (evaluation Y Y') h ↔
      TensorProduct.curry h.hom = TensorProduct.homTensorHomMap (.id R) X Y X' Y' := by
  refine (isTensorExternal_module_iff _ _ h).trans ⟨fun H => ?_, fun H φ ψ a b => ?_⟩
  · exact TensorProduct.ext' fun φ ψ => TensorProduct.ext' fun a b => H φ ψ a b
  · exact LinearMap.congr_fun (LinearMap.congr_fun H (φ ⊗ₜ ψ)) (a ⊗ₜ b)

/-- For finite projective `X` and `Y` the adjoint is bijective. -/
theorem bijective_curry_of_isTensorExternal [Module.Finite R X] [Module.Projective R X]
    [Module.Finite R Y] [Module.Projective R Y]
    {h : (ModuleCat.of R (X →ₗ[R] X') ⊗ ModuleCat.of R (Y →ₗ[R] Y')) ⊗ (X ⊗ Y) ⟶ X' ⊗ Y'}
    (H : IsTensorExternal (evaluation X X') (evaluation Y Y') h) :
    Function.Bijective (TensorProduct.curry h.hom) := by
  rw [(isTensorExternal_evaluation_iff h).1 H, ← homTensorHomEquiv_toLinearMap]
  exact (homTensorHomEquiv R X Y X' Y').bijective

end Modules

/-! ### Signs -/

section Signs

open Signs

/-- The object. -/
abbrev pt : (nerve OneObj) _⦋0⦌ := nerveEquiv.symm (SingleObj.star ℤˣ)

/-- The sign `c` is the exterior product of `a` and `b`. -/
def IsSignExternal (a b c : ℤˣ) : Prop :=
  IsExternalEvaluation.IsComposite pt mul (fst _ _) mul (fst _ _) mul (fst _ _) mul (fst _ _) mul
    (M := pt) (N := pt) (x := pt) (x' := pt) (y := pt) (y' := pt) (edge a _ _) (edge b _ _)
    (edge c _ _)

theorem sign_component_fst_comp {K : SSet.{0}} (g : K ⟶ nerve OneObj) (k : K _⦋0⦌) :
    sign (componentSimplex (fst K Δ[1] ≫ g) k) = 1 :=
  (congrArg sign (component_fst_comp g k)).trans (sign_σ _)

theorem sign_component_fst (v : (nerve OneObj) _⦋0⦌) :
    sign (componentSimplex (fst (nerve OneObj) Δ[1]) v) = 1 :=
  (congrArg (fun f => sign (componentSimplex f v)) (Category.comp_id _).symm).trans
    (sign_component_fst_comp (𝟙 _) v)

/-- The exterior product of two evaluations of signs is their product. -/
theorem isSignExternal_iff (a b c : ℤˣ) : IsSignExternal a b c ↔ c = a * b := by
  have hl : ((mul : nerve OneObj ⊗ nerve OneObj ⟶ nerve OneObj) ⊗ₘ mul) ≫ mul =
      tensorμ _ _ _ _ ≫ (mul ⊗ₘ mul) ≫ mul :=
    Signs.hom_ext fun m k i j l => mul_mul_mul_comm (G := ℤˣ) _ _ _ _
  have hθ : IsInterchange pt mul (fst _ _) mul (fst _ _) mul (fst _ _) mul (fst _ _) mul
      (fst _ _ ≫ ((mul ⊗ₘ mul) ≫ mul)) := by
    refine ⟨by simp, by simpa using hl, isInvertibleTransformation _, fun x y => ?_⟩
    obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ := (exists_simplex_iff
      (mul.app (op ⦋1⦌) (componentSimplex (fst _ Δ[1]) pt,
        (nerve OneObj).σ 0 (mul.app (op ⦋0⦌) (x, y))))
      (componentSimplex (fst _ Δ[1]) (mul.app (op ⦋0⦌) (x, y))) (edge 1 pt pt).edge).2 (by
        rw [sign_component_fst, sign_mul, sign_component_fst, sign_σ, sign_edge, one_mul, one_mul])
    obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := (exists_simplex_iff
      (componentSimplex (fst _ Δ[1] ≫ ((mul ⊗ₘ mul) ≫ mul)) ((pt, pt), (x, y)))
      (mul.app (op ⦋1⦌) (componentSimplex (fst _ Δ[1]) x, componentSimplex (fst _ Δ[1]) y))
      (edge 1 pt pt).edge).2 (by
        rw [sign_mul, sign_component_fst, sign_component_fst, sign_edge, one_mul, one_mul]
        exact (sign_component_fst_comp _ _).symm)
    exact ⟨σ, τ, hσ₁, hσ₂, hτ₁, hτ₂, hσ₃.trans hτ₃.symm⟩
  constructor
  · rintro ⟨θ, h, h'⟩
    obtain ⟨σ, τ, e₁, e₂, e₃, e₄, e₅⟩ := h.2.2.2 pt pt
    have h₁ := (exists_simplex_iff _ _ _).1 ⟨σ, e₁, e₂, rfl⟩
    have h₂ := (exists_simplex_iff _ _ _).1 ⟨τ, e₃, e₄, e₅.symm⟩
    rw [sign_component_fst, sign_mul, sign_component_fst, sign_σ, one_mul, one_mul] at h₁
    rw [sign_mul, sign_component_fst, one_mul, one_mul, h₁] at h₂
    have h₃ := (exists_simplex_iff _ _ (edge c _ _).edge).1 h'
    rw [sign_mul, ← h₂, mul_one] at h₃
    exact h₃
  · rintro rfl
    refine ⟨_, hθ, (exists_simplex_iff _ _ _).2 ?_⟩
    rw [sign_mul]
    exact ((congrArg (_ * ·) (sign_component_fst_comp _ _)).trans (mul_one _)).symm

/-- Example: the product of `-1` and `1`. -/
theorem isSignExternal_neg_one : IsSignExternal (-1) 1 (-1) :=
  (isSignExternal_iff _ _ _).2 rfl

/-- Two identities do not have the exterior product `-1`. -/
theorem not_isSignExternal_neg_one : ¬ IsSignExternal 1 1 (-1) :=
  fun h => absurd ((isSignExternal_iff _ _ _).1 h) (by decide)

end Signs

/-! ### Truth values -/

theorem monotone_and : Monotone fun z : Prop × Prop => z.1 ∧ z.2 :=
  fun _ _ h => And.imp (fun x => h.1 x) fun x => h.2 x

theorem monotone_right : Monotone fun z : Prop × Prop => (fun _ q => q) z.1 z.2 :=
  fun _ _ h => h.2

/-- Conjunction. -/
def conj : nerve Prop ⊗ nerve Prop ⟶ nerve Prop := pairNerve monotone_and

/-- The second of two truth values. -/
def second : nerve Prop ⊗ nerve Prop ⟶ nerve Prop := pairNerve (f := fun _ q => q) monotone_right

/-- The true value as a vertex. -/
abbrev top : (nerve Prop) _⦋0⦌ := nerveEquiv.symm True

/-- Some edges have a composite with an interchange. -/
def HasExternal {U C D T : SSet.{u}} (S : U _⦋0⦌) (aU : U ⊗ U ⟶ U) (ηU : U ⊗ Δ[1] ⟶ U)
    (aC : U ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C) (aD : U ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D) (aT : U ⊗ T ⟶ T)
    (ηT : T ⊗ Δ[1] ⟶ T) (P : C ⊗ D ⟶ T) : Prop :=
  ∃ (M N : U _⦋0⦌) (x x' : C _⦋0⦌) (y y' : D _⦋0⦌) (f : Edge (aC.app (op ⦋0⦌) (M, x)) x')
    (g : Edge (aD.app (op ⦋0⦌) (N, y)) y')
    (h : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))),
    IsExternalEvaluation.IsComposite S aU ηU aC ηC aD ηD aT ηT P f g h

/-- When the first action forgets the acting value, the interchange would have to turn `False`
into `True`, so nothing is an exterior product. -/
theorem not_hasExternal_second :
    ¬ HasExternal top conj (fst _ _) second (fst _ _) conj (fst _ _) conj (fst _ _) conj := by
  rintro ⟨_, _, _, _, _, _, _, _, _, θ, ⟨h₀, h₁, hi, -⟩, -⟩
  obtain ⟨g, -⟩ := hi ((nerveEquiv.symm False, top), (top, top))
  have hle := ((congrArg nerveEquiv (δ_zero_component θ _)).ge.trans
    (leOfHom (nerve.homEquiv g))).trans (congrArg nerveEquiv (δ_one_component θ _)).le
  rw [h₀, h₁] at hle
  exact (hle ⟨trivial, trivial, trivial⟩).1.1

end InfinityCat.ExternalEvaluationSanity
