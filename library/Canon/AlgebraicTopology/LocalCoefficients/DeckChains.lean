/-
The singular chains of a universal covering space as right modules over the group ring of the
fundamental group of the base.
-/
import Canon.Topology.UniversalCover
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Covering.Classification
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# The chains of a universal covering space as right modules over the group ring

Let `p : E → X` be a universal covering of a locally path-connected pointed space `(X, x₀)`,
with base point `e₀` over `x₀`, and let `π = π₁(X, x₀)`.

* `IsUniversalCovering.deck h g` is the covering transformation of the loop class `g`: the
  homeomorphism of `E` over `X` that moves `e₀` to the end point of the lift of `g` starting
  at `e₀`.  It is the only one (`IsUniversalCovering.eq_deck`), and
  `deck (g * g') = deck g' ∘ deck g` (`IsUniversalCovering.deck_mul`), so that
  `e · g = deck g e` is a right action of `π` on `E`.
* `IsUniversalCovering.deckChains h` is the integral singular chain complex of `E` as a complex
  of right modules over the group ring `ℤ[π]`: the loop class `g` sends a singular simplex `σ`
  to `deck g ∘ σ`.
* `IsUniversalCovering.simplexChain h n σ` is the chain of degree `n` of a singular simplex `σ`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace IsUniversalCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {e₀ : E} {x₀ : X}

/-- The end point of the lift, starting at the base point `e₀`, of a loop of the base in the
class `g`. -/
def liftEnd (h : IsUniversalCovering p e₀ x₀) (g : FundamentalGroup X x₀) : E :=
  (h.1.monodromy (FundamentalGroup.toPath g) ⟨e₀, h.2.2⟩ : p ⁻¹' {x₀})

/-- The end point of the lift of a loop at `x₀` lies over `x₀`. -/
theorem map_liftEnd (h : IsUniversalCovering p e₀ x₀) (g : FundamentalGroup X x₀) :
    p (h.liftEnd g) = x₀ :=
  (h.1.monodromy (FundamentalGroup.toPath g) ⟨e₀, h.2.2⟩).2

/-- A homeomorphism of the total space over the base is determined by the image of the base
point. -/
theorem homeomorph_ext (h : IsUniversalCovering p e₀ x₀) {φ ψ : E ≃ₜ E} (hφ : p ∘ φ = p)
    (hψ : p ∘ ψ = p) (h₀ : φ e₀ = ψ e₀) : φ = ψ :=
  haveI := h.2.1
  Homeomorph.ext fun a => congrFun
    (h.1.eq_of_comp_eq φ.continuous ψ.continuous (hφ.trans hψ.symm) e₀ h₀) a

section CoveringTransformation

variable [LocallyPathConnectedSpace X]

/-- Some homeomorphism of the total space over the base moves the base point `e₀` to a given
point of its fibre. -/
theorem exists_homeomorph_apply_base (h : IsUniversalCovering p e₀ x₀) {e₁ : E}
    (h₁ : p e₁ = x₀) : ∃ φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = e₁ :=
  haveI := h.2.1
  haveI := h.1.locallyPathConnectedSpace
  h.1.exists_homeomorph_of_simplyConnected h.1 e₀ e₁ (h.2.2.trans h₁.symm)

/-- The covering transformation of the loop class `g`: the homeomorphism of the total space
over the base that moves the base point `e₀` to the end point of the lift of `g` starting at
`e₀`. -/
def deck (h : IsUniversalCovering p e₀ x₀) (g : FundamentalGroup X x₀) : E ≃ₜ E :=
  Classical.choose (show ∃ φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = h.liftEnd g from
    h.exists_homeomorph_apply_base (h.map_liftEnd g))

/-- The covering transformation of a loop class commutes with the projection. -/
theorem comp_deck (h : IsUniversalCovering p e₀ x₀) (g : FundamentalGroup X x₀) :
    p ∘ h.deck g = p :=
  (Classical.choose_spec (show ∃ φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = h.liftEnd g from
    h.exists_homeomorph_apply_base (h.map_liftEnd g))).1

/-- The covering transformation of `g` moves the base point to the end point of the lift of
`g`. -/
theorem deck_base (h : IsUniversalCovering p e₀ x₀) (g : FundamentalGroup X x₀) :
    h.deck g e₀ = h.liftEnd g :=
  (Classical.choose_spec (show ∃ φ : E ≃ₜ E, p ∘ φ = p ∧ φ e₀ = h.liftEnd g from
    h.exists_homeomorph_apply_base (h.map_liftEnd g))).2

/-- The covering transformation of `g` is the only homeomorphism over the base that moves the
base point to the end point of the lift of `g`. -/
theorem eq_deck (h : IsUniversalCovering p e₀ x₀) {g : FundamentalGroup X x₀} {φ : E ≃ₜ E}
    (hφ : p ∘ φ = p) (h₀ : φ e₀ = h.liftEnd g) : φ = h.deck g :=
  h.homeomorph_ext hφ (h.comp_deck g) (h₀.trans (h.deck_base g).symm)

/-- The covering transformation of the constant loop is the identity. -/
theorem deck_one (h : IsUniversalCovering p e₀ x₀) : h.deck 1 = Homeomorph.refl E :=
  (h.eq_deck (g := 1) rfl
    (congrArg Subtype.val (congrFun h.1.monodromy_refl ⟨e₀, h.2.2⟩)).symm).symm

/-- The covering transformation of a product `g * g'`, the class of a loop of `g'` followed by
a loop of `g`, is the transformation of `g` followed by that of `g'`. -/
theorem deck_mul (h : IsUniversalCovering p e₀ x₀) (g g' : FundamentalGroup X x₀) :
    h.deck (g * g') = (h.deck g).trans (h.deck g') := by
  refine (h.eq_deck ?_ ?_).symm
  · funext a
    exact (congrFun (h.comp_deck g') _).trans (congrFun (h.comp_deck g) a)
  · change h.deck g' (h.deck g e₀) = _
    rw [h.deck_base g]
    refine (h.1.map_monodromy h.1 (h.deck g').continuous (congrFun (h.comp_deck g'))
      (FundamentalGroup.toPath g) ⟨e₀, h.2.2⟩).trans ?_
    change _ = ((h.1.monodromy ((FundamentalGroup.toPath g').trans (FundamentalGroup.toPath g))
      ⟨e₀, h.2.2⟩ : p ⁻¹' {x₀}) : E)
    rw [h.1.monodromy_trans_apply]
    congr 2
    exact Subtype.ext (h.deck_base g')

end CoveringTransformation

/-- The right action of the fundamental group of the base on the singular simplices of the
total space of a universal covering, written as an action of the opposite group: the loop class
`g` sends a simplex to its composite with the covering transformation of `g`. -/
@[reducible]
def simplexAction [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀)
    (n : SimplexCategoryᵒᵖ) :
    MulAction (FundamentalGroup X x₀)ᵐᵒᵖ ((TopCat.toSSet.obj (TopCat.of E)).obj n) where
  smul g τ := (TopCat.toSSet.map (TopCat.ofHom (h.deck g.unop : C(E, E)))).app n τ
  one_smul τ := by
    change (TopCat.toSSet.map (TopCat.ofHom (h.deck 1 : C(E, E)))).app n τ = τ
    rw [h.deck_one]
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom (f.app n) : _ → _))
      (TopCat.toSSet.map_id (TopCat.of E))) τ
  mul_smul a b τ := by
    change (TopCat.toSSet.map (TopCat.ofHom (h.deck (b.unop * a.unop) : C(E, E)))).app n τ =
      (TopCat.toSSet.map (TopCat.ofHom (h.deck a.unop : C(E, E)))).app n
        ((TopCat.toSSet.map (TopCat.ofHom (h.deck b.unop : C(E, E)))).app n τ)
    rw [h.deck_mul]
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom (f.app n) : _ → _))
      (TopCat.toSSet.map_comp (TopCat.ofHom (h.deck b.unop : C(E, E)))
        (TopCat.ofHom (h.deck a.unop : C(E, E))))) τ

/-- The singular simplices of the total space of a universal covering, as a simplicial set with
the right action of the fundamental group of the base by covering transformations. -/
def deckSimplices [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀) :
    SimplicialObject (Action (Type u) (FundamentalGroup X x₀)ᵐᵒᵖ) where
  obj n := @Action.ofMulAction (FundamentalGroup X x₀)ᵐᵒᵖ _ _ (h.simplexAction n)
  map f := ⟨↾((TopCat.toSSet.obj (TopCat.of E)).map f), fun g =>
    ConcreteCategory.hom_ext _ _ fun τ =>
      congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _))
        ((TopCat.toSSet.map (TopCat.ofHom (h.deck g.unop : C(E, E)))).naturality f)) τ⟩
  map_id n := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of E)).map_id n)
  map_comp f g := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of E)).map_comp f g)

end IsUniversalCovering

/-- The opposite of the integral group ring of a monoid `G` is the integral group ring of the
opposite monoid: the opposite of the element `g` of the group ring corresponds to the opposite
of `g`. -/
def MonoidAlgebra.opIntRingEquiv (G : Type*) [Monoid G] :
    (MonoidAlgebra ℤ G)ᵐᵒᵖ ≃+* MonoidAlgebra ℤ Gᵐᵒᵖ :=
  MonoidAlgebra.opRingEquiv.trans (MonoidAlgebra.mapRingEquiv Gᵐᵒᵖ (RingEquiv.toOpposite ℤ).symm)

namespace IsUniversalCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {e₀ : E} {x₀ : X}

/-- **The singular chains of the universal covering space as right modules over the group ring
of the fundamental group.**  Let `p : E → X` be a universal covering of the locally
path-connected pointed space `(X, x₀)`, with base point `e₀` over `x₀`, and let
`π = π₁(X, x₀)`.  A loop class `g` has a covering transformation `D_g`, the homeomorphism of
`E` over `X` that moves `e₀` to the end point of the lift of `g` starting at `e₀`, and
`e · g = D_g e` is a right action of `π` on `E`.  The complex is the integral singular chain
complex of `E`: its term of degree `n` is the free abelian group on the singular `n`-simplices
of `E`, and its differential is the alternating sum of the faces.  Every term is a right module
over the group ring `ℤ[π]`, in which `g` sends a simplex `σ` to `D_g ∘ σ`, and the
differentials are linear over `ℤ[π]`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.110.
See more: May–Shulman, Spectral sequences for local coefficients, Definition 1;
Friedl–Nagel–Orson–Powell, A survey of the foundations of four-manifold theory, arXiv:1910.07372,
Definition A.2
Convention: a right module over `R` is a module over `Rᵐᵒᵖ`; Mathlib's product `g * g'` of loop classes is a loop of `g'` followed by a loop of `g`, so that `D_(g * g') = D_g' ∘ D_g` and `σ ↦ D_g ∘ σ` is a right action; the base is locally path-connected and need not be path-connected. -/
def deckChains [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀) :
    ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ (FundamentalGroup X x₀))ᵐᵒᵖ) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (h.deckSimplices ⋙ Rep.linearization ℤ (FundamentalGroup X x₀)ᵐᵒᵖ ⋙
      Rep.toModuleMonoidAlgebra ⋙
      ModuleCat.restrictScalars (MonoidAlgebra.opIntRingEquiv (FundamentalGroup X x₀)).toRingHom)

/-- The chain of degree `n` of a singular `n`-simplex `σ` of the total space: the simplex `σ`
with coefficient one. -/
def simplexChain [LocallyPathConnectedSpace X] (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) : h.deckChains.X n :=
  (MonoidAlgebra.single (((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : ℤ) :
    MonoidAlgebra ℤ ((TopCat.toSSet.obj (TopCat.of E)).obj (op ⦋n⦌)))

end IsUniversalCovering
