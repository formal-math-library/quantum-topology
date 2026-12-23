/-
The chains of a universal covering space as right modules over the group ring: first properties.
-/
import Canon.AlgebraicTopology.LocalCoefficients.DeckChains
import Canon.Lemmas.SingularHomology.SimplexChain

/-!
# First properties of the chains of a universal covering space

For a universal covering `p : E → X` with base points `e₀`, `x₀`:

* the covering transformation of the class of a loop `γ` is read off from any lift of `γ`
  starting at `e₀` (`IsUniversalCovering.deck_fromPath_mk`);
* the loop class `g` sends the chain of a simplex `σ` to the chain of `deck g ∘ σ`
  (`IsUniversalCovering.op_of_smul_simplexChain`);
* the chains of degree `n` are the free abelian group on the singular `n`-simplices of `E`
  (`IsUniversalCovering.chainsAddEquiv`), and the differential of the chain of a simplex is the
  alternating sum of the chains of its faces (`IsUniversalCovering.d_simplexChain`);
* a loop class that fixes the chain of one simplex is trivial
  (`IsUniversalCovering.op_of_smul_simplexChain_eq_self_iff`).
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace IsUniversalCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {p : E → X} {e₀ : E} {x₀ : X}

omit [LocallyPathConnectedSpace X] in
/-- The lift of the class of a loop `γ` at `x₀` ends where any lift of `γ` that starts at the
base point `e₀` ends. -/
theorem liftEnd_fromPath_mk (h : IsUniversalCovering p e₀ x₀) (γ : Path x₀ x₀)
    {Γ : unitInterval → E} (hΓ : Continuous Γ) (hΓp : ∀ t, p (Γ t) = γ t) (hΓ₀ : Γ 0 = e₀) :
    h.liftEnd (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Γ 1 :=
  h.1.monodromy_mk_eq_of_lift γ ⟨e₀, h.2.2⟩ hΓ hΓp hΓ₀

/-- The covering transformation of the class of a loop `γ` at `x₀` is the homeomorphism over the
base that moves `e₀` to the end point of a lift of `γ` starting at `e₀`. -/
theorem deck_fromPath_mk (h : IsUniversalCovering p e₀ x₀) (γ : Path x₀ x₀)
    {Γ : unitInterval → E} (hΓ : Continuous Γ) (hΓp : ∀ t, p (Γ t) = γ t) (hΓ₀ : Γ 0 = e₀)
    {φ : E ≃ₜ E} (hφ : p ∘ φ = p) (hφ₀ : φ e₀ = Γ 1) :
    h.deck (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = φ :=
  (h.eq_deck hφ (hφ₀.trans (h.liftEnd_fromPath_mk γ hΓ hΓp hΓ₀).symm)).symm

/-- Two loop classes with the same covering transformation are equal. -/
theorem deck_injective (h : IsUniversalCovering p e₀ x₀) : Function.Injective h.deck := by
  intro g g' hgg'
  have := h.2.1
  have h1 : h.liftEnd g = h.liftEnd g' := by
    rw [← h.deck_base g, ← h.deck_base g', hgg']
  exact h.1.monodromy_injective_of_simplyConnected ⟨e₀, h.2.2⟩ (Subtype.ext h1)

/-- A covering transformation of a loop class with a fixed point is the identity, and the loop
class is trivial. -/
theorem eq_one_of_deck_apply_eq (h : IsUniversalCovering p e₀ x₀) {g : FundamentalGroup X x₀}
    {a : E} (ha : h.deck g a = a) : g = 1 := by
  have := h.2.1
  refine h.deck_injective ?_
  rw [h.deck_one]
  exact Homeomorph.ext fun b => congrFun
    (h.1.eq_of_comp_eq (h.deck g).continuous continuous_id (h.comp_deck g) a ha) b

/-- The loop class `g` sends the chain of a simplex `σ` to the chain of the composite of `σ`
with the covering transformation of `g`. -/
theorem op_of_smul_simplexChain (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (g : FundamentalGroup X x₀) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ =
      h.simplexChain n ((h.deck g : C(E, E)).comp σ) := by
  have h1 : (MonoidAlgebra.opIntRingEquiv (FundamentalGroup X x₀)).toRingHom
      (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g)) =
      MonoidAlgebra.single (MulOpposite.op g) 1 := by
    simp [MonoidAlgebra.opIntRingEquiv, MonoidAlgebra.of_apply]
  change (MonoidAlgebra.opIntRingEquiv (FundamentalGroup X x₀)).toRingHom
      (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g)) •
    (show ((Rep.linearization ℤ (FundamentalGroup X x₀)ᵐᵒᵖ).obj
        (h.deckSimplices.obj (op ⦋n⦌))).ρ.asModule from
      MonoidAlgebra.single (((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : ℤ)) = _
  rw [h1, Representation.single_smul, one_smul]
  erw [Representation.linearize_single]
  rfl

/-- The chains of degree `n` of the total space, as an abelian group: the free abelian group on
the singular `n`-simplices. -/
def chainsAddEquiv (h : IsUniversalCovering p e₀ x₀) (n : ℕ) :
    h.deckChains.X n ≃+ (C(stdSimplex ℝ (Fin (n + 1)), E) →₀ ℤ) :=
  AddEquiv.trans
    { toFun := fun c =>
        (show MonoidAlgebra ℤ ((TopCat.toSSet.obj (TopCat.of E)).obj (op ⦋n⦌)) from c)
      invFun := fun c => (show h.deckChains.X n from c)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
    (MonoidAlgebra.coeffAddEquiv.trans
      (Finsupp.domCongr ((TopCat.of E).toSSetObjEquiv (op ⦋n⦌))))

/-- The chain of a simplex `σ` is the generator of the free abelian group that belongs to
`σ`. -/
theorem chainsAddEquiv_simplexChain (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    h.chainsAddEquiv n (h.simplexChain n σ) = Finsupp.single σ 1 := by
  change Finsupp.domCongr ((TopCat.of E).toSSetObjEquiv (op ⦋n⦌))
    (Finsupp.single (((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : ℤ)) = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]

/-- Distinct simplices have distinct chains. -/
theorem simplexChain_injective (h : IsUniversalCovering p e₀ x₀) (n : ℕ) :
    Function.Injective (h.simplexChain n) := by
  intro σ τ hστ
  have := congrArg (h.chainsAddEquiv n) hστ
  rw [chainsAddEquiv_simplexChain, chainsAddEquiv_simplexChain] at this
  exact Finsupp.single_left_injective one_ne_zero this

/-- The action of a loop class `g` fixes the chain of a simplex only if `g` is trivial: the
fundamental group acts freely on the singular simplices of the universal covering space. -/
theorem op_of_smul_simplexChain_eq_self_iff (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (g : FundamentalGroup X x₀) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X x₀) g) • h.simplexChain n σ =
      h.simplexChain n σ ↔ g = 1 := by
  constructor
  · intro hg
    rw [op_of_smul_simplexChain] at hg
    have h2 := h.simplexChain_injective n hg
    exact h.eq_one_of_deck_apply_eq
      (a := σ (stdSimplex.vertex 0)) (congrArg (fun f => f (stdSimplex.vertex 0)) h2)
  · rintro rfl
    rw [MonoidAlgebra.of_apply, ← MonoidAlgebra.one_def, MulOpposite.op_one, one_smul]

/-- The differential of the chain of a simplex is the alternating sum of the chains of its
faces. -/
theorem d_simplexChain (h : IsUniversalCovering p e₀ x₀) (n : ℕ)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), E)) :
    (h.deckChains.d (n + 1) n).hom (h.simplexChain (n + 1) σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        h.simplexChain n (σ.comp (AlgebraicTopology.stdFace i)) := by
  let S : SimplicialObject (ModuleCat.{u} (MonoidAlgebra ℤ (FundamentalGroup X x₀))ᵐᵒᵖ) :=
    h.deckSimplices ⋙ Rep.linearization ℤ (FundamentalGroup X x₀)ᵐᵒᵖ ⋙
      Rep.toModuleMonoidAlgebra ⋙
      ModuleCat.restrictScalars (MonoidAlgebra.opIntRingEquiv (FundamentalGroup X x₀)).toRingHom
  have hd := AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq S n
  have key : ∀ i : Fin (n + 2),
      (S.δ i).hom (show S.obj (op ⦋n + 1⦌) from h.simplexChain (n + 1) σ) =
        (show S.obj (op ⦋n⦌) from h.simplexChain n (σ.comp (AlgebraicTopology.stdFace i))) := by
    intro i
    exact Representation.linearizeMap_single (k := ℤ) (h.deckSimplices.δ i)
      (show (h.deckSimplices.obj (op ⦋n + 1⦌)).V from
        ((TopCat.of E).toSSetObjEquiv (op ⦋n + 1⦌)).symm σ) (1 : ℤ)
  have hd' : (h.deckChains.d (n + 1) n).hom (h.simplexChain (n + 1) σ) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • S.δ i).hom
        (show S.obj (op ⦋n + 1⦌) from h.simplexChain (n + 1) σ) :=
    congrArg (fun f => f.hom (show S.obj (op ⦋n + 1⦌) from h.simplexChain (n + 1) σ)) hd
  rw [hd', ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModuleCat.hom_smul, LinearMap.smul_apply, key]
  rfl

end IsUniversalCovering
