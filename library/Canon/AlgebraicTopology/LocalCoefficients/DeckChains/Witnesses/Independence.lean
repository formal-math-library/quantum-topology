import Canon.AlgebraicTopology.LocalCoefficients.DeckChains.Witnesses.Basic

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace IsUniversalCovering

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [LocallyPathConnectedSpace X] {p : E → X} {p' : E' → X} {e₀ : E} {e₀' : E'} {x₀ : X}

/-- A homeomorphism over the base between two universal coverings that matches the base points
carries the covering transformation of a loop class to the covering transformation of the same
loop class. -/
theorem trans_deck_eq (h : IsUniversalCovering p e₀ x₀) (h' : IsUniversalCovering p' e₀' x₀)
    {Φ : E ≃ₜ E'} (hΦ : p' ∘ Φ = p) (hΦ₀ : Φ e₀ = e₀') (g : FundamentalGroup X x₀) :
    Φ.trans (h'.deck g) = (h.deck g).trans Φ := by
  have hΦ' : ∀ a, p' (Φ a) = p a := congrFun hΦ
  have h1 : (Φ.trans (h'.deck g)).trans Φ.symm = h.deck g := by
    refine h.eq_deck ?_ ?_
    · funext a
      change p (Φ.symm (h'.deck g (Φ a))) = p a
      rw [← hΦ' (Φ.symm _), Φ.apply_symm_apply]
      exact (congrFun (h'.comp_deck g) (Φ a)).trans (hΦ' a)
    · change Φ.symm (h'.deck g (Φ e₀)) = _
      rw [hΦ₀, h'.deck_base, Φ.symm_apply_eq]
      refine Eq.trans ?_ (h.1.map_monodromy h'.1 Φ.continuous hΦ' (FundamentalGroup.toPath g)
        ⟨e₀, h.2.2⟩).symm
      change ((h'.1.monodromy (FundamentalGroup.toPath g) ⟨e₀', h'.2.2⟩ : p' ⁻¹' {x₀}) : E') =
        ((h'.1.monodromy (FundamentalGroup.toPath g)
          ⟨Φ e₀, (hΦ' e₀).trans h.2.2⟩ : p' ⁻¹' {x₀}) : E')
      congr 2
      exact Subtype.ext hΦ₀.symm
  rw [← h1]
  ext a
  simp

/-- A homeomorphism over the base between two universal coverings that matches the base points
induces an isomorphism between their simplicial sets of singular simplices with the actions of
the fundamental group. -/
def deckSimplicesIso (h : IsUniversalCovering p e₀ x₀) (h' : IsUniversalCovering p' e₀' x₀)
    {Φ : E ≃ₜ E'} (hΦ : p' ∘ Φ = p) (hΦ₀ : Φ e₀ = e₀') : h.deckSimplices ≅ h'.deckSimplices :=
  NatIso.ofComponents
    (fun n => Action.mkIso ((TopCat.toSSet.mapIso (TopCat.isoOfHomeo Φ)).app n)
      (fun g => by
        refine ConcreteCategory.hom_ext _ _ fun τ => ?_
        have key : TopCat.ofHom (h.deck g.unop : C(E, E)) ≫ TopCat.ofHom (Φ : C(E, E')) =
            TopCat.ofHom (Φ : C(E, E')) ≫ TopCat.ofHom (h'.deck g.unop : C(E', E')) := by
          ext a
          exact (DFunLike.congr_fun (h.trans_deck_eq h' hΦ hΦ₀ g.unop) a).symm
        exact congrFun (congrArg (fun f => (ConcreteCategory.hom (f.app n) : _ → _))
          ((TopCat.toSSet.map_comp _ _).symm.trans
            ((congrArg TopCat.toSSet.map key).trans (TopCat.toSSet.map_comp _ _)))) τ))
    (fun f => by
      refine Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun τ => ?_)
      exact congrFun (congrArg (fun φ => (ConcreteCategory.hom φ : _ → _))
        ((TopCat.toSSet.map (TopCat.ofHom (Φ : C(E, E')))).naturality f)) τ)

/-- A homeomorphism over the base between two universal coverings of a pointed space that
matches the base points induces an isomorphism between their chain complexes of right modules
over the group ring. -/
def deckChainsIso (h : IsUniversalCovering p e₀ x₀) (h' : IsUniversalCovering p' e₀' x₀)
    {Φ : E ≃ₜ E'} (hΦ : p' ∘ Φ = p) (hΦ₀ : Φ e₀ = e₀') : h.deckChains ≅ h'.deckChains :=
  (AlgebraicTopology.alternatingFaceMapComplex _).mapIso
    (Functor.isoWhiskerRight (h.deckSimplicesIso h' hΦ hΦ₀) _)

/-- The isomorphism induced by a homeomorphism `Φ` over the base sends the chain of a simplex
`σ` to the chain of `Φ ∘ σ`. -/
theorem deckChainsIso_hom_f_simplexChain (h : IsUniversalCovering p e₀ x₀)
    (h' : IsUniversalCovering p' e₀' x₀) {Φ : E ≃ₜ E'} (hΦ : p' ∘ Φ = p) (hΦ₀ : Φ e₀ = e₀')
    (n : ℕ) (σ : C(stdSimplex ℝ (Fin (n + 1)), E)) :
    ((h.deckChainsIso h' hΦ hΦ₀).hom.f n).hom (h.simplexChain n σ) =
      h'.simplexChain n ((Φ : C(E, E')).comp σ) := by
  exact Representation.linearizeMap_single (k := ℤ)
    ((h.deckSimplicesIso h' hΦ hΦ₀).hom.app (op ⦋n⦌))
      (show (h.deckSimplices.obj (op ⦋n⦌)).V from
        ((TopCat.of E).toSSetObjEquiv (op ⦋n⦌)).symm σ) (1 : ℤ)

end IsUniversalCovering
