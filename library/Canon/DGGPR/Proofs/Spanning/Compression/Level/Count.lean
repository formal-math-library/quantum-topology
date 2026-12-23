/-
First Betti number and components of a surface cut along a band and capped.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Surface.Genus
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Bare
import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.CutSurface
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The count of a compressed surface

The first Betti number of a closed oriented surface is twice the number of its components less
its Euler characteristic.  So cutting along a band that separates no component, and capping,
keeps the components and lowers the first Betti number by two.

## Main results

* `BordismB.ClosedOrientedManifold.finrank_cohomologyOne_add_eulerChar`.
* `DGGPR.Spanning.natCard_connectedComponents_cut`, `DGGPR.Spanning.finrank_cut_add_two`.
-/

open scoped Manifold ContDiff
open Set Function Module AlgebraicTopology

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- The first real cohomology of a closed surface is finite-dimensional. -/
theorem finiteDimensional_cohomologyOne (M : ClosedOrientedManifold 2) :
    FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology M.toOther
  (otherRealCohomologyEquiv M.carrier).symm.finiteDimensional

/-- Real characters of a free abelian group of rank `n` form a space of dimension `n`. -/
theorem finrank_addMonoidHom {A : Type*} [AddCommGroup A] {n : ℕ} (e : A ≃+ (Fin n → ℤ)) :
    finrank ℝ (A →+ ℝ) = n := by
  rw [((addMonoidHomLequivInt ℝ).trans
    ((Basis.ofEquivFun e.toIntLinearEquiv).constr ℝ).symm).finrank_eq, finrank_fin_fun]

/-- A closed surface of genus `g` has first Betti number `2 g`. -/
theorem finrank_cohomologyOne_of_isSurfaceOfType {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {g : ℕ} (h : Canon.IsSurfaceOfType g 0 X) :
    finrank ℝ (singularCohomologyB ℝ X ℝ 1) = 2 * g := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨f⟩ := h.firstHomology x
  exact (otherRealCohomologyEquiv X).finrank_eq.trans (finrank_addMonoidHom
    ((Canon.Hurewicz.hurewiczIso x).toLinearEquiv.symm.toAddEquiv.trans f))

/-- A space that is homeomorphic to the surface of genus `g` has first Betti number `2 g`. -/
theorem finrank_cohomologyOne_of_homeomorph {X : Type} [TopologicalSpace X] {g : ℕ}
    (e : X ≃ₜ Canon.HandlebodyProfile.Surface g) :
    finrank ℝ (singularCohomologyB ℝ X ℝ 1) = 2 * g := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (Canon.HandlebodyProfile.Surface g)
  have : PathConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace X := e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact finrank_cohomologyOne_of_isSurfaceOfType
    ((Canon.StandardSurface.isSurfaceOfType g).of_homeomorph e.symm)

/-- **The first Betti number of a closed oriented surface**: twice the number of the components
less the Euler characteristic. -/
theorem finrank_cohomologyOne_add_eulerChar (M : ClosedOrientedManifold 2) :
    ∀ {χ : ℤ}, Canon.HasEulerChar M.carrier χ →
      (finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 1) : ℤ) + χ =
        2 * Nat.card (ConnectedComponents M.carrier) := by
  refine ClosedOrientedManifold.induction_on_components
    (P := fun M => ∀ {χ : ℤ}, Canon.HasEulerChar M.carrier χ →
      (finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 1) : ℤ) + χ =
        2 * Nat.card (ConnectedComponents M.carrier)) ?_ ?_ ?_ M
  · intro A B φ _ h χ hχ
    have e := h (hχ.of_homeomorph φ.toHomeomorph.symm)
    let f : C(A.carrier, B.carrier) := ⟨φ, φ.continuous⟩
    let g : C(B.carrier, A.carrier) := ⟨φ.symm, φ.symm.continuous⟩
    have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext φ.apply_symm_apply
    have hgf : g.comp f = ContinuousMap.id _ := ContinuousMap.ext φ.symm_apply_apply
    let E : singularCohomologyB ℝ A.carrier ℝ 1 ≃ₗ[ℝ] singularCohomologyB ℝ B.carrier ℝ 1 :=
      LinearEquiv.ofLinearMap (singularCohomologyB.map ℝ ℝ 1 g) (singularCohomologyB.map ℝ ℝ 1 f)
        (by rw [← singularCohomologyB.map_comp, hfg, singularCohomologyB.map_id])
        (by rw [← singularCohomologyB.map_comp, hgf, singularCohomologyB.map_id])
    rwa [Nat.card_congr φ.toHomeomorph.connectedComponentsEquiv, E.finrank_eq] at e
  · intro χ hχ
    have : IsEmpty (empty 2).carrier := inferInstance
    have := singularCohomologyB.subsingleton_of_isEmpty (R := ℝ) (X := (empty 2).carrier)
      (A := ℝ) (n := 1)
    have : IsEmpty (ConnectedComponents (empty 2).carrier) :=
      ConnectedComponents.surjective_coe.isEmpty
    rw [hχ.unique Canon.hasEulerChar_of_isEmpty, Module.finrank_zero_of_subsingleton]
    simp
  · intro A B hA hB χ hχ
    obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface A.toOther
    have hg : Canon.HasEulerChar A.carrier (2 - 2 * (g : ℤ)) :=
      (Canon.StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm
    obtain ⟨χB, hχB, -⟩ := B.toOther.exists_hasEulerChar
    obtain rfl := hχ.unique (hg.sum hχB)
    have hrA : finrank ℝ (singularCohomologyB ℝ A.carrier ℝ 1) = 2 * g := by
      exact finrank_cohomologyOne_of_homeomorph e.toHomeomorph
    have := A.finiteDimensional_cohomologyOne
    have := B.finiteDimensional_cohomologyOne
    have hf : finrank ℝ (singularCohomologyB ℝ (A.sum B).carrier ℝ 1) = 2 * g +
        finrank ℝ (singularCohomologyB ℝ B.carrier ℝ 1) := by
      rw [← hrA, ← Module.finrank_prod]
      exact LinearEquiv.finrank_eq
        (LinearEquiv.ofBijective _ (bijective_prod_map_sumInl_map_sumInr A B))
    have hc : Nat.card (ConnectedComponents (A.sum B).carrier) =
        1 + Nat.card (ConnectedComponents B.carrier) := by
      have := B.toOther.compactSpace
      have : LocallyConnectedSpace B.carrier :=
        ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) B.carrier
      have : Finite (ConnectedComponents B.carrier) := inferInstance
      have : Subsingleton (ConnectedComponents A.carrier) := inferInstance
      have : Nonempty (ConnectedComponents A.carrier) := inferInstance
      show Nat.card (ConnectedComponents (A.carrier ⊕ B.carrier)) = _
      rw [Nat.card_congr (ConnectedComponents.equivSum A.carrier B.carrier), Nat.card_sum,
        Nat.card_of_subsingleton (Classical.arbitrary (ConnectedComponents A.carrier))]
    have h := hB hχB
    rw [hf, hc]
    push_cast
    linarith

end BordismB.ClosedOrientedManifold

namespace DGGPR.Spanning

variable {S : BordismB.ClosedOrientedManifold 2}
  {γ : Canon.SimpleClosedCurve (𝓡 2) S.toOther.carrier} (c : γ.CutAndCap)

include c in
/-- A band that separates no component: cutting and capping keeps the number of components. -/
theorem natCard_connectedComponents_cut
    (h : ∀ x, IsPreconnected (connectedComponent x \ γ.range)) :
    Nat.card (ConnectedComponents c.surface.carrier) =
      Nat.card (ConnectedComponents S.carrier) := by
  have hcore : γ.range = range fun t => c.band (t, 0) :=
    congrArg range (funext fun t => (c.band_core t).symm)
  obtain ⟨n, b, hb, hbA⟩ := exists_bareSurface S (A := γ.range) fun x => by
    rw [hcore]
    exact not_connectedComponent_subset_core c.isAnnularBand_band x
  obtain ⟨g, hg, hgf⟩ :=
    Canon.DecoratedSurface.IsBandCut.exists_component (S := bareSurface S b hb) (c := c)
  have key : ∀ w ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier),
      ∃ i, ConnectedComponents.mk (c.toFun (b i)) = ConnectedComponents.mk w := fun w hw => by
    obtain ⟨i, hi⟩ := hb.2 (ConnectedComponents.mk (c.invFun w))
    refine ⟨i, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    exact ((h (c.invFun w)).image c.toFun
      (c.contMDiffOn_toFun.continuousOn.mono fun x hx => hx.2)).subset_connectedComponent
      ⟨_, ⟨mem_connectedComponent, c.mapsTo_invFun hw⟩, c.rightInvOn hw⟩
      ⟨_, ⟨ConnectedComponents.coe_eq_coe'.1 hi, hbA i⟩, rfl⟩
  have hbij : Bijective fun i =>
      (ConnectedComponents.mk (c.toFun (b i)) : ConnectedComponents c.surface.carrier) := by
    refine ⟨fun i j hij => hb.1 ?_, fun q => ?_⟩
    · show ConnectedComponents.mk (b i) = ConnectedComponents.mk (b j)
      rw [← hgf _ (hbA i), ← hgf _ (hbA j)]
      exact hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
        (ConnectedComponents.coe_eq_coe'.1 hij.symm)
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
      have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by simp
      have hd := Set.disjoint_iff_forall_ne.1 c.disjoint_discs
      by_cases hy : y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier)
      · exact key y hy
      rcases not_not.1 hy with rfl | rfl
      · obtain ⟨i, hi⟩ := key (c.disc₁ (EuclideanSpace.single 0 1)) <| by
          rintro (e | e)
          exacts [hne (c.injective_disc₁ e), hd ⟨_, rfl⟩ ⟨0, rfl⟩ e]
        exact ⟨i, hi.trans (ConnectedComponents.coe_eq_coe'.2
          ((isPreconnected_range c.isLocalDiffeomorph_disc₁.contMDiff.continuous
            ).subset_connectedComponent ⟨0, rfl⟩ ⟨_, rfl⟩))⟩
      · obtain ⟨i, hi⟩ := key (c.disc₂ (EuclideanSpace.single 0 1)) <| by
          rintro (e | e)
          exacts [hd ⟨0, rfl⟩ ⟨_, rfl⟩ e.symm, hne (c.injective_disc₂ e)]
        exact ⟨i, hi.trans (ConnectedComponents.coe_eq_coe'.2
          ((isPreconnected_range c.isLocalDiffeomorph_disc₂.contMDiff.continuous
            ).subset_connectedComponent ⟨0, rfl⟩ ⟨_, rfl⟩))⟩
  exact (Nat.card_eq_of_bijective _ hbij).symm.trans (Nat.card_eq_of_bijective _ hb)

include c in
/-- A band that separates no component: cutting and capping lowers the first Betti number by
two. -/
theorem finrank_cut_add_two (h : ∀ x, IsPreconnected (connectedComponent x \ γ.range)) :
    finrank ℝ (singularCohomologyB ℝ c.surface.carrier ℝ 1) + 2 =
      finrank ℝ (singularCohomologyB ℝ S.carrier ℝ 1) := by
  obtain ⟨χ, hχ, -⟩ := S.toOther.exists_hasEulerChar
  have hχ' := S.toOther.hasEulerChar_add_two_of_cut γ
    (show c.disc₁ 0 ≠ c.disc₂ 0 from fun e => disjoint_left.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, e.symm⟩)
    c.contMDiffOn_toFun.continuousOn c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun
    c.mapsTo_invFun c.leftInvOn c.rightInvOn hχ
  have h₁ := S.finrank_cohomologyOne_add_eulerChar hχ
  have h₂ := (BordismB.ClosedOrientedManifold.ofOther
    c.surface).finrank_cohomologyOne_add_eulerChar hχ'
  rw [natCard_connectedComponents_cut c h] at h₂
  linarith

end DGGPR.Spanning

end
