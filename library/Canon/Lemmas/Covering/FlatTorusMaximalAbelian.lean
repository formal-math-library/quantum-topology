/-
The maximal abelian covering of the torus `ℝᵈ / ℤᵈ`.
-/
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.Manifold.FlatTorusBundle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Maximal abelian coverings of spaces with a commutative fundamental group

If the fundamental group of `X` is commutative, a null-homologous loop of `X` is null-homotopic,
so a simply connected covering of `X` maps homeomorphically onto every maximal abelian covering
of `X`.  For the torus `ℝᵈ / ℤᵈ` this shows that the maximal abelian covering is contractible.

## Main results

* `IsMaximalAbelianCovering.nonempty_homeomorph_of_commute`: the comparison with a simply
  connected covering.
* `IsMaximalAbelianCovering.contractibleSpace_flatTorus`: the total space of a maximal abelian
  covering of the torus is contractible.
-/

universe u

open AlgebraicTopology

namespace IsMaximalAbelianCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- If the fundamental group of `X` is commutative, every simply connected covering of `X` is
homeomorphic to the total space of every maximal abelian covering of `X`. -/
theorem nonempty_homeomorph_of_commute (hp : IsMaximalAbelianCovering p) {F : Type*}
    [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F] (q : C(F, X))
    (hq : IsCoveringMap q)
    (hX : ∀ (x : X) (a b : FundamentalGroup X x), a * b = b * a) : Nonempty (F ≃ₜ E) := by
  have := hp.2.1
  have := hp.pathConnectedSpace_base
  obtain ⟨e₀⟩ := (inferInstance : Nonempty F)
  obtain ⟨a, ha⟩ := hp.surjective (q e₀)
  obtain ⟨Φ, ⟨hΦ0, hΦ⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts q e₀ a ha
  have hΦ' : ∀ y, p (Φ y) = q y := congrFun hΦ
  have hloc : IsLocalHomeomorph Φ :=
    IsLocalHomeomorph.of_comp (hΦ ▸ hq.isLocalHomeomorph) hp.isCoveringMap.isLocalHomeomorph
      Φ.continuous
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have h : q y = q x := by rw [← hΦ', ← hΦ', hxy]
    let γ : Path x y := PathConnectedSpace.somePath x y
    let L : Path (q x) (q x) := (γ.map q.continuous).cast rfl h.symm
    obtain ⟨z, hz, hz0⟩ := hp.exists_cycles_of_loop
      ⟨fun s => Φ (γ (stdSimplexHomeomorphUnitInterval s)),
        Φ.continuous.comp (γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous)⟩ (by
          show Φ (γ 1) = Φ (γ 0)
          rw [γ.source, γ.target, hxy])
    obtain ⟨z', hz', hzL⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex
      (p.comp ⟨fun s => Φ (γ (stdSimplexHomeomorphUnitInterval s)),
        Φ.continuous.comp (γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous)⟩) L
      fun t => by simp [L, hΦ']
    rw [Torsion.iCycles_injective _ 1 (hz'.trans hz.symm), hz0] at hzL
    have hL : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L) :
        FundamentalGroup X (q x)) = 1 := by
      have hcom := (Hurewicz.loopClass_eq_zero_iff _ _ _).1 hzL.symm
      rwa [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer.2 (fun g _ => ?_),
        Subgroup.mem_bot] at hcom
      exact Subgroup.mem_centralizer_iff.2 fun g' _ => hX _ g' g
    have h1 : hq.monodromy (Path.Homotopic.Quotient.mk L) ⟨x, rfl⟩ = ⟨y, h⟩ :=
      hq.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk γ) (congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun _ => rfl)))
    have h2 : hq.monodromy (Path.Homotopic.Quotient.mk L) ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
      rw [show (Path.Homotopic.Quotient.mk L : Path.Homotopic.Quotient (q x) (q x)) = .refl _ from hL,
        hq.monodromy_refl]
      rfl
    exact congrArg Subtype.val (h2.symm.trans h1)
  have hsurj : Function.Surjective Φ := by
    intro b
    let δ : Path a b := PathConnectedSpace.somePath a b
    obtain ⟨η, hη, hη0⟩ := hq.exists_path_lifts (p.comp δ.toContinuousMap) e₀ (by
      show p (δ 0) = q e₀
      rw [δ.source, ha])
    refine ⟨η 1, ?_⟩
    have h0 : p a = (p.comp δ.toContinuousMap) 0 := by
      show p a = p (δ 0)
      rw [δ.source]
    have h1 := (hp.isCoveringMap.eq_liftPath_iff' (γ := p.comp δ.toContinuousMap) h0.symm
      (Γ := δ.toContinuousMap)).2 ⟨rfl, δ.source⟩
    have h2 := (hp.isCoveringMap.eq_liftPath_iff' (γ := p.comp δ.toContinuousMap) h0.symm
      (Γ := Φ.comp η)).2 ⟨funext fun t => (hΦ' (η t)).trans (congrFun hη t),
        (congrArg Φ hη0).trans hΦ0⟩
    exact (congrArg (fun Γ : C(unitInterval, E) => Γ 1) (h2.trans h1.symm)).trans δ.target
  exact ⟨hloc.toHomeomorphOfBijective ⟨hinj, hsurj⟩⟩

end IsMaximalAbelianCovering

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The covering projection of the torus is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) := by
  have := discreteTopology_ker_projHom d
  exact ((isQuotientMap_proj (d := d)).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := projHom d) DiscreteTopology.isDiscrete).isCoveringMap

/-- The fundamental group of the torus is commutative at every base point. -/
theorem fundamentalGroup_mul_comm (x : FlatTorus d) (a b : FundamentalGroup (FlatTorus d) x) :
    a * b = b * a := by
  have : PathConnectedSpace (FlatTorus d) :=
    (proj_surjective (d := d)).pathConnectedSpace continuous_proj
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (0 : FlatTorus d)).trans
    (windingEquiv d)
  exact e.injective (by rw [map_mul, map_mul, mul_comm])

end Manifold.FlatTorus

/-- **The maximal abelian covering of the torus `ℝᵈ / ℤᵈ` is contractible.** -/
theorem IsMaximalAbelianCovering.contractibleSpace_flatTorus {d : ℕ} {E : Type}
    [TopologicalSpace E]
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Manifold.FlatTorus d))) E]
    {p : C(E, Manifold.FlatTorus d)} (hp : IsMaximalAbelianCovering p) :
    ContractibleSpace E := by
  obtain ⟨e⟩ := hp.nonempty_homeomorph_of_commute
    ⟨Manifold.FlatTorus.proj, Manifold.FlatTorus.continuous_proj⟩
    Manifold.FlatTorus.isCoveringMap_proj Manifold.FlatTorus.fundamentalGroup_mul_comm
  exact e.symm.contractibleSpace
