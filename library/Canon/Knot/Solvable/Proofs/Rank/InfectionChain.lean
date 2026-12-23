/-
Infection by a knot with a chain gives a chain one higher.
-/
import Canon.Knot.Solvable.Proofs.Rank.InfectionSolution
import Canon.Lemmas.TopologicalTheories.Rank.GeneratesOfHomology
import Canon.Lemmas.TopologicalTheories.Rank.InfectionModule.Splice
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.Agrees
import Canon.Knot.Solvable.Proofs.Rank.Family
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.TopologicalFour.InfiniteRank.Infection.Splice

/-!
# Infection adds a level to a chain

Let `W₁` be a solution with no second homology for the model and let the infecting knot have a
chain of height `n`.  If the axis carries the Alexander module of the infected knot, the glued
solution is a chain of height `n + 1`.

Route: the piece is the solution of the infecting knot, the curve its meridian, and the cycle of
the glued manifold is chosen to agree with that of the piece with sign one.

## Main results

* `FarTopology.Rank.exists_isChain_infection`.
* `FarTopology.Rank.exists_hasChainFilling_succ`: the step for the model knot.
-/

open CategoryTheory AlgebraicTopology Function Metric Set Topology
open TopManifold TopManifold.IsRhoInvariant SingularHomology Knot
open TopologicalFour.InfiniteRank.Infection
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

/-- A chain has a relative fundamental cycle and second Betti number two. -/
theorem IsChain.cycle_and_finrank {m n : ℕ} {M W : Type} [TopologicalSpace M]
    [TopologicalSpace W] {i : C(M, W)} {z : singularChain W 4} (h : IsChain m n i z) :
    IsRelativeFundamentalCycle z ∧
      Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 := by
  cases n with
  | zero => exact ⟨h.2.1, h.2.2.1⟩
  | succ n => exact ⟨h.2.1, h.2.2.1⟩

/-- **Infection adds a level to a chain.** -/
theorem exists_isChain_infection {m n : ℕ} {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [PathConnectedSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁]
    [TopologicalSpace W₂] {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (h₁ : IsSolution (2 * (n + 1)) i₁)
    (hH₂W₁ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W₁)))
    {z' : singularChain W₂ 4} (h₂ : IsChain m n i₂ z')
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)).hom p = 0)
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)} (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : Set.range a₁ ∪ Set.range a₂ = Set.univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1)
    (hα : HasCyclicRootModule M (a₂.comp c₂)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (z : singularChain W 4),
      IsChain m (n + 1) i z := by
  obtain ⟨hz', hrank⟩ := h₂.cycle_and_finrank
  have hs₂ := h₂.isSolution
  obtain ⟨W, tW, i, e₁, e₂, hsol, hpiece, hzero, hsum, hia₂⟩ :=
    exists_piece_of_infection (m := 2 * n) h₁ hs₂ hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₂ hC₂ hcov hmeet
  obtain ⟨⟨hW, hWc, hWo, -⟩, hWconn, -⟩ := hsol.isH1Bordism
  obtain ⟨⟨hW₂, hW₂c, -, -⟩, hW₂conn, -⟩ := hs₂.isH1Bordism
  obtain ⟨z₀, hz₀⟩ := exists_isRelativeFundamentalCycle hW hWo.some
  obtain ⟨z, hz, hag⟩ := exists_agrees_one hW₂ hW hpiece hz' hz₀
  have := hW.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hWconn
  refine ⟨W, tW, i, z, hsol, hz, ?_, a₂.comp c₂, hα, M₂, W₂, inferInstance, inferInstance, i₂, z',
    e₂, ⟨fun u => (c₂ u : M₂), by fun_prop⟩, h₂, hpiece, killsAbelian_of_map_eq_zero e₂ hzero,
    generates_of_surjective _ ?_, hag, ?_⟩
  · have hb : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)).hom := by
      refine ⟨fun x y h => ?_, fun w => ?_⟩
      · exact congrArg Prod.snd (hsum.1 (a₁ := (0, x)) (a₂ := (0, y)) (by simpa using h))
      · obtain ⟨⟨p, q⟩, rfl⟩ := hsum.2 w
        exact ⟨q, by simp [Subsingleton.elim p 0]⟩
    exact (LinearEquiv.ofBijective _ hb).finrank_eq.symm.trans hrank
  · have h := hH₂.comp (bijective_homology_circle_prod_one 1)
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp] at h
    convert h.2 using 4
    ext u
    exact hc₂ u
  · rw [show i.comp (a₂.comp c₂) = (e₂.comp i₂).comp ⟨fun u => (c₂ u : M₂), by fun_prop⟩ from
      ContinuousMap.ext fun u => hia₂ (c₂ u)]

open CappedTube (Sphere₃ linkPoint)

/-- A map out of a solid torus whose core is null-homologous is zero on first homology. -/
theorem map_eq_zero_of_core {X : Type} [TopologicalSpace X] (z : C(Circle × ℂ, X))
    (h : ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨fun φ => z (φ, 0), by fun_prop⟩ : C(Circle, X)))).hom p = 0) (p) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z)).hom p = 0 := by
  let c : C(Circle, Circle × (univ : Set ℂ)) := ⟨fun u => (u, ⟨0, mem_univ _⟩), by fun_prop⟩
  let v : C(Circle × (univ : Set ℂ), Circle × ℂ) :=
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.Set.univ ℂ) : C(_, _))
  obtain ⟨p, rfl⟩ := (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.Set.univ ℂ)).toHomotopyEquiv).surjective p
  obtain ⟨q, rfl⟩ := (TopManifold.bijective_homology_circle_prod (convex_univ (𝕜 := ℝ) (E := ℂ))
    ⟨0, mem_univ _⟩ 1).2 p
  show (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z)).hom
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom v)).hom
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c)).hom q)) = 0
  rw [← homology_map_comp_apply, ← homology_map_comp_apply]
  exact h q

/-- **Infection of the model raises the height of a chain filling.**  The model knot `R` has a
narrow tube, the axis carries the Alexander module of its zero surgery and a solution of every
level has no second homology. -/
theorem exists_hasChainFilling_succ {R : Link (𝓡 3) Sphere₃ 1} (T₁ : Tube R) {r : ℝ} (hr : 0 < r)
    (hn : IsNarrow T₁ r) (hz₁ : T₁.IsZeroFramed) (a : C(Circle, T₁.exterior))
    (ha : ∀ φ, (a φ : Sphere₃) = linkPoint φ 0)
    (ha0 : ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (T₁.toSurgery.comp a))).hom p = 0)
    {W₁ : Type} [TopologicalSpace W₁] {i₁ : C(T₁.ZeroSurgerySpace, W₁)}
    (h₁ : ∀ k, IsSolution k i₁)
    (hH₂W₁ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W₁)))
    (hα : HasCyclicRootModule T₁.ZeroSurgerySpace (T₁.toSurgery.comp a)) {m n : ℕ}
    {J : Link (𝓡 3) Sphere₃ 1} (hJ : HasChainFilling m n J) :
    ∃ K, HasChainFilling m (n + 1) K := by
  obtain ⟨T₂, W₂, tW₂, i₂, z', hz₂, h₂⟩ := hJ
  obtain ⟨z₁, z₂, a₁, a₂, c₂, hz₁o, hz₂o, haxis, hc₂, hH₂, hC₂, ha₁, ha₂, hcov, hmeet⟩ :=
    exists_infection_splice T₁ T₂ hr hn hz₂
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T₂
  have := Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T₁
  have hcore : (⟨fun φ => z₁ (φ, 0), by fun_prop⟩ : C(Circle, T₁.ZeroSurgerySpace)) =
      T₁.toSurgery.comp a := ContinuousMap.ext fun φ => by
    obtain ⟨x, hx, e⟩ := haxis φ
    exact e.trans (congrArg T₁.toSurgery (Subtype.ext (hx.trans (ha φ).symm)))
  have hH₁ := map_eq_zero_of_core z₁ (hcore ▸ ha0)
  obtain ⟨W, tW, i, z, h⟩ := exists_isChain_infection (h₁ _) hH₂W₁ h₂ hz₁o hz₂o hH₁ hH₂ ha₁
    ha₂ hc₂ hC₂ hcov hmeet (InfectionModule.hasCyclicRootModule_of_infection hz₁o hz₂o hH₂ ha₁ ha₂
      hc₂ hC₂ hcov hmeet (hcore ▸ hα))
  exact ⟨_, infectTube T₂ hr.ne' T₁ hn, W, tW, i, z,
    isZeroFramed_infectTube T₂ hr T₁ hn hz₁ hz₂, h⟩

end FarTopology.Rank

end
