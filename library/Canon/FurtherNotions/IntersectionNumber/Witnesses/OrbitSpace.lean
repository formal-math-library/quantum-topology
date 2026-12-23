/-
Orbit spaces of manifolds.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorPush
import Canon.Lemmas.TopManifold.Basic
import Canon.Topology.Covering.Deck
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.Topology.Covering.Quotient

/-!
# Orbit spaces of manifolds

The orbit space of a manifold by a free and properly discontinuous group of homeomorphisms is a
manifold, and the projection is a regular covering.

## Main results

* `FurtherNotions.Wall.exists_orbitSpace`: the orbit space.
* `FurtherNotions.Wall.exists_doubleCover`: the group of an involution without fixed points.
* `FurtherNotions.Wall.exists_cyclicCover`: the group of a homeomorphism that raises a height.
-/

open Set TopManifold Topology

namespace FurtherNotions.Wall

variable {n : ℕ} [NeZero n] {E : Type} [TopologicalSpace E] (hE : IsTopologicalManifold n E)

include hE

/-- **The orbit space** of a free and properly discontinuous group of homeomorphisms. -/
theorem exists_orbitSpace {G : Subgroup (E ≃ₜ E)} (hfree : ∀ g ∈ G, ∀ e, g e = e → g = 1)
    (hfin : ∀ K L : Set E, IsCompact K → IsCompact L → {g : G | (g.1 '' K ∩ L).Nonempty}.Finite) :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : C(E, X)), IsTopologicalManifold n X ∧
      IsCoveringMap p ∧ Function.Surjective p ∧ ∀ e e', p e = p e' ↔ ∃ g ∈ G, g e = e' := by
  have := hE.t2Space
  have := hE.secondCountableTopology
  have := MixedLemmas.locallyCompactSpace_of_isTopologicalManifold hE
  let _ : MulAction G E :=
    { smul := fun g e => g.1 e
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousConstSMul G E := ⟨fun g => g.1.continuous⟩
  have : IsCancelSMul G E := isCancelSMul_iff_eq_one_of_smul_eq.2 fun g e h =>
    Subtype.ext (hfree g.1 g.2 e h)
  have : ProperlyDiscontinuousSMul G E := ⟨fun {K L} => hfin K L⟩
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := E)
  have := ContinuousConstSMul.secondCountableTopology (Γ := G) (T := E)
  refine ⟨MulAction.orbitRel.Quotient G E, _, ⟨_, hq.isCoveringMap.continuous⟩,
    isTopologicalManifold_of_forall_exists_chart fun x => ?_, hq.isCoveringMap, hq.surjective,
    fun e e' => eq_comm.trans (hq.apply_eq_iff_mem_orbit.trans
      ⟨fun ⟨g, hg⟩ => ⟨g.1, g.2, hg⟩, fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩⟩)⟩
  obtain ⟨e, rfl⟩ := hq.surjective x
  obtain ⟨φ, he, hφ⟩ := hq.isCoveringMap.isLocalHomeomorph e
  obtain ⟨Φ, hΦ⟩ := hE.exists_halfSpace_chart e
  refine ⟨φ.symm.trans Φ, ?_⟩
  rw [hφ]
  exact ⟨φ.map_source he, by simpa [φ.left_inv he] using hΦ⟩

/-- **The orbit space of an involution** without fixed points of a connected manifold. -/
theorem exists_doubleCover [ConnectedSpace E] {τ : E ≃ₜ E} (hτ : τ * τ = 1)
    (hfree : ∀ e, τ e ≠ e) :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : C(E, X)), IsTopologicalManifold n X ∧
      Function.Surjective p ∧ IsNormalCovering p ∧ τ ∈ deckTransformations p ∧
        ∀ σ ∈ deckTransformations p, σ = 1 ∨ σ = τ := by
  have hG : ∀ g ∈ Subgroup.zpowers τ, g = 1 ∨ g = τ := by
    rintro _ ⟨m, rfl⟩
    have h2 : τ ^ (2 : ℤ) = 1 := by rw [zpow_two, hτ]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · exact Or.inl (by simp [zpow_mul, h2])
    · exact Or.inr (by simp [zpow_add, zpow_mul, h2])
  have : Finite (Subgroup.zpowers τ) := (finite_zpowers.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq τ).trans hτ⟩)).to_subtype
  obtain ⟨X, _, p, hX, hp, hs, hfib⟩ := exists_orbitSpace hE (G := Subgroup.zpowers τ)
    (fun g hg e h => (hG g hg).resolve_right fun hg => hfree e (hg ▸ h)) fun K L _ _ => toFinite _
  have hdeck : ∀ g ∈ Subgroup.zpowers τ, p ∘ g = p := fun g hg =>
    funext fun e => ((hfib e (g e)).2 ⟨g, hg, rfl⟩).symm
  refine ⟨X, _, p, hX, hs, ⟨hp, fun e e' h => ?_⟩, hdeck τ (Subgroup.mem_zpowers τ), fun σ hσ => ?_⟩
  · obtain ⟨g, hg, h⟩ := (hfib e e').1 h
    exact ⟨g, hdeck g hg, h⟩
  · obtain ⟨e⟩ : Nonempty E := inferInstance
    obtain ⟨g, hg, h⟩ := (hfib e (σ e)).1 (congrFun hσ e).symm
    exact (Homeomorph.ext (congrFun (hp.eq_of_comp_eq σ.continuous g.continuous
      (hσ.trans (hdeck g hg).symm) e h.symm))) ▸ hG g hg

/-- **The orbit space of a homeomorphism** that raises a height by one. -/
theorem exists_cyclicCover [PathConnectedSpace E] {t : E ≃ₜ E} {h : E → ℝ} (hc : Continuous h)
    (ht : ∀ e, h (t e) = h e + 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (p : C(E, X)), IsTopologicalManifold n X ∧
      IsInfiniteCyclicCovering p t := by
  have hn : ∀ (m : ℤ) e, h ((t ^ m) e) = h e + m := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro e
      rw [zpow_add_one, Homeomorph.mul_apply, ih, ht]
      push_cast
      ring
    | pred m ih =>
      intro e
      have h1 := ht (t⁻¹ e)
      rw [← Homeomorph.mul_apply, mul_inv_cancel, Homeomorph.one_apply] at h1
      rw [zpow_sub_one, Homeomorph.mul_apply, ih, h1]
      push_cast
      ring
  have hfree : ∀ (m : ℤ) e, (t ^ m) e = e → m = 0 := fun m e he => by
    have := hn m e
    rw [he] at this
    exact_mod_cast (left_eq_add.1 this)
  have hfin : ∀ K L : Set E, IsCompact K → IsCompact L →
      {g : Subgroup.zpowers t | (g.1 '' K ∩ L).Nonempty}.Finite := fun K L hK hL => by
    obtain ⟨a, ha⟩ := (hK.image hc).isBounded.subset_closedBall 0
    obtain ⟨b, hb⟩ := (hL.image hc).isBounded.subset_closedBall 0
    refine ((finite_Icc (-⌈a + b⌉) ⌈a + b⌉).image
      fun m : ℤ => (⟨t ^ m, m, rfl⟩ : Subgroup.zpowers t)).subset ?_
    rintro ⟨_, m, rfl⟩ ⟨_, ⟨e, he, rfl⟩, hL⟩
    have h1 := ha ⟨e, he, rfl⟩
    have h2 := hb ⟨_, hL, hn m e⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h1 h2
    have h3 := Int.le_ceil (a + b)
    exact ⟨m, ⟨by exact_mod_cast (by push_cast; linarith : ((-⌈a + b⌉ : ℤ) : ℝ) ≤ m),
      by exact_mod_cast (by linarith : (m : ℝ) ≤ ⌈a + b⌉)⟩, rfl⟩
  obtain ⟨X, _, p, hX, hp, hs, hfib⟩ := exists_orbitSpace hE (G := Subgroup.zpowers t)
    (by
      rintro _ ⟨m, rfl⟩ e he
      rw [hfree m e he]
      rfl) hfin
  refine ⟨X, _, p, hX, hp, hs, ‹_›, fun e e' => (hfib e e').trans ⟨?_, ?_⟩, hfree⟩
  · rintro ⟨_, ⟨m, rfl⟩, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨_, ⟨m, rfl⟩, hm⟩

end FurtherNotions.Wall
