/-
The bound for two like parallels passes from narrow model tubes to every tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Operators
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeStrands
import Canon.Lasagna.SphereProduct.Proofs.CapCup.TurnedTube
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube

/-!
# Two like parallels in model tubes

An isotopy that carries one tube to another carries the permutations of the parallels of the one to
those of the other.  So the bound for the antisymmetric part under the exchange of two like
parallels passes to all tubes from the narrow tubes of winding links, in which the discs of one
component may be turned.

## Main results

* `Lasagna.Theory.permMap_cableTransport`: the permutations of carried tubes.
* `Lasagna.hasLikeBound_of_model`: the reduction.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Module Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {F : Type} [Field F] {A : Theory.{0} F 2}
  {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {k : (Fin m → ℕ) × (Fin m → ℕ)}
  {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The permutations of carried tubes** are intertwined. -/
theorem Theory.permMap_cableTransport (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hfac' : ∀ k, A.FactorsThroughSymmetricGroups T' k) (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) (σ : CablePerm k)
    (v : ⨁ d, A.space (cable T k) d) :
    A.permMap (hfac' k) σ (A.cableTransport hi hT k v) =
      A.cableTransport hi hT k (A.permMap (hfac k) σ v) := by
  obtain ⟨b, E', hb, hE', -⟩ := A.exists_braid_strandDot (T := T') σ
  obtain ⟨E, hE, h⟩ := A.exists_isBraid_comp_transportSum hi hT hE'
  rw [← hb, ← Theory.totalMap_eq_permMap hfac hE, ← Theory.totalMap_eq_permMap hfac' hE']
  exact LinearMap.congr_fun h v

/-- **Bounds pass along isotopies of tubes**: the part of the homology of a cable on which a
permutation is `-1` has the same dimension for carried tubes, and so has the homology of a cable. -/
theorem Theory.finrank_carried (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k)
    (hfac' : ∀ k, A.FactorsThroughSymmetricGroups T' k) (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hT : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (T i (t, w)) = T' i (t, w)) (σ : CablePerm k)
    (l : (Fin m → ℕ) × (Fin m → ℕ)) :
    finrank F (End.eigenspace (A.permMap (hfac' k) σ) (-1)) =
        finrank F (End.eigenspace (A.permMap (hfac k) σ) (-1)) ∧
      finrank F (⨁ d, A.space (cable T' l) d) = finrank F (⨁ d, A.space (cable T l) d) :=
  ⟨(StatementNotions.finrank_eigenspace_eq (A.cableTransport hi hT _) (fun v =>
    (Theory.permMap_cableTransport hfac hfac' hi hT σ v).symm) (-1)).symm,
    (A.cableTransport hi hT l).finrank_eq.symm⟩

/-- **The bound for two like parallels for every tube** follows from that for the narrow tubes of
winding links in which the discs of the component are turned about the parallel at `7 / 12`, midway
between the two, at each point of the circle by some angle. -/
theorem hasLikeBound_of_model
    (hfac : ∀ {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) k,
      A.FactorsThroughSymmetricGroups T k)
    (hmodel : ∀ (W : CableBraid.Winding m) (h : W.IsEmbedded), W.IsGeneric →
      ∀ (q : Fin m → ℕ) (j : Fin m) (hq : q j = 2)
        (π : CablePerm ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))),
      π.onStrands = Equiv.swap ⟨j, .inl ⟨0, by simp [hq]⟩⟩ ⟨j, .inl ⟨1, by simp [hq]⟩⟩ →
      ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Function.Periodic β (2 * Real.pi) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ T₀ : Knot.Tube (W.link h), (∀ i p, T₀ i p = W.tubePoint ε i p) →
        ∀ {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (T : Knot.Tube L'),
          (∀ t z, ‖z‖ ≤ 1 →
            T j (t, z) = T₀ j (t, 7 / 12 + Complex.exp (β t * Complex.I) * (z - 7 / 12))) →
          (∀ i ≠ j, ∀ p, T i p = T₀ i p) →
          finrank F (End.eigenspace (A.permMap (hfac T.toSphere (q, 0)) π) (-1)) ≤
            finrank F (⨁ d, A.space (cable T.toSphere (Function.update q j 0, 0)) d))
    (T : Knot.Tube L) : HasLikeBound (hfac T) := by
  intro q j hq π hπ
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨β, hβ, hper, hb⟩ := hmodel W hW hgen q j hq π hπ
  obtain ⟨ε, ⟨L', T', Ξ, hΞ, hmod, hT⟩, ⟨T₀, hT₀⟩, hb⟩ :=
    (hev.and ((CableBraid.Winding.eventually_exists_spaceTube hgen hW).and hb)).exists
  obtain ⟨_, S, hS, hS', Υ, hΥ, hΥS⟩ :=
    T₀.exists_turnedTube j (c := 7 / 12) (by norm_num) hβ hper
  have hΞS : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      (Υ.trans Ξ.symm) (S.toSphere i (t, w)) = T i (t, w) := by
    intro i t w hw
    have e : Υ (S.toSphere i (t, w)) = Ξ (T i (t, w)) := by
      rw [hΥS, hT i t w hw, hmod.2]
      exact congrArg Knot.stereoInv (hT₀ i (t, w))
    rw [Diffeomorph.coe_trans, Function.comp_apply, e, Ξ.symm_apply_apply]
  obtain ⟨h₁, h₂⟩ := Theory.finrank_carried (hfac S.toSphere) (hfac T) (hΥ.trans hΞ.symm) hΞS π
    (Function.update q j 0, 0)
  rw [h₁, h₂]
  exact hb T₀ hT₀ S hS hS'

end Lasagna

end
