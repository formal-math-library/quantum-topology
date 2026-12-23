/-
The group of string links in a thickened surface up to simple `A_k`-moves.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.StringLink.Group
import Canon.Bridge.Proofs.Clasper.StringLink.SimpleModel

/-!
# String links up to simple `A_k`-moves

A simple `A_k`-move is surgery on an admissible graph clasper of `A`-degree `k` each of whose
disk-leaves meets the string link in one point.  String links in a thickened surface form a finitely
generated nilpotent group also up to these moves.

## Main results

* `Clasper.exists_group_stringLink_simpleAEquivalent`
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Clasper

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] {a c : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'}
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ γ' : Link I M P c} {k : ℕ}

/-- An orientation-preserving diffeomorphism carries simple `A_k`-moves to simple `A_k`-moves. -/
theorem IsSimpleAMove.mapDiffeomorph (h : γ.IsSimpleAMove o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).IsSimpleAMove o' k (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨G, γ₁, hadm, hs, hdeg, ⟨f, hf, harc, hcirc⟩, he⟩ := h
  have hγ : ∀ x, Φ x ∈ (γ.mapDiffeomorph Φ hP).carrier ↔ x ∈ γ.carrier :=
    γ.apply_mem_carrier_mapDiffeomorph_iff Φ hP
  exact ⟨G.mapDiffeomorph Φ hor hγ, γ₁.mapDiffeomorph Φ hP, hadm.mapDiffeomorph Φ hor hγ,
    hs.mapDiffeomorph Φ hor hγ, (G.aDegree_mapDiffeomorph Φ hor hγ).trans hdeg,
    ⟨_, hf.mapDiffeomorph Φ hor hor' hγ, fun i t => by simp [harc], fun j s => by simp [hcirc]⟩,
    he.mapDiffeomorph Φ hP⟩

/-- An orientation-preserving diffeomorphism carries links related by simple `A_k`-moves to links
related by simple `A_k`-moves. -/
theorem SimpleAEquivalent.mapDiffeomorph (h : γ.SimpleAEquivalent o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).SimpleAEquivalent o' k (γ'.mapDiffeomorph Φ hP) := by
  induction h with
  | rel A B hAB =>
    exact .rel _ _ (hAB.imp (fun h => h.mapDiffeomorph Φ hP hor hor')
      fun h => h.mapDiffeomorph Φ hP)
  | refl A => exact .refl _
  | symm A B _ ih => exact ih.symm _ _
  | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Links are related by simple `A_k`-moves exactly when their images under an
orientation-preserving diffeomorphism are. -/
theorem simpleAEquivalent_mapDiffeomorph_iff (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e)
    (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).SimpleAEquivalent o' k (γ'.mapDiffeomorph Φ hP) ↔
      γ.SimpleAEquivalent o k γ' := by
  refine ⟨fun h => ?_, fun h => h.mapDiffeomorph Φ hP hor hor'⟩
  have h' := h.mapDiffeomorph Φ.symm (fun e => by rw [← hP e, Φ.symm_apply_apply]) hor' hor
  rwa [mapDiffeomorph_symm_mapDiffeomorph, mapDiffeomorph_symm_mapDiffeomorph] at h'

end Link

/-- **String links in a thickened surface form, up to simple `A_k`-moves, a finitely generated
nilpotent group** under composition.  These are the surgeries on admissible graph claspers of
`A`-degree `k` each of whose disk-leaves meets the string link in exactly one point. -/
theorem exists_group_stringLink_simpleAEquivalent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (T : Surface.CompactConnectedOriented I S) {n : ℕ} (x : Fin n → S)
    (hx : Injective x) (hint : ∀ i, x i ∈ I.interior S) (k : ℕ) (hk : 1 ≤ k) :
    IsClassGroup (fun γ γ' : StringLink I x =>
      γ.SimpleAEquivalent (T.orientation.prod (Manifold.Orientation.icc 0 1)) k γ')
      IsComposition := by
  obtain ⟨μ, hm⟩ := ModelBridge.exists_backModel_isCarrying
  refine isClassGroup_of_planar T x hint fun e o hor hx' =>
    ⟨Link.MoveEquivalent (Link.IsSimpleAMove o k), fun γ γ' => ?_,
      CylinderLink.isClassGroup_of_models _ hm ModelBridge.backModel_axis ModelBridge.forthModel e
        hor hx' hx (Link.isSurgeryMove_isSimpleAMove o k) k fun l γ γ' hl h => ?_⟩
  · exact Link.simpleAEquivalent_mapDiffeomorph_iff _ _ hor hor.diffeomorph_symm
  · obtain ⟨A, f, hf, hc, hs, hd, rfl⟩ := GraphClasper.exists_simple_of_axis _ hm
      ModelBridge.backModel_axis ModelBridge.forthModel hk
    exact h.simpleAEquivalent_of_model hf hc hs hd hl

end Clasper
