/-
Deck transformations of a simply connected covering and the lifts of simplices.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Topology.Covering.Deck
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Deck transformations and lifts of simplices

Let `p : E → X` be a covering with simply connected, locally path connected total space. Its deck
transformations permute every fibre simply transitively. If the loops of a path connected subset `T` commute up to homotopy in `T`,
then the deck transformations preserving a component of `p ⁻¹' T` commute.

## Main results

* `IsCoveringMap.existsUnique_deck`: simple transitivity on the fibres.
* `IsCoveringMap.exists_lift_simplex`: lifts of simplices.
* `IsCoveringMap.commute_of_image_component`: the stabiliser of a component is commutative.
-/

open Set Topology SingularSubdivision

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

namespace IsCoveringMap

/-- A singular simplex has a lift through any point over one of its points. -/
theorem exists_lift_simplex (hp : IsCoveringMap p) {n : ℕ} (σ : C(Splx n, X)) (t₀ : Splx n)
    {e : E} (he : p e = σ t₀) : ∃ τ : C(Splx n, E), τ t₀ = e ∧ ∀ t, p (τ t) = σ t := by
  have : ContractibleSpace (Splx n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨t₀, t₀.2⟩
  have : LocallyPathConnectedSpace (Splx n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨τ, ⟨h₀, h⟩, -⟩ := hp.existsUnique_continuousMap_lifts σ t₀ e he
  exact ⟨τ, h₀, congrFun h⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

/-- **The deck transformations act simply transitively on every fibre.** -/
theorem existsUnique_deck (hp : IsCoveringMap p) {e e' : E} (h : p e = p e') :
    ∃! g : deckTransformations p, (g : E ≃ₜ E) e = e' := by
  obtain ⟨φ, hφ, hφe⟩ := hp.exists_homeomorph_of_simplyConnected hp e e' h
  refine ⟨⟨φ, hφ⟩, hφe, fun g hg => Subtype.ext (Homeomorph.ext fun a => ?_)⟩
  exact congrFun (hp.eq_of_comp_eq g.1.continuous φ.continuous
    ((g.2 : p ∘ g.1 = p).trans hφ.symm) e (hg.trans hφe.symm)) a

/-- Two deck transformations that agree at one point are equal. -/
theorem deck_eq_of_apply_eq (hp : IsCoveringMap p) {g h : deckTransformations p} {e : E}
    (hgh : (g : E ≃ₜ E) e = (h : E ≃ₜ E) e) : g = h :=
  (hp.existsUnique_deck (congrFun h.2 e).symm).unique hgh rfl

/-- **The stabiliser of a component over a subset with commuting loops is commutative.** -/
theorem commute_of_image_component (hp : IsCoveringMap p) {T : Set X} [LocallyPathConnectedSpace T]
    (hT : ∀ (t : T) (a b : Path t t), (a.trans b).Homotopic (b.trans a)) {e : E}
    (he : p e ∈ T) {g h : deckTransformations p}
    (hg : (g : E ≃ₜ E) '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e)
    (hh : (h : E ≃ₜ E) '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e) :
    Commute g h := by
  have hq := hp.restrictPreimage T
  have := hq.isLocalHomeomorph.locallyPathConnectedSpace
  have hK : IsPathConnected (connectedComponentIn (p ⁻¹' T) e) := by
    rw [connectedComponentIn_eq_image (show e ∈ p ⁻¹' T from he),
      ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  have hloop : ∀ f : deckTransformations p,
      (f : E ≃ₜ E) '' connectedComponentIn (p ⁻¹' T) e = connectedComponentIn (p ⁻¹' T) e →
      ∃ (γ : Path e ((f : E ≃ₜ E) e)) (ℓ : Path (⟨p e, he⟩ : T) ⟨p e, he⟩),
        ∀ s, p (γ s) = ℓ s := by
    intro f hf
    have hfe : (f : E ≃ₜ E) e ∈ connectedComponentIn (p ⁻¹' T) e :=
      hf ▸ mem_image_of_mem _ (mem_connectedComponentIn he)
    obtain ⟨γ, hγ⟩ := hK.joinedIn e (mem_connectedComponentIn he) _ hfe
    exact ⟨γ, ⟨⟨fun s => ⟨p (γ s), connectedComponentIn_subset (p ⁻¹' T) e (hγ s)⟩,
        (hp.continuous.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg p γ.source),
      Subtype.ext ((congrArg p γ.target).trans (congrFun f.2 e))⟩, fun _ => rfl⟩
  obtain ⟨γg, ℓg, hℓg⟩ := hloop g hg
  obtain ⟨γh, ℓh, hℓh⟩ := hloop h hh
  let ι : C(T, X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the two ways round lift paths to the two products
  have key : ∀ (f f' : deckTransformations p) (γ : Path e ((f : E ≃ₜ E) e))
      (γ' : Path e ((f' : E ≃ₜ E) e)) (ℓ ℓ' : Path (⟨p e, he⟩ : T) ⟨p e, he⟩),
      (∀ s, p (γ s) = ℓ s) → (∀ s, p (γ' s) = ℓ' s) →
      (hp.monodromy ⟦(ℓ.trans ℓ').map ι.continuous⟧ ⟨e, rfl⟩ : E) =
        (f : E ≃ₜ E) ((f' : E ≃ₜ E) e) := by
    intro f f' γ γ' ℓ ℓ' hℓ hℓ'
    refine hp.monodromy_mk_eq_of_forall_eq ⟨e, rfl⟩ (γ.trans (γ'.map f.1.continuous)) _
      fun s => ?_
    rw [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (hℓ _).symm
    · exact ((congrFun f.2 (γ' _)).trans (hℓ' _)).symm
  have heq : (⟦(ℓg.trans ℓh).map ι.continuous⟧ : Path.Homotopic.Quotient (p e) (p e)) =
      ⟦(ℓh.trans ℓg).map ι.continuous⟧ := Quotient.sound ((hT _ ℓg ℓh).map ι)
  refine hp.deck_eq_of_apply_eq (e := e) ?_
  change (g : E ≃ₜ E) ((h : E ≃ₜ E) e) = (h : E ≃ₜ E) ((g : E ≃ₜ E) e)
  rw [← key g h γg γh ℓg ℓh hℓg hℓh, ← key h g γh γg ℓh ℓg hℓh hℓg]
  exact congrArg (fun q => (hp.monodromy q ⟨e, rfl⟩ : E)) heq

end IsCoveringMap
