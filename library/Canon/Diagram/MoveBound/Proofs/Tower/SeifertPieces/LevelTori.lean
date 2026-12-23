/-
The group of a level and its tori.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CommutativeLevel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.KillingClass

/-!
# The group of a level and its tori

The group of a level with more than one torus is a bordered Seifert group with planar base, one
boundary circle for each torus of the frontier, and a power of the fibre class is a power of the
fibre.  A map to the circle winds on the loops of a torus as on the classes of its circle.

## Main results

* `LowDimensionalTopology.Tower.exists_levelTori`: the group with its tori.
* `LowDimensionalTopology.Tower.exists_torus_loop`, `LowDimensionalTopology.Tower.exists_peripheral_class`: windings
  on a torus and in its peripheral subgroup.
-/

open Set Topology
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered

noncomputable section

namespace LowDimensionalTopology.Tower

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}

/-- **The group of a level with its tori.** -/
theorem exists_levelTori (hX : IsSeifertLevel t X h) (hne : ¬ IsConnected (frontier X)) (x₀ : X) :
    ∃ (r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (φ : Fin n → C(Circle × Circle, X))
      (e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 n α β),
      2 ≤ n ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      (∀ i, Subtype.val '' range (φ i) ⊆ frontier X) ∧
      (∀ i a, connectedComponentIn (frontier X) (φ i a : EuclideanSpace ℝ (Fin 3)) =
        Subtype.val '' range (φ i)) ∧
      (∀ x ∈ frontier X, ∃ i, x ∈ Subtype.val '' range (φ i)) ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) x₀,
        (FundamentalGroup.map (φ i) (1, 1)).range.map
          (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
            peripheralSubgroup i) ∧
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ e (h x₀) ^ i = fibre ^ j := by
  obtain ⟨-, r, n, α, β, φ, e, hn, hα, hco, hφ, hd, hcov, hper, hij⟩ :=
    hX.exists_borderedGroup_tori hne x₀
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have hfr : frontier X = ⋃ i, Subtype.val '' range (φ i) := by
    rw [← image_iUnion, hcov, hX.manifoldBoundary_eq, image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hX.polyhedron.isCompact.isClosed.frontier_subset)]
  refine ⟨r, n, α, β, φ, e, hn, hα, hco, hφ, hd, fun i => hfr.symm.subset.trans' ?_,
    fun i a => ?_, fun x hx => mem_iUnion.1 (hfr.subset hx), hper, hij⟩
  · exact subset_iUnion (fun i => Subtype.val '' range (φ i)) i
  · rw [hfr]
    exact (eq_connectedComponentIn_of_iUnion
      (fun k => ((isCompact_range (φ k).continuous).image continuous_subtype_val).isClosed)
      (fun k => ((isConnected_range (φ k).continuous).image _
        continuous_subtype_val.continuousOn).isPreconnected)
      (fun k l hkl => (disjoint_image_iff Subtype.val_injective).2 (hd hkl)) i
      ⟨_, mem_range_self a, rfl⟩).symm

variable {x₀ : X} {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
  {φ : Fin n → C(Circle × Circle, X)} {e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 n α β}

/-- A peripheral class winds as some loop of its torus. -/
theorem exists_torus_loop {k : Fin n}
    (hper : ∃ p : Path (φ k (1, 1)) x₀, (FundamentalGroup.map (φ k) (1, 1)).range.map
      (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup k)
    {g : BorderedGroup true 0 n α β} (hg : g ∈ peripheralSubgroup k) (a : Circle × Circle) :
    ∃ v : FundamentalGroup (Circle × Circle) a, ∀ G : C(X, Circle),
      circleHom (G.comp (φ k)) a v = circleHom G x₀ (e.symm g) := by
  obtain ⟨p, hp⟩ := hper
  rw [← hp] at hg
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hg
  let δ : Path ((1, 1) : Circle × Circle) a := PathConnectedSpace.somePath _ _
  refine ⟨fundamentalGroupMulEquivOfPath δ v, fun G => ?_⟩
  rw [circleHom_mulEquivOfPath, show e.symm g = fundamentalGroupMulEquivOfPath p
    (FundamentalGroup.map (φ k) (1, 1) v) from e.symm_apply_eq.2 hv.symm, circleHom_mulEquivOfPath]
  exact circleHom_comp G (φ k) (1, 1) v

/-- A loop of a torus winds as some peripheral class. -/
theorem exists_peripheral_class {k : Fin n}
    (hper : ∃ p : Path (φ k (1, 1)) x₀, (FundamentalGroup.map (φ k) (1, 1)).range.map
      (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup k)
    {a : Circle × Circle} (v : FundamentalGroup (Circle × Circle) a) :
    ∃ g ∈ (peripheralSubgroup k : Subgroup (BorderedGroup true 0 n α β)), ∀ G : C(X, Circle),
      circleHom G x₀ (e.symm g) = circleHom (G.comp (φ k)) a v := by
  obtain ⟨p, hp⟩ := hper
  let δ : Path a ((1, 1) : Circle × Circle) := PathConnectedSpace.somePath _ _
  set u := fundamentalGroupMulEquivOfPath p
    (FundamentalGroup.map (φ k) (1, 1) (fundamentalGroupMulEquivOfPath δ v))
  refine ⟨e u, hp ▸ ⟨_, ⟨_, rfl⟩, rfl⟩, fun G => ?_⟩
  rw [e.symm_apply_apply, circleHom_mulEquivOfPath]
  refine (circleHom_comp G (φ k) _ _).symm.trans ?_
  exact circleHom_mulEquivOfPath (G.comp (φ k)) δ v

end LowDimensionalTopology.Tower
