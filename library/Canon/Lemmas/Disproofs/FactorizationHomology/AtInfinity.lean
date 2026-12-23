import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Spaces that are contractible at infinity

A space `M` is *contractible at infinity* when a neighbourhood of the point at infinity in the
one-point compactification of `M` contracts to that point inside the compactification, the point
staying fixed.  The interior of a compact manifold with boundary has this property: push the
collar of the boundary to infinity.

## Main definitions and results

* `Disproofs.ContractibleAtInfinity M`: the property.
* `Disproofs.ContractibleAtInfinity.exists_forall_homotopic_refl`: then in every
  neighbourhood of infinity all loops that are close enough to infinity are null-homotopic.
-/

open Set Topology OnePoint unitInterval

namespace Disproofs

/-- The space `M` is *contractible at infinity*: there are a neighbourhood `U` of the point at
infinity in the one-point compactification of `M` and a homotopy, continuous on `U`, from the
inclusion of `U` in the compactification to the constant map at infinity, which keeps the point at
infinity fixed. -/
def ContractibleAtInfinity (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ U ∈ 𝓝 (∞ : OnePoint M), ∃ H : OnePoint M × I → OnePoint M, ContinuousOn H (U ×ˢ univ) ∧
    (∀ x ∈ U, H (x, 0) = x) ∧ (∀ x ∈ U, H (x, 1) = ∞) ∧ ∀ t, H (∞, t) = ∞

/-- A homotopy that is continuous near a point and fixes it keeps the points close to it in a
given neighbourhood of its value there. -/
theorem exists_mem_nhds_forall_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X} {q : Y} {U : Set X} (hU : U ∈ 𝓝 p) {H : X × I → Y}
    (hH : ContinuousOn H (U ×ˢ univ)) (hp : ∀ t, H (p, t) = q) {W : Set Y} (hW : W ∈ 𝓝 q) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ x ∈ V, ∀ t, H (x, t) ∈ W := by
  have h : ∀ᶠ x in 𝓝 p, ∀ t ∈ (univ : Set I), H (x, t) ∈ W :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      (hH.continuousAt (prod_mem_nhds hU Filter.univ_mem)).preimage_mem_nhds (by rwa [hp t])
  exact ⟨U ∩ {x | ∀ t ∈ (univ : Set I), H (x, t) ∈ W}, Filter.inter_mem hU h, inter_subset_left,
    fun x hx t => hx.2 t (mem_univ t)⟩

/-- If a continuous map of the square takes the same values on the left and on the right side and
is constant on the upper side, then the loop on the lower side is null-homotopic. -/
theorem homotopic_refl_of_square {X : Type*} [TopologicalSpace X] (G : C(I × I, X)) {x : X}
    (γ : Path x x) (h0 : ∀ s, G (s, 0) = γ s) (h1 : ∀ s, G (s, 1) = G (0, 1))
    (h : ∀ t, G (1, t) = G (0, t)) : γ.Homotopic (Path.refl x) := by
  have h00 : G (0, 0) = x := by rw [h0, γ.source]
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  -- the lower side is homotopic in the square to the path along the three other sides
  let lower : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let upper : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  obtain ⟨K⟩ : lower.Homotopic ((left.trans upper).trans right.symm) :=
    SimplyConnectedSpace.paths_homotopic _ _
  -- whose image is a path followed by a constant path and the inverse path
  let β : Path x (G (0, 1)) := ⟨⟨fun t => G (0, t), by fun_prop⟩, h00, rfl⟩
  have hγ : (lower.map G.continuous).cast h00.symm ((h 0).trans h00).symm = γ :=
    Path.ext (funext fun s => h0 s)
  have hβ : (((left.trans upper).trans right.symm).map G.continuous).cast h00.symm
      ((h 0).trans h00).symm = (β.trans (Path.refl _)).trans β.symm := by
    ext s
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with hs hs'
    · rfl
    · exact h1 _
    · exact h _
  have key : γ.Homotopic ((β.trans (Path.refl _)).trans β.symm) :=
    ⟨((K.map G).pathCast h00.symm ((h 0).trans h00).symm).cast hγ hβ⟩
  exact key.trans ((Path.Homotopic.hcomp ⟨Path.Homotopy.transRefl β⟩ (.refl _)).trans
    ⟨(Path.Homotopy.reflTransSymm β).symm⟩)

variable {M : Type*} [TopologicalSpace M]

/-- If the space `M` is contractible at infinity, then for every neighbourhood `W` of infinity in
the one-point compactification there is a smaller one, `V`, such that every loop of `W` that stays
in `V` is null-homotopic in `W`. -/
theorem ContractibleAtInfinity.exists_forall_homotopic_refl (hM : ContractibleAtInfinity M)
    {W : Set (OnePoint M)} (hW : W ∈ 𝓝 ∞) :
    ∃ V ∈ 𝓝 (∞ : OnePoint M), ∀ (x : W) (γ : Path x x), (∀ s, (γ s : OnePoint M) ∈ V) →
      γ.Homotopic (Path.refl x) := by
  obtain ⟨U, hU, H, hH, hH0, hH1, hHp⟩ := hM
  obtain ⟨V, hV, hVU, hVW⟩ := exists_mem_nhds_forall_mem hU hH hHp hW
  refine ⟨V, hV, fun x γ hγ => ?_⟩
  have hcont : Continuous fun p : I × I => H ((γ p.1 : OnePoint M), p.2) :=
    hH.comp_continuous (by fun_prop) fun p => ⟨hVU (hγ p.1), mem_univ _⟩
  let G : C(I × I, W) := ⟨fun p => ⟨H ((γ p.1 : OnePoint M), p.2), hVW _ (hγ p.1) _⟩,
    hcont.subtype_mk _⟩
  refine homotopic_refl_of_square G γ (fun s => Subtype.ext (hH0 _ (hVU (hγ s))))
    (fun s => Subtype.ext ((hH1 _ (hVU (hγ s))).trans (hH1 _ (hVU (hγ 0))).symm)) fun t => ?_
  refine Subtype.ext ?_
  change H ((γ 1 : OnePoint M), t) = H ((γ 0 : OnePoint M), t)
  rw [γ.source, γ.target]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
