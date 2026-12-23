/-
A surface whose class is not fibred has a side which is no product.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence
import Canon.Lemmas.Covering.FiniteGeneration

/-!
# A side of the top cut is no product

If the groups of the pieces on both sides of a connected surface fix the edges at them, every
vertex of the tree of the surface has one edge on either side, so the tree is a line on which a
class with lift off the surface is the displacement: its kernel is the group of the surface, hence
finitely generated.  So this fails for the surface of a class that is not fibred.

## Main results

* `Canon.TwoSidedCut.ker_eq_pi1Image_of_stabilizer_le`
* `NormalSurfaces.Haken.Hierarchy.IsTopCutSurface.exists_smul_side_ne`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (E : TwoSidedCut M)

include hloc in
/-- Along a path in a tree with one edge on either side of each vertex the height changes by the
same amount at each step. -/
theorem height_eq_of_isPath {η : Piece x₀ E.surfaceᶜ → ℤ} {a : ℤ}
    (ha : ∀ e, η (E.plus e) = η (E.minus e) + a) (hm : Injective (E.minus (x₀ := x₀)))
    (hp : Injective (E.plus (x₀ := x₀))) :
    ∀ {u v : Piece x₀ E.surfaceᶜ} (q : (E.graph x₀).Walk u v), q.IsPath → ¬ q.Nil →
      (E.IsPositive u q.snd ∧ η v = η u + q.length * a) ∨
        (E.IsPositive q.snd u ∧ η v = η u - q.length * a) := by
  intro u v q
  induction q with
  | nil => exact fun _ h => (h .nil).elim
  | @cons u w v h q ih =>
    intro hq _
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.length_cons]
    push_cast
    by_cases hnil : q.Nil
    · obtain rfl := hnil.eq
      rw [SimpleGraph.Walk.length_eq_zero_iff.2 hnil]
      rcases (E.graph_adj_iff hloc).1 h with h | h <;> obtain ⟨e, rfl, rfl⟩ := h
      · exact .inl ⟨⟨e, rfl, rfl⟩, by rw [ha]; simp⟩
      · exact .inr ⟨⟨e, rfl, rfl⟩, by rw [ha]; simp⟩
    · have hne : q.snd ≠ u := fun h' => hq.2 (h' ▸ q.getVert_mem_support 1)
      rcases ih hq.1 hnil with ⟨⟨e', h1', h2'⟩, hv⟩ | ⟨⟨e', h1', h2'⟩, hv⟩ <;>
        rcases (E.graph_adj_iff hloc).1 h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
      · have hw : η w = η u + a := h1 ▸ h2 ▸ ha e
        exact .inl ⟨⟨e, h1, h2⟩, by rw [hv, hw]; ring⟩
      · obtain rfl := hm (h1'.trans h1.symm)
        exact (hne (h2'.symm.trans h2)).elim
      · obtain rfl := hp (h2'.trans h2.symm)
        exact (hne (h1'.symm.trans h1)).elim
      · have hu : η u = η w + a := h1 ▸ h2 ▸ ha e
        exact .inr ⟨⟨e, h1, h2⟩, by rw [hv, hu]; ring⟩

include hloc in
/-- **A product on both sides.**  If the stabilisers of the two ends of each edge fix the edge, a
non-trivial class which kills the loops off a connected surface has the group of the surface as
kernel. -/
theorem ker_eq_pi1Image_of_stabilizer_le {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hφ : φ ≠ 1) (h : KillsSetLoops φ E.surfaceᶜ) (hconn : IsPathConnected E.surface)
    (hm : ∀ (g : FundamentalGroup M x₀) (e : Piece x₀ E.surface),
      g • E.minus e = E.minus e → g • e = e)
    (hp : ∀ (g : FundamentalGroup M x₀) (e : Piece x₀ E.surface),
      g • E.plus e = E.plus e → g • e = e)
    (w : E.surface) (γ : Path x₀ (w : M)) :
    φ.ker = CharacterVariety.pi1Image E.surface w γ := by
  classical
  have : PathConnectedSpace E.surface := isPathConnected_iff_pathConnectedSpace.1 hconn
  have hminj : Injective (E.minus (x₀ := x₀)) := fun e e' he => by
    obtain ⟨g, rfl⟩ := E.exists_smul_eq_of_connected e e'
    rw [E.minus_smul] at he
    exact (hm g e he.symm).symm
  have hpinj : Injective (E.plus (x₀ := x₀)) := fun e e' he => by
    obtain ⟨g, rfl⟩ := E.exists_smul_eq_of_connected e e'
    rw [E.plus_smul] at he
    exact (hp g e he.symm).symm
  obtain ⟨η, hη⟩ := h.exists_height
  let e₀ : Piece x₀ E.surface := Piece.of w.2 (qmk γ)
  obtain ⟨a, ha⟩ : ∃ a, ∀ e, η (E.plus e) = η (E.minus e) + a :=
    ⟨η (E.plus e₀) - η (E.minus e₀), fun e => by
      obtain ⟨g, rfl⟩ := E.exists_smul_eq_of_connected e₀ e
      rw [E.plus_smul, E.minus_smul, hη, hη]
      ring⟩
  have hline : ∀ g : FundamentalGroup M x₀, g • E.minus e₀ ≠ E.minus e₀ →
      ∃ n : ℕ, n ≠ 0 ∧ ((φ g).toAdd = n * a ∨ (φ g).toAdd = -(n * a)) := fun g hg => by
    obtain ⟨q, hq⟩ := ((E.isTree_graph hloc).connected.preconnected
      (E.minus e₀) (g • E.minus e₀)).exists_isPath
    have hnil : ¬ q.Nil := fun hn => hg hn.eq.symm
    refine ⟨q.length, fun h0 => hnil (SimpleGraph.Walk.length_eq_zero_iff.1 h0), ?_⟩
    rcases E.height_eq_of_isPath hloc ha hminj hpinj q hq hnil with ⟨-, hv⟩ | ⟨-, hv⟩ <;>
      rw [hη] at hv
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have ha0 : a ≠ 0 := fun h0 => hφ <| MonoidHom.ext fun g => Multiplicative.toAdd.injective <| by
    by_cases hg : g • E.minus e₀ = E.minus e₀
    · rw [h.apply_eq_one hg]
      rfl
    · obtain ⟨n, -, hn⟩ := hline g hg
      subst h0
      simpa using hn
  refine Subgroup.ext fun g => ?_
  rw [MonoidHom.mem_ker, ← Piece.smul_mk_eq_iff g w.2 γ]
  refine ⟨fun hg => hm g e₀ (by_contra fun hne => ?_),
    fun hg => h.apply_eq_one (v := E.minus e₀) (by rw [← E.minus_smul, hg])⟩
  obtain ⟨n, hn, hna⟩ := hline g hne
  rw [hg, toAdd_one] at hna
  rcases hna with hna | hna
  · exact mul_ne_zero (by exact_mod_cast hn) ha0 hna.symm
  · exact mul_ne_zero (by exact_mod_cast hn) ha0 (neg_eq_zero.1 hna.symm)

end Canon.TwoSidedCut

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The top cut is no product.**  The pieces at a surface whose class is not fibred do not all
fix their edges. -/
theorem IsTopCutSurface.exists_smul_side_ne {S : Set M} (hS : IsTopCutSurface S)
    (E : TwoSidedCut M) (hE : E.surface = S) (x₀ : M) :
    ∃ (g : FundamentalGroup M x₀) (e : Piece x₀ E.surface),
      g • e ≠ e ∧ (g • E.minus e = E.minus e ∨ g • E.plus e = E.plus e) := by
  obtain ⟨hS, -, hc, -, f, ⟨θ, hθ, hθf⟩, hno, hf⟩ := hS
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  have : CompactSpace E.surface := isCompact_iff_compactSpace.1 E.isCompact
  have : ConnectedSpace E.surface := isConnected_iff_connectedSpace.1 (hE ▸ hc)
  have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
  have : PathConnectedSpace E.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hkills : KillsSetLoops (windingHom f x₀) E.surfaceᶜ := by
    rw [hE]
    exact killsSetLoops_of_lift f hθ hθf
  by_contra hall
  push Not at hall
  obtain ⟨x, hx⟩ := (hE ▸ hc).nonempty
  let γ : Path x₀ x := PathConnectedSpace.somePath _ _
  have hker := E.ker_eq_pi1Image_of_stabilizer_le hloc (windingHom_ne_one_of_no_lift f hno x₀)
    hkills (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
    (fun g e h => by_contra fun hne => (hall g e hne).1 h)
    (fun g e h => by_contra fun hne => (hall g e hne).2 h) ⟨x, hx⟩ γ
  have hT : IsTopologicalManifoldWithBoundary 2 E.surface := by
    rw [hE]
    exact hS.isTopologicalManifoldWithBoundary
  have hT' := TopManifold.IsTopologicalManifold.ofOther hT
  have := hT'.semilocallySimplyConnected.fundamentalGroup_fg (⟨x, hx⟩ : E.surface)
  refine hf x₀ ?_
  rw [hker]
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_range _)

end NormalSurfaces.Haken.Hierarchy

end
