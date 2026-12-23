/-
Connected surfaces of classes without lift do not separate.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Class

/-!
# Surfaces dual to classes do not separate

If a map to the circle has a lift off a connected collared surface and none globally, then some
translate of the negative end of an edge of the tree of the surface is its positive end: otherwise
the translates of the positive end could be raised by one step of the height, which would then be
constant, and the degree would vanish.  So the two sides of the collar are joined off the surface
and what is left is connected.

## Main results

* `Canon.TwoSidedCut.exists_smul_minus_eq_plus`
* `Canon.TwoSidedCut.isPreconnected_compl`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {x₀ : M}
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (E : TwoSidedCut M)

include hloc in
/-- A class that kills the loops off a connected surface and is not trivial carries the negative
end of each edge to its positive end. -/
theorem exists_smul_minus_eq_plus {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (h : KillsSetLoops φ E.surfaceᶜ) [PathConnectedSpace E.surface] (e₀ : Piece x₀ E.surface) :
    ∃ g : FundamentalGroup M x₀, g • E.minus e₀ = E.plus e₀ := by
  classical
  by_contra! hne
  obtain ⟨η, hη⟩ := h.exists_height
  let P : Piece x₀ E.surfaceᶜ → Prop := fun v => ∃ g : FundamentalGroup M x₀, g • E.plus e₀ = v
  have hP : ∀ (k : FundamentalGroup M x₀) v, P (k • v) ↔ P v := fun k v =>
    ⟨fun ⟨g, hg⟩ => ⟨k⁻¹ * g, by rw [mul_smul, hg, inv_smul_smul]⟩,
      fun ⟨g, hg⟩ => ⟨k * g, by rw [mul_smul, hg]⟩⟩
  let η' : Piece x₀ E.surfaceᶜ → ℤ := fun v =>
    η v - if P v then η (E.plus e₀) - η (E.minus e₀) else 0
  have hp : P (E.plus e₀) := ⟨1, one_smul _ _⟩
  have hm : ¬ P (E.minus e₀) := fun ⟨k, hk⟩ => hne k⁻¹ (inv_smul_eq_iff.2 hk.symm)
  have hedge : ∀ e, η' (E.minus e) = η' (E.plus e) := fun e => by
    obtain ⟨g, rfl⟩ := E.exists_smul_eq_of_connected e₀ e
    simp only [η', E.plus_smul, E.minus_smul, hP, hη, if_pos hp, if_neg hm]
    ring
  have hconst : ∀ {u v}, (E.graph x₀).Reachable u v → η' u = η' v := by
    rintro u v ⟨q⟩
    induction q with
    | nil => rfl
    | @cons a b c hab _ ih =>
      refine Eq.trans ?_ ih
      rcases (E.graph_adj_iff hloc).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [hedge e, (hedge e).symm]
  refine hφ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
  have h' := hconst ((E.isTree_graph hloc).connected.preconnected (E.plus e₀) (g • E.plus e₀))
  simp only [η', hP, hη] at h'
  rw [MonoidHom.one_apply, toAdd_one]
  linarith

include hloc in
/-- **A connected surface off which a map without lift has one does not separate.** -/
theorem isPreconnected_compl (hconn : IsPathConnected E.surface) (f : C(M, Circle)) {θ : M → ℝ}
    (hθ : ContinuousOn θ E.surfaceᶜ) (hθf : ∀ x ∉ E.surface, Circle.exp (θ x) = f x)
    (hno : ∀ L : C(M, ℝ), ∃ x, Circle.exp (L x) ≠ f x) : IsPreconnected E.surfaceᶜ := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  have : PathConnectedSpace E.surface := isPathConnected_iff_pathConnectedSpace.1 hconn
  have hopen : IsOpen E.surfaceᶜ := E.isCompact.isClosed.isOpen_compl
  obtain ⟨g, hg⟩ := E.exists_smul_minus_eq_plus hloc (φ := windingHom f x)
    (fun h => by
      obtain ⟨L, hL⟩ := exists_circleLift_of_windingHom_eq_one f x h
      obtain ⟨y, hy⟩ := hno L
      exact hy (hL y))
    (killsSetLoops_of_lift f hθ hθf) (Piece.of hx (qmk (Path.refl x)))
  simp only [minus, plus, side_of, Piece.smul_of, Piece.of_eq_of_iff] at hg
  obtain ⟨γ, hγ, -⟩ := hg
  let half : Bool → Set M := fun b =>
    E.collar '' {p | if b then 0 < p.2 else p.2 < 0}
  have hsub : ∀ b, half b ⊆ E.surfaceᶜ := by
    rintro b _ ⟨⟨s, t⟩, ht, rfl⟩ hmem
    cases b <;> simp_all [E.collar_mem_surface_iff.1 hmem]
  have hhalf : ∀ b, IsPreconnected (half b) := fun b => by
    refine IsPreconnected.image ?_ _ E.isOpenEmbedding.continuous.continuousOn
    have hS : IsPreconnected (univ : Set E.surface) := isPreconnected_univ
    cases b
    · convert hS.prod (isPreconnected_Iio (a := (0 : ℝ))) using 1
      ext; simp
    · convert hS.prod (isPreconnected_Ioi (a := (0 : ℝ))) using 1
      ext; simp
  let U := half true ∪ half false ∪ range γ
  have hmem : ∀ b, E.collar (⟨x, hx⟩, if b then 1 else -1) ∈ half b := fun b =>
    ⟨_, by cases b <;> simp, rfl⟩
  have hU : IsPreconnected U := by
    rw [show U = half true ∪ (range γ ∪ half false) by simp only [U]; ac_rfl]
    refine IsPreconnected.union _ (hmem true) (.inl ⟨1, ?_⟩) (hhalf true)
      (IsPreconnected.union _ ⟨0, ?_⟩ (hmem false) (isPreconnected_range γ.continuous)
        (hhalf false))
    · simp
    · simp
  have hUsub : U ⊆ E.surfaceᶜ :=
    union_subset (union_subset (hsub true) (hsub false)) (range_subset_iff.2 hγ)
  refine isPreconnected_of_forall (E.collar (⟨x, hx⟩, 1)) fun y hy => ?_
  refine ⟨connectedComponentIn E.surfaceᶜ y, connectedComponentIn_subset _ _, ?_,
    mem_connectedComponentIn hy, isPreconnected_connectedComponentIn⟩
  have hK : IsOpen (connectedComponentIn E.surfaceᶜ y) := hopen.connectedComponentIn
  by_contra hxK
  have hclosed : IsClosed (connectedComponentIn E.surfaceᶜ y) := by
    refine isClosed_of_closure_subset fun z hz => ?_
    by_cases hzS : z ∈ E.surface
    · exfalso
      obtain ⟨w, ⟨⟨s, t⟩, hwt⟩, hwK⟩ := mem_closure_iff.1 hz _ E.isOpenEmbedding.isOpen_range
        (E.surface_subset_range hzS)
      subst hwt
      have ht : t ≠ 0 := fun h => connectedComponentIn_subset _ _ hwK
        (E.collar_mem_surface_iff.2 h)
      have hwU : E.collar (s, t) ∈ U := by
        rcases lt_or_gt_of_ne ht with h | h
        · exact .inl (.inr ⟨_, by simpa using h, rfl⟩)
        · exact .inl (.inl ⟨_, by simpa using h, rfl⟩)
      refine hxK (connectedComponentIn_eq hwK ▸ ?_)
      exact hU.subset_connectedComponentIn hwU hUsub (.inl (.inl (hmem true)))
    · obtain ⟨w, hwz, hwy⟩ := mem_closure_iff.1 hz _ hopen.connectedComponentIn
        (mem_connectedComponentIn hzS)
      rw [connectedComponentIn_eq hwy, ← connectedComponentIn_eq hwz]
      exact mem_connectedComponentIn hzS
  have huniv := IsClopen.eq_univ ⟨hclosed, hK⟩ ⟨y, mem_connectedComponentIn hy⟩
  exact connectedComponentIn_subset E.surfaceᶜ y (huniv.ge (mem_univ x)) hx

end Canon.TwoSidedCut

end
