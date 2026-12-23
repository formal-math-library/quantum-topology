/-
Locally finite chains represented by manifolds.
-/
import Canon.Lemmas.Bordism.ProperFilling.BoundaryCorrection
import Canon.Lemmas.Bordism.ProperFilling.Proofs.Stages
import Canon.Lemmas.Bordism.ProperFilling.TargetChains
import Canon.Lemmas.Bordism.ProperFilling.Union

/-!
# Locally finite chains represented by manifolds

Let `f : N → X` be a proper map of an oriented manifold of dimension two or three without boundary,
and let `b` be a locally finite chain of `X` whose boundary is the image of a fundamental cycle of
`N`.  Then `N` is the boundary of an oriented manifold `W` with a proper map to `X` which extends `f`
and represents `b`.  The manifold `W` is the union of compact manifolds: the fillings of the compact
parts of `N`, closed off large compact sets of `X`.

## Main results

* `BordismB.exists_properRealisation`
-/

open Set Function AlgebraicTopology
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) N] [IsManifold (𝓡 (m + 1 + 1)) ∞ N]
  {X : Type} [TopologicalSpace X]

/-- **Locally finite chains are represented by manifolds.**  If the image of the fundamental cycle
`y` of the oriented manifold `N` under the proper map `f` is the boundary of the locally finite chain
`b`, then `N` is the oriented boundary of a manifold `W`, and `f` extends to a proper map of `W`.  The
image of a fundamental chain of `W` differs from `b` by a boundary. -/
theorem exists_properRealisation [T2Space N] [SigmaCompactSpace N] [T2Space X] [SigmaCompactSpace X]
    [WeaklyLocallyCompactSpace X] (hm : m + 2 ≤ 3) (o : Manifold.Orientation (𝓡 (m + 1 + 1)) N)
    {f : C(N, X)} (hf : IsProperMap f) {y : locallyFiniteChains N (m + 1 + 1)}
    (hy : Manifold.IsFundamentalChain o 1 y) {b : locallyFiniteChains X (m + 1 + 2)}
    (hb : locallyFiniteBoundary (m + 1 + 1) b = locallyFinitePush (m + 1 + 1) hf y) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SigmaCompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace (m + 1 + 2)) W) (_ : IsManifold (𝓡∂ (m + 1 + 2)) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ (m + 1 + 2)) W) (j : N → W) (F : C(W, X)) (hF : IsProperMap F)
      (w : locallyFiniteChains W (m + 1 + 2)) (e : locallyFiniteChains X (m + 1 + 3)),
      ContMDiff (𝓡 (m + 1 + 1)) (𝓡∂ (m + 1 + 2)) ∞ j ∧ o.IsBoundary j oW ∧ (∀ x, F (j x) = f x) ∧
        Manifold.IsFundamentalChain oW 1 w ∧
        locallyFiniteBoundary (m + 1 + 2) e = locallyFinitePush (m + 1 + 2) hF w - b := by
  obtain ⟨K, hK⟩ : ∃ K : CompactExhaustion X, Nonempty N → (f ⁻¹' K 0).Nonempty := by
    let L : CompactExhaustion X := default
    cases isEmpty_or_nonempty N with
    | inl h => exact ⟨L, fun ⟨x⟩ => isEmptyElim x⟩
    | inr h =>
      obtain ⟨x⟩ := h
      refine ⟨⟨fun n => L (n + L.find (f x)), fun n => L.isCompact _, fun n => ?_, ?_⟩,
        fun _ => ⟨x, ?_⟩⟩
      · rw [Nat.add_right_comm]
        exact L.subset_interior_succ _
      · exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨L.find p, L.subset (Nat.le_add_right _ _)
          (L.mem_find p)⟩
      · show f x ∈ L (0 + L.find (f x))
        rw [zero_add]
        exact L.mem_find _
  obtain ⟨D, c, d, hcD, hd⟩ := exists_exhaustion_preimage o K hf hy
  have hb' : locallyFiniteBoundary (m + 1 + 1) (b + locallyFinitePush (m + 1 + 2) hf d) =
      locallyFinitePush (m + 1 + 1) hf c := by
    rw [map_add, hb, locallyFiniteBoundary_push, hd, map_sub, add_sub_cancel]
  obtain ⟨v, q, hv, hvv, hq, hvq, -, -⟩ := D.exists_chains_of_boundary_eq hf hcD hb'
  have hV : ∀ n, Nonempty (D.Wall v n) := fun n => D.nonempty_wall v (by omega) (by
    have h : succBoundary X (m + 1 + 1) (v n) = singularChainPush (m + 1 + 1)
      (f.comp (D.incl n)) (D.partCycle n) - q n := hvq n
    rw [h, sub_sub_cancel_left]
    exact neg_mem (hq n))
  let V := fun n => Classical.choice (hV n)
  obtain ⟨A, κ, hA⟩ := Exhaustion.Wall.exists_stages hm V K.subset_succ hvv
  -- the manifold in the boundaries of the stages
  have hpart : ∀ n x, f x ∈ K n → ∃ w ∈ (𝓡∂ (m + 1 + 1)).interior (D.part n).carrier,
      D.incl n w = x := fun n x hx => D.exists_mem_interior n x hx
  have hne : ∀ n, N → (V n).closed.carrier := fun n x =>
    (V n).partIncl (hpart n _ (K.subset (Nat.zero_le n) (hK ⟨x⟩).choose_spec)).choose
  let ψ : ∀ n, N → (V n).closed.carrier := fun n => extend (D.incl n) (V n).partIncl (hne n)
  have hψ : ∀ n w, ψ n (D.incl n w) = (V n).partIncl w :=
    fun n => (D.injective_incl n).extend_apply _ _
  have hmap : ∀ n p, (A n).map ((A n).bounding.collar (halfLineMk 0, p)) = (V n).closedMap p :=
    fun n => (A n).map_boundaryMap
  have h1 := exists_union_of_bounding (m := m + 1 + 1) (J := 𝓡∂ (m + 1 + 1)) (N := N)
    (P := fun n => (V n).closed.carrier) (oP := fun n => (V n).closed.orientation)
    (fun n => (A n).bounding) (V := fun n => range ((A n).bounding.boundaryMap ∘ (V n).wallIncl))
    (fun n => (isCompact_range ((A n).bounding.boundaryMap.continuous.comp
      (V n).wallIncl.continuous)).isClosed) (κ := κ) (fun n => (hA n).injective)
    (fun n => (hA n).isLocalDiffeomorphAt) (fun n => (hA n).notMem_wall) K
    (F := fun n => (A n).map) (fun n => (hA n).map_eq)
    (by
      rintro n _ ⟨w, rfl⟩
      exact fun h => (V n).map_notMem w (((hmap n _).trans ((V n).closedMap_wallIncl w)) ▸ h))
    (fun n => (hA n).mem_range) o hf (ψ := ψ)
    (fun n x hx => by
      obtain ⟨w, hw, rfl⟩ := hpart n x hx
      have h2 := D.isLocalDiffeomorphAt_incl n w hw
      have h3 : w ∉ (D.part n).outCollar '' {p | p.1.1 0 = 0} := fun h =>
        (Set.disjoint_left.1 (𝓡∂ (m + 1 + 1)).disjoint_interior_boundary) hw
          (by rw [(D.part n).boundary_eq]; exact Or.inr h)
      have h4 := (V n).isGluing_closed.isLocalDiffeomorphAt_left w h3
      have h5 : ψ n ∘ D.incl n = (V n).partIncl := funext (hψ n)
      have h6 := Manifold.isLocalDiffeomorphAt_of_comp_right h2 (h5 ▸ h4)
      exact ⟨h6, (D.preservesAt_incl n w hw).of_comp_right
        (h5 ▸ (V n).isGluing_closed.preservesAt_left w h3) (h6.mdifferentiableAt (by simp))
        (h2.mdifferentiableAt (by simp))⟩)
    (fun n x hx x' hx' h => by
      obtain ⟨w, -, rfl⟩ := hpart n x hx
      obtain ⟨w', -, rfl⟩ := hpart n x' hx'
      rw [hψ, hψ] at h
      exact congrArg _ ((V n).isGluing_closed.injective_left h))
    (fun n x hx => by
      obtain ⟨w, -, rfl⟩ := hpart n x hx
      rw [hψ]
      exact (hmap n _).trans ((V n).closedMap_partIncl w))
    (fun n x hx => by
      obtain ⟨w, -, rfl⟩ := hpart n x hx
      have h2 := hψ (n + 1) (D.left n w)
      rw [D.incl_left] at h2
      rw [hψ, h2]
      exact (hA n).boundaryMap_eq w)
    (fun n p hp => by
      rw [hmap] at hp
      rcases (V n).isGluing_closed.range_union.ge (mem_univ p) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨D.incl n w, (V n).closedMap_partIncl w ▸ hp, hψ n w⟩
      · exact absurd ((V n).closedMap_wallIncl w ▸ hp) ((V n).map_notMem w))
    (z := fun n => (A n).cycle) (fun n => (A n).isFundamentalCycle_cycle)
    (fun n => (hA n).cycle_sub_mem) (b := b + locallyFinitePush (m + 1 + 2) hf d)
    (e := fun n => (A n).error) (fun n => (hA n).error_sub_mem) (fun n s hs => by
      rw [(A n).boundary_error, Finsupp.sub_apply, Finsupp.sub_apply, hv n s hs,
        apply_eq_zero_of_mem_compl (V n).error_mem hs, sub_zero])
  obtain ⟨W, iW, iT, iS, iC, iM, oW, j, F, hF, w, e, hj, hjW, hFj, hw, he⟩ := h1
  obtain ⟨w', hw', he'⟩ := exists_realisation_of_boundary_eq_sub (m := m + 1) hf hF hjW hFj hw d he
  exact ⟨W, iW, iT, iS, iC, iM, oW, j, F, hF, w', e, hj, hjW, hFj, hw', he'⟩

end BordismB
