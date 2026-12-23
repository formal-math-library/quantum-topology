/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.Core
import Canon.Lemmas.Cluster.CoefficientTransfer.BoundaryExponents
import Canon.MarkedSurface.BandGraph.Proofs.Transfer

/-!
# The bangles basis from realised values

Values of arcs, loops and boundary segments that every model realises satisfy the three conditions
of the transfer between coefficient systems: independence, spanning, and loops as combinations of
products of arcs, all over the Laurent polynomials in the boundary weights.

## Main results

* `MarkedSurface.bangles_basis_of_realisedValue`: the bangles basis from realised values.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {R : Realisation o T} {K : Type*} [Field K] {val : R.CurveKind → K}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The product over a collection and boundary segments, in two factors. -/
theorem curveProduct_eq
    (q : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ)) :
    R.curveProduct val q =
      CompatibleCollection.bangleProd (fun γ => val (Sum.inl (Sum.inl γ)))
        (fun ℓ => val (Sum.inl (Sum.inr ℓ))) q.1 * q.2.prod fun s k => val (Sum.inr s) ^ k := by
  rw [Realisation.curveProduct, Realisation.kindsOf, Finsupp.prod_sumElim,
    CompatibleCollection.bangleProd]
  congr 1
  exact Finsupp.prod_congr fun c _ => by rcases c with γ | ℓ <;> rfl

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

open Canon.MarkedSurface in
/-- **The bangles basis from realised values.** -/
theorem bangles_basis_of_realisedValue {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M} (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) {val : R.CurveKind → K}
    (hval : R.IsRealisedValue val)
    (hirr : ∀ {k C}, R.IsCurveOf k C → IsIrreducible (↑M : Set S) C ∧ IsConnected (C \ ↑M))
    (hkind : ∀ {C}, IsIrreducible (↑M : Set S) C → IsConnected (C \ ↑M) → ∃ k, R.IsCurveOf k C)
    (huniq : ∀ {k k' C}, R.IsCurveOf k C → R.IsCurveOf k' C → k = k')
    (hreps : ∀ q, ∃ C : R.CurveKind → Set S, (∀ k ∈ (R.kindsOf q).support, R.IsCurveOf k (C k)) ∧
      ((R.kindsOf q).support : Set R.CurveKind).Pairwise fun k k' => C k ∩ C k' ⊆ (↑M : Set S))
    (hex : ∀ k, ∃ C, R.IsCurveOf k C)
    (hbdry : ∀ (m : TriangulatedModel R) (s : Fin R.segmentCount) (L : Link m.X),
      m.U.IsEdgeLink (m.edgeEquiv (Sum.inr s)) L →
        R.IsCurveOf (Sum.inr s) (m.h '' L.toCurveDiagram.image))
    {w : Fin n ⊕ Fin R.segmentCount → K} (hw : AlgebraicIndependent ℤ w)
    (hwb : ∀ s, val (Sum.inr s) = w (Sum.inr s))
    (hA₀ : ∀ i, val (Sum.inl (Sum.inl (T i))) = w (Sum.inl i))
    (hA : ∀ γ ∉ range T, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.IsCrossingSequence γ ∧ val (Sum.inl (Sum.inl γ)) = c.snakeValue w)
    (hU : ∀ ℓ, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.RunsAround ℓ ∧ val (Sum.inl (Sum.inr ℓ)) = c.bandValue w)
    {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} {m : ℕ} {gen : Fin m → P} (hgen : IsTropicalSemifield gen)
    (C : Matrix (Fin m) (Fin n) ℤ) (hB₀ : S₀.B = R.matrix)
    (hy₀ : ∀ j, S₀.y j = ∏ i, gen i ^ C i j)
    (hrank : ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n) :
    (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Bijective fun z => (φ z).arc) ∧
    (∀ ℓ : EssentialLoop (𝓡∂ 2) M,
      ∃! z, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 z) ∧
    ∀ (φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M)
      (a : Arc (𝓡∂ 2) M → F) (u : EssentialLoop (𝓡∂ 2) M → F),
      IsClusterArcCorrespondence T S₀ φ → (∀ z, a (φ z).arc = z.1) →
      (∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 (u ℓ)) →
      (∀ i, a (T i) = S₀.x i) ∧
      (∀ μ, CompatibleCollection.bangleProd a u μ ∈ S₀.clusterAlgebra) ∧
      Injective (CompatibleCollection.bangleProd a u) ∧
      LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a u) ∧
      Submodule.span (MonoidAlgebra ℤ P)
          (range (CompatibleCollection.bangleProd a u)) = S₀.clusterAlgebra.toSubmodule := by
  classical
  set A : Arc (𝓡∂ 2) M → K := fun γ => val (Sum.inl (Sum.inl γ)) with hAdef
  set U : EssentialLoop (𝓡∂ 2) M → K := fun ℓ => val (Sum.inl (Sum.inr ℓ))
  let b : Fin R.segmentCount → K := fun s => w (Sum.inr s)
  have hb : ∀ s, b s ≠ 0 := fun s => hw.ne_zero _
  have hprod : (fun t : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ) =>
      CompatibleCollection.bangleProd A U t.1 * t.2.prod fun s k => b s ^ k) =
        R.curveProduct val := by
    funext t
    rw [curveProduct_eq]
    simp only [hwb]
    rfl
  refine bangles_basis_of_weights hS hbd hT hTri R hw A U hA₀ hA hU ?_ (fun d => ?_) (fun ℓ => ?_)
    hgen C hB₀ hy₀ hrank
  · refine linearIndependent_zpow_mul_of_pow (b := b) hb ?_
    rw [hprod]
    exact Realisation.linearIndependent_curveProduct hval hbd hM hirr huniq hreps
  · refine mem_span_zpow_mul_of_mul_pow (b := b) hb 0 ?_
    rw [hprod, Finsupp.prod_zero_index, mul_one]
    let l := d.toMultiset.toList
    have h := Realisation.prod_mem_span_curveProduct hval hbd hirr hkind hex
      fun i : Fin l.length => (Sum.inl (Sum.inl l[i]) : R.CurveKind)
    have e : (∏ i : Fin l.length, val (Sum.inl (Sum.inl l[i]))) = d.prod fun γ k => A γ ^ k := by
      have hm : (d.toMultiset.map A).prod = d.prod fun γ k => A γ ^ k := by
        rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
          Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
      rw [← hm, show d.toMultiset.map A = Multiset.map A ↑l by simp [l], Multiset.map_coe,
        Multiset.prod_coe, ← List.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map l A)
    rwa [e] at h
  · obtain ⟨z, hz, hzmem⟩ :=
      Realisation.exists_mul_mem_closure_curveValue hval hbd hM hkind hirr hbdry ℓ
    -- the monomial in the boundary weights
    have hmon : ∀ x ∈ Submonoid.closure (range fun s => val (Sum.inr s)),
        ∃ q : Fin R.segmentCount →₀ ℕ, (q.prod fun s k => b s ^ k) = x := fun x hx => by
      induction hx using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        exact ⟨Finsupp.single s 1, by simp [b, hwb]⟩
      | one => exact ⟨0, Finsupp.prod_zero_index⟩
      | mul x y _ _ hx hy =>
        obtain ⟨q, rfl⟩ := hx
        obtain ⟨q', rfl⟩ := hy
        exact ⟨q + q', Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _⟩
    obtain ⟨q, rfl⟩ := hmon z hz
    refine mem_span_zpow_mul_of_mul_pow (b := b)
      (v := fun d : Arc (𝓡∂ 2) M →₀ ℕ => d.prod fun γ k => A γ ^ k) hb q ?_
    set W := range fun t : (Arc (𝓡∂ 2) M →₀ ℕ) × (Fin R.segmentCount →₀ ℕ) =>
      (t.1.prod fun γ k => A γ ^ k) * t.2.prod fun s k => b s ^ k
    have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
      rintro _ ⟨⟨d, r⟩, rfl⟩ _ ⟨⟨d', r'⟩, rfl⟩
      refine ⟨(d + d', r + r'), ?_⟩
      simp only [Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
      ring
    have hone : (1 : K) ∈ W := ⟨(0, 0), by simp⟩
    refine (Subring.closure_le (t := ((Submodule.span ℤ W).toSubalgebra
      (Submodule.subset_span hone) fun x y hx hy => ?_).toSubring)).2 ?_ hzmem
    · refine (Submodule.mul_le.2 fun x hx y hy => ?_) (Submodule.mul_mem_mul hx hy)
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy => exact Submodule.subset_span (hmul x hx y hy)
      | zero_left y _ => simp
      | zero_right x _ => simp
      | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
      | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
      | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    · rintro _ (⟨γ, rfl⟩ | ⟨s, rfl⟩)
      · exact Submodule.subset_span ⟨(Finsupp.single γ 1, 0), by simp [A]⟩
      · exact Submodule.subset_span ⟨(0, Finsupp.single s 1), by simp [b, hwb]⟩

end MarkedSurface
