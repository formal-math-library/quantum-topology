/-
The zeros of a function on a surface with boundary.
-/
import Canon.Lemmas.BareCurves.BoundaryZeros
import Canon.Lemmas.SkeinCount.BoundaryTurn

/-!
# Zeros and turns

A complex function on a compact Riemann surface with boundary that has no zeros on the boundary has
as many zeros, with signs, as it turns round zero along the boundary: it can be changed inside into
a function that is `1` away from the boundary.

## Main result

* `BareCurves.hasZeroNumber_eq_sum`
-/

open EmbeddedContact.Ends Function Manifold Set SignedZeros SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **The number of zeros** of a function on a surface is the number of its turns along the
boundary. -/
theorem hasZeroNumber_eq_sum {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ) {κ}
    (hκ : IsInsideAtlas (BorderedRiemannSurface.orientation S) κ) {f : S → ℂ} (hf : Continuous f)
    {w : Fin n → ℤ} (hw : ∀ k, HasWinding (fun t => f (γ k t)) 1 (w k)) :
    HasZeroNumber κ univ (fun p => !₂[(f p).re, (f p).im]) (∑ k, w k) := by
  have hγc (k) : IsCompact (range (γ k)) := Periodic.compact_of_continuous
    (fun t => ((hγ.1 k).2 t).1) one_ne_zero (hγ.1 k).1.continuous
  have hi (k) : InjOn (γ k) (Ico 0 1) := fun s hs t ht h => by
    exact congrArg Prod.snd ((hγ.2 _ ((hγ.1 k).2 s).2.1).unique (y₁ := (k, s)) (y₂ := (k, t))
      ⟨hs, rfl⟩ ⟨ht, h.symm⟩)
  -- disjoint neighbourhoods of the boundary circles
  have hd : Pairwise (Disjoint on fun k => 𝓝ˢ (range (γ k))) := fun k l hkl => by
    refine separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hγc k) (hγc l) ?_)
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    exact hkl (hγ.eq_iff hs).1.symm
  obtain ⟨G, hG, hGd⟩ := hd.exists_mem_filter_of_disjoint
  choose A hAG hA hγA _ hAn using fun k => exists_isOpen_hasZeroNumber (hγ.1 k).1
    (fun t => ((hγ.1 k).2 t).1) (fun t => ((hγ.1 k).2 t).2.1) (fun t => ((hγ.1 k).2 t).2.2) (hi k)
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 (hG k))
  choose L hL hγL hLA using fun k => exists_compact_between (hγc k) (hA k) (hγA k)
  -- a function that is `1` away from the boundary
  obtain ⟨φ, hφ1, hφ0, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_iUnion hγc)
    (isOpen_iUnion fun k => isOpen_interior (s := L k)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (iUnion_mono hγL))
  have hφγ (k t) : φ (γ k t) = 1 := hφ1 (mem_iUnion.2 ⟨k, t, rfl⟩)
  have hφL (p) (hp : ∀ k, p ∉ L k) : φ p = 0 := hφ0 fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hp k (interior_subset hk)
  let g (s : ℝ) (p : S) : ℂ := 1 + ((1 - s) * φ p + s : ℝ) * (f p - 1)
  have hg : Continuous fun q : ℝ × S => g q.1 q.2 := by fun_prop
  have hgγ (s k t) : g s (γ k t) = f (γ k t) := by simp [g, hφγ]
  have hG0 (k l) (hkl : k ≠ l) (p) (hp : p ∈ A k) (hp' : p ∈ A l) : False :=
    disjoint_left.1 (hGd hkl) (interior_subset (hAG k hp)) (interior_subset (hAG l hp'))
  have hg0 {s p} : !₂[(g s p).re, (g s p).im] = 0 ↔ g s p = 0 :=
    Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
  have hgL {p} (hp : ∀ k, p ∉ L k) : g 0 p = 1 := by simp [g, hφL p hp]
  have hg0 {s p} : !₂[(g s p).re, (g s p).im] = 0 ↔ g s p = 0 :=
    Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
  have hgL {p} (hp : ∀ k, p ∉ L k) : g 0 p = 1 := by simp [g, hφL p hp]
  have h0 : HasZeroNumber κ {p | (0, p) ∈ (univ : Set (ℝ × (𝓡∂ 2).interior S))}
      (fun p => !₂[(g 0 p).re, (g 0 p).im]) (∑ k, w k) := by
    refine (hκ.isOrientedAtlas.hasZeroNumber_iUnion (V := fun k => {p | (p : S) ∈ A k})
      (fun k l hkl => disjoint_left.2 fun p hp hp' => hG0 k l hkl p hp hp')
      fun k => hAn k κ hκ (g 0) (L k) (w k) (by fun_prop) (hL k) (hLA k) (fun p hp => ?_) ?_).mono
        (subset_univ _) fun p _ hp => ?_
    · refine hgL fun l hl => ?_
      rcases eq_or_ne k l with rfl | hkl
      · exact hp.2 hl
      · exact hG0 k l hkl p hp.1 (hLA l hl)
    · simpa only [hgγ] using hw k
    · by_contra h1
      exact one_ne_zero ((hgL fun k hk => h1 (mem_iUnion.2 ⟨k, hLA k hk⟩)).symm.trans (hg0.1 hp))
  -- the change of the function
  have h1 : IsCompact {q : ℝ × S | q.1 ∈ Icc (0 : ℝ) 1 ∧ g q.1 q.2 = 0} := by
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).inter_right
      (isClosed_eq hg (continuous_const (y := (0 : ℂ)))) using 1
    ext q
    simp
  have h2 : ∀ q : ℝ × S, g q.1 q.2 = 0 → q.2 ∈ (𝓡∂ 2).interior S := fun q hq => by
    by_contra h3
    obtain ⟨⟨k, t⟩, ⟨-, h4⟩, -⟩ := hγ.2 q.2 (((𝓡∂ 2).compl_interior (M := S)).subset h3)
    exact (hw k).1 t ((hgγ q.1 k t).symm.trans (h4 ▸ hq))
  have h3 : Continuous fun q : ℝ × (𝓡∂ 2).interior S => g q.1 q.2 :=
    hg.comp (f := fun q : ℝ × (𝓡∂ 2).interior S => (q.1, (q.2 : S))) (by fun_prop)
  have h4 := hκ.isOrientedAtlas.hasZeroNumber_of_homotopy isOpen_univ
    (F := fun s p => !₂[(g s p).re, (g s p).im])
    (Complex.orthonormalBasisOneI.repr.continuous.comp h3).continuousOn ?_ h0
  · simpa [g] using h4
  · convert (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal
      (p := (· ∈ (𝓡∂ 2).interior S)))).isInducing.isCompact_preimage' h1
        fun q hq => ⟨(q.1, ⟨q.2, h2 q hq.2⟩), rfl⟩ using 1
    ext q
    simp [hg0]

end BareCurves
