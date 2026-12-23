/-
One circle more than the genus separates a surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ConnectedSubfamily
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.SphereType

/-!
# One circle more than the genus separates

A surface of genus `g` cut along `g` disjoint circles which do not separate it is a punctured
plane, where every further circle separates by the Jordan curve theorem.

## Main results

* `FloerAnalysis.INV.not_isPreconnected_compl_union`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- A closed curve in a set which is a punctured plane separates this set. -/
theorem not_isPreconnected_diff_range_of_invOn {X : Type*} [TopologicalSpace X] {W : Set X}
    {g : X → ℂ} {f : ℂ → X} {P : Set ℂ} (hP : P.Finite) (hg : ContinuousOn g W)
    (hinv : InvOn g f Pᶜ W) (hfm : MapsTo f Pᶜ W) {c : Circle → X}
    (hc : Continuous c) (hci : Injective c) (hcW : range c ⊆ W) :
    ¬ IsPreconnected (W \ range c) := by
  intro hpre
  set c' : Circle → ℂ := g ∘ c
  have hc' : Continuous c' := hg.comp_continuous hc fun u => hcW (mem_range_self u)
  have hci' : Injective c' := fun u v e => hci <| by
    have := congrArg f e
    simp only [c', comp_apply] at this
    rwa [hinv.2 (hcW (mem_range_self u)), hinv.2 (hcW (mem_range_self v))] at this
  refine Jordan.not_isPreconnected_compl_range hc' hci' ?_
  have himg : (range c')ᶜ \ P ⊆ g '' (W \ range c) := fun z hz => by
    refine ⟨f z, ⟨hfm hz.2, fun ⟨u, hu⟩ => hz.1 ⟨u, ?_⟩⟩, hinv.1 hz.2⟩
    simp only [c', comp_apply, hu, hinv.1 hz.2]
  have himg' : g '' (W \ range c) ⊆ (range c')ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨u, hu⟩
    refine hy.2 ⟨u, ?_⟩
    have := congrArg f hu
    simp only [c', comp_apply] at this
    rwa [hinv.2 (hcW (mem_range_self u)), hinv.2 hy.1] at this
  refine (hpre.image g (hg.mono sdiff_subset)).subset_closure himg' ?_
  refine Subset.trans ?_ (closure_mono himg)
  intro z hz
  rw [sdiff_eq]
  exact (hP.countable.dense_compl ℝ).open_subset_closure_inter
    (isCompact_range hc').isClosed.isOpen_compl hz

/-- On a surface of genus `g` the union of `g + 1` disjoint circles separates. -/
theorem not_isPreconnected_compl_union {X : Type} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    {γ : Fin g → Circle → X} (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcd : ∀ i, Disjoint (range (γ i)) (range c)) :
    ¬ IsPreconnected ((⋃ i, range (γ i)) ∪ range c)ᶜ := by
  intro hpre
  set W : Set X := (⋃ i, range (γ i))ᶜ with hW
  have hcW : range c ⊆ W := fun y hy h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hcd i) hi hy
  have hWo : IsOpen W := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ i).isEmbedding.continuous).isClosed).isOpen_compl
  rw [compl_union, ← hW, ← sdiff_eq] at hpre
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := hX.nonempty_homeomorph_sphere
    have hdense : Dense (⋃ _i : Fin 1, range c)ᶜ := dense_compl_iUnion_range (c := fun _ => c)
      (Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i i' hii =>
        absurd (Subsingleton.elim i i') hii)
    obtain ⟨q, -, hq⟩ := hdense.inter_open_nonempty univ isOpen_univ ⟨c 1, mem_univ _⟩
    have hq' : q ∉ range c := fun h => hq (mem_iUnion.2 ⟨0, h⟩)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let L := Complex.orthonormalBasisOneI.repr
    let Φ : OpenPartialHomeomorph X ℂ :=
      (e.toOpenPartialHomeomorph ≫ₕ stereographic' 2 (e q)) ≫ₕ
        L.symm.toHomeomorph.toOpenPartialHomeomorph
    have hsrc : Φ.source = {q}ᶜ := by
      ext y; simp [Φ]
    have htgt : Φ.target = univ := by
      ext y; simp [Φ]
    have hW' : W \ range c = univ \ range c := by
      rw [show W = univ by simp [hW]]
    rw [hW'] at hpre
    refine not_isPreconnected_diff_range_of_invOn (W := ({q} : Set X)ᶜ) (f := Φ.symm) (g := Φ)
      finite_empty (hsrc ▸ Φ.continuousOn) ⟨fun z _ => Φ.right_inv (htgt ▸ mem_univ z),
        fun y hy => Φ.left_inv (hsrc ▸ hy)⟩
      (fun z _ => hsrc ▸ Φ.map_target (htgt ▸ mem_univ z)) hc.isEmbedding.continuous
      hc.isEmbedding.injective (fun y hy h => hq' (h ▸ hy)) ?_
    have := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; simp)
      (isOpen_univ.sdiff (isCompact_range hc.isEmbedding.continuous).isClosed) hpre
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton q)
    convert this using 1
    ext y
    simp [and_comm]
  · have hdense : Dense (⋃ _i : Fin 1, range c)ᶜ := dense_compl_iUnion_range (c := fun _ => c)
      (Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i i' hii =>
        absurd (Subsingleton.elim i i') hii)
    have hWpre : IsPreconnected W := hpre.subset_closure sdiff_subset fun y hy => by
      refine closure_mono (fun z hz => ?_) (hdense.open_subset_closure_inter hWo hy)
      exact ⟨hz.1, fun h => hz.2 (mem_iUnion.2 ⟨0, h⟩)⟩
    have hsys : MOV.IsSystem (∅ : Set X) γ :=
      ⟨hγ, hd, fun _ => disjoint_empty _, hWpre⟩
    obtain ⟨e, -, -, hmodel⟩ := MOV.exists_planeModel hX hsys
    have hcard : Fintype.card (Fin g × Bool) = Fintype.card (Option (Fin (2 * g - 1))) := by
      simp
      omega
    obtain ⟨f, G, δ, hf, hG, hinv, hfm, -⟩ := hmodel (Fintype.equivOfCardEq hcard)
    exact not_isPreconnected_diff_range_of_invOn (finite_range _) hG.continuousOn hinv hfm
      hc.isEmbedding.continuous hc.isEmbedding.injective hcW hpre

end FloerAnalysis.INV
