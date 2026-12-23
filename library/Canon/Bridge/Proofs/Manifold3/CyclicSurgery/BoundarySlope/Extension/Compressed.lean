/-
Compressing a labelled surface that misses the boundary, keeping the labels there.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Manifold3.Irreducible

/-!
# Compressed surfaces with labels

A smooth two-sided surface off the boundary of an irreducible 3-manifold, labelled together with
its complement, compresses to a π₁-injective one without simply connected components, whose
labellings agree on the boundary with the given one.  Loops in the complement at the base point fix
its label, and loops in the surface fix the labels along the paths to them.

## Main results

* `CyclicSurgery.Compress.exists_compressed`: the compressed surface.
* `CyclicSurgery.Compress.act_eq_of_loop`: loops in a labelled set fix the labels there.
-/

open Set Metric Topology
open scoped Manifold ContDiff unitInterval
open Canon
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace CyclicSurgery.Compress

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V E : Type*}
  {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → E → E}

/-- A loop inside a labelled set, carried to the base point along a path, fixes the label at the
end of that path. -/
theorem act_eq_of_loop {W : Set M} (L : Labelling actV W) {y : M} (hy : y ∈ W)
    (q : Path.Homotopic.Quotient x₀ y) (δ : Path y y) (hδ : ∀ t, δ t ∈ W) :
    actV (FundamentalGroup.fromPath ((q.trans (mk δ)).trans q.symm)) (L.toFun y hy q) =
      L.toFun y hy q := by
  set g := FundamentalGroup.fromPath ((q.trans (mk δ)).trans q.symm) with hg
  have h1 := L.map_loop y hy g⁻¹ q
  rw [inv_inv] at h1
  rw [← h1]
  have h2 : (g⁻¹).toPath = (q.trans (mk δ.symm)).trans q.symm := by
    show ((q.trans (mk δ)).trans q.symm).symm = _
    induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  rw [h2, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  exact L.map_path y y hy hy q δ.symm fun t => hδ _

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [CompactSpace M]

/-- A simply connected component off the boundary can be deleted with a ball, without changing the
labels on the boundary. -/
theorem exists_lt_of_simplyConnected_component (hirr : Manifold3.IsIrreducible M) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hoff : S ∩ manifoldBoundary 3 M = ∅)
    (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S) {x : M} (hx : x ∈ S)
    (hsc : SimplyConnectedSpace (connectedComponentIn S x)) :
    ∃ S', IsSmoothTwoSidedSurface S' ∧ S' ∩ manifoldBoundary 3 M = ∅ ∧
      surfaceMeasure S' < surfaceMeasure S ∧ ∃ L' : Labelling actV S'ᶜ,
        Nonempty (Labelling actE S') ∧
        ∀ y ∈ manifoldBoundary 3 M, ∀ (hy' : y ∈ S'ᶜ) (hy : y ∈ Sᶜ) p,
          L'.toFun y hy' p = Lc.toFun y hy p := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  set C := connectedComponentIn S x with hCdef
  have hC := hS.component x
  have hX := hC.isTopologicalManifoldWithBoundary
  obtain ⟨hCcl, hrest⟩ := hS.isClosed_component x
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCcl.isCompact
  have hCS : C ⊆ S := connectedComponentIn_subset S x
  have hb : manifoldBoundary 2 C = ∅ := eq_empty_of_forall_notMem fun y hy =>
    (hoff ▸ notMem_empty (y : M)) ⟨hCS y.2, (hC.mem_boundary_iff y).1 hy⟩
  let z : C := ⟨x, mem_connectedComponentIn hx⟩
  have h1 : homTwoCard C = 1 := by
    rw [homTwoCard_eq z]
    have : Subsingleton (FundamentalGroup C z →* Multiplicative (ZMod 2)) :=
      ⟨fun f g => MonoidHom.ext fun a => by
        rw [Subsingleton.elim a 1, map_one, map_one]⟩
    exact Nat.card_unique
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_homTwoCard_eq_one hX hb h1
  obtain ⟨c, hc, hc₀, hcS⟩ := hS.isTwoSided.exists_collar hCS (by
    have : (Subtype.val ⁻¹' C : Set S) = (Subtype.val ⁻¹' (S \ C))ᶜ := by
      ext y; simp
    rw [this]
    exact (hrest.preimage continuous_subtype_val).isOpen_compl)
  obtain ⟨f, hf, -, hfS⟩ := hirr (fun p => c (e.symm p.1, p.2))
    (hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hrim : (range fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (e.symm v, 0)) = C := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      show c (e.symm v, 0) ∈ C
      rw [hc₀]
      exact (e.symm v).2
    · intro hy
      refine ⟨e ⟨y, hy⟩, ?_⟩
      show c (e.symm (e _), 0) = y
      rw [e.symm_apply_apply, hc₀]
  obtain ⟨hK, hKC, hCK, hint, L', hL'⟩ := exists_labelling_of_ball
    isTopologicalManifoldWithBoundary_of_chartedSpace hS.1 hc hc₀ hcS ⟨e⟩ hf
    (hfS.trans hrim) Lc
  obtain ⟨hS', hlt⟩ := hS.surfaceMeasure_diff_lt hx hK hKC hCK
  refine ⟨S \ range f, hS', subset_empty_iff.1 (hoff ▸ inter_subset_inter_left _ sdiff_subset),
    hlt, L', ⟨Ls.restrict sdiff_subset⟩, fun y hyb hy' hy p => hL' y hy' hy (fun hyf => ?_) p⟩
  by_cases hyC : y ∈ C
  · exact hy (hCS hyC)
  · exact hyb (hint ⟨hyf, hyC⟩)

/-- **The compressed surface.**  A labelled smooth two-sided surface off the boundary of an
irreducible manifold leads to a π₁-injective one without simply connected components, also off
the boundary, with labellings that agree with the given one on the boundary. -/
theorem exists_compressed (hirr : Manifold3.IsIrreducible M) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hoff : S ∩ manifoldBoundary 3 M = ∅)
    (Lc : Labelling actV Sᶜ) (Ls : Labelling actE S) :
    ∃ T, IsSmoothTwoSidedSurface T ∧ T ∩ manifoldBoundary 3 M = ∅ ∧ IsPi1Injective T ∧
      (∀ x ∈ T, ¬ SimplyConnectedSpace (connectedComponentIn T x)) ∧
      ∃ (Lc' : Labelling actV Tᶜ) (_ : Labelling actE T),
        ∀ y ∈ manifoldBoundary 3 M, ∀ (hy' : y ∈ Tᶜ) (hy : y ∈ Sᶜ) p,
          Lc'.toFun y hy' p = Lc.toFun y hy p := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    have next' : ∀ (S₁ : Set M) (L₁ : Labelling actV S₁ᶜ), IsSmoothTwoSidedSurface S₁ →
        S₁ ∩ manifoldBoundary 3 M = ∅ → surfaceMeasure S₁ < surfaceMeasure S →
        Nonempty (Labelling actE S₁) →
        (∀ y ∈ manifoldBoundary 3 M, ∀ (hy' : y ∈ S₁ᶜ) (hy : y ∈ Sᶜ) p,
          L₁.toFun y hy' p = Lc.toFun y hy p) →
        ∃ T, IsSmoothTwoSidedSurface T ∧ T ∩ manifoldBoundary 3 M = ∅ ∧ IsPi1Injective T ∧
          (∀ x ∈ T, ¬ SimplyConnectedSpace (connectedComponentIn T x)) ∧
          ∃ (Lc' : Labelling actV Tᶜ) (_ : Labelling actE T),
            ∀ y ∈ manifoldBoundary 3 M, ∀ (hy' : y ∈ Tᶜ) (hy : y ∈ Sᶜ) p,
              Lc'.toFun y hy' p = Lc.toFun y hy p := by
      rintro S₁ L₁ h₁ hoff₁ hlt ⟨Ls₁⟩ hagree
      obtain ⟨T, hT, hTo, hTi, hTs, LT, LTs, hLT⟩ := ih _ (hm ▸ hlt) h₁ hoff₁ L₁ Ls₁ rfl
      refine ⟨T, hT, hTo, hTi, hTs, LT, LTs, fun y hyb hy' hy p => ?_⟩
      have hy₁ : y ∈ S₁ᶜ := fun h => (hoff₁ ▸ notMem_empty y) ⟨h, hyb⟩
      rw [hLT y hyb hy' hy₁ p, hagree y hyb hy₁ hy p]
    by_cases hinj : IsPi1Injective S
    swap
    · obtain ⟨e, he, hS', hlt⟩ := hS.exists_compressionChart_of_not_isPi1Injective hinj
      obtain ⟨L₁, hL₁⟩ := he.exists_labelling_compl Lc
      refine next' _ L₁ hS' (he.compressed_inter_boundary.trans hoff) hlt
        (he.nonempty_labelling Ls) fun y hyb hy' hy p => hL₁ y hy' hy (fun hyc => ?_) p
      rw [manifoldBoundary_eq_boundary] at hyb
      exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
        (he.target_subset (he.image_core_subset hyc)) hyb
    by_cases hsc : ∀ x ∈ S, ¬ SimplyConnectedSpace (connectedComponentIn S x)
    · exact ⟨S, hS, hoff, hinj, hsc, Lc, Ls, fun y _ hy' hy p => rfl⟩
    push Not at hsc
    obtain ⟨x, hx, hC⟩ := hsc
    obtain ⟨S₁, h₁, hoff₁, hlt, L₁, hLs, hagree⟩ :=
      exists_lt_of_simplyConnected_component hirr hS hoff Lc Ls hx hC
    exact next' S₁ L₁ h₁ hoff₁ hlt hLs hagree

end CyclicSurgery.Compress

end
