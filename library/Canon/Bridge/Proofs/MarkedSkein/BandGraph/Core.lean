/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcGeneration
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelExists
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.SegmentCurves
import Canon.Bridge.Proofs.MarkedSkein.ClassicalHom
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Lemmas.MarkedSurface.SnakeGraph.MinimalItinerary
import Canon.Lemmas.TopManifold.Boundary
import Canon.MarkedSurface.BandGraph.Collection
import Canon.MarkedSurface.Lamination.Proofs
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BangleBasis

/-!
# Values of collections in the models

Values in a field of the arcs, the essential loops and the boundary segments that every model of
the surface realises by an injective homomorphism of its classical skein algebra form the bangles
of a basis: products of values over collections and boundary segments are independent, they span
the products of values of arcs, and a loop is a polynomial in arcs up to boundary segments.

## Main definitions

* `MarkedSurface.Realisation.IsCurveOf`: the curves of arcs, loops and boundary segments.

## Main results

* `MarkedSurface.Realisation.linearIndependent_curveProduct`
* `MarkedSurface.Realisation.prod_mem_span_curveProduct`
* `MarkedSurface.Realisation.exists_mul_mem_closure_curveValue`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

namespace Realisation

variable (R : Realisation o T)

/-- The kinds of curves of a collection read with the boundary: arcs, loops and segments. -/
abbrev CurveKind : Type _ :=
  CurveClass (𝓡∂ 2) M ⊕ Fin R.segmentCount

/-- The set `C` is a curve of the kind `k`: a representative of an arc or a loop, or a curve
parallel to a boundary segment. -/
def IsCurveOf (k : R.CurveKind) (C : Set S) : Prop :=
  Sum.elim (fun a : CurveClass (𝓡∂ 2) M => a.IsRepresentative C)
    (fun s => R.IsSegmentCurve s C) k

variable {R}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The kind of a curve is kept by isotopy. -/
theorem IsCurveOf.of_ambientIsotopic {k : R.CurveKind} {C C' : Set S} (hC : R.IsCurveOf k C)
    (h : AmbientIsotopic (↑M) C C') : R.IsCurveOf k C' := by
  rcases k with (γ | ℓ) | s
  · exact Arc.IsRepresentative.of_ambientIsotopic hC h
  · exact EssentialLoop.IsRepresentative.of_ambientIsotopic hC h
  · exact IsSegmentCurve.of_ambientIsotopic hC h

/-- The kinds of the curves of a collection and some boundary segments, with multiplicities. -/
abbrev kindsOf (R : Realisation o T)
    (q : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ)) : R.CurveKind →₀ ℕ :=
  q.1.1.sumElim q.2

variable [Finite ι] {K : Type*} [Field K]

/-- The product of the values of the kinds of curves with multiplicities. -/
abbrev curveProduct (R : Realisation o T) (val : R.CurveKind → K)
    (q : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ)) : K :=
  (R.kindsOf q).prod fun k e => val k ^ e

/-- Values that every model realises: an injective homomorphism of its classical skein algebra
sends each curve of a kind to the value of the kind in a field over the given one. -/
def IsRealisedValue (R : Realisation o T) (val : R.CurveKind → K) : Prop :=
  ∀ m : TriangulatedModel R, ∃ (L : Type) (_ : Field L)
    (Θ : Canon.MarkedSurface.ClassicalSkeinAlgebra m.X →+* L) (φ : K →+* L), Injective Θ ∧
      ∀ (D : Canon.MarkedSurface.CurveDiagram m.X) (k : R.CurveKind), D.numCurves = 1 →
        D.IsCrossingless → R.IsCurveOf k (m.h '' D.image) →
        Θ (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk D) = φ (val k)

variable {val : R.CurveKind → K}

open Canon.MarkedSurface in
/-- **Independence.** -/
theorem linearIndependent_curveProduct (hval : R.IsRealisedValue val)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    (hirr : ∀ {k C}, R.IsCurveOf k C → IsIrreducible (↑M : Set S) C ∧ IsConnected (C \ ↑M))
    (huniq : ∀ {k k' C}, R.IsCurveOf k C → R.IsCurveOf k' C → k = k')
    (hreps : ∀ q, ∃ C : R.CurveKind → Set S, (∀ k ∈ (R.kindsOf q).support, R.IsCurveOf k (C k)) ∧
      ((R.kindsOf q).support : Set R.CurveKind).Pairwise fun k k' => C k ∩ C k' ⊆ (↑M : Set S)) :
    LinearIndependent ℤ (R.curveProduct val) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc q₁ hq₁
  choose C₀ hC₀ hd₀ using hreps
  let qq : Fin s.card → _ := fun a => (s.equivFin.symm a).1
  let kk : ∀ a, Fin (R.kindsOf (qq a)).support.card → R.CurveKind := fun a i =>
    ((R.kindsOf (qq a)).support.equivFin.symm i).1
  have hkk : ∀ a, Injective (kk a) := fun a => Subtype.val_injective.comp (Equiv.injective _)
  obtain ⟨m, C', hiso, hd, hD⟩ := exists_triangulatedModel_of_groups R hb
    (fun a i => C₀ (qq a) (kk a i)) (fun a i => hirr (hC₀ _ _ (Subtype.prop _)))
    (fun a i j hij => hd₀ _ (Subtype.prop _) (Subtype.prop _) fun e => hij (hkk a e))
  choose D₁ hD₁n hD₁c hD₁i using hD
  -- the curves of each summand
  let D : ∀ q, R.CurveKind → CurveDiagram m.X := fun q k =>
    if hq : q ∈ s then
      if hk : k ∈ (R.kindsOf (qq (s.equivFin ⟨q, hq⟩))).support then
        D₁ (s.equivFin ⟨q, hq⟩) ((R.kindsOf _).support.equivFin ⟨k, hk⟩)
      else CurveDiagram.empty m.X
    else CurveDiagram.empty m.X
  let C : _ → R.CurveKind → Set S := fun q k => m.h '' (D q k).image
  have hqq : ∀ q (h : q ∈ s), qq (s.equivFin ⟨q, h⟩) = q := fun q h => by simp [qq]
  have key : ∀ q ∈ s, ∀ k ∈ (R.kindsOf q).support, (D q k).numCurves = 1 ∧
      (D q k).IsCrossingless ∧ R.IsCurveOf k (C q k) ∧
      ∀ k' ∈ (R.kindsOf q).support, k ≠ k' → C q k ∩ C q k' ⊆ (↑M : Set S) := by
    intro q hq k hk
    have h1 : ∀ k' ∈ (R.kindsOf q).support, ∃ i, kk (s.equivFin ⟨q, hq⟩) i = k' ∧
        D q k' = D₁ (s.equivFin ⟨q, hq⟩) i := fun k' hk' => by
      refine ⟨(R.kindsOf _).support.equivFin ⟨k', (hqq q hq).symm ▸ hk'⟩, by simp [kk], ?_⟩
      exact (dif_pos hq).trans (dif_pos ((hqq q hq).symm ▸ hk'))
    obtain ⟨i, hi, e⟩ := h1 k hk
    refine ⟨e ▸ hD₁n _ _, e ▸ hD₁c _ _, ?_, fun k' hk' hne => ?_⟩
    · simp only [C, e, hD₁i]
      refine IsCurveOf.of_ambientIsotopic ?_ (hiso _ _)
      rw [hi, hqq q hq]
      exact hC₀ q k hk
    · obtain ⟨j, hj, e'⟩ := h1 k' hk'
      simp only [C, e, e', hD₁i]
      exact hd _ fun h => hne (by rw [← hi, ← hj, h])
  obtain ⟨L, _, Θ, φ, hΘ, hv⟩ := hval m
  let x : _ → ClassicalSkeinAlgebra m.X := fun q =>
    (R.kindsOf q).prod fun k e => ClassicalSkeinAlgebra.mk (D q k) ^ e
  have hx : ∀ q ∈ s, Θ (x q) = φ (R.curveProduct val q) := fun q hq => by
    simp only [x, curveProduct, map_finsuppProd, map_pow]
    exact Finsupp.prod_congr fun k hk =>
      congrArg (· ^ _) (hv _ _ (key q hq k hk).1 (key q hq k hk).2.1 (key q hq k hk).2.2.1)
  have h0 : ∑ q ∈ s, c q • x q = 0 := hΘ (by
    rw [map_zero, ← map_zero φ, ← hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun q hq => by rw [map_zsmul, map_zsmul, hx q hq])
  -- in the algebra of curves on the surface
  obtain ⟨Φ, hΦ⟩ := exists_classicalHom m.X (fun _ _ h => h.ambientIsotopic) m.h m.image_marked
  let lam : _ → Set S →₀ ℕ := fun q => (R.kindsOf q).mapDomain (C q)
  have hbang : ∀ q, Φ (x q) = bangle (↑M : Set S) (lam q) := fun q => by
    rw [bangle, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]
    simp only [x, map_finsuppProd, map_pow, hΦ]
    rfl
  have hinjC : ∀ q ∈ s, InjOn (C q) (R.kindsOf q).support := fun q hq k hk k' hk' e =>
    huniq (key q hq k hk).2.2.1 (e ▸ (key q hq k' hk').2.2.1)
  have hmem : ∀ {q C₁}, C₁ ∈ (lam q).support → ∃ k ∈ (R.kindsOf q).support, C q k = C₁ :=
    fun h => Finset.mem_image.1 (Finsupp.mapDomain_support h)
  have hlam : ∀ q ∈ s, IsIntegerLamination (↑M : Set S) (lam q) := fun q hq => by
    refine ⟨fun C₁ h₁ => ?_, fun C₁ h₁ C₂ h₂ hne => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hmem h₁
      exact hirr (key q hq k hk).2.2.1
    · obtain ⟨k, hk, rfl⟩ := hmem h₁
      obtain ⟨k', hk', rfl⟩ := hmem h₂
      exact ⟨(key q hq k hk).2.2.2 k' hk' fun e => hne (e ▸ rfl), fun h => hne (congrArg (C q)
        (huniq ((key q hq k hk).2.2.1.of_ambientIsotopic h) (key q hq k' hk').2.2.1))⟩
  have happ : ∀ q ∈ s, ∀ k ∈ (R.kindsOf q).support, lam q (C q k) = R.kindsOf q k := fun q hq k hk =>
    Finsupp.mapDomain_apply' _ _ subset_rfl (hinjC q hq) hk
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hsm : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  obtain ⟨hli, -, hiso'⟩ := bangles_bands_bracelets_basis_proved o
    (⟨finrank_euclideanSpace_fin, M.finite_toSet⟩ : IsMarkedSurface (𝓡∂ 2) S (↑M : Set S))
    (fun y _ h => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter, ncard_coe_finset] at h
      omega) (bangle (↑M : Set S)) (mem_insert _ _)
  have hdiff : InjOn (fun q => bangle (↑M : Set S) (lam q)) s := fun q hq q' hq' e => by
    obtain ⟨g, hgc, hg0, hfix, hg⟩ := (hiso' _ _ (hlam q hq) (hlam q' hq')).1 e
    have hiso₁ : ∀ K₁, AmbientIsotopic (↑M : Set S) K₁ (g 1 '' K₁) := fun K₁ =>
      ⟨g, hgc, hg0, hfix, rfl⟩
    have hk : ∀ k ∈ (R.kindsOf q).support, R.kindsOf q' k = R.kindsOf q k := fun k hk => by
      have h := (hg _).trans (happ q hq k hk)
      obtain ⟨k', hk', hC⟩ := hmem (q := q')
        (Finsupp.mem_support_iff.2 (h.trans_ne (Finsupp.mem_support_iff.1 hk)))
      obtain rfl : k' = k := huniq (hC ▸ (key q' hq' k' hk').2.2.1)
        ((key q hq k hk).2.2.1.of_ambientIsotopic (hiso₁ _))
      rw [← happ q' hq' k' hk', hC, h]
    have hk' : (R.kindsOf q').support ⊆ (R.kindsOf q).support := fun k hk₁ => by
      have h := (hg ((g 1).symm '' C q' k)).symm
      rw [Homeomorph.image_symm, image_preimage_eq _ (g 1).surjective, happ q' hq' k hk₁] at h
      obtain ⟨k', hk₂, hC⟩ := hmem (q := q)
        (Finsupp.mem_support_iff.2 (h.trans_ne (Finsupp.mem_support_iff.1 hk₁)))
      obtain rfl : k' = k := huniq (((key q hq k' hk₂).2.2.1.of_ambientIsotopic (hiso₁ _)))
        (by rw [hC, image_preimage_eq _ (g 1).surjective]; exact (key q' hq' k hk₁).2.2.1)
      exact hk₂
    refine Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.comp
      (show Injective (fun q : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount →₀ ℕ) =>
        ((q.1.1, q.2) : _ × _)) from fun a b e => Prod.ext (Subtype.ext (Prod.mk.inj e).1)
          (Prod.mk.inj e).2) (Finsupp.ext fun k => ?_)
    by_cases hmem₁ : k ∈ (R.kindsOf q).support
    · exact (hk k hmem₁).symm
    · exact (Finsupp.notMem_support_iff.1 hmem₁).trans
        (Finsupp.notMem_support_iff.1 fun h => hmem₁ (hk' h)).symm
  refine linearIndependent_iff'.1 ((LinearIndepOn.linearIndependent hli).comp
    (fun q : s => (⟨_, lam q, hlam q q.2, rfl⟩ : ↥(bangle (↑M : Set S) '' _)))
    fun a b e => Subtype.ext (hdiff a.2 b.2 (congrArg Subtype.val e)))
    Finset.univ (fun q => c q) ?_ ⟨q₁, hq₁⟩ (Finset.mem_univ _)
  have := congrArg Φ h0
  simp only [map_sum, map_zsmul, map_zero, hbang] at this
  rw [← this, ← s.sum_coe_sort]
  rfl

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] [Finite ι] in
/-- The values of a family of one-curve diagrams of pairwise meeting in marked points only
combine to a product of one collection. -/
theorem exists_prod_eq_curveProduct {n : ℕ} (k : Fin n → R.CurveKind) (C : Fin n → Set S)
    (hk : ∀ i, R.IsCurveOf (k i) (C i)) (hd : Pairwise fun i j => C i ∩ C j ⊆ (↑M : Set S))
    (e : Fin n → ℕ) : ∃ q, R.curveProduct val q = ∏ i, val (k i) ^ e i := by
  classical
  let f : R.CurveKind →₀ ℕ := ∑ i, Finsupp.single (k i) (e i)
  have hsupp : ∀ {a}, Sum.inl a ∈ f.support → ∃ i, k i = Sum.inl a := fun ha => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ha)
    exact ⟨i, (Finset.mem_singleton.1 (Finsupp.support_single_subset hi)).symm⟩
  let μ : CompatibleCollection (𝓡∂ 2) M := ⟨(Finsupp.sumFinsuppEquivProdFinsupp f).1, by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.fst_sumFinsuppEquivProdFinsupp,
      ← Finsupp.mem_support_iff] at ha hb
    obtain ⟨i, hi⟩ := hsupp ha
    obtain ⟨j, hj⟩ := hsupp hb
    have h1 := hk i
    have h2 := hk j
    rw [hi] at h1
    rw [hj] at h2
    exact Or.inr ⟨C i, C j, h1, h2, hd fun h => hab (Sum.inl_injective (hi.symm.trans (h ▸ hj)))⟩⟩
  refine ⟨(μ, (Finsupp.sumFinsuppEquivProdFinsupp f).2), ?_⟩
  have hf : R.kindsOf (μ, (Finsupp.sumFinsuppEquivProdFinsupp f).2) = f :=
    Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply f
  rw [curveProduct, hf, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _]
  exact Finset.prod_congr rfl fun i _ => Finsupp.prod_single_index (pow_zero _)

open Canon.MarkedSurface in
/-- **Spanning.** -/
theorem prod_mem_span_curveProduct (hval : R.IsRealisedValue val)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hirr : ∀ {k C}, R.IsCurveOf k C → IsIrreducible (↑M : Set S) C ∧ IsConnected (C \ ↑M))
    (hkind : ∀ {C}, IsIrreducible (↑M : Set S) C → IsConnected (C \ ↑M) → ∃ k, R.IsCurveOf k C)
    (hex : ∀ k, ∃ C, R.IsCurveOf k C) {n : ℕ} (k : Fin n → R.CurveKind) :
    ∏ i, val (k i) ∈ Submodule.span ℤ (range (R.curveProduct val)) := by
  classical
  choose C₀ hC₀ using hex
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R hb
    (n := fun _ : Fin n => 1) (fun a _ => C₀ (k a)) (fun a _ => hirr (hC₀ _))
    fun a i j hij => absurd (Subsingleton.elim i j) hij
  choose D hDn hDc hDi using hD
  obtain ⟨L, _, Θ, φ, -, hv⟩ := hval m
  have hx : Θ (∏ a, ClassicalSkeinAlgebra.mk (D a 0)) = φ (∏ a, val (k a)) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun a _ => hv _ _ (hDn a 0) (hDc a 0)
      (hDi a 0 ▸ (hC₀ (k a)).of_ambientIsotopic (hiso a 0))
  let W : Submodule ℤ L :=
    (Submodule.span ℤ (range (R.curveProduct val))).map φ.toAddMonoidHom.toIntLinearMap
  have hle : Submodule.span ℤ (range (IntegerLamination.bangle (S := m.X))) ≤
      W.comap Θ.toAddMonoidHom.toIntLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, rfl⟩
    have himg : ∀ i, (m.h '' μ.component i) \ (↑M : Set S) =
        m.h '' (μ.component i \ (m.X.marked : Set m.X.carrier)) := fun i => by
      rw [← m.image_marked, ← image_sdiff m.h.injective]
    have hirr' : ∀ i, IsIrreducible (↑M : Set S) (m.h '' μ.component i) := fun i => by
      rw [← m.image_marked]
      exact (μ.isIrreducible.isIrreducible_component i).image m.h
    choose k' hk' using fun i => hkind (hirr' i)
      (himg i ▸ (μ.toCurveDiagram.isConnected_component_diff i).image _ m.h.continuous.continuousOn)
    obtain ⟨q, hq⟩ := R.exists_prod_eq_curveProduct (val := val) k' _ hk' (fun i j hij => by
      simp only
      rw [← image_inter m.h.injective, ← m.image_marked]
      exact image_mono (μ.isIrreducible.1.component_inter_subset hij)) μ.weight
    refine ⟨_, Submodule.subset_span ⟨q, rfl⟩, ?_⟩
    show φ (R.curveProduct val q) = Θ μ.bangle
    rw [hq, IntegerLamination.bangle, IntegerLamination.classicalProduct, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hv' : Θ (ClassicalSkeinAlgebra.mk (μ.single i)) = φ (val (k' i)) :=
      hv (μ.single i) (k' i) rfl
        (fun a b u hu t ht h => ⟨Subsingleton.elim (α := Fin 1) _ _, (μ.isIrreducible.1 i i u hu t ht h).2⟩)
        (by rw [CurveDiagram.single_image]; exact hk' i)
    cases μ.isArc i <;> simp [hv']
  have hmem := hle (IntegerLamination.span_range_bangle m.X ▸ Submodule.mem_top
    (x := ∏ a, ClassicalSkeinAlgebra.mk (D a 0)))
  obtain ⟨y, hy, e⟩ := hmem
  rwa [φ.injective (e.trans hx)] at hy

open Canon.MarkedSurface in
/-- **Polynomials in arcs.** -/
theorem exists_mul_mem_closure_curveValue (hval : R.IsRealisedValue val)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card)
    (hkind : ∀ {C}, IsIrreducible (↑M : Set S) C → IsConnected (C \ ↑M) → ∃ k, R.IsCurveOf k C)
    (hirr : ∀ {k C}, R.IsCurveOf k C → IsIrreducible (↑M : Set S) C ∧ IsConnected (C \ ↑M))
    (hbdry : ∀ (m : TriangulatedModel R) (s : Fin R.segmentCount) (L : Link m.X),
      m.U.IsEdgeLink (m.edgeEquiv (Sum.inr s)) L →
        R.IsCurveOf (Sum.inr s) (m.h '' L.toCurveDiagram.image))
    (ℓ : EssentialLoop (𝓡∂ 2) M) :
    ∃ b ∈ Submonoid.closure (range fun s => val (Sum.inr s)),
      val (Sum.inl (Sum.inr ℓ)) * b ∈ Subring.closure
        (range (fun γ => val (Sum.inl (Sum.inl γ))) ∪ range fun s => val (Sum.inr s)) := by
  classical
  obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep ℓ
  set k : R.CurveKind := Sum.inl (Sum.inr (Quot.mk _ ⟨C, hC⟩)) with hk
  have hCk : R.IsCurveOf k C := ⟨hC, rfl⟩
  obtain ⟨m, C', hiso, -, hD⟩ := exists_triangulatedModel_of_groups R hb
    (n := fun _ : Fin 1 => 1) (fun _ _ => C) (fun _ _ => hirr hCk)
    fun a i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨D, hDn, hDc, hDi⟩ := hD 0 0
  obtain ⟨L, _, Θ, φ, -, hv⟩ := hval m
  have hbm : m.X.BoundaryMarked := fun x hx => by
    have h := hb _ (m.image_marked ▸ mem_image_of_mem m.h hx : m.h x ∈ (↑M : Set S))
    rw [← TopManifold.boundary_eq_modelBoundary,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding m.h.isOpenEmbedding,
      TopManifold.boundary_eq_modelBoundary] at h
    exact h
  have hcard : 2 ≤ m.X.marked.card := by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ m.h.injective, m.image_marked,
      ncard_coe_finset]
    exact hM
  have : ConnectedSpace m.X.carrier :=
    m.h.symm.surjective.connectedSpace m.h.symm.continuous
  obtain ⟨b, hbmem, hb'⟩ := exists_mul_mem_closure_arcs hbm hcard m.U
    (ClassicalSkeinAlgebra.mk D)
  have hB : Θ b ∈ (Submonoid.closure (range fun s => val (Sum.inr s))).map
      (φ : K →* L) := by
    refine (Submonoid.closure_le
      (S := ((Submonoid.closure _).map (φ : K →* L)).comap (Θ : _ →* L))).2 ?_ hbmem
    rintro _ ⟨i, Lk, hi, hLk, rfl⟩
    obtain ⟨e, rfl⟩ := m.edgeEquiv.surjective i
    obtain ⟨s, rfl⟩ := Sum.isRight_iff.1
      ((m.isBoundary_edge_iff e).1 ((m.U.gluing_isBoundaryEdge_iff _).1 hi))
    exact ⟨_, Submonoid.subset_closure ⟨s, rfl⟩, (hv Lk.toCurveDiagram _ hLk.1.1
      hLk.1.2.1.1 (hbdry m s Lk hLk)).symm⟩
  have hA : Θ (ClassicalSkeinAlgebra.mk D * b) ∈ (Subring.closure
      (range (fun γ => val (Sum.inl (Sum.inl γ))) ∪ range fun s => val (Sum.inr s))).map φ := by
    refine (Subring.closure_le (t := ((Subring.closure _).map φ).comap Θ)).2 ?_ hb'
    rintro _ ⟨E, hEn, hEarc, hEirr, rfl⟩
    have hone : ∀ i : Fin E.numCurves, E.component i = E.image := fun i => by
      refine subset_antisymm (subset_iUnion E.component i) (iUnion_subset fun j => ?_)
      rw [show j = i from Fin.ext (by omega)]
    let i₀ : Fin E.numCurves := ⟨0, by omega⟩
    obtain ⟨k', hk'⟩ := hkind (C := m.h '' E.image)
      (by rw [← hone i₀, ← m.image_marked]; exact (hEirr.isIrreducible_component i₀).image m.h)
      (by
        rw [← hone i₀, ← m.image_marked, ← image_sdiff m.h.injective]
        exact (E.isConnected_component_diff i₀).image _ m.h.continuous.continuousOn)
    refine ⟨_, Subring.subset_closure ?_, (hv E k' hEn hEirr.1 hk').symm⟩
    rcases k' with (γ | ℓ') | s
    · exact Or.inl ⟨γ, rfl⟩
    · exfalso
      obtain ⟨f, -, hr, hoff, -⟩ := hk'.1
      have h1 := (CurveDiagram.start_mem i₀ (hEarc i₀)).1
      have h2 := (CurveDiagram.start_mem i₀ (hEarc i₀)).2
      obtain ⟨z, hz⟩ : m.h (E.curve i₀ 0) ∈ range f := hr ▸ mem_image_of_mem m.h (hone i₀ ▸ h1)
      exact (hoff z).1 (hz ▸ (m.image_marked ▸ mem_image_of_mem m.h h2 :
        m.h (E.curve i₀ 0) ∈ (↑M : Set S)))
    · exact Or.inr ⟨s, rfl⟩
  obtain ⟨b', hb₁, hb₂⟩ := hB
  obtain ⟨a, ha, hea⟩ := hA
  have hDk : Θ (ClassicalSkeinAlgebra.mk D) = φ (val k) :=
    hv D k hDn hDc (hDi ▸ hCk.of_ambientIsotopic (hiso 0 0))
  refine ⟨b', hb₁, ?_⟩
  have : φ (val k * b') = φ a := by
    rw [map_mul, hea, map_mul, hDk]
    exact congrArg (φ (val k) * ·) hb₂
  rw [φ.injective this]
  exact ha

end Realisation

end MarkedSurface

end
