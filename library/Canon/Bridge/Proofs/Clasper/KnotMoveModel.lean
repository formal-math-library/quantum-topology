/-
Simple moves of knot types as simple tree surgery on knots of space, from the two chart models.
-/
import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Knot.Link
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.Link
import Canon.Other.Proofs.FiniteType.Clasper.KnotMove
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TamingUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# Simple moves of knot types in the star chart model

A clasper in hairpin charts translated to star charts gives a framed link which a diffeomorphism
carries onto its link.  The surgery on the one is then surgery on the other, so a simple move of
knot types is realised by simple strict tree surgery in star charts.  A translation in the other
direction, inside a given neighbourhood, makes tree claspers tame there.

## Main results

* `Canon.GraphClasper.IsCarriedLink.exists_gluing_id_off`: a carried framed link of a tree is
  reglued inside a compact set that holds the tree.
* `Clasper.Link.exists_isSimpleCMove_of_models`: simple moves of knot types are simple moves of
  knots of space, given the translations.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.GraphClasper.IsCarriedLink

open Canon.Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {P : GraphClasper o}

/-- A framed link carried onto the link of an admissible tree clasper by a diffeomorphism is
reglued to the manifold by a map which fixes the outside of every compact set holding the region
of the clasper and the support of the diffeomorphism. -/
theorem exists_gluing_id_off {κ : Type*} {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    {e : κ ≃ Fin P.numEdges × Bool} {η : κ → Circle × ℂ → M} (h : P.IsCarriedLink Φ e η)
    (hΦ : IsOrientationPreserving o o Φ) (hT : P.IsTree) (hA : P.IsAdmissible) {K : Set M}
    (hPK : P.region ⊆ K) (hfix : ∀ x ∉ K, Φ x = x) :
    ∃ σ f, IsFramedSurgeryGluing o o η σ f ∧ ∀ x ∉ K, f x = x := by
  obtain ⟨ψ, τ, σ, hτ, g, hψ⟩ := exists_isTamingMap_of_isAdmissible hT hA
  have hd : ∀ i, Disjoint (P.halfEdgeImage i hairpin) (interior K)ᶜ := fun i => by
    rw [← (hτ.2 i).2.1]
    exact disjoint_compl_right.mono_left ((coreCircle_subset_range _).trans
      ((hτ.2 i).1.trans (interior_mono hPK)))
  obtain ⟨σ', f, g', hf⟩ := h.exists_gluing hΦ hτ g isOpen_interior.isClosed_compl hd
  refine ⟨σ', f, g', fun x hx => ?_⟩
  rw [hf x (by rw [hfix x hx]; exact fun hi => hx (interior_subset hi)), hfix x hx]
  exact hψ x fun hi => hx (hPK hi)

end Canon.GraphClasper.IsCarriedLink

namespace Clasper

namespace Link

variable {P₀ : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}

/-- **A simple move of knot types is a simple move of knots of space.**  Assume that every simple
strict tree in hairpin charts for a knot has a translation to star charts which carries its framed
link onto that of the given tree by a diffeomorphism fixing the knot, and that framed links of
strict trees in star charts are reglued inside their neighbourhood.  Then a simple move between
knot types is realised by simple strict tree surgery in star charts. -/
theorem exists_isSimpleCMove_of_models
    (hback : ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (G : Canon.GraphClasper (Manifold.Orientation.euclidean 3).toOther),
      G.IsTree → G.IsStrict → G.IsSimpleFor L.carrier →
      ∃ (G₁ : GraphClasper (Manifold.Orientation.euclidean 3)
          (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).carrier)
        (U : Set (EuclideanSpace ℝ (Fin 3)))
        (τ : Fin G₁.numEdges × Bool → Circle × ℂ → EuclideanSpace ℝ (Fin 3))
        (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
        (e : Fin G₁.numEdges × Bool ≃ Fin G.numEdges × Bool),
        G₁.IsTree ∧ G₁.IsStrict ∧ G₁.IsSimple ∧ G₁.degree = G.treeDegree ∧
          G₁.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧
          Canon.IsOrientationPreserving (Manifold.Orientation.euclidean 3).toOther
            (Manifold.Orientation.euclidean 3).toOther Φ ∧
          G.IsCarriedLink Φ e τ ∧ ∀ p ∈ L.carrier, Φ p = p)
    (htame : ∀ (γ : Set (EuclideanSpace ℝ (Fin 3)))
      (G₁ : GraphClasper (Manifold.Orientation.euclidean 3) γ)
      (U : Set (EuclideanSpace ℝ (Fin 3)))
      (τ : Fin G₁.numEdges × Bool → Circle × ℂ → EuclideanSpace ℝ (Fin 3)),
      G₁.IsTree → G₁.IsStrict → G₁.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) →
      Canon.IsFramedLinkTubes (Manifold.Orientation.euclidean 3).toOther τ →
      ∃ σ f, Canon.IsFramedSurgeryGluing (Manifold.Orientation.euclidean 3).toOther
          (Manifold.Orientation.euclidean 3).toOther τ σ f ∧
        ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p ∉ K, f p = p)
    {k : ℕ} {κ κ' : Canon.KnotType} (h : Canon.IsSimpleCkMove k κ κ') :
    ∃ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = κ ∧ L'.toPeriodOneKnot.type = κ' ∧
        (ofLink L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P₀ 1).IsSimpleCMove
          (Manifold.Orientation.euclidean 3) k (ofLink L') := by
  unfold Canon.IsSimpleCkMove at h
  rw [← Manifold.Orientation.toOther_euclidean 3] at h
  obtain ⟨K, K', G, rfl, rfl, hT, hS, hdeg, hsimp, ψ, hψ, hK'⟩ := h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hper : ∀ J : Canon.Knot, (Knot.Link.ofPeriodOne J.1 (finCongr J.2.symm)).toPeriodOneKnot.type
      = J.type := fun J => Canon.Knot.type_eq_of_curve_eq (funext fun t => by
    rw [Knot.Link.toPeriodOneKnot_curve, Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hπ,
      Canon.Knot.curve_apply])
  set L := Knot.Link.ofPeriodOne K.1 (finCongr K.2.symm)
  have hL : ∀ t, L 0 t = K.curve ((2 * Real.pi)⁻¹ * t) := fun t => by
    rw [Knot.Link.ofPeriodOne_apply, Canon.Knot.curve_apply]
  have hcar : L.carrier = range K.curve := by
    ext p
    rw [Knot.Link.mem_carrier]
    constructor
    · rintro ⟨j, s, rfl⟩
      rw [Subsingleton.elim j 0, hL]
      exact mem_range_self _
    · rintro ⟨t, rfl⟩
      exact ⟨0, 2 * Real.pi * t, by rw [hL, inv_mul_cancel_left₀ hπ]⟩
  obtain ⟨G₁, U, τ, Φ, e, hT₁, hS₁, hs₁, hd₁, hU, hΦor, hcarr, hΦ⟩ :=
    hback L G hT hS (hcar ▸ hsimp)
  obtain ⟨σ, f, gf, C, hC, hCU, hfC⟩ := htame _ G₁ U τ hT₁ hS₁ hU hcarr.link
  -- the knot misses the cores
  have hcl : IsClosed (range K.curve) :=
    (K.periodic_curve.compact_of_continuous one_ne_zero K.contDiff_curve.continuous).isClosed
  have hd : ∀ i, Disjoint (G.halfEdgeImage i Canon.Clasper.hairpin) (range K.curve) := fun i =>
    disjoint_left.2 fun p hp => Canon.GraphClasper.notMem_halfEdgeImage_hairpin hsimp.1 i hp
  have hKcore : ∀ t, K.curve t ∈ (⋃ i, Canon.coreCircle (τ i))ᶜ := by
    intro t hm
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    have h2 : Φ (τ i (z, 0)) ∈ Canon.coreCircle (Φ ∘ τ i) := ⟨z, rfl⟩
    rw [hcarr.core i, show τ i (z, 0) = K.curve t from hz, hΦ _ (hcar ▸ mem_range_self t)] at h2
    exact disjoint_left.1 (hd _) h2 (mem_range_self t)
  -- the knot carried by the regluing, and its type
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Canon.Knot, K₁.curve = f ∘ K.curve := by
    refine K.exists_curve_eq_comp gf.isOpen_compl_core
      (fun p hp => (contMDiffAt_iff_contDiffAt.1 (gf.contMDiffOn.contMDiffAt
        (gf.isOpen_compl_core.mem_nhds hp))).contDiffWithinAt) gf.injOn (fun p hp => ?_) ?_
    · have h1 := (Canon.bijective_differential (gf.isLocalDiffeomorphAt hp) (by simp)).1
      rwa [Canon.differential, mfderiv_eq_fderiv] at h1
    · rintro _ ⟨t, rfl⟩
      exact hKcore t
  obtain ⟨τ₀, σ₀, hτ₀, g₀, -⟩ := hψ
  obtain ⟨σ₁, χ, gχ, hχ⟩ := hcarr.exists_gluing hΦor hτ₀ g₀ hcl hd
  obtain ⟨D, hD, hDf⟩ := gf.exists_diffeomorph gχ
  have hDK : ∀ t, D (K₁.curve t) = K'.curve t := fun t => by
    rw [hK₁, hK', comp_apply, comp_apply, hDf _ (hKcore t),
      hχ _ (by rw [hΦ _ (hcar ▸ mem_range_self t)]; exact mem_range_self t),
      hΦ _ (hcar ▸ mem_range_self t)]
  have hdet : 0 < (fderiv ℝ D 0).det := by
    rw [Manifold.Orientation.toOther_euclidean] at hD
    have h0 : Canon.PreservesOrientation (Canon.differential (𝓡 3) (𝓡 3) D 0).toLinearMap
        ((Canon.standardOrientation 3).orient 0) ((Canon.standardOrientation 3).orient (D 0)) :=
      hD 0
    rw [Canon.differential, mfderiv_eq_fderiv] at h0
    exact (Canon.preservesOrientation_self_iff_det_pos _ _).1 h0
  have htype : K₁.type = K'.type :=
    (Canon.Knot.IsotopicNear.of_diffeomorph (A := univ) fun O _ hO =>
      ⟨D, hdet, fun x hx => absurd (hO (mem_univ x)) hx, hDK⟩).type_eq
  refine ⟨L, Knot.Link.ofPeriodOne K₁.1 (finCongr K₁.2.symm), hper K, (hper K₁).trans htype,
    G₁, ofLink (Knot.Link.ofPeriodOne K₁.1 (finCongr K₁.2.symm)), hT₁, hS₁, hs₁,
    hd₁.trans hdeg, ⟨f, ⟨U, _, _, hU, ⟨C, hC, hCU, hfC⟩, gf.isFramedSurgery⟩, fun i => i.elim0,
      fun j s => ?_⟩, Equivalent.refl _⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  show Knot.Link.ofPeriodOne K₁.1 (finCongr K₁.2.symm) 0 s = f (L 0 s)
  rw [Knot.Link.ofPeriodOne_apply, hL, ← comp_apply (f := f), ← hK₁, Canon.Knot.curve_apply]

end Link

end Clasper
