/-
A simple tree clasper of the other part of the library as one over star charts, for the same set.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.CentredLeaves
import Canon.Bridge.Proofs.Clasper.TreeCompare

/-!
# Simple tree claspers for a link over star charts

When the maps of the models send only the axis of a disk-leaf's star chart to the axis, the star
charts of a centred clasper form an atlas in standard position with respect to the link, and the
carrying diffeomorphism fixes the link.

## Main results

* `Clasper.StarModel.exists_starTree`: the translation of an admissible simple tree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.StarModel

open Canon.Clasper (Constituent edgeRegion)

variable (m : StarModel) {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {P : Canon.GraphClasper o.toOther} {γ : Set M}
  {nl nd nn : ℕ} (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
  (hf : ∀ c, P.kind (f c) = kindOf c)

include hf in
/-- The star charts of a centred clasper meet the link on the axes of the disk-leaves only. -/
theorem starChart_mem_iff (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (hfor : P.IsFor γ)
    (hcen : ∀ v, P.kind v = .diskLeaf → P.DiskLeafMeets γ v {((0 : ℝ), (0 : ℝ))})
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    m.starChart P f c p ∈ γ ↔ kindOf c = .diskLeaf ∧ p.2 = 0 := by
  rw [← starDomain_eq P f hf] at hp
  rw [← hf]
  rcases m.mem_body_or_box hp with hb | ⟨j, q, hq, rfl⟩
  · rw [starChart, m.chart_of_mem hb]
    by_cases hk : P.kind (f c) = .diskLeaf
    · rw [hk] at hb ⊢
      have hslab : m.bodyMap .diskLeaf p ∈ Canon.Clasper.slab := m.mapsTo_bodyMap _ hb
      rw [(hcen _ hk).2 _ hslab, Finset.mem_singleton, Prod.ext_iff, haxis p hb]
      simp
    · refine iff_of_false (fun hm => disjoint_left.1 ((hfor.2 _).2 hk) ?_ hm) fun h => hk h.1
      exact mem_image_of_mem _ (m.mapsTo_bodyMap _ hb)
  · rw [starChart, m.chart_slotRot _ j hq]
    refine iff_of_false (fun hm => disjoint_left.1 (hfor.1 _)
      (mem_image_of_mem _ (m.mapsTo_endMap _ _ hq)) hm) fun h => ?_
    have h0 : slotDir (endSlotOf (P.kind (f c)) j) * q.2 = 0 := h.2
    obtain ⟨-, hq2, -, -⟩ := hq
    have hq0 := (mul_eq_zero.1 h0).resolve_left (slotDir_ne_zero _)
    rw [hq0] at hq2
    norm_num at hq2

include hf in
/-- The star charts of a centred clasper form an atlas in standard position with respect to the
link. -/
theorem isAtlas_starChart_for (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (hfor : P.IsFor γ)
    (hcen : ∀ v, P.kind v = .diskLeaf → P.DiskLeafMeets γ v {((0 : ℝ), (0 : ℝ))}) :
    IsAtlas o γ (m.clasper P f hf).leaf (m.clasper P f hf).diskLeaf (m.clasper P f hf).node
      (m.clasper P f hf).edge (starEnds P f hf) (m.edgeTwist P) (m.starChart P f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := m.isAtlas_starChart P f hf
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun l p hp hm => ?_, fun v p hp hm => ?_, fun d =>
    ⟨{0}, by simp, fun p hp => ?_⟩⟩
  · exact Constituent.noConfusion ((m.starChart_mem_iff f hf haxis hfor hcen (.inl l) hp).1 hm).1
  · exact Constituent.noConfusion
      ((m.starChart_mem_iff f hf haxis hfor hcen (.inr (.inr v)) hp).1 hm).1
  · exact (m.starChart_mem_iff f hf haxis hfor hcen (.inr (.inl d)) hp).trans
      ((and_iff_right rfl).trans Finset.mem_singleton.symm)

omit f hf in
/-- **An admissible simple tree for a link is one over star charts.**  It has the same kinds and
incidences, its neighbourhood lies in the region, and an orientation-preserving diffeomorphism,
the identity off the region and on the link, carries its framed link onto that of the tree. -/
theorem exists_starTree [T2Space M]
    {ψ : Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} (h : m.IsCarrying ψ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (P : Canon.GraphClasper o.toOther) (hT : P.IsTree) (hA : P.IsAdmissible)
    (hs : P.IsSimpleFor γ) :
    ∃ (G : GraphClasper o γ) (U : Set M) (τ : Fin G.numEdges × Bool → Circle × ℂ → M)
      (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : Fin G.numEdges × Bool ≃ Fin P.numEdges × Bool),
      G.IsTree ∧ G.IsAdmissible ∧ G.IsSimple ∧ G.aDegree = P.aDegree ∧
        (P.IsStrict → G.IsStrict ∧ G.degree = P.treeDegree) ∧
        G.IsSurgeryTube U (fun i => Canon.solidTorusCover (τ i)) ∧ U ⊆ P.region ∧
        Canon.IsOrientationPreserving o.toOther o.toOther D ∧
        (∀ x ∉ P.region, D x = x) ∧ (∀ x ∈ γ, D x = x) ∧ P.IsCarriedLink D e τ := by
  obtain ⟨Q, hQs, hcen, hQT, hQS, hQd, hQA, hQa, hQreg, i, hQc⟩ := P.exists_centred hs
  obtain ⟨nl, nd, nn, f, hf⟩ := exists_kindEquiv Q.kind
  have hatlas := m.isAtlas_starChart_for f hf haxis hQs.1 hcen
  obtain ⟨τ, D, hD, hDout, hDsupp, hτ, -, hcar⟩ := m.exists_carriedLink h f hf
  let G : GraphClasper o γ :=
    { numLeaves := nl
      numDiskLeaves := nd
      numNodes := nn
      numEdges := Q.numEdges
      leaf := (m.clasper Q f hf).leaf
      diskLeaf := (m.clasper Q f hf).diskLeaf
      node := (m.clasper Q f hf).node
      edge := (m.clasper Q f hf).edge
      exists_atlas' := ⟨_, _, _, hatlas⟩ }
  have hadj : ∀ v w, v ≠ w → (Q.Adjacent v w ↔ ∃ x y, endConstituent x = f.symm v ∧
      endConstituent y = f.symm w ∧ (starEnds Q f hf x).1 = (starEnds Q f hf y).1) := by
    intro v w _
    constructor
    · rintro ⟨a, b, hab⟩
      obtain ⟨x, hx⟩ := (endAt Q f hf).surjective ⟨v, a⟩
      obtain ⟨y, hy⟩ := (endAt Q f hf).surjective ⟨w, b⟩
      refine ⟨x, y, ?_, ?_, ?_⟩
      · rw [eq_comm, f.symm_apply_eq, ← (endAt_spec Q f hf x).1, hx]
      · rw [eq_comm, f.symm_apply_eq, ← (endAt_spec Q f hf y).1, hy]
      · show (Q.endEquiv (endAt Q f hf x)).1 = (Q.endEquiv (endAt Q f hf y)).1
        rw [hx, hy]
        exact hab
    · rintro ⟨x, y, hx, hy, hxy⟩
      obtain ⟨⟨v', a⟩, hva⟩ : ∃ z, endAt Q f hf x = z := ⟨_, rfl⟩
      obtain ⟨⟨w', b⟩, hwb⟩ : ∃ z, endAt Q f hf y = z := ⟨_, rfl⟩
      have hv : v' = v := by
        rw [← f.apply_symm_apply v, ← hx, ← (endAt_spec Q f hf x).1, hva]
      have hw : w' = w := by
        rw [← f.apply_symm_apply w, ← hy, ← (endAt_spec Q f hf y).1, hwb]
      subst hv hw
      refine ⟨a, b, ?_⟩
      rw [← hva, ← hwb]
      exact hxy
  have hk : ∀ v, Q.kind v = kindOf (f.symm v) := fun v => by rw [← hf, f.apply_symm_apply]
  have hl : ∀ v, Q.kind v = .leaf ↔ ∃ l, f.symm v = Sum.inl l := fun v => by
    rw [hk]
    rcases f.symm v with l | d | u <;> simp [kindOf]
  have hd : ∀ v, Q.kind v = .diskLeaf ↔ ∃ d, f.symm v = Sum.inr (Sum.inl d) := fun v => by
    rw [hk]
    rcases f.symm v with l | d | u <;> simp [kindOf]
  have hfix : ∀ x ∈ γ, D x = x := fun x hx => hDsupp x fun c p hp he =>
    hatlas.notMem_of_mem_supportRegion hp (he ▸ hx)
  refine ⟨G, ⋃ c, m.starChart Q f c '' chartDomain c, τ, D, (Equiv.refl _).trans i,
    (G.isTree_iff_other Q hatlas hadj rfl).2 (hQT hT),
    (G.isAdmissible_iff_other Q hatlas hd hadj).2 (hQA hA),
    GraphClasper.isSimple_of_axis (G := G) hatlas fun d p hp => ?_,
    (G.aDegree_eq_other Q hatlas hl hadj).trans hQa, fun hS =>
      ⟨(G.isStrict_iff_other Q hatlas hl hd hadj).2 (hQS hS),
        (G.degree_eq_other Q hl hd (hQT hT).1).trans hQd⟩,
    ⟨_, _, _, hatlas, rfl, hτ⟩, hQreg ▸ iUnion_subset (m.image_starChart_subset Q f hf), hD,
    fun x hx => hDout x (hQreg.symm ▸ hx), hfix, hQc D.continuous hcar⟩
  exact (m.starChart_mem_iff f hf haxis hQs.1 hcen (.inr (.inl d)) hp).trans (and_iff_right rfl)

end Clasper.StarModel
