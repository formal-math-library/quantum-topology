import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlideWord
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Manifolds obtained by surgery on closed braids

A braid with one integer at each position presents every closed oriented 3-manifold obtained by
surgery on its closure so framed. The Markov moves and Kirby equivalences keep this set. It refines
`Canon.BraidGroup.closureClass` of the older proofs, which sees the homology spheres only.

## Main results

* `Export.ClosureSurgery.presented_conj`, `Export.ClosureSurgery.presented_stabilization`
* `Export.ClosureSurgery.presented_eq_of_isKirbyEquivalent`
-/

noncomputable section

open Canon Canon.BraidGroup Function
open scoped Manifold ContDiff

namespace Export.ClosureSurgery

variable {n m : ℕ} {β : Canon.BraidGroup n} {β' : Canon.BraidGroup m} {φ : Fin n → ℤ}
  {φ' : Fin m → ℤ} {X : ClosedOrientedManifold 3}

/-- The closed oriented manifolds that surgery on a closure of `β`, the component through the
position `p` framed `φ p`, presents. -/
def presented (β : Canon.BraidGroup n) (φ : Fin n → ℤ) : Set (ClosedOrientedManifold 3) :=
  {X | ∃ (L : Link) (ν : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hν : ∀ i, IsFraming (L.curve i) (ν i))
    (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, IsFraming (L.curve i) (v i)) (f : Fin n → Fin L.numComponents),
    β.IsLabelledClosure ⟨L, ν, hν⟩ f ∧
      (∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p) ∧
      X.IsPresentedBy ⟨L, v, hv⟩}

/-- The numbers of a presentation are constant along the strands of the closure. -/
theorem apply_toPerm (h : X ∈ presented β φ) (p : Fin n) : φ (toPerm β p) = φ p := by
  obtain ⟨L, ν, hν, v, hv, f, hc, hφ, -⟩ := h
  rw [← hφ, ← hφ, (hc.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left]

/-- Numbers that vary along a strand present nothing. -/
theorem presented_eq_empty {p : Fin n} (h : φ (toPerm β p) ≠ φ p) : presented β φ = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hX => h (apply_toPerm hX p)

/-- Isotopic framed links present the same manifolds. -/
theorem isPresentedBy_of_isIsotopic {F G : SpatialFramedLink} (h : X.IsPresentedBy F)
    (hFG : F.IsIsotopic G) : X.IsPresentedBy G :=
  let ⟨N, hN, hNX⟩ := h
  ⟨N, hN.of_isIsotopicUnoriented hFG.symm.isIsotopicUnoriented, hNX⟩

/-- Every word of the braid carries a presentation on its closed link. -/
theorem exists_closedLink (h : X ∈ presented β φ) {v : BraidWord n} (hv : ofWord v = β) :
    ∃ (w : Fin v.closedLink.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hw : ∀ i, IsFraming (v.closedLink.curve i) (w i)),
      (∀ p, SpatialFramedLink.framingNumber ⟨v.closedLink, w, hw⟩ (v.componentAt p) = φ p) ∧
        X.IsPresentedBy ⟨v.closedLink, w, hw⟩ := by
  obtain ⟨L, ν, hν, u, hu, f, hc, hφ, hX⟩ := h
  obtain ⟨e, ψ, k, hk, he⟩ := hc.isIsotopicMatching_closedLink hv
  obtain ⟨w, hw, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply v.closedLink fun j =>
    SpatialFramedLink.framingNumber ⟨L, u, hu⟩ (e.symm j)
  refine ⟨w, hw, fun p => ?_, isPresentedBy_of_isIsotopic hX ⟨e,
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L, u, hu⟩)
      (G := ⟨v.closedLink, w, hw⟩) e ψ k hk fun i => (hn _).trans (by rw [e.symm_apply_apply])⟩⟩
  rw [hn, ← he p, e.symm_apply_apply, hφ]

/-- An isotopy of closed links that matches the positions along `r` carries a presentation. -/
theorem mem_of_isIsotopicMatching {v : BraidWord n} {w : BraidWord m}
    (h : X ∈ presented (ofWord v) φ) {r : Fin m → Fin n}
    (hm : v.closedLink.IsIsotopicMatching w.closedLink (v.componentAt ∘ r) w.componentAt) :
    X ∈ presented (ofWord w) (φ ∘ r) := by
  obtain ⟨u, hu, hφ, hX⟩ := exists_closedLink h rfl
  obtain ⟨e, ψ, k, hk, he⟩ := hm
  obtain ⟨hg, hl⟩ := w.exists_isLabelledClosure_closedLink
  obtain ⟨u', hu', hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply w.closedLink fun j =>
    SpatialFramedLink.framingNumber ⟨v.closedLink, u, hu⟩ (e.symm j)
  refine ⟨w.closedLink, _, _, u', hu', w.componentAt, hl, fun q => ?_,
    isPresentedBy_of_isIsotopic hX ⟨e,
      SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨v.closedLink, u, hu⟩)
        (G := ⟨w.closedLink, u', hu'⟩) e ψ k hk
        fun i => (hn _).trans (by rw [e.symm_apply_apply])⟩⟩
  rw [hn, ← he q, e.symm_apply_apply]
  exact hφ (r q)

/-- A manifold presented by a framed braid is presented by its conjugates. -/
private theorem mem_conj (h : X ∈ presented β φ) (g : Canon.BraidGroup n) :
    X ∈ presented (g⁻¹ * β * g) (φ ∘ toPerm g) := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, hw⟩ := ofWord_surjective (g⁻¹ * ofWord v * g)
  rw [← hw]
  exact mem_of_isIsotopicMatching h (BraidWord.isIsotopicMatching_closedLink_conj g hw)

/-- Conjugate braids present the same manifolds, the numbers following the strands. -/
theorem presented_conj (β g : Canon.BraidGroup n) (φ : Fin n → ℤ) :
    presented (g⁻¹ * β * g) (φ ∘ toPerm g) = presented β φ := by
  refine Set.ext fun X => ⟨fun h => ?_, fun h => mem_conj h g⟩
  have h' := mem_conj h g⁻¹
  rwa [map_inv, Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id, show g⁻¹⁻¹ * (g⁻¹ * β * g) * g⁻¹ = β by group] at h'

/-- Conjugation by a pure braid keeps the numbers. -/
theorem presented_conj_of_pure (β : Canon.BraidGroup n) {g : Canon.BraidGroup n}
    (hg : toPerm g = 1) (φ : Fin n → ℤ) : presented (g⁻¹ * β * g) φ = presented β φ := by
  simpa [hg] using presented_conj β g φ

/-- A pure factor moves around the closure. -/
theorem presented_mul_comm (a : Canon.BraidGroup n) {b : Canon.BraidGroup n} (hb : toPerm b = 1)
    (φ : Fin n → ℤ) : presented (a * b) φ = presented (b * a) φ := by
  simpa [mul_assoc] using presented_conj_of_pure (b * a) hb φ

/-- Stabilised braids present the same manifolds, the new strand framed as the last one. -/
theorem presented_stabilization (β : Canon.BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ) (o : Bool) :
    presented (stabilization n.succ_pos β o) (Fin.snoc φ (φ (Fin.last n))) = presented β φ := by
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  obtain ⟨w, hw⟩ := ofWord_surjective (stabilization n.succ_pos (ofWord v) o)
  have hm := BraidWord.isIsotopicMatching_closedLink_stabilization v n.succ_pos o w hw
  rw [← hw]
  refine Set.ext fun X => ⟨fun h => ?_, fun h => ?_⟩
  · have := mem_of_isIsotopicMatching h hm
    rwa [show (Fin.snoc φ (φ (Fin.last n)) : Fin (n + 2) → ℤ) ∘ Fin.castSucc = φ from
      Fin.snoc_comp_castSucc] at this
  · convert mem_of_isIsotopicMatching h (r := Fin.lastCases (Fin.last n) id) ?_ using 1
    · congr 1
      funext q
      induction q using Fin.lastCases <;> simp
    · obtain ⟨e, ψ, k, hk, he⟩ := hm.symm
      refine ⟨e, ψ, k, hk, fun q => ?_⟩
      induction q using Fin.lastCases with
      | cast p => simpa using he p
      | last =>
        rw [Function.comp_apply, Fin.lastCases_last, he, Function.comp_apply,
          ← w.componentAt_toPerm (Fin.last n).castSucc, hw,
          (toPerm_stabilization_apply (ofWord v) o).1]

variable {L L' : Link}
  {ν v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hν : ∀ i, IsFraming (L.curve i) (ν i)} {hv : ∀ i, IsFraming (L.curve i) (v i)}
  {f : Fin n → Fin L.numComponents}
  {ν' v' : Fin L'.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
  {hν' : ∀ i, IsFraming (L'.curve i) (ν' i)} {hv' : ∀ i, IsFraming (L'.curve i) (v' i)}
  {f' : Fin m → Fin L'.numComponents}

/-- Every closure of a braid with the right numbers presents what the braid presents. -/
theorem isPresentedBy_of_mem (h : X ∈ presented β φ) (hl : β.IsLabelledClosure ⟨L, ν, hν⟩ f)
    (hn : ∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p) :
    X.IsPresentedBy ⟨L, v, hv⟩ := by
  obtain ⟨L₀, ν₀, hν₀, v₀, hv₀, f₀, hc, hφ, hX⟩ := h
  obtain ⟨e, ψ, k, hk, he⟩ := hc.isIsotopicMatching hl
  exact isPresentedBy_of_isIsotopic hX ⟨e,
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L₀, v₀, hv₀⟩)
      (G := ⟨L, v, hv⟩) e ψ k hk fun i => by
        obtain ⟨p, rfl⟩ := hc.surjective i
        rw [he p, hn, hφ]⟩

/-- Kirby equivalent framed links present the same manifolds. -/
theorem isPresentedBy_of_isKirbyEquivalent {F G : SpatialFramedLink} (h : X.IsPresentedBy F)
    (hK : F.IsKirbyEquivalent G) : X.IsPresentedBy G := by
  obtain ⟨N, hN, hNX⟩ := h
  obtain ⟨N', hN'⟩ := G.exists_isSurgeryPresentation
  exact ⟨N', hN', (hK.areOrientedHomeomorphic hN hN').symm.trans hNX⟩

/-- Closures that are Kirby equivalent present the same manifolds. -/
theorem presented_eq_of_isKirbyEquivalent (hl : β.IsLabelledClosure ⟨L, ν, hν⟩ f)
    (hn : ∀ p, SpatialFramedLink.framingNumber ⟨L, v, hv⟩ (f p) = φ p)
    (hl' : β'.IsLabelledClosure ⟨L', ν', hν'⟩ f')
    (hn' : ∀ p, SpatialFramedLink.framingNumber ⟨L', v', hv'⟩ (f' p) = φ' p)
    (hK : SpatialFramedLink.IsKirbyEquivalent ⟨L, v, hv⟩ ⟨L', v', hv'⟩) :
    presented β φ = presented β' φ' :=
  Set.ext fun _ => ⟨fun h => ⟨L', ν', hν', v', hv', f', hl', hn',
      isPresentedBy_of_isKirbyEquivalent (isPresentedBy_of_mem h hl hn) hK⟩,
    fun h => ⟨L, ν, hν, v, hv, f, hl, hn,
      isPresentedBy_of_isKirbyEquivalent (isPresentedBy_of_mem h hl' hn') (.symm _ _ hK)⟩⟩

end Export.ClosureSurgery

end
