import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Reviewed
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosureClass
import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Bridge.Proofs.Kirby.MoveTranslation
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Export.FiniteType.FramedBraidClosure

/-!
# Closures of framed braids in the two parts of the library

A closure of a framed braid is isotopic to a labelled closure of the older part of the library, two framed
braids that present the same manifolds have Kirby equivalent closures, and closures keep under
conjugation by pure braids.

## Main results

* `Export.IsBraidClosureThrough.exists_spatial`
* `Export.kirbyEquivalent_of_presented_eq`
* `Export.IsBraidClosureThrough.conj_of_pure`
-/

noncomputable section

open Function
open scoped Manifold ContDiff
open Metric (sphere)

namespace Export

open ClosureSurgery

variable {n n' m m' : ℕ} {β : Braid.BraidGroup n} {β' : Braid.BraidGroup n'} {φ : Fin n → ℤ}
  {φ' : Fin n' → ℤ} {g : Fin n → Fin m} {g' : Fin n' → Fin m'}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}

/-- The cycles of the permutation of a word and of its braid are the same. -/
theorem sameCycle_strandPerm_iff {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = β) {p q : Fin n} :
    (Braid.strandPerm w).SameCycle p q ↔ (Braid.BraidGroup.toPerm n β).SameCycle p q := by
  rw [Braid.strandPerm_eq_toPerm_inv, hw, Equiv.Perm.sameCycle_inv]

/-- A closure of a framed braid is isotopic to a labelled closure of the older part of the library with the
same numbers and the same names. -/
theorem IsBraidClosureThrough.exists_spatial (h : IsBraidClosureThrough β g L.toLink)
    (hφ : ∀ p, L.framing (g p) = φ p) :
    ∃ (L₁ : Canon.Link) (ν : Fin L₁.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hν : ∀ i, Canon.IsFraming (L₁.curve i) (ν i))
      (v : Fin L₁.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, Canon.IsFraming (L₁.curve i) (v i)) (a : Fin m ≃ Fin L₁.numComponents),
      Canon.BraidGroup.IsLabelledClosure (Bridge.Braid.groupEquiv n β) ⟨L₁, ν, hν⟩ (a ∘ g) ∧
        (∀ p, Canon.SpatialFramedLink.framingNumber ⟨L₁, v, hv⟩ (a (g p)) = φ p) ∧
        L.toLink.IsotopicB (Knot.Link.ofPeriodOne L₁ a).toSphere ∧
        ∀ c, Canon.SpatialFramedLink.framingNumber ⟨L₁, v, hv⟩ (a c) = L.framing c := by
  obtain ⟨w, f, L₀, rfl, hB, hiso, hcyc⟩ := h
  obtain ⟨ν, hν, g₀, hg₀, hl, -⟩ := hB.exists_isLabelledClosure
  obtain ⟨v, hv, hn⟩ :=
    Canon.SpatialFramedLink.exists_framingNumber_eq_apply L₀.toPeriodOne L.framing
  obtain rfl : g₀ = g := funext fun p =>
    (hB.1 p).unique (hg₀ p) ((sameCycle_strandPerm_iff rfl).2 (hcyc p))
  rw [Braid.groupEquiv_mk]
  refine ⟨L₀.toPeriodOne, ν, hν, v, hv, Equiv.refl (Fin m), hl,
    fun p => (hn (g₀ p)).trans (hφ p), ?_, hn⟩
  exact hiso.trans (Knot.Link.IsotopicB.of_eq
    (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm))

/-- Two strands lie on one component exactly when they are on one cycle. -/
theorem IsBraidClosureThrough.apply_eq_iff (h : IsBraidClosureThrough β g L.toLink)
    (p q : Fin n) :
    g p = g q ↔ (Canon.BraidGroup.toPerm (Bridge.Braid.groupEquiv n β)).SameCycle p q := by
  obtain ⟨L₁, ν, hν, v, hv, a, hl, -⟩ := h.exists_spatial (fun _ => rfl)
  exact a.injective.eq_iff.symm.trans (hl.apply_eq_iff p q)

/-- The crossings of two components count twice their linking number in the sphere. -/
theorem IsBraidClosureThrough.crossingCount_eq (h : IsBraidClosureThrough β g L.toLink)
    {i j : Fin m}
    (hij : i ≠ j) :
    Canon.BraidGroup.crossingCount (Bridge.Braid.groupEquiv n β) g s(i, j) =
      2 * L.toLink.sphereLinkingNumber i j := by
  obtain ⟨L₁, ν, hν, v, hv, a, hl, -, hiso, -⟩ := h.exists_spatial (fun _ => rfl)
  rw [← Canon.BraidGroup.crossingCount_comp _ g a.injective, Sym2.map_mk,
    hl.crossingCount_eq (a.injective.ne hij), hiso.sphereLinkingNumber_eq,
    Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne L₁ a hij,
    Canon.SpatialFramedLink.linkingMatrix, dif_neg (a.injective.ne hij)]

/-- Framed braids that present the same manifolds have Kirby equivalent closures. -/
theorem kirbyEquivalent_of_presented_eq (hL : (IsBraidClosureThrough β g L.toLink ∧
                                                 ∀ p, L.framing (g p) = φ p))
    (hL' : (IsBraidClosureThrough β' g' L'.toLink ∧
              ∀ p, L'.framing (g' p) = φ' p))
    (h : presented (Bridge.Braid.groupEquiv n β) φ =
      presented (Bridge.Braid.groupEquiv n' β') φ') :
    Kirby.Equivalent L L' := by
  obtain ⟨L₁, ν₁, hν₁, v₁, hv₁, a, hl₁, hn₁, ht₁, hf₁⟩ := hL.1.exists_spatial hL.2
  obtain ⟨L₂, ν₂, hν₂, v₂, hv₂, b, hl₂, hn₂, ht₂, hf₂⟩ := hL'.1.exists_spatial hL'.2
  have hi₁ : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne ⟨L₁, v₁, hv₁⟩ a).toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink ht₁ hf₁
  have hi₂ : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne ⟨L₂, v₂, hv₂⟩ b).toSphere :=
    Knot.IntFramedLink.isotopicB_of_toLink ht₂ hf₂
  obtain ⟨N, hN⟩ := Canon.SpatialFramedLink.exists_isSurgeryPresentation ⟨L₁, v₁, hv₁⟩
  have hmem : N ∈ presented (Bridge.Braid.groupEquiv n β) φ :=
    ⟨L₁, ν₁, hν₁, v₁, hv₁, a ∘ g, hl₁, hn₁, N, hN, .refl _⟩
  rw [h] at hmem
  obtain ⟨N', hN', hNN'⟩ := isPresentedBy_of_mem (v := v₂) (hv := hv₂) hmem hl₂ hn₂
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsMove)
    (Move := Canon.SpatialFramedLink.IsKirbyMove)
    (fun _ _ hm hF hG => hm.isKirbyEquivalent hF hG) (fun a b hm => hm.eqvGen_isMove a b)
    (x := ⟨m, L⟩) (y := ⟨m', L'⟩) (Kirby.isotopicB_numbering hi₁ (Equiv.refl _))
    (Kirby.isotopicB_numbering hi₂ (Equiv.refl _))).2
      ((hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').1 hNN'.symm)

/-- Conjugating by a pure braid keeps a closure. -/
private theorem IsBraidClosureThrough.conj {x : Braid.BraidGroup n}
    (h : IsBraidClosureThrough β g L.toLink) (hx : x ∈ Braid.PureBraidGroup n) :
    IsBraidClosureThrough (x⁻¹ * β * x) g L.toLink := by
  obtain ⟨w, f, L₀, rfl, hB, hiso, hcyc⟩ := h
  obtain ⟨y, hy⟩ := Braid.BraidGroup.mk_surjective n
    (x⁻¹ * Braid.BraidGroup.mk n (FreeGroup.mk w) * x)
  obtain ⟨w', rfl⟩ : ∃ w', FreeGroup.mk w' = y := ⟨y.toWord, FreeGroup.mk_toWord⟩
  have hx1 : Braid.BraidGroup.toPerm n x = 1 := hx
  have hperm : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w')) =
      Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
    rw [hy, map_mul, map_mul, map_inv, hx1, inv_one, one_mul, mul_one]
  have hiff : ∀ p q, (Braid.strandPerm w').SameCycle p q ↔ (Braid.strandPerm w).SameCycle p q :=
    fun p q => by rw [sameCycle_strandPerm_iff rfl, hperm, sameCycle_strandPerm_iff rfl]
  obtain ⟨L₀', hB'⟩ : ∃ L₀', Braid.IsClosedBraidFrom w' f L₀' :=
    ⟨_, Braid.ClosedBraid.isClosedBraidFrom_closedBraid w' f fun k => by
      simpa only [hiff] using hB.1 k⟩
  have hg : ∀ p, (Braid.strandPerm w).SameCycle (f (g p)) p := fun p =>
    (sameCycle_strandPerm_iff rfl).2 (hcyc p)
  have hw' : Canon.BraidGroup.ofWord w' = (Bridge.Braid.groupEquiv n x)⁻¹ *
      Canon.BraidGroup.ofWord w * Bridge.Braid.groupEquiv n x := by
    rw [← Braid.groupEquiv_mk, ← Braid.groupEquiv_mk, hy, map_mul, map_mul, map_inv]
  have hc := Canon.BraidWord.isIsotopicMatching_closedLink_conj
    (Bridge.Braid.groupEquiv n x) hw'
  rw [Braid.toPerm_groupEquiv, hx1] at hc
  obtain ⟨e, ψ, r, H, he⟩ := (hB.isIsotopicMatching_closedLink g hg).trans
    (hc.trans (hB'.isIsotopicMatching_closedLink g fun p => (hiff _ _).2 (hg p)).symm)
  refine ⟨w', f, L₀', hy, hB', hiso.trans ?_, fun p => ?_⟩
  · have hid : ∀ c, e c = c := fun c => by
      have : g (f c) = c := (hB.1 _).unique (hg _) (Equiv.Perm.SameCycle.refl _ _)
      rw [← this, he]
    refine (Knot.Link.isotopicB_ofPeriodOne (Equiv.refl (Fin m)) ψ r fun c t =>
      (H c t).trans (congrArg (fun i => L₀'.toPeriodOne.curve i _) (hid c))).toSphere.trans ?_
    exact Knot.Link.IsotopicB.of_eq
      (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀'))
  · rw [← hy, hperm]
    exact hcyc p

/-- Conjugation by a pure braid keeps the closures of a braid and the names of their
components. -/
theorem IsBraidClosureThrough.conj_of_pure {x : Braid.BraidGroup n}
    (hx : x ∈ Braid.PureBraidGroup n) :
    IsBraidClosureThrough (x⁻¹ * β * x) g L.toLink ↔ IsBraidClosureThrough β g L.toLink :=
  ⟨fun h => by simpa [mul_assoc] using h.conj (inv_mem hx), fun h => h.conj hx⟩

end Export

end
