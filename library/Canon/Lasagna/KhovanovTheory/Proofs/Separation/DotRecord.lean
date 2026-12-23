/-
Dots on the records of the cables of a knot are injective two above the lowest line.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.CableRecord
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.DotInjective

/-!
# Dots on the records of cables

The drawn link to whose vertical mirror a cable of a framed knot is carried is isotopic, after
the reversed strands are turned back, to mirrored parallels of the knot.  So its code is one of
parallels, and its dots are injective two above the lowest line under the same hypotheses on
dimensions as for the cable of a code of the mirror image.

## Main results

* `Lasagna.exists_parallels_of_carried`: the code of a record as a code of parallels.
* `Lasagna.exists_differential_eq_of_basepointMap_record`: dots on the record are injective.
-/

open scoped Manifold ContDiff
open Metric Module Kirby.ExoticTrace

noncomputable section

namespace Lasagna

open _root_.Diagram (PD PlaneDiagram)

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)
  {P : PD} {o : P.Orientation}

/-- **The record of a cable as a code of parallels.**  With the reversed strands turned back the
drawn link of a cable is that of parallels at the points of the strands; turning them forward
again adds the linking numbers of the pairs of strands of unlike direction. -/
theorem exists_parallels_of_carried (hP : P.IsDiagramOfSphere o L.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1)
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {X : DrawnRecord} (e : Fin X.frame.n ≃ Strand k)
    {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΞ : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hcurve : ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t)) :
    ∃ (oE : X.diagram.toCode.1.Orientation) (D : PlaneDiagram X.frame.n)
      (comp : X.diagram.toCode.1.Dart → Fin X.frame.n) (par : X.diagram.toCode.1.Dart → ℝ)
      (N : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.frame.n),
      Function.Injective (fun a => (e a).point) ∧
      (∀ i j, i ≠ j → N.linkingNumber i j = P.writhe o) ∧
      X.diagram.toCode.1.IsMarking oE D comp par ∧
      (∀ (ε : Fin X.frame.n → Bool)
        (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) X.frame.n),
        (∀ a t, (L' a t : EuclideanSpace ℝ (Fin 4)) =
          Knot.sphereMirrorMap (T 0 (bif ε a then -t else t, (e a).point))) →
        L'.IsotopicB (N.reorient ε).toSphere ∧ (D.reorient ε).IsDiagramOf (N.reorient ε)) ∧
      ((Finset.univ.filter fun c =>
          X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ) =
        (Finset.univ.filter fun c => X.diagram.toCode.1.sign oE c = -1).card +
          2 * P.writhe o * (k.1 0) * (k.2 0) := by
  classical
  have hq : Function.Injective fun a => (e a).point := fun a b h =>
    e.injective (Strand.point_injective (Subsingleton.elim _ _) h)
  obtain ⟨L₁, hL₁⟩ := T.exists_constLink _ hq
  let δ : Fin X.frame.n → Bool := fun a => (e a).2.isRight
  have hA : (L₁.reorient δ).mapDiffeo Ξ = X.link.mirror.toSphere :=
    Knot.Link.ext fun a t => by
      rw [hcurve]
      show Ξ (L₁ a (Knot.Link.flip (δ a) t)) = _
      rw [hL₁, strandCurve]
      congr 1
      rw [Subsingleton.elim (e a).1 0]
      rcases h : (e a).2 with x | x <;> simp [δ, h, Strand.direction, Knot.Link.flip]
  let N := X.link.reorient δ
  have hN : L₁.sphereMirror.IsotopicB N.toSphere := by
    have h1 := LinkPoly.MortonCromwell.isotopic_sphereMirror
      (isotopicB_mapDiffeo hΞ (L₁.reorient δ))
    rw [hA, LinkPoly.MortonCromwell.toSphere_mirror,
      LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at h1
    have h2 := h1.reorient δ
    rw [← Knot.Link.toSphere_reorient] at h2
    have e₁ : (L₁.reorient δ).sphereMirror.reorient δ = L₁.sphereMirror :=
      Knot.Link.reorient_reorient_self L₁.sphereMirror δ
    rwa [e₁] at h2
  have hlk : ∀ i j, i ≠ j → N.linkingNumber i j = P.writhe o := by
    obtain ⟨q', oE', D', comp', par', N', hq', hlk', -, -, hL'⟩ :=
      exists_cable_of_parallels T hP hw X.frame.n
    obtain ⟨L₀, hL₀⟩ := T.exists_constLink q' hq'
    have hiso : N.IsotopicB N' := Knot.Link.isotopic_of_isotopic_toSphere
      (hN.symm.trans ((LinkPoly.MortonCromwell.isotopic_sphereMirror
        (T.isotopic_constLinks hq hq' hL₁ hL₀)).trans
        (hL' (fun _ => false) L₀.sphereMirror fun l t => by
          show Knot.sphereMirrorMap (L₀ l t : EuclideanSpace ℝ (Fin 4)) = _
          rw [hL₀]
          rfl).1))
    intro i j hij
    rw [hiso.linkingNumber_eq, hlk' i j hij, hw]
  obtain ⟨oE, hoE⟩ := X.frame.isMarking.exists_orientation_reorient δ
  have hm := X.frame.isMarking.reorient δ hoE
  have hD : (X.frame.diagram.reorient δ).IsDiagramOf N :=
    X.frame.isProjectionOf.isDiagramOf.reorient δ
  refine ⟨oE, _, _, _, N, hq, hlk, hm, fun ε L' hL' => ⟨?_, hD.reorient ε⟩, ?_⟩
  · have hE : L' = (L₁.reorient ε).sphereMirror := Knot.Link.ext fun a t => Subtype.ext <| by
      show _ = Knot.sphereMirrorMap (L₁ a (Knot.Link.flip (ε a) t) : EuclideanSpace ℝ (Fin 4))
      rw [hL', hL₁]
      rfl
    rw [hE, Knot.Link.toSphere_reorient]
    exact hN.reorient ε
  · have ho : ∀ d, X.diagram.toCode.2.out d = (oE.out d != δ (X.frame.comp d)) := fun d => by
      rw [hoE]
      cases X.diagram.toCode.2.out d <;> cases δ (X.frame.comp d) <;> rfl
    rw [hm.card_negative_reorient_of_linkingNumber hD (δ := fun _ => false) (l := P.writhe o)
      (fun i j hij => by rw [hlk i j hij, if_pos rfl]) ho]
    have hδ : (Finset.univ.filter fun a => δ a) =
        Finset.univ.map ⟨fun j : Fin (k.2 0) => e.symm ⟨0, Sum.inr j⟩, fun i j h => by
          simpa using e.symm.injective h⟩ := by
      ext a
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨-, ha⟩
        rcases hs : e a with ⟨i, x | x⟩
        · simp only [δ] at ha
          rw [hs] at ha
          exact absurd ha (by simp)
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          exact ⟨x, Finset.mem_univ _, e.symm_apply_eq.2 hs.symm⟩
      · rintro ⟨j, -, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        show (e (e.symm ⟨0, Sum.inr j⟩)).2.isRight = true
        rw [e.apply_symm_apply]
        rfl
    have hn : (X.frame.n : ℤ) = (k.1 0 : ℤ) + k.2 0 := by
      have h := Fintype.card_congr e
      simp only [Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_sum] at h
      exact_mod_cast h
    simp only [Bool.false_bne, hδ, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    rw [hn]
    push_cast
    ring

open KhovanovB in
/-- **Dots on the record of a cable are injective two above the lowest line.**  The cable has `r`
copies of one direction and `r + 1` of the other; the dimensions are over the rationals, the
cycle over any field of characteristic zero, and `f` marks one arc on each component. -/
theorem exists_differential_eq_of_basepointMap_record (F : Type*) [Field F] [CharZero F]
    (hP : P.IsDiagramOfSphere o L.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1)
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {X : DrawnRecord} (e : Fin X.frame.n ≃ Strand k)
    {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΞ : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hcurve : ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t)) {r : ℕ}
    (hk : k.1 0 = r ∧ k.2 0 = r + 1 ∨ k.1 0 = r + 1 ∧ k.2 0 = r)
    {a : ℤ}
    (hlow : ∀ j < a, finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 j) = 0)
    (h0 : finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 a) ≤ 1)
    (h1 : finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 (a + 1)) = 0)
    (h2 : finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 (a + 2)) ≤ 2 * r + 1)
    (hsum : ∀ M : ℤ, ∑ j ∈ Finset.Icc (a + 1) M,
      finrank ℚ (homology ℚ X.diagram.toCode.1 X.diagram.toCode.2 0 j) <
        2 * Nat.choose (2 * r + 1) r)
    {ι : Type*} (f : ι → X.diagram.toCode.1.Edge)
    (hf : Function.Surjective fun j => X.diagram.toCode.1.edgeComponent (f j)) {d N : ℤ}
    (hd : d = ((Finset.univ.filter fun c =>
      X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ))
    (hN : N = a + (-((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c =>
        X.diagram.toCode.1.sign X.diagram.toCode.2 c = -1).card : ℤ)))
    {z : EnhancedState X.diagram.toCode.1 → F}
    (hz : z ∈ bracketPiece F X.diagram.toCode.1 d (N + 2))
    (hdz : differential F X.diagram.toCode.1 z = 0)
    (hx : ∀ j, ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) N,
      differential F X.diagram.toCode.1 u = basepointMap F X.diagram.toCode.1 (f j) z) :
    ∃ u ∈ bracketPiece F X.diagram.toCode.1 (d - 1) (N + 2),
      differential F X.diagram.toCode.1 u = z := by
  classical
  obtain ⟨oE, D, comp, par, N', hq, hlk, hm, hL, hneg⟩ :=
    exists_parallels_of_carried T hP hw e hΞ hcurve
  have hn : X.frame.n = 2 * r + 1 := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_sum] at h
    omega
  refine exists_differential_eq_of_basepointMap_parallels F T hn hq hm hlk hL _ ?_ hlow h0 h1 h2
    hsum (fun C => f (Function.surjInv hf C)) (Function.surjInv_eq hf) hd hN hz hdz
    fun C => hx _
  rw [hneg]
  rcases hk with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rw [hp, hq] <;> push_cast <;> ring

end Lasagna
