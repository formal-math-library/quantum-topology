/-
Traces of banded links in the 3-sphere in characteristic five.
-/
import Canon.Lemmas.ComplementaryLemmas.LinkTrace.Cyclotomic
import Canon.Lemmas.ComplementaryLemmas.LinkTrace.QuarterTurn
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Knot.SphereLinkingClass

/-!
# Traces of banded links in the 3-sphere in characteristic five

In characteristic `5`, where a root of `A ^ 2 = -1` is a root of the twentieth cyclotomic
polynomial, the presentations with surgery components have the denominator zero.  So only the
presentations without surgery components count, a banded link in the 3-sphere has exactly one trace
of level `p = 10`, and this trace is a formula in its linking matrix.

## Main statements

* `ComplementaryLemmas.LinkTrace.isColouredLinkTrace_sphere_iff`: the trace of a banded link.
-/

open Diagram Finset LinkPoly Metric Polynomial WRT
open scoped ContDiff Manifold Matrix

namespace ComplementaryLemmas.LinkTrace

/-- Surgery along no solid torus identifies the sphere with the manifold. -/
theorem exists_diffeomorph {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {T : Knot.Tube K}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryAlong T o g) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      ⇑Φ = g ∧ (Manifold.sphereOrientation 3).Preserves o Φ := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have hopen (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : x ∉ T.openTube := fun hx =>
    (Set.mem_iUnion.1 hx).elim fun i _ => i.elim0
  have hclosed (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : x ∉ T.closedTube := fun hx =>
    (Set.mem_iUnion.1 hx).elim fun i _ => i.elim0
  obtain ⟨e₀, he₀⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero (Kirby.attachingMap T)
  have hg : g = e.symm ∘ e₀ := funext fun x =>
    (Homeomorph.eq_symm_apply e).2 (Subtype.ext ((h1 x (hopen x)).trans (he₀ x).symm))
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiffOn_univ.1 (Set.eq_univ_of_forall (s := T.closedTubeᶜ) hclosed ▸ h2))
    (hg ▸ e.symm.bijective.comp e₀.bijective) fun x => by
      obtain ⟨B, hB, -⟩ := h3 x (hclosed x)
      exact (funext hB : ⇑B = _) ▸ B.bijective
  exact ⟨Φ, hΦ, fun x => hΦ ▸ h3 x (hclosed x)⟩

/-- The linking numbers of a matched diagram are those of the link. -/
theorem linking_eq {k : ℕ} {P : PD} {o : P.Orientation}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {lab : P.Component → Fin k}
    (h : IsMatchedDiagram P o L lab) {s t : P.Component} (hst : s ≠ t) :
    P.linking o s t = L.sphereLinkingNumber (lab s) (lab t) := by
  obtain ⟨hlab, K, D, comp, par, hL, hD, hm, hcomp⟩ := h
  rw [hL.sphereLinkingNumber_eq, Knot.Link.sphereLinkingNumber_toSphere]
  exact hm.linking_eq hD (Equiv.ofBijective lab hlab) hcomp hst

variable {F : Type*} [CommRing F] {A : Fˣ} {k : ℕ}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}

/-- The bracket of a presentation without surgery components. -/
theorem traceBracket_eq (hA : A ^ 2 = -1) {TK : Knot.Tube K}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + k)}
    {T : Knot.Tube L.toLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {D : PD}
    {o : D.Orientation} {lab : D.Component → Fin (0 + k)}
    (hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hg : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) (Manifold.sphereOrientation 3) g)
    (hTK : ∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
      g (T (Fin.natAdd 0 j) (s, w)) = TK j (s, w))
    (hlab : IsMatchedDiagram D o L.toLink lab) (r : ℕ) (c : Fin k → ℕ) :
    traceBracket A r D o lab L.framing c = (∏ i, (c i : F)) *
      ((A ^ ((fun i => (c i : ℤ) - 1) ⬝ᵥ K.linkingMatrix
        (fun i => (TK.corePair i).sphereLinkingNumber 0 1) *ᵥ fun i => (c i : ℤ) - 1) : Fˣ) :
          F) := by
  obtain ⟨Φ, rfl, hΦ⟩ := exists_diffeomorph hg
  let E : D.Component ≃ Fin k := (Equiv.ofBijective lab hlab.1).trans (finCongr (zero_add k))
  have hE (s : D.Component) : lab s = Fin.natAdd 0 (E s) := Fin.ext (zero_add _).symm
  refine traceBracket_fin_zero hA r D o lab E hE L.framing c _ fun s t => ?_
  unfold Knot.Link.linkingMatrix framedLinkingMatrix
  rw [Matrix.of_apply, Matrix.of_apply]
  by_cases hst : s = t
  · subst hst
    rw [if_pos rfl, if_pos rfl]
    have h : TK.corePair (E s) = (T.corePair (lab s)).mapDiffeo Φ := Knot.Link.ext fun i t => by
      refine (hTK (E s) t _ ?_).symm.trans (by rw [← hE]; rfl)
      fin_cases i <;> simp
    change (TK.corePair (E s)).sphereLinkingNumber 0 1 = L.framing (lab s)
    rw [h, Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ, hfr]
  · have h : K = (L.toLink.sublink (Fin.natAddEmb 0)).mapDiffeo Φ := Knot.Link.ext fun i t => by
      rw [← TK.core, ← hTK i t 0 (by simp)]
      exact congrArg Φ (T.core _ t)
    rw [if_neg fun h => hst (E.injective h), if_neg hst, linking_eq hlab hst, hE, hE, h,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ, Knot.Link.sphereLinkingNumber_sublink]
    rfl

/-- **The trace of a banded link in the 3-sphere** of level `p = 10` in characteristic `5`, where
`A ^ 2 = -1`. -/
theorem isColouredLinkTrace_sphere_iff [CharP F 5] (hA : A ^ 2 = -1) (TK : Knot.Tube K)
    (c : Fin k → ℕ) (t : F) :
    IsColouredLinkTrace A 5 (Manifold.sphereOrientation 3) TK c t ↔
      t = (∏ i, (c i : F)) * ((A ^ ((fun i => (c i : ℤ) - 1) ⬝ᵥ K.linkingMatrix
        (fun i => (TK.corePair i).sphereLinkingNumber 0 1) *ᵥ fun i => (c i : ℤ) - 1) : Fˣ) :
          F) := by
  constructor
  · rintro ⟨-, -, n, L, T, g, D, o, lab, hfr, hg, hTK, hlab, hden, ht⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [← traceBracket_eq hA hfr hg hTK hlab 5 c, ← ht,
        traceBracket_eq hA hfr hg hTK hlab 5 fun _ => 1]
      simp
    · obtain ⟨s, hs⟩ := hlab.1.2 (Fin.castAdd k ⟨0, hn⟩)
      rw [traceBracket_eq_zero (CharP.cast_eq_zero F 5) hA D o lab L.framing hs,
        isUnit_zero_iff] at hden
      exact (subsingleton_of_zero_eq_one hden).elim _ _
  · rintro rfl
    let e : Fin (0 + k) ↪ Fin k := (finCongr (zero_add k)).toEmbedding
    let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + k) :=
      ⟨K.sublink e, fun i => (TK.corePair (e i)).sphereLinkingNumber 0 1⟩
    let T : Knot.Tube L.toLink := TK.sublink e
    obtain ⟨D, o, lab, K₁, D₁, comp, par, hL, ⟨K₂, hK, hD⟩, hm, hcomp⟩ :=
      PD.exists_numbered_marking L.toLink
    obtain ⟨h, hh⟩ := Kirby.Trace.exists_homeomorph_boundary_of_fin_zero
      (Kirby.attachingMap (T.sublink (Fin.castAddEmb k)))
    have hfr (i) : (T.corePair i).sphereLinkingNumber 0 1 = L.framing i := rfl
    have hg : IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) (Manifold.sphereOrientation 3) id :=
      ⟨h, fun x _ => hh x, contMDiffOn_id, fun x _ => Manifold.Orientation.preservesAt_id _ x⟩
    have hTK (j : Fin k) (s : ℝ) (w : ℂ) (_ : w ∈ closedBall (0 : ℂ) 1) :
        id (T (Fin.natAdd 0 j) (s, w)) = TK j (s, w) := by
      have hj : e (Fin.natAdd 0 j) = j := Fin.ext (zero_add _)
      exact congrArg (fun i => TK i (s, w)) hj
    have hlab : IsMatchedDiagram D o L.toLink lab :=
      ⟨lab.bijective, K₂, D₁, comp, par, hL.trans hK.toSphere, hD, hm, hcomp⟩
    have hden : traceBracket A 5 D o lab L.framing (fun _ => 1) = 1 := by
      rw [traceBracket_eq hA hfr hg hTK hlab]
      simp
    exact ⟨by norm_num, isRoot_cyclotomic hA, 0, L, T, id, D, o, lab, hfr, hg, hTK, hlab,
      hden ▸ isUnit_one, by rw [hden, mul_one, traceBracket_eq hA hfr hg hTK hlab]⟩

end ComplementaryLemmas.LinkTrace
