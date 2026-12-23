/-
A drawn record of a cable of a knot, and the cable of a code that it is joined to.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.CableRecord
import Canon.Lemmas.Diagram.CableNegative
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Reversal
import Canon.Lemmas.Knot.TubePoints
import Canon.Lemmas.Lasagna.CableBraid.Model.EveryTube
import Canon.Lemmas.Lasagna.GlTwo.Framing.Cable
import Canon.Lemmas.Lasagna.GlTwo.Framing.VerticalNumber
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# Records of the cables of a knot

A diffeomorphism isotopic to the identity carries every cable of a framed knot to the vertical
mirror of a drawn link.  Let a code be a diagram of the mirror image of the knot with writhe minus
the framing.  Then the cable of the code with as many copies as there are strands, some reversed,
and the code of the drawn link are joined by Reidemeister moves.

## Main results

* `Lasagna.exists_record_carried_cable`: the drawn link of a cable.
* `Lasagna.exists_planarChain_of_carried`: the chain from any carried record to the cable of a
  code.
* `Lasagna.exists_planarChain_record_cable`: its chain to the cable of a code.
-/

open scoped Manifold ContDiff Topology
open Metric Filter Set

noncomputable section

namespace Lasagna

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)

/-- A cable of a knot is carried by the end of an isotopy to the vertical mirror of a drawn link,
strand by strand. -/
theorem exists_record_carried_cable (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    ∃ (X : DrawnRecord) (e : Fin X.frame.n ≃ Strand k)
      (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧ (cable T k).IsMappedTo Ξ K' ∧
        IsVerticalMirror K' X.link ∧
        ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t) := by
  obtain ⟨W, hW, hgen, hev⟩ := CableBraid.exists_isModelTube_carried T
  obtain ⟨ε₀, hε₀, hrec⟩ := W.exists_record_cable hgen hW
  obtain ⟨ε₁, hε₁, hpos⟩ := W.exists_width_pos
  obtain ⟨ε, ⟨L', T', Ξ, hΞ, hmod, hT⟩, hεr, hεw⟩ :=
    (hev.and (inter_mem (Ioo_mem_nhdsGT hε₀) (Ioo_mem_nhdsGT hε₁))).exists
  obtain ⟨X, e, hcurve, hmir⟩ := hrec ε hεr T' hmod k (hpos ε hεw)
  refine ⟨X, e.trans (Fintype.equivFin (Strand k)).symm, Ξ, _, hΞ, isMappedTo_cable hT k, hmir,
    fun a t => ?_⟩
  rw [Knot.Link.toSphere_apply, hcurve, CableBraid.Winding.curve_cableParallels, ← hmod.2]
  exact (hT _ _ _ (norm_strandPoint_lt_one _).le).symm

/-- The image of a link under the end of an isotopy is isotopic to it. -/
theorem isotopicB_mapDiffeo {n : ℕ}
    {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.IsotopicB (K.mapDiffeo Ξ) := by
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_family
  have hs : Knot.Link.IsSmoothFamily fun u => K.mapDiffeo (ψ u) := fun i =>
    hψ.comp (contMDiff_fst.prodMk ((K.contMDiff i).comp contMDiff_snd))
  have e0 : K.mapDiffeo (ψ 0) = K := Knot.Link.ext fun i t => h0 _
  have e1 : K.mapDiffeo (ψ 1) = K.mapDiffeo Ξ := Knot.Link.ext fun i t => h1 _
  simpa only [e0, e1] using Knot.Link.isotopic_of_isSmoothFamily hs 0 1

open _root_.Diagram (PD PlaneDiagram) in
/-- **Any record of a carried cable and the cable of a code.**  Let the code `P` be a diagram of
the mirror image of the knot whose writhe is minus the framing, and let a cable of `p` copies and
`q` reversed ones be carried to the vertical mirror of a drawn link, strand by strand.  Then that
has the writhe `w (p - q)²` and its code is joined by moves to the cable of `P` with `p + q`
copies, oriented with `n² n₋ + 2 w p q` negative crossings. -/
theorem exists_planarChain_of_carried {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1)
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} {X : DrawnRecord} (e : Fin X.frame.n ≃ Strand k)
    {Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hΞ : Manifold.IsSmoothlyIsotopicRefl Ξ)
    {K' : SphereLink} (hmap : (cable T k).IsMappedTo Ξ K') (hmir : IsVerticalMirror K' X.link)
    (hcurve : ∀ a t, X.link.mirror.toSphere a t = Ξ (strandCurve T (e a) t)) {n : ℕ}
    (hn : n = k.1 0 + k.2 0) :
    (X.diagram.numNegative : ℤ) - X.diagram.numPositive =
        -(P.writhe o * ((k.1 0 : ℤ) - k.2 0) ^ 2) ∧
    ∃ od : (P.cable fun _ => n).Orientation,
      ((Finset.univ.filter fun c => (P.cable fun _ => n).sign od c = -1).card : ℤ) =
          (n : ℤ) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * (k.1 0) * (k.2 0) ∧
      PD.PlanarChain (⟨X.diagram.toCode.1, X.diagram.toCode.2⟩ : Σ D : PD, D.Orientation)
        ⟨P.cable fun _ => n, od⟩ := by
  classical
  obtain rfl : n = X.frame.n := by
    rw [hn, ← Fintype.card_fin X.frame.n, Fintype.card_congr e, Fintype.card_sigma,
      Fin.sum_univ_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨q, oE, D, comp, par, N, hq, hlk, hoE, hm, hL⟩ :=
    Kirby.ExoticTrace.exists_cable_of_parallels T hP hw X.frame.n
  obtain ⟨L₀, hL₀⟩ := T.exists_constLink q hq
  have hp : Function.Injective fun a => (e a).point := fun a b h =>
    e.injective (Strand.point_injective (Subsingleton.elim _ _) h)
  obtain ⟨L₁, hL₁⟩ := T.exists_constLink _ hp
  let ε : Fin X.frame.n → Bool := fun a => (e a).2.isRight
  have hA : (L₁.reorient ε).mapDiffeo Ξ = X.link.mirror.toSphere :=
    Knot.Link.ext fun a t => by
      rw [hcurve]
      show Ξ (L₁ a (Knot.Link.flip (ε a) t)) = _
      rw [hL₁, strandCurve]
      congr 1
      rw [Subsingleton.elim (e a).1 0]
      rcases h : (e a).2 with x | x <;> simp [ε, h, Strand.direction, Knot.Link.flip]
  have hmirror : ∀ l t, ((L₀.reorient ε).sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
      Knot.sphereMirrorMap (T 0 (bif ε l then -t else t, q l)) := fun l t => by
    show Knot.sphereMirrorMap (L₀ l (Knot.Link.flip (ε l) t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hL₀]
    rfl
  obtain ⟨hiso, hdiag⟩ := hL ε _ hmirror
  have hX : X.link.toSphere.IsotopicB (N.reorient ε).toSphere := by
    have h1 := LinkPoly.MortonCromwell.isotopic_sphereMirror ((isotopicB_mapDiffeo hΞ _).symm.trans
      ((T.isotopic_constLinks hp hq hL₁ hL₀).reorient ε))
    rw [hA, LinkPoly.MortonCromwell.toSphere_mirror,
      LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at h1
    exact h1.trans hiso
  obtain ⟨od, hod⟩ := hm.exists_orientation_reorient ε
  refine ⟨?_, od, ?_, ?_⟩
  · have hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 =
        (fun _ : Fin 1 => -P.writhe o) i := fun i => by
      rw [Subsingleton.elim i 0, hw, neg_neg]
    rw [← GlTwo.framingNumber_eq_of_isVerticalMirror X.frame hmir,
      ← GlTwo.framingNumber_mapped (preserves_of_isotopicRefl hΞ) hmap,
      GlTwo.framingNumber_cable T hf k]
    simp [dotProduct, Matrix.mulVec, Knot.Link.linkingMatrix]
    ring
  · have hDN : D.IsDiagramOf N := by
      have hmirror' : ∀ l t, (L₀.sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
          Knot.sphereMirrorMap (T 0 (bif (fun _ => false) l then -t else t, q l)) := fun l t => by
        show Knot.sphereMirrorMap (L₀ l t : EuclideanSpace ℝ (Fin 4)) = _
        rw [hL₀]
        rfl
      have h := (hL (fun _ => false) _ hmirror').2
      rwa [Knot.Link.reorient_false, PlaneDiagram.reorient_false] at h
    have hε : (Finset.univ.filter fun a => ε a) =
        Finset.univ.map ⟨fun j : Fin (k.2 0) => e.symm ⟨0, Sum.inr j⟩, fun i j h => by
          simpa using e.symm.injective h⟩ := by
      ext a
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨-, ha⟩
        rcases hs : e a with ⟨i, x | x⟩
        · simp only [ε] at ha
          rw [hs] at ha
          exact absurd ha (by simp)
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          exact ⟨x, Finset.mem_univ _, e.symm_apply_eq.2 hs.symm⟩
      · rintro ⟨j, -, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        show (e (e.symm ⟨0, Sum.inr j⟩)).2.isRight = true
        rw [e.apply_symm_apply]
        rfl
    rw [hm.card_negative_reorient_of_linkingNumber hDN (δ := fun _ => false) (l := P.writhe o)
        (fun i j hij => by rw [hlk i j hij, hw, if_pos rfl]) hod,
      P.card_negative_cable_const o _ oE hoE]
    simp only [Bool.false_bne, hε, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Bool.false_eq_true, Finset.filter_false, Finset.card_empty]
    rw [hn]
    push_cast
    ring
  · exact PD.IsDiagramOfSphere.planarChain_of_isotopic hX
      ⟨X.link, Knot.Link.IsotopicB.refl _, X.frame.diagram,
        ⟨X.frame.comp, X.frame.par, X.frame.isMarking⟩, X.frame.isProjectionOf.isDiagramOf⟩
      ⟨N.reorient ε, Knot.Link.IsotopicB.refl _, D.reorient ε,
        ⟨comp, _, hm.reorient ε hod⟩, hdiag⟩

open _root_.Diagram (PD PlaneDiagram) in
/-- **The record and the cable of a code.**  Let the code `P` be a diagram of the mirror image of
the knot whose writhe is minus the framing.  A cable of `p` copies and `q` reversed ones is
carried to the vertical mirror of a drawn link of writhe `w (p - q)²` whose code is joined by
moves to the cable of `P` with `p + q` copies, oriented with `n² n₋ + 2 w p q` negative
crossings. -/
theorem exists_planarChain_record_cable {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o L.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1)
    (k : (Fin 1 → ℕ) × (Fin 1 → ℕ)) {n : ℕ} (hn : n = k.1 0 + k.2 0) :
    ∃ (X : DrawnRecord) (Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K' : SphereLink)
      (od : (P.cable fun _ => n).Orientation),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (cable T k).IsMappedTo Ξ K' ∧ IsVerticalMirror K' X.link ∧
      (X.diagram.numNegative : ℤ) - X.diagram.numPositive =
        -(P.writhe o * ((k.1 0 : ℤ) - k.2 0) ^ 2) ∧
      ((Finset.univ.filter fun c => (P.cable fun _ => n).sign od c = -1).card : ℤ) =
          (n : ℤ) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
            2 * P.writhe o * (k.1 0) * (k.2 0) ∧
      PD.PlanarChain (⟨X.diagram.toCode.1, X.diagram.toCode.2⟩ : Σ D : PD, D.Orientation)
        ⟨P.cable fun _ => n, od⟩ := by
  obtain ⟨X, e, Ξ, K', hΞ, hmap, hmir, hcurve⟩ := exists_record_carried_cable T k
  obtain ⟨hwr, od, hneg, hchain⟩ :=
    exists_planarChain_of_carried T hP hw e hΞ hmap hmir hcurve hn
  exact ⟨X, Ξ, K', od, preserves_of_isotopicRefl hΞ, hmap, hmir, hwr, hneg, hchain⟩

end Lasagna
