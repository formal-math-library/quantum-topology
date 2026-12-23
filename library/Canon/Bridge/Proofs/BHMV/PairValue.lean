/-
The invariants of pairs in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.PairLinks
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Skein.Functoriality
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationTransport
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance

/-!
# The invariants of pairs in the two parts of the library

A value of the invariant of Reshetikhin and Turaev of a pair, read from a framed diagram and the
bands of a link, is the value of the invariant of pairs on every framed link given by curves and
vectors with the same class, at the same unit.

## Main results

* `WRT.isPairValue_toOther`: the values read from diagrams are those of the other part of the library.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Metric Canon

namespace WRT

/-- A value of the invariant of a pair is a value of the invariant of pairs on every framed link
with curves and vectors whose thickening is the link. -/
theorem isPairValue_toOther {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {Λ : Skein.FramedLink (𝓡 3) M.carrier} {L : Canon.FramedLink (𝓡 3) M.carrier}
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ)
    {z : ℂ}
    (h : IsPairValue p A M.carrier (Manifold.Orientation.ofOther M.orientation) Λ z) :
    M.IsPairValue p A L z := by
  obtain ⟨P, o, f, c, ⟨k, l, Lk, T, e, g, hfr, hdia, hc, hS, hΛ⟩, rfl⟩ := h
  obtain ⟨hbij, K, D, comp, par, hiso, hproj, hm, he, hfe⟩ := hdia
  -- the tube is moved into space
  obtain ⟨Φ₀, s, hs, S, hΦo, hSeq, hSlk⟩ := T.exists_toSphere_of_isotopicB hiso
  obtain ⟨b, hb⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨b', hb'⟩ := (T.squeeze s hs).exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ := (T.conjOn b).exists_diffeomorph_of_sphereLinkingNumber_eq
    ((T.squeeze s hs).conjOn b') hb hb' fun i => by
      rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn]
      exact (T.corePair_squeeze_isotopicB s hs i).sphereLinkingNumber_eq 0 1
  let Θ := Ξ.trans Φ₀
  have hΘ : ∀ i, ∃ d, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Θ (T i (t, w)) = S.toSphere i (Knot.Tube.discConjIf d (t, w)) := by
    intro i
    refine ⟨xor (b i) (b' i), fun t w hw => ?_⟩
    show Φ₀ (Ξ (T i (t, w))) = _
    have h1 := hΞ i t (Knot.Tube.discConjIf (b i) (t, w)).2
    rw [hSeq]
    cases hbi : b i <;> cases hbi' : b' i <;>
      simp [Knot.Tube.conjOn_apply, hbi, hbi', Knot.Tube.discConjIf, Knot.Tube.discConj] at h1 ⊢ <;>
      exact h1 hw
  have hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      Θ := fun x => by
    show Manifold.Orientation.PreservesAt _ _ (Φ₀ ∘ Ξ) x
    exact Manifold.Orientation.PreservesAt.comp (hΦo (Ξ x)) (hΞo x)
      (Φ₀.mdifferentiable (by simp) _) (Ξ.mdifferentiable (by simp) x)
  -- the surgery on the first tori and a gluing on the same tori
  let T₁ := T.relabel (Fin.castAddEmb l) fun _ => false
  let S₁ := (S.relabel (Fin.castAddEmb l) fun _ => false).toSphere
  have hS₁ : IsSurgeryOnTori (fun i => S₁ i) M.carrier
      (Manifold.Orientation.ofOther M.orientation) (g ∘ Θ.symm) :=
    IsSurgeryOnTori.of_diffeomorph (T := T₁) (T' := S₁) hS Θ hΘo fun i =>
      hΘ (Fin.castAdd l i)
  obtain ⟨N, ψ, σ, gN⟩ := S.isOpenTubeFamily_surgeryTubes.exists_isSurgeryGluing
  have : ConnectedSpace N.carrier := gN.connectedSpace
  have hN : IsSurgeryOnTori (fun i => S₁ i) N.carrier
      (Manifold.Orientation.ofOther N.orientation) ψ := by
    have h := gN.isSurgeryOnTori (Equiv.refl (Fin k))
    convert h using 1
    funext i q
    show Knot.stereoInv _ = Knot.stereoInv
      (S (Fin.castAdd l i) (2 * Real.pi * ((2 * Real.pi)⁻¹ * q.1), q.2))
    rw [mul_inv_cancel_left₀ (by positivity)]
    rfl
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ j : Fin l,
      S.toSphere (Fin.natAdd k j) '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hC : IsCompact C := isCompact_iUnion fun j => S.toSphere.isCompact_image_closedBall _ 1
  have hCT : Disjoint C S₁.closedTube := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, ⟨t', w'⟩, -, he⟩ := mem_iUnion.1 hx'
    have hv : (i : ℕ) = k + j := congrArg (fun x : Fin (k + l) => (x : ℕ))
      (S.toSphere.injective (i := Fin.castAdd l i) (j := Fin.natAdd k j) he).1
    omega
  obtain ⟨Ψ, hΨo, hΨ⟩ := hS₁.exists_diffeomorph_eqOn hN hC hCT
  -- the link is carried to the glued bands
  have hband : ∀ (j : Fin l) (t r : ℝ), |r| ≤ 1 →
      Ψ (g (T (Fin.natAdd k j) (t, (r : ℂ)))) = ψ (S.toSphere (Fin.natAdd k j) (t, (r : ℂ))) := by
    intro j t r hr
    obtain ⟨d, hd⟩ := hΘ (Fin.natAdd k j)
    have h1 := hd t r (by simpa using hr)
    rw [show Knot.Tube.discConjIf d (t, (r : ℂ)) = (t, (r : ℂ)) by
      cases d <;> simp [Knot.Tube.discConjIf, Knot.Tube.discConj]] at h1
    rw [← hΨ _ (mem_iUnion.2 ⟨j, (t, (r : ℂ)), ⟨mem_univ _, by simpa using hr⟩, rfl⟩), ← h1]
    simp
  have hfam := S.isBandFamily_gluedBand gN
  let LN : Canon.FramedLink (𝓡 3) N.carrier := Skein.OtherBridge.bandLink hfam.isBandGerm
  let KN : Skein.FramedLink (𝓡 3) N.carrier := ⟨_, l, _, hfam, rfl⟩
  have himg : (KN : Set N.carrier) = Ψ '' (Λ : Set M.carrier) := by
    rw [hΛ, image_image]
    show Skein.bandSet (S.gluedBand ψ) = _
    ext x
    simp only [Skein.bandSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, t, r, hr, rfl⟩
      refine ⟨_, ⟨j, 2 * Real.pi * t, r, hr, rfl⟩, (hband j _ r hr).trans ?_⟩
      exact congrArg ψ (congrFun Knot.toSphereThree_eq_stereoInv _).symm
    · rintro ⟨_, ⟨j, t, r, hr, rfl⟩, rfl⟩
      refine ⟨j, (2 * Real.pi)⁻¹ * t, r, hr, Eq.trans ?_ (hband j t r hr).symm⟩
      show ψ (toSphereThree (S (Fin.natAdd k j) (2 * Real.pi * ((2 * Real.pi)⁻¹ * t), (r : ℂ)))) = _
      rw [mul_inv_cancel_left₀ (by positivity), Knot.toSphereThree_eq_stereoInv]
      rfl
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) Ψ x) := fun x =>
    ((Ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hiso : (L.map Ψ.contMDiff Ψ.injective himm).IsIsotopic LN := by
    refine Skein.OtherBridge.isIsotopic_of_linkClass_eq N.orientation finrank_euclideanSpace_fin ?_
    rw [Skein.OtherBridge.linkClass_map Ψ.contMDiff Ψ.injective hΨo himm
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hL,
      Skein.OtherBridge.linkClass_eq_germClass
        (Skein.OtherBridge.isGermOf_bandLink hfam.isBandGerm)]
    refine Eq.trans (congrArg _ (Skein.FramedLink.ext
      ((Skein.FramedLink.coe_map Ψ.contMDiff Ψ.injective hΨo Λ).trans himg.symm))) ?_
    exact (Skein.OtherBridge.germClass_eq_of_isBandFamily hfam KN rfl).symm
  -- the values agree
  let eq' : P.Component ≃ Fin (k + l) := Equiv.ofBijective e hbij
  have hval := (S.isPairValue_gluedBand hp hA gN).of_isIsotopic hiso
  rw [pairDiagramValue_eq_threadValue hm hproj eq' he hc
    (g := S.toSpatial.framing) (hg := S.toSpatial.isFraming)
    (fun a => (S.framingNumber_toSpatial _).trans
      ((hSlk _).trans ((hfr _).trans (hfe a).symm))) p A]
  refine hval.of_diffeomorph (φ := Ψ.symm) ?_ ?_
  · exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
      fun x => hΨo.diffeomorph_symm x
  · rw [Canon.FramedLink.support_map, image_image]
    refine (image_congr fun v _ => ?_).trans (image_id _)
    rw [← tangentMap_comp_at v (Ψ.symm.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)]
    rw [show (Ψ.symm : N.carrier → M.carrier) ∘ Ψ = id
      from funext Ψ.symm_apply_apply, tangentMap_id]

end WRT
