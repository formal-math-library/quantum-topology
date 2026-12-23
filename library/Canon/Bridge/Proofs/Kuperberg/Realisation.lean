/-
The Kuperberg invariant read from a Heegaard code.
-/
import Canon.Bridge.Proofs.Kuperberg.NodeOfCircles
import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Bridge.Proofs.Kuperberg.SmoothCopy
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Node
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.NodeInvariant

/-!
# The Kuperberg invariant of a Heegaard code

The smooth copy of the surface of a Heegaard code is the middle surface of a node, whose manifold
is homeomorphic to the given one.  At a crossing the straightening of space decides whether the
homeomorphism preserves orientation, so all charts at the crossings have one sign, and with the
surface oriented accordingly the contraction of the code, divided by the power of the dimension,
is an invariant in the sense of the other part of the library.

## Main results

* `Manifold3.SmoothCopy.isTopologicallyOrientationPreserving`: the sign of one chart decides;
* `Manifold3.IsHeegaardCode.isKuperbergInvariant`.
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Manifold3

universe u v

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace SmoothCopy

variable {T : Canon.ClosedOrientedManifold 3} {g n : ℕ} {H₁ H₂ : Set T.carrier}
  {α β : Fin g → Circle → T.carrier} {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
  {F : Canon.ClosedOrientedManifold 2}

/-- The copy with the surface oriented the other way. -/
def reverse (S : SmoothCopy T H₁ H₂ α β lower upper ε F) :
    SmoothCopy T H₁ H₂ α β lower upper ε F.reverse :=
  { S with }

variable (S : SmoothCopy T H₁ H₂ α β lower upper ε F)

/-- A homeomorphism of a node to the space of a code, matching surfaces and sides, carries the
orientation to `o'` if the differential of a chart at a crossing followed by `r` is positive and
the straightening of space preceded by `R` is positive for `o'`. -/
theorem isTopologicallyOrientationPreserving [ConnectedSpace T.carrier]
    {M : Canon.ClosedOrientedManifold 3} {N : Canon.SplittingNode M}
    {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier} {Ψ : M.carrier ≃ₜ T.carrier}
    (hφ : Canon.IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = S.incl q)
    (hU : Ψ '' closure N.middle.lowSide = H₁) (hV : Ψ '' N.middle.lowSideᶜ = H₂)
    (x : Fin n) (r : E2 ≃L[ℝ] E2) (R : E3 ≃L[ℝ] E3)
    (hR : ∀ v, Canon.planeLineSplit (R v) = (r.symm (Canon.planeLineSplit v).1, v 2))
    {o' : Canon.ManifoldOrientation (𝓡 3) T.carrier} {s : _root_.Orientation ℝ E3
      (Fin (finrank ℝ E3))}
    (hRs : Canon.PreservesOrientation R.toLinearEquiv.toLinearMap (Canon.euclideanOrientation 3) s)
    (hs : Canon.PreservesOrientation (Canon.differential (𝓡 3) (𝓡 3) (S.space x) 0).toLinearMap s
      (o'.orient (S.space x 0)))
    (hc : Canon.PreservesOrientation (r.toLinearEquiv.toLinearMap ∘ₗ
        (Canon.differential (𝓡 2) (𝓡 2) (S.chart x)
          (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))).toLinearMap)
      (F.orientation.orient (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)))
      (Canon.euclideanOrientation 2)) :
    Canon.IsTopologicallyOrientationPreserving M.orientation o' Ψ := by
  set p := S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)
  let T' : Canon.ClosedOrientedManifold 3 := { carrier := T.carrier, orientation := o' }
  have : ConnectedSpace T'.carrier := ‹ConnectedSpace T.carrier›
  let c : OpenPartialHomeomorph F.carrier E2 :=
    (S.chart x).trans r.toHomeomorph.toOpenPartialHomeomorph
  have hp : p ∈ c.source := by simpa [c] using S.chart_mem x
  have hc0 : c p = 0 := by
    show r (S.chart x p) = 0
    rw [S.chart_point x, map_zero]
  have hcd : HasMFDerivAt (𝓡 2) (𝓡 2) c p
      (r.toContinuousLinearMap.comp (mfderiv (𝓡 2) (𝓡 2) (S.chart x) p)) :=
    r.toContinuousLinearMap.hasMFDerivAt.comp p
      ((S.chart_smooth x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h0t : (0 : E2) ∈ c.target := hc0 ▸ c.map_source hp
  have hsp : c.symm 0 = p := by rw [← hc0, c.left_inv hp]
  have hcs' : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm 0 := by
    refine c.contMDiffAt_symm_of_bijective_mfderiv h0t (by simp) ?_ ?_ <;> rw [hsp]
    · exact r.toContinuousLinearMap.contMDiff.contMDiffAt.comp p (S.chart_smooth x)
    · rw [hcd.mfderiv]
      exact r.bijective.comp (S.chart_regular x)
  have hopen : IsOpenEmbedding (S.space x) :=
    .of_continuous_injective_isOpenMap (S.space_smooth x).continuous (S.space_injective x)
      (Canon.isOpenMap_of_injective_interior (n := 3)
        (fun v => ⟨OpenPartialHomeomorph.refl _, mem_univ v⟩)
        (fun y => ⟨chartAt E3 y, mem_chart_source E3 y⟩) (S.space_smooth x).continuous
        (S.space_injective x))
  let K : OpenPartialHomeomorph E3 T'.carrier :=
    (R.toHomeomorph.toOpenPartialHomeomorph.trans
      (hopen.toOpenPartialHomeomorph (S.space x))).restrOpen
      ((fun v => (Canon.planeLineSplit v).1) ⁻¹' c.target) (c.open_target.preimage (by fun_prop))
  have hside : ∀ v, (R v) 2 = v 2 := fun v => by
    rw [← Canon.planeLineSplit_snd, hR]
  have hK0 : (0 : E3) ∈ K.source := by simpa [K] using h0t
  refine Canon.SplittingNode.isTopologicallyOrientationPreserving_of_chart (M := T') (ι := S.incl)
    hφ hι hU hV hp hc0 hcd.mdifferentiableAt (hcs'.mdifferentiableAt (by simp)) ?_ K hK0
    (fun v hv hv2 => ?_) (fun v _ h => (hside v).symm.le.trans ((S.space_mem_fst x (R v)).1 h))
    (fun v _ h => ((S.space_mem_snd x (R v)).1 h).trans (hside v).le) ?_
  · rw [Canon.differential, hcd.mfderiv]
    exact hc
  · show S.space x (R v) = S.incl ((S.chart x).symm (r.symm (Canon.planeLineSplit v).1))
    have ht : r.symm (Canon.planeLineSplit v).1 ∈ (S.chart x).target := by
      simpa [c] using hv.2
    rw [← S.space_eq x (R v) ((hside v).trans hv2) (by rw [hR]; exact ht), hR]
  · have hd : HasMFDerivAt (𝓡 3) (𝓡 3) (S.space x ∘ R) 0
        ((mfderiv (𝓡 3) (𝓡 3) (S.space x) (R 0)).comp R.toContinuousLinearMap) :=
      (((S.space_smooth x) (R 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
        R.toContinuousLinearMap.hasMFDerivAt
    refine Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
      (mem_univ _) ((hopen.continuous.comp R.continuous).continuousOn)
      ((hopen.injective.comp R.injective).injOn) hd.mdifferentiableAt ?_
    show Canon.PreservesOrientation (Canon.differential (𝓡 3) (𝓡 3) (S.space x ∘ R) 0).toLinearMap
      (Canon.euclideanOrientation 3) (o'.orient (S.space x (R 0)))
    rw [Canon.differential, hd.mfderiv, map_zero]
    exact hRs.comp hs

/-- If the homeomorphism preserves orientation then every chart at a crossing is positive. -/
theorem chart_positive [ConnectedSpace T.carrier] [ConnectedSpace F.carrier]
    {M : Canon.ClosedOrientedManifold 3} {N : Canon.SplittingNode M}
    {φ : F.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.middle.surface.carrier} {Ψ : M.carrier ≃ₜ T.carrier}
    (hφ : Canon.IsOrientationPreserving F.orientation N.middle.surface.orientation φ)
    (hι : ∀ q, Ψ (N.middle.collar (φ q, 0)) = S.incl q)
    (hU : Ψ '' closure N.middle.lowSide = H₁) (hV : Ψ '' N.middle.lowSideᶜ = H₂) (x : Fin n) :
    (Canon.IsTopologicallyOrientationPreserving M.orientation T.orientation Ψ →
      Canon.PreservesOrientation (Canon.differential (𝓡 2) (𝓡 2) (S.chart x)
          (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))).toLinearMap
        (F.orientation.orient (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)))
        (Canon.euclideanOrientation 2)) ∧
    (Canon.IsTopologicallyOrientationPreserving M.orientation (-T.orientation) Ψ →
      Canon.PreservesOrientation (Canon.differential (𝓡 2) (𝓡 2) (S.chart x)
          (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x))).toLinearMap
        (F.reverse.orientation.orient (S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)))
        (Canon.euclideanOrientation 2)) := by
  have : ConnectedSpace M.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  set p := S.lowerSystem.curve (S.lowerIdx x) (S.lowerTime x)
  set D := (Canon.differential (𝓡 2) (𝓡 2) (S.chart x) p).toLinearMap
  have hspace : Canon.PreservesOrientation
      (Canon.differential (𝓡 3) (𝓡 3) (S.space x) 0).toLinearMap (Canon.euclideanOrientation 3)
      (T.orientation.orient (S.space x 0)) := by
    have h := (Manifold.Orientation.preserves_toOther_iff _ _ (S.space x)).2 (S.space_preserves x) 0
    rw [Manifold.Orientation.toOther_euclidean] at h
    exact h
  have hexcl : Canon.IsTopologicallyOrientationPreserving M.orientation T.orientation Ψ →
      ¬ Canon.IsTopologicallyOrientationPreserving M.orientation (-T.orientation) Ψ :=
    fun h h' => by
      obtain ⟨q⟩ := (inferInstance : Nonempty M.carrier)
      refine ((Canon.isTopologicallyOrientationPreserving_iff_forall_at.1 h).2 q).not_neg_left
        h.1.continuousAt ?_
      simpa using ((Canon.isTopologicallyOrientationPreserving_iff_forall_at.1 h').2 q).neg
  rcases Canon.preservesOrientation_or_neg (A := D) (S.chart_regular x)
      (F.orientation.orient p) (Canon.euclideanOrientation 2) with hpos | hneg
  · have hpres := S.isTopologicallyOrientationPreserving hφ hι hU hV x
      (ContinuousLinearEquiv.refl ℝ E2) (ContinuousLinearEquiv.refl ℝ E3)
      (fun v => Prod.ext rfl rfl) (Canon.preservesOrientation_id _) hspace hpos
    exact ⟨fun _ => hpos, fun h => (hexcl hpres h).elim⟩
  · have hrev : Canon.PreservesOrientation D (F.reverse.orientation.orient p)
        (Canon.euclideanOrientation 2) := by
      have := Canon.preservesOrientation_neg_iff.2 hneg
      rwa [show - -Canon.euclideanOrientation 2 = Canon.euclideanOrientation 2 from
        neg_neg (Canon.euclideanOrientation 2)] at this
    have hR : ∀ v, Canon.planeLineSplit (Canon.flipAt (0 : Fin 3) v) =
        ((Canon.flipAt (0 : Fin 2)).symm (Canon.planeLineSplit v).1, v 2) := fun v => by
      refine Prod.ext ((Canon.flipAt (0 : Fin 2)).injective ?_) ?_
      · rw [(Canon.flipAt (0 : Fin 2)).apply_symm_apply]
        ext i
        fin_cases i <;> simp [Canon.planeLineSplit, Canon.flipAt_apply]
      · simp [Canon.flipAt_apply]
    have hflip3 : Canon.PreservesOrientation (Canon.flipAt (0 : Fin 3)).toLinearEquiv.toLinearMap
        (Canon.euclideanOrientation 3) (-Canon.euclideanOrientation 3) := by
      have := Canon.preservesOrientation_neg_iff.2 (Canon.preservesOrientation_flipAt (0 : Fin 3))
      rwa [show - -Canon.euclideanOrientation 3 = Canon.euclideanOrientation 3 from
        neg_neg (Canon.euclideanOrientation 3)] at this
    have hpres := S.isTopologicallyOrientationPreserving hφ hι hU hV x
      (Canon.flipAt (0 : Fin 2)) (Canon.flipAt (0 : Fin 3)) hR (o' := -T.orientation) hflip3
      (Canon.preservesOrientation_neg_iff.2 hspace)
      (hneg.comp (Canon.preservesOrientation_flipAt (0 : Fin 2)))
    exact ⟨fun h => (hexcl h hpres).elim, fun _ => hrev⟩

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

include S in
/-- The contraction of the code of a smooth copy, divided by the power of the dimension, is a
Kuperberg invariant. -/
theorem isKuperbergInvariant [ConnectedSpace T.carrier] [ConnectedSpace F.carrier]
    (hd : IsHeegaardDiagram g H₁ H₂ α β) :
    Canon.IsKuperbergInvariant k H T (((finrank k H : k) ^ g)⁻¹ *
      Canon.Kuperberg.circleContraction k H (Module.finBasis k H) upper lower
        fun x => decide (ε x = 1)) := by
  have hs := Bridge.isHeegaardSplitting_toOther hd.isHeegaardSplitting
  have hdisc : ∀ {U : Set T.carrier} {γ : Circle → T.carrier},
      (∃ D : Metric.closedBall (0 : ℂ) 1 → T.carrier, IsEmbedding D ∧ range D ⊆ U ∧
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = γ u) →
      ∃ D : C(Metric.closedBall (0 : ℂ) 1, U),
        ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → (D z : T.carrier) = γ u :=
    fun ⟨D, hD, hDU, hDγ⟩ => ⟨⟨fun z => ⟨D z, hDU (mem_range_self z)⟩,
      hD.continuous.subtype_mk _⟩, hDγ⟩
  obtain ⟨M, N, φ, Ψ, hφ, hsM, hU, hV, hι, hlow, hhigh⟩ :=
    S.lowerSystem.exists_node_of_boundingCircles S.upperSystem S.isEmbedding hs S.range_eq
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDα⟩ := hd.lower_bounds i
        obtain ⟨D', hD'⟩ := hdisc ⟨D, hD, hDU, hDα⟩
        exact ⟨α i, D', hd.lower_isEmbedding i, S.image_lower i, hD'⟩)
      (fun i => by
        obtain ⟨D, hD, hDU, -, hDβ⟩ := hd.upper_bounds i
        obtain ⟨D', hD'⟩ := hdisc ⟨D, hD, hDU, hDβ⟩
        exact ⟨β i, D', hd.upper_isEmbedding i, S.image_upper i, hD'⟩)
  have : ConnectedSpace M.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  rcases Canon.isTopologicallyOrientationPreserving_or_neg_of_homeomorph Ψ with hΨ | hΨ
  · obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph M.orientation T.orientation Ψ hΨ
    exact Canon.Kuperberg.isKuperbergInvariant_of_node ⟨n, upper, lower, _, _, _,
        S.isCrossingCode fun x => (S.chart_positive hφ hι hlow hhigh x).1 hΨ, rfl⟩
      S.isTransverse N φ hφ Φ hΦ hsM hU hV
  · obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph M.orientation (-T.orientation) Ψ hΨ
    let N' : Canon.SplittingNode T := ⟨N.flow.map Φ, N.middle.mapReversing Φ hΦ⟩
    have : ConnectedSpace F.reverse.carrier := ‹ConnectedSpace F.carrier›
    have hlow' : N'.middle.lowSide = Φ '' N.middle.lowSide := by
      change (N.flow.toLinearZeroFlow.map Φ).lowGraph ∪ (Φ ∘ N.middle.collar) '' _ = _
      rw [Canon.LinearZeroFlow.lowGraph_map, Canon.HeegaardFlow.MiddleSurface.lowSide, image_union]
      exact congrArg (Φ '' _ ∪ ·) (image_comp Φ N.middle.collar _)
    have hcl : closure N'.middle.lowSide = Φ '' closure N.middle.lowSide := by
      rw [hlow']
      exact (Φ.toHomeomorph.image_closure _).symm
    have hco : N'.middle.lowSideᶜ = Φ '' N.middle.lowSideᶜ := by
      rw [hlow', image_compl_eq (f := ⇑Φ) Φ.bijective]
    have hint : closure N'.middle.lowSide ∩ N'.middle.lowSideᶜ =
        Φ '' (closure N.middle.lowSide ∩ N.middle.lowSideᶜ) := by
      rw [hcl, hco, image_inter (f := ⇑Φ) Φ.injective]
    refine Canon.Kuperberg.isKuperbergInvariant_of_node (F := F.reverse) (a := S.lowerSystem)
      (b := S.upperSystem) ⟨n, upper, lower, _, _, _,
        S.reverse.isCrossingCode fun x => (S.chart_positive hφ hι hlow hhigh x).2 hΨ, rfl⟩
      S.isTransverse N' φ (Canon.isOrientationPreserving_neg_neg_iff.2 hφ)
      (Diffeomorph.refl (𝓡 3) T.carrier ∞) (Canon.isOrientationPreserving_id _) ?_ ?_ ?_
    · rw [hcl, hco]
      exact hsM.image Φ.toHomeomorph
    · rw [hint, hcl]
      have h := hU.imageHomeomorph Φ.toHomeomorph
      simp only [image_image] at h
      exact h
    · rw [hint, hco]
      have h := hV.imageHomeomorph Φ.toHomeomorph
      simp only [image_image] at h
      exact h

end SmoothCopy

/-- The contraction of a Heegaard code, divided by the power of the dimension, is a Kuperberg
invariant in the sense of the other part of the library. -/
theorem IsHeegaardCode.isKuperbergInvariant {k : Type u} [Field k] {H : Type v} [Ring H]
    [HopfAlgebra k H] [Module.Finite k H] [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]
    (T : Canon.ClosedOrientedManifold 3) [ConnectedSpace T.carrier] {g n : ℕ}
    {H₁ H₂ : Set T.carrier} {α β : Fin g → Circle → T.carrier}
    {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
    (h : IsHeegaardCode (Manifold.Orientation.ofOther T.orientation) H₁ H₂ α β lower upper ε) :
    Canon.IsKuperbergInvariant k H T (((finrank k H : k) ^ g)⁻¹ *
      Canon.Kuperberg.circleContraction k H (Module.finBasis k H) upper lower
        fun x => decide (ε x = 1)) := by
  obtain ⟨F, _, ⟨S⟩⟩ := h.exists_smoothCopy T
  exact S.isKuperbergInvariant h.1

end Manifold3

end
