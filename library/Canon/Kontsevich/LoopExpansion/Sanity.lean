/-
Tests of the Kontsevich integral among open diagrams.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Aarhus.SurgeryPairing
import Canon.Kontsevich.UnknotOpen.Sanity
import Canon.Kontsevich.UnknotOpen
import Canon.Kontsevich.Framed.Sanity
import Canon.Vassiliev.Symbol
import Canon.Jacobi.ChordSpace.Sanity
import Canon.Jacobi.LoopPart.Sanity
import Canon.Lemmas.Jacobi.Parallel.DoubledWheeling
import Canon.Lemmas.Jacobi.Resolution.Bijective
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Kontsevich.Amphicheiral
import Canon.Lemmas.Kontsevich.FramedKnotInvariant
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.SkeinStructure.LoopExpansion.ConnectedSum
import Canon.Lemmas.SkeinStructure.LoopExpansion.LogConnected
import Canon.Lemmas.SkeinStructure.LoopExpansion.MorsePosition
import Canon.Lemmas.ShortProofs.LoopExpansion.Normalisations
import Canon.Lemmas.SkeinStructure.LoopExpansion.TrefoilValues
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.Vassiliev.Universal

/-!
# Tests of the Kontsevich integral among open diagrams

* Defining properties: symmetrization gives back the integrals, which for a Morse knot are formed
  on the knot itself.
* Values: on the unknot the three series are the wheels element, one and zero, also for the circle
  of the horizontal plane, which is not a Morse knot.
* Low degrees: constant term one, and no term of degree one, as the framing is zero.
* Invariance: isotopic knots have the same series.
* Chirality: each degree is a Vassiliev invariant with the symbol of Kontsevich's theorem, and the
  mirror image changes the sign of the odd degrees.
* Examples: on the left trefoil the three series differ from their values on the unknot, and their
  terms of degree two are multiples of the wheel with two spokes, as the one-loop formula asks for
  its Alexander polynomial.
* Normalisations: the two logarithms differ by that of the wheels element.
* Laws: the Wheeling map takes the logarithm to the logarithm for the connected sum; the
  normalised integral, which is the normalised integral of chord diagrams, is multiplicative and
  the logarithm additive under connected sum, and this is a series of connected diagrams.
-/



noncomputable section

namespace Kontsevich

namespace LoopExpansionSanity

open scoped Manifold

open Jacobi GradedCompletion

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- Property. The symmetrization of `openIntegral K` is the invariant of `K` with framing zero. -/
theorem completedSymmetrization_openIntegral :
    completedSymmetrization ℂ (openIntegral K) =
      ofCompletedChordSpace ℂ (framedLinkIntegral ⟨K, 0⟩) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)) _

/-- Property. For a Morse knot it is the final framed integral of the knot itself. -/
theorem completedSymmetrization_openIntegral_of_isMorse (hK : K.IsMorse) :
    completedSymmetrization ℂ (openIntegral K) =
      ofCompletedChordSpace ℂ (finalFramedIntegral K 0) := by
  rw [completedSymmetrization_openIntegral,
    SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse hK]

/-- Property. The symmetrization of `normalizedOpenIntegral K` is the quotient by the unknot. -/
theorem completedSymmetrization_normalizedOpenIntegral :
    completedSymmetrization ℂ (normalizedOpenIntegral K) =
      ofCompletedChordSpace ℂ
        (framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0)) :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)) _

/-- Property. The Wheeling map `χ ∘ ∂_Ω` takes `openLogIntegral K` to the logarithm, for the
product of closed diagrams, of the integral normalised to be one on the unknot. -/
theorem completedWheeling_openLogIntegral :
    completedWheeling ℂ (openLogIntegral K) =
      log (ofCompletedChordSpace ℂ
        (framedLinkIntegral ⟨K, 0⟩ * Ring.inverse (finalFramedIntegral hump 0))) := by
  rw [openLogIntegral, SkeinStructure.LoopExpansion.completedWheeling_log]
  congr 1
  change completedSymmetrization ℂ (wheelingEquiv ℂ ((wheelingEquiv ℂ).symm _)) = _
  rw [LinearEquiv.apply_symm_apply, completedSymmetrization_normalizedOpenIntegral]

/-- Value. The integral begins with the empty diagram. -/
theorem component_zero_symmetrization_openIntegral :
    component _ 0 (completedSymmetrization ℂ (openIntegral K)) = 1 := by
  rw [completedSymmetrization_openIntegral, framedLinkIntegral,
    ChordSpaceSanity.component_zero_ofCompletedChordSpace_finalFramedIntegral]

/-- Value. The framing is zero: there is no term of degree one. -/
theorem component_one_symmetrization_openIntegral :
    component _ 1 (completedSymmetrization ℂ (openIntegral K)) = 0 := by
  rw [completedSymmetrization_openIntegral, framedLinkIntegral,
    ChordSpaceSanity.component_one_ofCompletedChordSpace_finalFramedIntegral]
  simp

/-- Link. On the hump it is the Kontsevich integral of the unknot among open diagrams, hence the
wheels element. -/
theorem openIntegral_hump :
    openIntegral hump = unknotOpenIntegral ∧ openIntegral hump = wheelsElement ℂ := by
  have e : openIntegral hump = unknotOpenIntegral := by
    rw [openIntegral, SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse
      Invariance.isMorse_hump]
    rfl
  exact ⟨e, e.trans UnknotOpenSanity.unknotOpenIntegral_eq_wheelsElement⟩

/-- Non-example. On the hump it is not the unit. -/
theorem openIntegral_hump_ne_one : openIntegral hump ≠ 1 :=
  openIntegral_hump.1 ▸ UnknotOpenSanity.unknotOpenIntegral_ne_one

/-- The final framed integral of the hump is invertible. -/
theorem isUnit_finalFramedIntegral_hump : IsUnit (finalFramedIntegral hump 0) := by
  rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
    (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump),
    ← framedIntegral.toFramed_ringInverse (isUnit_integral hump)]
  exact IsUnit.of_mul_eq_one (framedIntegral.toFramed (integral hump)) <| by
    rw [← framedIntegral.toFramed_mul, Ring.inverse_mul_cancel _ (isUnit_integral hump),
      framedIntegral.toFramed_one]

/-- Value. On the unknot the normalised integral is one. -/
theorem normalizedOpenIntegral_hump : normalizedOpenIntegral hump = 1 :=
  (completedSymmetrization_bijective ℂ).1 <| by
    rw [completedSymmetrization_normalizedOpenIntegral,
      SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump,
      Ring.mul_inverse_cancel _ isUnit_finalFramedIntegral_hump,
      ChordSpaceSanity.ofCompletedChordSpace_one, ChordSpaceSanity.completedSymmetrization_one]

/-- Value. On the unknot the logarithm is zero. -/
theorem openLogIntegral_hump : openLogIntegral hump = 0 :=
  SkeinStructure.LoopExpansion.completedWheeling_injective ℂ <| by
    rw [completedWheeling_openLogIntegral,
      SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump,
      Ring.mul_inverse_cancel _ isUnit_finalFramedIntegral_hump,
      ChordSpaceSanity.ofCompletedChordSpace_one, GradedCompletion.log_one, map_zero]

/-- Value. The normalised integral begins with the empty diagram. -/
theorem component_zero_symmetrization_normalizedOpenIntegral :
    component _ 0 (completedSymmetrization ℂ (normalizedOpenIntegral K)) = 1 := by
  have h : component _ 0 (ofCompletedChordSpace ℂ (finalFramedIntegral hump 0) *
      ofCompletedChordSpace ℂ (Ring.inverse (finalFramedIntegral hump 0))) = 1 := by
    rw [← ChordSpaceSanity.ofCompletedChordSpace_mul,
      Ring.mul_inverse_cancel _ isUnit_finalFramedIntegral_hump,
      ChordSpaceSanity.ofCompletedChordSpace_one, GradedCompletion.component_one, if_pos rfl]
  rw [completedSymmetrization_normalizedOpenIntegral, framedLinkIntegral,
    ChordSpaceSanity.ofCompletedChordSpace_mul]
  simp only [GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    ChordSpaceSanity.component_zero_ofCompletedChordSpace_finalFramedIntegral, one_mul] at h ⊢
  exact h

/-- Property. The logarithm has no term of degree zero, and exponentiating its image under the
Wheeling map, for the product of closed diagrams, gives the normalised integral back. -/
theorem exp_openLogIntegral :
    component _ 0 (completedWheeling ℂ (openLogIntegral K)) = 0 ∧
      exp (completedWheeling ℂ (openLogIntegral K)) =
        completedSymmetrization ℂ (normalizedOpenIntegral K) := by
  rw [completedWheeling_openLogIntegral, ← completedSymmetrization_normalizedOpenIntegral]
  exact ⟨component_zero_log _, exp_log (component_zero_symmetrization_normalizedOpenIntegral K)⟩

/-- Link. In the normalisation that gives the unknot the wheels element the logarithm, read by the
Wheeling map, is that of `openLogIntegral K` plus the logarithm of this element. -/
theorem log_symmetrization_openIntegral :
    log (completedSymmetrization ℂ (openIntegral K)) =
      completedWheeling ℂ (openLogIntegral K) +
        log (completedSymmetrization ℂ (wheelsElement ℂ)) := by
  have hN := component_zero_symmetrization_normalizedOpenIntegral K
  rw [completedSymmetrization_normalizedOpenIntegral] at hN
  rw [← openIntegral_hump.2, completedWheeling_openLogIntegral,
    completedSymmetrization_openIntegral,
    completedSymmetrization_openIntegral_of_isMorse hump Invariance.isMorse_hump,
    ← GradedCompletion.log_mul hN
      (ChordSpaceSanity.component_zero_ofCompletedChordSpace_finalFramedIntegral hump 0)
      (mul_comm _ _),
    ← ChordSpaceSanity.ofCompletedChordSpace_mul, mul_assoc,
    Ring.inverse_mul_cancel _ isUnit_finalFramedIntegral_hump, mul_one]

/-- Property. Isotopic knots, Morse or not, have the same integrals among open diagrams and the
same logarithm. -/
theorem eq_of_isotopic
    {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') :
    openIntegral K = openIntegral K' ∧ normalizedOpenIntegral K = normalizedOpenIntegral K' ∧
      openLogIntegral K = openLogIntegral K' := by
  have m := (framedLinkIntegral.morsePosition ⟨K, 0⟩).2
  have m' := (framedLinkIntegral.morsePosition ⟨K', 0⟩).2
  have e : framedLinkIntegral ⟨K, 0⟩ = framedLinkIntegral ⟨K', 0⟩ :=
    finalFramedIntegral_eq_of_isotopic_of_isMorse m.2 m'.2 (m.1.symm.trans (h.trans m'.1)) 0
  simp only [openLogIntegral, openIntegral, normalizedOpenIntegral, e, and_self]

/-- Value. On the circle of the horizontal plane, which is not a Morse knot, the three series are
still those of the unknot. -/
theorem openIntegral_unknot :
    openIntegral Knot.unknot = wheelsElement ℂ ∧ normalizedOpenIntegral Knot.unknot = 1 ∧
      openLogIntegral Knot.unknot = 0 := by
  obtain ⟨e, e', e''⟩ := eq_of_isotopic Knot.unknot Invariance.unknot_isotopic_hump
  rw [e, e', e'']
  exact ⟨openIntegral_hump.2, normalizedOpenIntegral_hump, openLogIntegral_hump⟩

/-- Property. Every term of the logarithm is a combination of connected open diagrams of its
degree. -/
theorem openLogIntegral_mem_connected (d : ℕ) :
    component _ d (openLogIntegral K) ∈ Submodule.span ℂ {x : OpenSpace ℂ |
      ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧
        x = TangleSpace.of ℂ (fun _ : Unit => SiteKind.asterisk) D} := by
  obtain ⟨K', h, hK'⟩ := Knot.Link.exists_isotopic_isMorse K
  rw [(eq_of_isotopic K h).2.2]
  exact SkeinStructure.LoopExpansion.component_openLogIntegral_mem_connectedSpan hK' d

/-- Law. The logarithm is additive under connected sum of Morse knots. -/
theorem openLogIntegral_add
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse) (hK : K.IsMorse) (h : Knot.IsConnectedSum K₁ K₂ K) :
    openLogIntegral K = openLogIntegral K₁ + openLogIntegral K₂ :=
  SkeinStructure.LoopExpansion.openLogIntegral_add_of_isConnectedSum h₁ h₂ hK h

/-- Link. With the framing zero the term of degree `d` of the symmetrization is the term of the
final Kontsevich integral of the knot, in any position, lifted by deframing. -/
theorem component_symmetrization_openIntegral (d : ℕ) :
    component _ d (completedSymmetrization ℂ (openIntegral K)) =
      ofChordSpace ℂ (ChordDiagram.unframedSection ℂ 1 (finalIntegral K d)) := by
  have m := (framedLinkIntegral.morsePosition ⟨K, 0⟩).2
  rw [completedSymmetrization_openIntegral, ChordSpaceSanity.component_ofCompletedChordSpace,
    framedLinkIntegral, finalFramedIntegral_eq_toFramed_mul,
    show ((⟨K, 0⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).framing 0 : ℂ) / 2 = 0
      by simp, FramedSanity.expTheta_zero, mul_one, FramedSanity.toFramed_apply,
    ← finalIntegral_of_isMorse m.2, ← finalIntegral_eq_of_isotopicB m.1]

/-- Law. The mirror image multiplies the term of degree `d` by `(-1) ^ d`. -/
theorem openIntegral_mirror (d : ℕ) :
    component _ d (openIntegral K.mirror) = (-1 : ℂ) ^ d • component _ d (openIntegral K) := by
  apply (symmetrizationAt_bijective_of_circle (k := ℂ) (s := ()) (κ := fun _ : Unit => SiteKind.asterisk)
    (κ' := fun _ : Unit => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht) (fun t ht => absurd (Subsingleton.elim t ()) ht)).1
  rw [map_smul, ← ChordSpaceSanity.component_completedSymmetrization,
    ← ChordSpaceSanity.component_completedSymmetrization, component_symmetrization_openIntegral,
    component_symmetrization_openIntegral, finalIntegral_mirror_apply, map_smul, map_smul]

/-- Value. The term of degree `d` is a Vassiliev invariant of order at most `d`, and on a singular
knot with chord diagram `D` of order `d`, a positive crossing counting with the sign `+`, its value
is the deframed class of `D`.  In odd degrees this tells the integral from that of the mirror
image. -/
theorem isSymbolAt_symmetrization_openIntegral (d : ℕ)
    (D : {D : ChordDiagram.OnCircles 1 // D.order = d}) :
    Vassiliev.IsSymbolAt
      (fun L => component _ d (completedSymmetrization ℂ (openIntegral L))) D.1
      (ofChordSpace ℂ (ChordDiagram.unframedSection ℂ 1 (ChordDiagram.unframedClass ℂ d D))) := by
  obtain ⟨v, hM, hV, hS, -⟩ := exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hL hL' h => Invariance.finalIntegral_eq_of_isotopic hL hL' h) d
  have hv : v = fun L => finalIntegral L d := by
    funext L
    obtain ⟨L', h, hL'⟩ := L.exists_isotopic_isMorse
    rw [hV.1 L L' h, hM L' hL', finalIntegral_eq_of_isotopicB h]
  rw [hv] at hS
  simp only [component_symmetrization_openIntegral]
  exact Vassiliev.isSymbol_map hS ((ofChordSpace ℂ).toAddMonoidHom.comp
    ((ChordDiagram.unframedSection ℂ 1).toAddMonoidHom.comp
      (ChordDiagram.ReducedSpace.degree ℂ 1 d).subtype.toAddMonoidHom)) D

/-- Link. The normalised integral among open diagrams is the normalised integral of chord
diagrams, for a knot in any position, lifted by deframing and taken to open diagrams. -/
theorem completedSymmetrization_normalizedOpenIntegral_eq :
    completedSymmetrization ℂ (normalizedOpenIntegral K) =
      ofCompletedChordSpace ℂ (framedIntegral.toFramed (normalizedIntegral K)) := by
  have m := (framedLinkIntegral.morsePosition ⟨K, 0⟩).2
  rw [completedSymmetrization_normalizedOpenIntegral, framedLinkIntegral,
    SkeinStructure.LoopExpansion.normalized_eq_toFramed m.2,
    ← finalIntegral_eq_of_isotopicB m.1, ← normalizedIntegral_eq_integral_hump_mul]

/-- Law. The normalised integral, read on a circle, is multiplicative under connected sum. -/
theorem normalizedOpenIntegral_mul
    {K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse) (hK : K.IsMorse) (h : Knot.IsConnectedSum K₁ K₂ K) :
    completedSymmetrization ℂ (normalizedOpenIntegral K) =
      completedSymmetrization ℂ (normalizedOpenIntegral K₁) *
        completedSymmetrization ℂ (normalizedOpenIntegral K₂) := by
  simp only [completedSymmetrization_normalizedOpenIntegral,
    SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse, hK, h₁, h₂,
    SkeinStructure.LoopExpansion.normalized_mul_of_isConnectedSum h₁ h₂ hK h,
    ChordSpaceSanity.ofCompletedChordSpace_mul]

/-- Link. In the normalisation that gives the unknot the wheels element the logarithm among open
diagrams is that of `openLogIntegral K` plus the logarithm of this element. -/
theorem log_wheelingEquiv_symm_openIntegral :
    log ((wheelingEquiv ℂ).symm (openIntegral K)) =
      openLogIntegral K + log (wheelsElement ℂ) := by
  apply SkeinStructure.LoopExpansion.completedWheeling_injective ℂ
  rw [map_add, SkeinStructure.LoopExpansion.completedWheeling_log,
    SkeinStructure.LoopExpansion.completedWheeling_log,
    show completedWheeling ℂ ((wheelingEquiv ℂ).symm (openIntegral K)) =
      completedSymmetrization ℂ (openIntegral K) from
      congrArg (completedSymmetrization ℂ) ((wheelingEquiv ℂ).apply_symm_apply (openIntegral K)),
    log_symmetrization_openIntegral]
  congr 2
  change completedSymmetrization ℂ _ = completedSymmetrization ℂ (wheelingEquiv ℂ _)
  congr 1
  exact GradedCompletion.ext fun d => by
    rw [wheelingEquiv, LinearEquiv.ofBijective_apply, component_mapL,
      wheelingMap_component_wheelsElement]

/-- Non-example. In the normalisation that gives the unknot the wheels element the logarithm
among open diagrams is not additive under connected sum: on a sum of unknots it would be twice
itself, while it is the logarithm of the wheels element, which is not zero. -/
theorem log_wheelingEquiv_symm_openIntegral_not_additive :
    ¬ ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₁.IsMorse → K₂.IsMorse → K.IsMorse → Knot.IsConnectedSum K₁ K₂ K →
        log ((wheelingEquiv ℂ).symm (openIntegral K)) =
          log ((wheelingEquiv ℂ).symm (openIntegral K₁)) +
            log ((wheelingEquiv ℂ).symm (openIntegral K₂)) := by
  intro h
  obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum hump hump
  obtain ⟨K', hK', hM⟩ := Knot.Link.exists_isotopic_isMorse K
  obtain ⟨k₁, k₂, k, h₁, h₂, hk, hs⟩ := hK
  have hS : Knot.IsConnectedSum hump hump K' := ⟨k₁, k₂, k, h₁, h₂, hk.trans hK', hs⟩
  have e := h hump hump K' Invariance.isMorse_hump Invariance.isMorse_hump hM hS
  simp only [log_wheelingEquiv_symm_openIntegral,
    openLogIntegral_add K' Invariance.isMorse_hump Invariance.isMorse_hump hM hS,
    openLogIntegral_hump, zero_add] at e
  apply openIntegral_hump_ne_one
  rw [openIntegral_hump.2, ← exp_log (WheelingSanity.component_zero_wheelsElement ℂ),
    left_eq_add.mp e, exp_zero]

/-- **The normalisations differ in one loop alone**: all other loop parts of the logarithm in the
normalisation of Ohtsuki's (24) are those of `openLogIntegral`, as (26) needs. -/
theorem loopPart_log_wheelingEquiv_symm_openIntegral {n : ℕ} (hn : n ≠ 1) :
    loopPart ℂ n (log ((wheelingEquiv ℂ).symm (openIntegral K))) =
      loopPart ℂ n (openLogIntegral K) := by
  rw [log_wheelingEquiv_symm_openIntegral, map_add,
    ShortProofs.LoopExpansion.loopPart_log_wheelsElement, if_neg hn, add_zero]

/-- **The part with one loop in Ohtsuki's (24)**: his left side is the logarithm of the
normalised integral, which the Alexander polynomial gives, plus that of the wheels element. -/
theorem loopPart_one_log_wheelingEquiv_symm_openIntegral (hK : K.IsMorse) :
    loopPart ℂ 1 (log ((wheelingEquiv ℂ).symm (openIntegral K))) =
      loopPart ℂ 1 (log (normalizedOpenIntegral K)) + log (wheelsElement ℂ) := by
  rw [log_wheelingEquiv_symm_openIntegral, map_add,
    ShortProofs.LoopExpansion.loopPart_log_wheelsElement, if_pos rfl,
    ShortProofs.LoopExpansion.loopPart_one_openLogIntegral hK]

/-- Link. Read among open diagrams that may have vertexless components it is the series
`Aarhus.knotOpenIntegral` of the rational surgery formula. -/
theorem openIntegral_eq_knotOpenIntegral :
    GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
        (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) (openIntegral K) =
      Aarhus.knotOpenIntegral K :=
  rfl

/-- Example. The left trefoil has another integral among open diagrams than the unknot. -/
theorem openIntegral_leftTrefoil_ne_hump :
    openIntegral Knot.leftTrefoil ≠ openIntegral hump := by
  intro h
  have h2 := congrArg (component _ 2) (congrArg (completedSymmetrization ℂ) h)
  rw [completedSymmetrization_openIntegral_of_isMorse _ Knot.isMorse_leftTrefoil,
    completedSymmetrization_openIntegral_of_isMorse _ Invariance.isMorse_hump,
    ChordSpaceSanity.component_ofCompletedChordSpace,
    ChordSpaceSanity.component_ofCompletedChordSpace] at h2
  have h3 := congrArg (ChordDiagram.Space.toReduced ℂ 1) (ofChordSpace_injective ℂ h2)
  rw [← ChordDiagram.Space.Completed.toReduced_apply,
    ← ChordDiagram.Space.Completed.toReduced_apply] at h3
  have e : ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsMorse → ChordDiagram.Space.Completed.toReduced ℂ 1 (finalFramedIntegral L 0) =
        finalIntegral L := fun L hL => by
    rw [finalFramedIntegral_eq_toFramed_mul, Pi.zero_apply, Int.cast_zero, zero_div,
      FramedSanity.expTheta_zero, mul_one, FramedSanity.toReduced_toFramed, finalIntegral, finalIntegral.extend, if_pos hL]
  rw [e _ Knot.isMorse_leftTrefoil, e _ Invariance.isMorse_hump,
    finalIntegral_leftTrefoil_apply_two_eq_add, add_eq_left] at h3
  exact ChordDiagram.ReducedSpace.of_cross_ne_zero ℂ (by decide) h3

/-- Example. On the left trefoil the normalised integral is not one. -/
theorem normalizedOpenIntegral_leftTrefoil_ne_one :
    normalizedOpenIntegral Knot.leftTrefoil ≠ 1 := by
  intro h
  apply openIntegral_leftTrefoil_ne_hump
  rw [← normalizedOpenIntegral_hump] at h
  have e := symmetrizationInverse.injective h
  rw [SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Knot.isMorse_leftTrefoil,
    SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump] at e
  have e2 := congrArg (fun x => x * ofCompletedChordSpace ℂ (finalFramedIntegral hump 0)) e
  simp only [← ChordSpaceSanity.ofCompletedChordSpace_mul, mul_assoc,
    Ring.inverse_mul_cancel _ isUnit_finalFramedIntegral_hump, mul_one] at e2
  rw [openIntegral, openIntegral,
    SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Knot.isMorse_leftTrefoil,
    SkeinStructure.LoopExpansion.framedLinkIntegral_mk_of_isMorse Invariance.isMorse_hump, e2]

/-- Example. On the left trefoil the logarithm is not zero. -/
theorem openLogIntegral_leftTrefoil_ne_zero : openLogIntegral Knot.leftTrefoil ≠ 0 := by
  intro h
  apply normalizedOpenIntegral_leftTrefoil_ne_one
  refine (completedSymmetrization_bijective ℂ).1 ?_
  rw [← (exp_openLogIntegral Knot.leftTrefoil).2, h, map_zero, exp_zero,
    ChordSpaceSanity.completedSymmetrization_one]

/-- Value. The terms of degree two on the left trefoil: `-23/48`, `-1/2` and `-1/2` times the
wheel with two spokes. -/
theorem component_two_leftTrefoil :
    component _ 2 (openIntegral Knot.leftTrefoil) = (-23 / 48 : ℂ) • wheel ℂ 2 ∧
      component _ 2 (normalizedOpenIntegral Knot.leftTrefoil) = (-1 / 2 : ℂ) • wheel ℂ 2 ∧
      component _ 2 (openLogIntegral Knot.leftTrefoil) = (-1 / 2 : ℂ) • wheel ℂ 2 :=
  ⟨SkeinStructure.LoopExpansion.component_two_openIntegral_leftTrefoil,
    SkeinStructure.LoopExpansion.component_two_normalizedOpenIntegral_leftTrefoil,
    SkeinStructure.LoopExpansion.component_two_openLogIntegral_leftTrefoil⟩

end LoopExpansionSanity

end Kontsevich

end
