/-
Spans of systems of curves with given crossings and signs from the crossing spans of flat links.
-/
import Canon.Bridge.Proofs.Export.TQFT.CurveVectors
import Canon.Bridge.Proofs.Export.TQFT.CollarSides
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLine
import Canon.Surface.ClosedOriented
import Canon.TuraevViro.Admissible

/-!
# Crossing spans of a splitting

The crossing spans of the flat links of the collar of the standard handlebody are carried into
the spans of the vectors of the systems of curves of the Heegaard surface with the same signs and
crossing numbers, so the results on region lines hold for every splitting.

## Main results

* `Export.map_crossingSpan_le`
* `Export.exists_line_curveClass`
* `Export.mem_span_curveClass_of_not_admissible`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Skein.OtherBridge

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F]
  {g : ℕ} {oF : Manifold.Orientation (𝓡 2) F} (s : WRT.HeegaardSplitting oF g)
  {K : Type*} [Field K] {A : Kˣ} {k : ℕ} (P : Knot.Link (𝓡 2) F k)

omit [T2Space F] [CompactSpace F] in
/-- The crossing numbers of a flat link with the diagram of a system of curves. -/
theorem crossingNumbers_linkDiagram (h : ∀ i, ¬ (componentCurve P i).BoundsDisc)
    {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} {n : ℕ}
    {C : Knot.Link (𝓡 2) F n} (hL : L.shadow = C.carrier) :
    crossingNumbers (linkDiagram P h) L =
      fun e => (C.carrier ∩ Set.range (P e)).ncard :=
  funext fun e => by
    show (L.shadow ∩ (componentCurve P e).range).ncard = _
    rw [hL]
    exact congrArg (fun X => (C.carrier ∩ X).ncard) (range_componentCurve P e)

omit [CompactSpace F] in
/-- The image of a crossing span lies in the span of the vectors of the systems of curves with
the signs and the crossing numbers. -/
theorem map_crossingSpan_le
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (Θ : bhmvStateSpace K A [g] →ₗ[K] WRT.BHMVSpace s K A)
    (hΘ : ∀ L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsFlat →
      WRT.skeinOperator s K A (Skein.curveClass oF K A L.shadow)
          (WRT.BHMVSpace.ofLink s K A ∅) =
        Θ (collarVector hc K A (Canon.SkeinModule.mk _ K A L)))
    (h : ∀ i, ¬ (componentCurve P i).BoundsDisc) {σ : BHMVPlanar.Hole [g] → ℤˣ}
    {σ' : C(s.lower, Circle) → ℤˣ}
    (hσσ' : ∀ {n : ℕ} (C : Knot.Link (𝓡 2) F n)
      {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
      (η : Fin L.numComponents ≃ Fin n),
      (∀ i t, (L.curve i t).1 = C (η i) (2 * Real.pi * t)) → collarSigns c L = σ →
        collarSign s C = σ')
    (Q : (Fin k → ℕ) → Prop) :
    (crossingSpan hc K A (linkDiagram P h) σ Q).map Θ ≤
      Submodule.span K {v : WRT.BHMVSpace s K A |
        ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
          (∀ i e a b, C' i a = P e b → LinearIndependent ℝ
            ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) ∧
          collarSign s C' = σ' ∧
          Q (fun e => (C'.carrier ∩ Set.range (P e)).ncard) ∧
          WRT.skeinOperator s K A (Skein.curveClass oF K A C'.carrier)
            (WRT.BHMVSpace.ofLink s K A ∅) = v} := by
  unfold crossingSpan
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨L, ⟨⟨hflat, htr⟩, hσ, hQ⟩, rfl⟩, rfl⟩
  obtain ⟨C, hC, hη⟩ := exists_link_of_flat hflat
  refine ⟨_, C, (isShadowTransverse_componentCurve_iff C P (Equiv.refl _) hη).1 htr,
    hσσ' C (Equiv.refl _) hη hσ,
    crossingNumbers_linkDiagram P h hC.symm ▸ hQ, ?_⟩
  rw [hC]
  exact hΘ L hflat

variable (S : _root_.Surface.ClosedOriented F g) (s' : WRT.HeegaardSplitting S.orientation g)
  (hk : 1 < k)
  (hP : _root_.Surface.IsPantsDecomposition (Set.range fun e => Set.range (P e)))
  (D : Fin k → Set SphereThree)
  (hD : ∀ e, Manifold3.IsProperDisc
    (X := ((s'.upper : Set SphereThree)ᶜ : Set SphereThree)) (Subtype.val ⁻¹' D e))
  (hDH : ∀ e, D e ⊆ (s'.upper : Set SphereThree)ᶜ)
  (hDP : ∀ e, D e ∩ ((s'.lower : Set SphereThree) ∪ s'.upper)ᶜ =
    (fun x => s'.bicollar (x, 0)) '' Set.range (P e))

omit s in
include hk hP hD hDH hDP in
/-- **Systems of curves with given crossing numbers and signs span one line** modulo fewer
crossings, for every splitting. -/
theorem exists_line_curveClass [ConnectedSpace F] (hA : (A : K) ^ 2 + (↑A⁻¹ : K) ^ 2 ≠ 0)
    (m : Fin k → ℕ) (σ : C(s'.lower, Circle) → ℤˣ) :
    ∃ w : WRT.BHMVSpace s' K A, ∀ (n : ℕ) (C : Knot.Link (𝓡 2) F n),
      (∀ i e a b, C i a = P e b → LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) →
      collarSign s' C = σ → (fun e => (C.carrier ∩ Set.range (P e)).ncard) = m →
      WRT.skeinOperator s' K A (Skein.curveClass S.orientation K A C.carrier)
          (WRT.BHMVSpace.ofLink s' K A ∅) ∈
        Submodule.span K {w} ⊔ Submodule.span K {v : WRT.BHMVSpace s' K A |
          ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
            (∀ i e a b, C' i a = P e b → LinearIndependent ℝ
              ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
                mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) ∧
            collarSign s' C' = σ ∧ (fun e => (C'.carrier ∩ Set.range (P e)).ncard) < m ∧
            WRT.skeinOperator s' K A (Skein.curveClass S.orientation K A C'.carrier)
              (WRT.BHMVSpace.ofLink s' K A ∅) = v} := by
  by_cases hex : ∃ (n : ℕ) (C : Knot.Link (𝓡 2) F n), collarSign s' C = σ
  swap
  · exact ⟨0, fun n C _ hσ _ => absurd ⟨n, C, hσ⟩ hex⟩
  obtain ⟨n₀, C₀, rfl⟩ := hex
  obtain ⟨e, c, hc, Θ, hec, hΘ⟩ := exists_collar_curveClass_ofLink s' K A
  obtain ⟨h, hPd⟩ := isPantsDecomposition_linkDiagram S.orientation.toOther P hP
  choose d hd using fun i => exists_isMeridianDisc_of_isProperDisc s' e hec hc (componentCurve P i)
    (D i) (hD i) (hDH i) ((hDP i).trans (by rw [range_componentCurve]))
  obtain ⟨L₀, -, -, η₀, hη₀⟩ := exists_flat_of_link C₀
  obtain ⟨w, hw⟩ := hPd.exists_vector_span_of_one_lt hc hk hd
    (fun h' => hA (neg_eq_zero.1 ((neg_add' _ _).trans h'))) m (collarSigns c L₀)
  refine ⟨Θ w, fun n C hC hσ hm => ?_⟩
  obtain ⟨L, hflat, hsh, η, hη⟩ := exists_flat_of_link C
  have := Submodule.mem_map_of_mem (f := Θ) (hw L
    ⟨hflat, (isShadowTransverse_componentCurve_iff C P η hη).2 hC⟩
    ((collarSign_eq_iff s' e hc hec C C₀ η hη η₀ hη₀).1 hσ)
    ((crossingNumbers_linkDiagram P h hsh).trans hm))
  rw [← hΘ L hflat, hsh, Submodule.map_sup, Submodule.map_span, image_singleton] at this
  exact sup_le_sup le_rfl (map_crossingSpan_le s' P hc Θ hΘ h
    (fun C' _ η' hη' hσ' => (collarSign_eq_iff s' e hc hec C' C₀ η' hη' η₀ hη₀).2 hσ') (· < m)) this

omit s in
include hk hP hD hDH hDP in
/-- **An inadmissible pair of pants reduces the crossing numbers**, for every splitting. -/
theorem mem_span_curveClass_of_not_admissible [ConnectedSpace F] {N : ℕ} (hN : Odd N)
    (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
    (β : Fin k → Circle × ℝ → F) (hβ : ∀ e, Topology.IsOpenEmbedding (β e))
    (hβP : ∀ e t, β e (Circle.exp t, 0) = P e t)
    (hβd : Pairwise fun e e' => Disjoint (Set.range (β e)) (Set.range (β e')))
    {n : ℕ} (C : Knot.Link (𝓡 2) F n)
    (hC : ∀ i e a b, C i a = P e b → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)])
    (hm : ∀ e, Even (C.carrier ∩ Set.range (P e)).ncard ∧
      (C.carrier ∩ Set.range (P e)).ncard ≤ N - 2)
    (q : Fin 3 → Fin k × Bool) (hq : Function.Injective q)
    (hqs : ∀ l, connectedComponentIn P.carrierᶜ (β (q l).1 (1, bif (q l).2 then 1 else -1)) =
      connectedComponentIn P.carrierᶜ (β (q 0).1 (1, bif (q 0).2 then 1 else -1)))
    (hadm : ¬ TuraevViro.Admissible N (C.carrier ∩ Set.range (P (q 0).1)).ncard
      (C.carrier ∩ Set.range (P (q 1).1)).ncard (C.carrier ∩ Set.range (P (q 2).1)).ncard) :
    WRT.skeinOperator s' K A (Skein.curveClass S.orientation K A C.carrier)
        (WRT.BHMVSpace.ofLink s' K A ∅) ∈
      Submodule.span K {v : WRT.BHMVSpace s' K A |
        ∃ (n' : ℕ) (C' : Knot.Link (𝓡 2) F n'),
          (∀ i e a b, C' i a = P e b → LinearIndependent ℝ
            ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C' i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
              mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P e) b (1 : ℝ)]) ∧
          collarSign s' C' = collarSign s' C ∧
          (fun e => (C'.carrier ∩ Set.range (P e)).ncard) <
            (fun e => (C.carrier ∩ Set.range (P e)).ncard) ∧
          WRT.skeinOperator s' K A (Skein.curveClass S.orientation K A C'.carrier)
            (WRT.BHMVSpace.ofLink s' K A ∅) = v} := by
  obtain ⟨e, c, hc, Θ, hec, hΘ⟩ := exists_collar_curveClass_ofLink s' K A
  obtain ⟨h, hPd⟩ := isPantsDecomposition_linkDiagram S.orientation.toOther P hP
  choose d hd using fun i => exists_isMeridianDisc_of_isProperDisc s' e hec hc (componentCurve P i)
    (D i) (hD i) (hDH i) ((hDP i).trans (by rw [range_componentCurve]))
  obtain ⟨L, hflat, hsh, η, hη⟩ := exists_flat_of_link C
  have hnum := crossingNumbers_linkDiagram P h hsh
  obtain ⟨b, hb, hbd⟩ := (linkDiagram P h).exists_bands S.orientation.toOther
  have hsup : (linkDiagram P h).support = P.carrier :=
    iUnion_congr fun i => range_componentCurve P i
  have hcore : ∀ i, (range fun z => β i (z, 0)) = ((linkDiagram P h).component i).range := by
    intro i
    refine Eq.trans ?_ (range_componentCurve P i).symm
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨Complex.arg (z : ℂ), by rw [← hβP, Circle.exp_arg]; exact hz⟩,
      fun ⟨t, ht⟩ => ⟨Circle.exp t, (hβP i t).trans ht⟩⟩
  choose τ hτ using
    fun i => exists_sideRegion_eq_collarSide hb hbd hβ hβd hcore i
  have key := Submodule.mem_map_of_mem (f := Θ)
    (hPd.mem_crossingSpan_of_not_isAdmissibleTriple hc hk hd hN hN3 hA hb hbd
      (L := L) ⟨hflat, (isShadowTransverse_componentCurve_iff C P η hη).2 hC⟩
      (fun i => by rw [hnum]; exact hm i) (q := fun l => ((q l).1, τ (q l).1 (q l).2))
      (fun l l' hl => hq (Prod.ext_iff.2 ⟨(Prod.ext_iff.1 hl).1, by
        have h1 := (Prod.ext_iff.1 hl).1
        have h2 := (Prod.ext_iff.1 hl).2
        simp only at h1 h2
        rw [h1] at h2
        exact (τ _).injective h2⟩))
      (fun l => by
        refine (hτ _ _).trans (Eq.trans ?_ (hτ _ _).symm)
        rw [hsup]
        exact hqs l)
      (fun hadm' => hadm (by
        rw [hnum] at hadm'
        dsimp only at hadm'
        obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, he, hs⟩ := hadm'
        exact ⟨by omega, by omega, by omega, b1, b2, b3, he, by omega⟩)))
  rw [← hΘ L hflat, hsh] at key
  have := map_crossingSpan_le s' P hc Θ hΘ h
    (fun C' _ η' hη' hσ' => (collarSign_eq_iff s' e hc hec C' C η' hη' η hη).2 hσ')
    (· < crossingNumbers (linkDiagram P h) L) key
  rwa [hnum] at this

end Export

end
