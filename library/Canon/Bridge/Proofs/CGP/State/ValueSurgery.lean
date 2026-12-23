/-
Values of surgery presentations of read triples in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.SurgeryReading
import Canon.Bridge.Proofs.CGP.SurgeryValue
import Canon.Bridge.Proofs.CGP.State.ValueReading
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Existence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Diffeomorphism
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.DiffeomorphicAdmissible
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn

/-!
# Values of surgery presentations in the other part of the library

A coloured triple that reads a compatible triple is diffeomorphic by the identity to the one
whose graph is a drawing of the triple.  So a value of the invariant computed from a surgery
presentation of the triple is a value of the invariant of the coloured triple.

## Main results

* `CGP.IsTripleReading.exists_isDiffeomorphic`: the coloured triple of a drawing.
* `CGP.IsTripleReading.isCompatible`: a reading of a compatible triple is compatible.
* `CGP.IsTripleReading.isCGPInvariant`: a value of the triple is one of its readings.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther Y.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A reading is diffeomorphic to the coloured triple with the graph of a drawing. -/
theorem IsTripleReading.exists_isDiffeomorphic (hY : IsTripleReading Y T w) :
    ∃ (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
        (Manifold.Orientation.ofOther Y.manifold.orientation)) (R : P.diagram.Realisation)
      (θ : Canon.singularHomology 1 ↥(R.embedded (weightLabelling P.diagram.colouring)
          P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      P.graph = T ∧
      (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1.image = T.support ∧
      Y.IsDiffeomorphic ⟨Y.manifold, _, (R.embedded (weightLabelling P.diagram.colouring)
        P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩ ∧
      ∀ (γ : C(Circle, ↥(R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
          P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ))
        (γ' : C(Circle, ↥(T.support)ᶜ)), (∀ z, (γ' z : Y.manifold.carrier) = γ z) →
        θ (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w := by
  obtain ⟨P, R, rfl, hc, hω⟩ := hY
  set G := (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty).1
  have himg : Y.graph.image = G.image := by simpa using hc.image_eq
  let j : C(↥G.imageᶜ, ↥Y.graph.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (himg.subset hp)⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(↥Y.graph.imageᶜ, ↥G.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (himg.superset hp)⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨P, R, Y.omega.comp (Canon.singularHomologyMap 1 j), rfl, ?_, ⟨Diffeomorph.refl _ _ _,
    Canon.isOrientationPreserving_id _, hc, f, fun _ => rfl, fun z => ?_⟩, fun γ γ' hγ => ?_⟩
  · rw [R.image_embedded, P.support_graph]
  · show Y.omega (Canon.singularHomologyMap 1 j (Canon.singularHomologyMap 1 f z)) = _
    rw [← Canon.singularHomologyMap_comp, show j.comp f = ContinuousMap.id _ from
      ContinuousMap.ext fun p => Subtype.ext rfl, Canon.singularHomologyMap_id]
  · show Y.omega (Canon.singularHomologyMap 1 j (Canon.loopHomologyClass γ)) = _
    rw [Canon.singularHomologyMap_loopHomologyClass]
    exact hω (j.comp γ) γ' hγ

/-- The graph of a reading covers the triple. -/
theorem IsTripleReading.image_eq (hY : IsTripleReading Y T w) : Y.graph.image = T.support := by
  obtain ⟨P, R, rfl, hc, -⟩ := hY
  have h : Y.graph.image = (R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty).1.image := by simpa using hc.image_eq
  rw [h, R.image_embedded, P.support_graph]

/-- A reading of a compatible triple is compatible. -/
theorem IsTripleReading.isCompatible (hY : IsTripleReading Y T w) (hc : IsCompatible r T w) :
    Y.IsCompatible := by
  obtain ⟨P, R, θ, rfl, hK, hd, hθ⟩ := hY.exists_isDiffeomorphic
  refine Canon.ColouredTriple.IsCompatible.of_isDiffeomorphic ?_ hd.symm
  obtain ⟨θ', -, hθ', hY'⟩ := exists_compatible_colouredTriple (X₀ := Y.manifold)
    (e := Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞)
    (by rw [Manifold.Orientation.toOther_ofOther]; exact Canon.isOrientationPreserving_id _)
    P R (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  intro a γ hγ
  let γ' : C(Circle, ↥(P.graph.support)ᶜ) :=
    ⟨fun z => ⟨(γ z).1, fun h => (γ z).2 (hK.superset h)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  show Canon.UnrolledWeightModule.weightDegree (θ (Canon.loopHomologyClass γ)) _
  rw [(hθ γ γ' fun _ => rfl).trans (hθ' γ γ' fun _ => rfl).symm]
  exact hY' a γ hγ

/-- **A value of the invariant from a surgery presentation is a value of a reading.** -/
theorem IsTripleReading.isCGPInvariant (hval : FiguresHaveValues r) (hY : IsTripleReading Y T w)
    {x : ℂ} (hx : IsSurgeryValue r T w x) : Y.IsCGPInvariant x := by
  obtain ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, h, hα, hv, rfl⟩ := hx
  obtain ⟨P, RP, θ, rfl, hK, hd, hθ⟩ := hY.exists_isDiffeomorphic
  set Y' : Canon.ColouredTriple r := ⟨Y.manifold, _, _, θ⟩
  refine Canon.ColouredTriple.IsCGPInvariant.of_isDiffeomorphic hd.symm (hY.isCompatible hc) ?_
  have hY' : Y'.IsCompatible :=
    Canon.ColouredTriple.IsCompatible.of_isDiffeomorphic (hY.isCompatible hc) hd
  have he : Canon.IsOrientationPreserving Y'.manifold.orientation
      (Manifold.Orientation.ofOther Y.manifold.orientation).toOther
      (Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  obtain ⟨R⟩ := Λ.exists_realisation
  have hG := h.1.1.isReadingGraph (R.withoutAnnuli h.1.1.annular_of_mem) P rfl RP (Y := Y')
    (Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) rfl
  set G := h.1.1.readingGraph (R.withoutAnnuli h.1.1.annular_of_mem)
  set F := Λ.annuliLink h.1.1.2.1 fun j => (h.1.1.2.2.1 j).1
  obtain ⟨τ, σ, hτ, hg⟩ := h.1.1.exists_gluing_copy he
  have hR := hG.isReadBy (h := h.1) ((image_id _).trans hK) fun γ γ' hγ => hθ γ γ' hγ
  obtain ⟨D, num, hD⟩ := Canon.SurgeryRibbonDiagram.exists_depicts F G hR.disjoint
  have hP := Canon.SurgeryRibbonDiagram.presents_of_isReadBy hτ hg hR hD
  have hgen : ∀ i (m : ℤ), g (κ i) ≠ QuotientAddGroup.mk (m : ℂ) :=
    h.2.elim (fun hn => hn.2) fun hn i => Fin.elim0 (hn.1 ▸ i)
  have hnum : D.numSurgery = n := (Fin.equiv_iff_eq.1 ⟨num⟩).symm
  have hcomp : D.IsComputable Y' (fun j => g (κ (num.symm j))) := by
    refine ⟨⟨_, hP⟩, ?_⟩
    rcases h.2 with hn | ⟨hn, ρ, hρ⟩
    · exact Or.inl ⟨hnum ▸ hn.1, fun j => hn.2 _⟩
    · obtain ⟨a, ha⟩ := h.1.1.hasProjectiveStrand (R.withoutAnnuli h.1.1.annular_of_mem) hn hρ
      obtain ⟨eL, eE, -, hL, hE, -⟩ := hG.carried
      refine Or.inr ⟨hnum.trans hn, Sum.map eL eE a, ?_⟩
      rcases a with i | i
      · rw [Sum.map_inl, show Y'.graph.strandColour (.inl (eL i)) = _ from hL i]
        exact ha
      · rw [Sum.map_inr, show Y'.graph.strandColour (.inr (eE i)) = _ from hE i]
        exact ha
  let Ω : Fin D.numSurgery → Canon.UnrolledWeightModule r →₀ ℂ :=
    fun j => (kirbyColor r (α (num.symm j))).mapDomain Bridge.toOtherObj
  have hΩ : ∀ j, Canon.UnrolledWeightModule.IsKirbyColour r (g (κ (num.symm j))) (Ω j) := by
    intro j
    let i : Fin n := num.symm j
    show Canon.UnrolledWeightModule.IsKirbyColour r (g (κ i))
      ((kirbyColor r (α i)).mapDomain Bridge.toOtherObj)
    rw [← hα i]
    refine Bridge.isKirbyColour_mapDomain fun k hk => hgen i k ?_
    rw [← hα i, hk]
  obtain ⟨y, hy, hinv⟩ :=
    Canon.exists_isCGPInvariant_of_presents h4 Y' hY' D _ F hP hcomp Ω hΩ
  have hvy : v = y := by
    refine (eq_valueWithLoops_of_isColouredValue hval h.1.1 R _ hv).trans ?_
    refine Eq.trans ?_ (Canon.valueWithLoops_eq_of_depicts D F num G.1 hD Ω y hy.2).2
    refine congrArg (G.valueWithLoops F.toFramedLink) (funext fun i => ?_)
    exact (congrArg (fun k : Fin n => (kirbyColor r (α k)).mapDomain Bridge.toOtherObj)
      (num.symm_apply_apply i)).symm
  rw [h.1.1.normalizedValue_eq, hvy]
  exact hinv

end CGP

end
