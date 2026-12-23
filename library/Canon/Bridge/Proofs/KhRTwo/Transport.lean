/-
Comparisons of complexes carried along relabelled diagrams.
-/
import Canon.Bridge.Proofs.KhRTwo.Over
import Canon.Bridge.Proofs.KhRTwo.RelabelledStates

/-!
# Comparisons along relabelled diagrams

An isomorphism of foam complexes that goes with a relabelling of the records of the mirror images
carries comparisons of the one drawn link to comparisons of the other.

## Main results

* `KhRTwo.IsComparison.transport`: the carried comparison.
-/

noncomputable section

open BarNatan FoamCat GlFoam Set
open Canon.LinkHomology
open Canon (LinkDiagram VirtualTangleDiagram)
open FloerLinks.Window (pieceDot toFun_apply)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink}

/-- A relabelling that keeps the winding colours carries signed dots along. -/
theorem relabelChains_signedDot (M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram)
    {q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram}
    (h : windingColour (mirrorDrawn Y) (M.point q) = windingColour (mirrorDrawn X) q)
    (z : MirrorChains X) : relabelChains ℤ M (signedDot ℤ (mirrorDrawn X) q z) =
      signedDot ℤ (mirrorDrawn Y) (M.point q) (relabelChains ℤ M z) := by
  rw [signedDot, signedDot, h, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
  exact congrArg _ (LinearMap.congr_fun (relabelChains_comp_pointDot (R := ℤ) M
    (mirrorDrawn X).drawing.isPlanar_ofLinkDiagram
    (mirrorDrawn Y).drawing.isPlanar_ofLinkDiagram q) z)

/-- A value on one resolution comes from a part of the chain map. -/
theorem exists_component_ne_zero {d i : ℤ} (F : GradedChainMap 2 X.diagram Y.diagram d)
    (f : Y.diagram.Chain 2 ℤ i →+ MirrorChains Y)
    (r : {r : X.diagram.State // X.diagram.stateDegree r = i})
    (v : StateSpace 2 ℤ (X.diagram.resolution r.1))
    {g : KhovanovGenerator (mirrorDrawn Y).diagram.toUnorientedDiagram}
    (h : f (F.toFun i (LinearMap.single (SymPoly 2 ℤ) (fun s : {r : X.diagram.State //
      X.diagram.stateDegree r = i} => StateSpace 2 ℤ (X.diagram.resolution s.1)) r v)) g ≠ 0) :
    ∃ r', f (LinearMap.single (SymPoly 2 ℤ) (fun s : {r : Y.diagram.State //
      Y.diagram.stateDegree r = i} => StateSpace 2 ℤ (Y.diagram.resolution s.1)) r'
        (F.component r.1 r'.1 v)) g ≠ 0 := by
  classical
  by_contra! h'
  refine h ?_
  obtain ⟨r, rfl⟩ := r
  rw [← Finset.univ_sum_single (F.toFun _ _), map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r' _ => Eq.trans ?_ (h' r')
  rw [GradedChainMap.component, dif_pos r'.2]
  rfl

/-- A chain map keeps what vanishes at `x₁ = x₂ = 0`. -/
theorem toFun_mem_augmentation {d i : ℤ} (F : GradedChainMap 2 X.diagram Y.diagram d)
    {x : X.diagram.Chain 2 ℤ i} (hx : x ∈ DrawnDiagram.augmentationIdeal 2 ℤ •
      (⊤ : Submodule (SymPoly 2 ℤ) (X.diagram.Chain 2 ℤ i))) :
    F.toFun i x ∈ DrawnDiagram.augmentationIdeal 2 ℤ •
      (⊤ : Submodule (SymPoly 2 ℤ) (Y.diagram.Chain 2 ℤ i)) := by
  have := Submodule.mem_map_of_mem (f := F.toFun i) hx
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

variable {φ : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y}

/-- **Comparisons are carried along** isomorphisms of foam complexes that go with a relabelling of
the records. -/
theorem IsComparison.transport (hφ : IsComparison Y φ)
    {F : GradedChainMap 2 X.diagram Y.diagram 0} {G : GradedChainMap 2 Y.diagram X.diagram 0}
    (hGF : ∀ i x, G.toFun i (F.toFun i x) = x) (hFG : ∀ i x, F.toFun i (G.toFun i x) = x)
    (M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram)
    {σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings}
    (hpos : ∀ c, Y.diagram.IsPositive (σ c) ↔ X.diagram.IsPositive c)
    (hat : ∀ c x, IsAt X c x → IsAt Y (σ c) (M.crossing x))
    (hcomp : ∀ r r', (∃ c, (r c : ℕ) ≠ r' (σ c)) → F.component r r' = 0)
    (hcolour : ∀ q, windingColour (mirrorDrawn Y) (M.point q) = windingColour (mirrorDrawn X) q)
    (hdot : ∀ e, X.diagram.IsPlain e → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q, IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) →
      ∃ e', Y.diagram.IsPlain e' ∧ ∃ s' ∈ Ioo (0 : ℝ) 1, IsOver (mirrorDrawn Y) (M.point q)
          (Y.chart (AffineMap.lineMap (Y.diagram.tail e') (Y.diagram.head e') s')) ∧
        ∀ i x, F.toFun i (edgeDot X.diagram e i x) = edgeDot Y.diagram e' i (F.toFun i x)) :
    IsComparison X fun i => (relabelChains ℤ M.inverse).toAddMonoidHom.comp
      ((φ i).comp (F.toFun i).toAddMonoidHom) := by
  have hD := (mirrorDrawn X).drawing.isPlanar_ofLinkDiagram
  have hD' := (mirrorDrawn Y).drawing.isPlanar_ofLinkDiagram
  have hBi : ∀ z, relabelChains ℤ M.inverse (relabelChains ℤ M z) = z :=
    LinearMap.congr_fun (relabelChains_inverse_comp M hD hD')
  have hB : ∀ z, relabelChains ℤ M (relabelChains ℤ M.inverse z) = z :=
    LinearMap.congr_fun (relabelChains_inverse_comp M.inverse hD' hD)
  have hd : ∀ z, khovanovDifferential ℤ _ (relabelChains ℤ M.inverse z) =
      relabelChains ℤ M.inverse (khovanovDifferential ℤ _ z) :=
    LinearMap.congr_fun (khovanovDifferential_comp_relabelChains M.inverse hD' hD)
  have hne : ∀ z (g : KhovanovGenerator (mirrorDrawn X).diagram.toUnorientedDiagram),
      relabelChains ℤ M.inverse z g ≠ 0 → ∃ g', z g' ≠ 0 ∧ g'.state = g.state.image M.crossing ∧
        g'.homologicalDegree = g.homologicalDegree ∧ g'.quantumDegree = g.quantumDegree := by
    intro z g hg
    obtain ⟨g', hs, hh, hq, hv⟩ := exists_relabelled M hD hD' g
    exact ⟨g', fun h => hg ((hv _).1 (by rwa [hB])), hs, hh, hq⟩
  refine ⟨fun i x => ?_, fun i z => ?_, fun i x => ?_, fun i j x hx g hg => ?_,
    fun i r v g hg c x hx => ?_, fun i e he s hs q hq x => ?_⟩
  · show relabelChains ℤ M.inverse (φ i (F.toFun i x)) = 0 ↔ _
    have h0 : ∀ z, relabelChains ℤ M.inverse z = 0 ↔ z = 0 := fun z =>
      ⟨fun h => by rw [← hB z, h, map_zero], fun h => by rw [h, map_zero]⟩
    rw [h0, hφ.apply_eq_zero_iff]
    exact ⟨fun h => by simpa only [hGF] using toFun_mem_augmentation G h, toFun_mem_augmentation F⟩
  · have h₁ : relabelChains ℤ M z ∈ heightChains ℤ _ i ↔ z ∈ heightChains ℤ _ i := by
      refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
      · obtain ⟨g', -, hh, -, hv⟩ := exists_relabelled M hD hD' g
        exact (hv z).1 (h g' fun e => hg (hh.symm.trans e))
      · obtain ⟨g', -, hh, -, hv⟩ := exists_relabelled M.inverse hD' hD g
        exact (hv _).1 (by rw [hBi]; exact h g' fun e => hg (hh.symm.trans e))
    rw [← h₁, ← hφ.mem_range_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨F.toFun i x, (hB _).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨G.toFun i y, ?_⟩
      show relabelChains ℤ M.inverse (φ i (F.toFun i (G.toFun i y))) = z
      rw [hFG, hy, hBi]
  · show khovanovDifferential ℤ _ (relabelChains ℤ M.inverse (φ i (F.toFun i x))) =
      relabelChains ℤ M.inverse (φ (i + 1) (F.toFun (i + 1) _))
    rw [hd, hφ.comm]
    exact congrArg (fun y => relabelChains ℤ M.inverse (φ (i + 1) y))
      (LinearMap.congr_fun (F.comm i (i + 1)) x)
  · obtain ⟨g', hg', -, -, hq⟩ := hne _ g hg
    rw [← hq]
    exact hφ.quantumDegree i j _ (by simpa using F.shifts i j x hx) g' hg'
  · obtain ⟨g', hg', hs, -, -⟩ := hne _ g hg
    obtain ⟨r', hr'⟩ := exists_component_ne_zero F (φ i) r v hg'
    have hσ : ∀ c, (r.1 c : ℕ) = r'.1 (σ c) := by
      by_contra! h
      refine hr' ?_
      rw [hcomp _ _ h, LinearMap.zero_apply, map_zero, map_zero]
      rfl
    have := hφ.state i r' _ g' hr' (σ c) (M.crossing x) (hat c x hx)
    rw [hs, M.crossing.injective.mem_finset_image, ← hσ, hpos] at this
    exact this
  · obtain ⟨e', he', s', hs', ho, hF⟩ := hdot e he s hs q hq
    show relabelChains ℤ M.inverse (φ i (F.toFun i (edgeDot X.diagram e i x))) =
      signedDot ℤ _ q (relabelChains ℤ M.inverse (φ i (F.toFun i x)))
    rw [hF, hφ.dot i e' he' s' hs' _ ho, ← hBi (signedDot ℤ _ q _),
      relabelChains_signedDot M (hcolour q), hB]

end KhRTwo

end
