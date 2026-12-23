/-
Isotopies of the plane agree with their values in Bar-Natan's theory.
-/
import Canon.Bridge.Proofs.BarNatan.ShownStep
import Canon.Bridge.Proofs.KhRTwo.Arcs
import Canon.Bridge.Proofs.KhRTwo.FormalValues
import Canon.Bridge.Proofs.KhRTwo.PlanarDots
import Canon.Bridge.Proofs.KhRTwo.PlanarDrawn
import Canon.Bridge.Proofs.KhRTwo.PlanarTraces
import Canon.Bridge.Proofs.KhRTwo.Transport

/-!
# Isotopies of the plane

The mirror image of an isotopy of the plane relabels the record, and its value in Bar-Natan's theory
is the map of the relabelling.  A comparison at the end of the isotopy is carried back to the start
along the map of the isotopy and the relabelling, and then the two agree.

## Main results

* `KhRTwo.agrees_of_planar`: **the map of an isotopy of the plane agrees with its value.**
-/

noncomputable section

open BarNatan Canon.BarNatan FoamCat GlFoam Set
open Canon (LinkDiagram)
open Canon.LinkHomology
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)
open scoped Manifold

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {X Y : DrawnLink}

/-- A cobordism swept out by a relabelling has the map of the relabelling as value, and keeps the
winding colours. -/
theorem exists_isFormalValue_relabel {E : Knot.LinkCobordism X.link Y.link}
    {M : (mirrorDrawn X).diagram.Relabelling (mirrorDrawn Y).diagram}
    (hM : (mirrorCobordism E).toSlab.IsPlanarIsotopyPiece 0 1 (mirrorDrawn X).drawing
      (mirrorDrawn Y).drawing M) :
    ∃ χ, (mirrorCobordism E).toSlab.IsFormalValue (mirrorDrawn X).drawing (mirrorDrawn Y).drawing
        ((toKobUpToSign ℤ).map χ) ∧ formalChains ℤ χ = relabelChains ℤ M ∧
      ∀ q, windingColour (mirrorDrawn Y) (M.point q) = windingColour (mirrorDrawn X) q := by
  obtain ⟨g, ⟨c₁, c₂, h₁, h₂, h₃⟩, ⟨hD, hD', φ, χ, ψ, hφ, hχ, hψ, rfl⟩, hg⟩ :=
    Knot.MovieStep.isStepValue_of_sweptOut (F := (mirrorRecord X).frame)
      (G := (mirrorRecord Y).frame) (E := mirrorCobordism E)
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab
        (Knot.LinkCobordism.SameFrames.refl _).isotopicB)
      ⟨_, _, identityRelabelling _, .relabel M, identityRelabelling _⟩ _ _
      ⟨fun _ _ => rfl, fun _ => rfl⟩ ⟨fun _ _ => rfl, fun _ => rfl⟩ hM
  refine ⟨_, hg, ?_, fun q => ?_⟩
  · rw [formalChains_comp, formalChains_comp, formalChains_relabel _ hφ, formalChains_relabel _ hχ,
      formalChains_relabel _ hψ, relabelChains_identityRelabelling hD,
      relabelChains_identityRelabelling hD', LinearMap.comp_id, LinearMap.id_comp]
  · have hid : ∀ {D : LinkDiagram} p, (identityRelabelling D).point p = p := fun p => by
      rcases p with p | k <;> rfl
    have h := (h₃ _).trans ((h₂ _).trans (h₁ q))
    rwa [hid, hid] at h

/-- **The map of an isotopy of the plane agrees with its value.** -/
theorem agrees_of_planar {φ : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} (hφ : IsComparison Y φ)
    {E : Knot.LinkCobordism X.link Y.link} {ψ : PlaneIsotopy}
    {σ : Fin X.diagram.numCrossings ≃ Fin Y.diagram.numCrossings}
    {F : GradedChainMap 2 X.diagram Y.diagram 0}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hF : IsTracingMap ψ σ F) (hE : IsTracedBy X Y E Φ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1, Draws X.diagram (Φ t) (H t))
    (h0 : EqOn (H 0) X.chart (diagramSupport X.diagram))
    (h1 : EqOn (H 1) (fun x => Y.chart (ψ.toFun 1 x)) (markedSupport X.diagram)) :
    Agrees E F := by
  obtain ⟨M, hM, hcross, hplain⟩ := exists_relabelling hE hH hdraw h0
  obtain ⟨G, hGF, hFG⟩ := exists_inverse_of_planar hE hdraw h0 hF h1
  obtain ⟨χ, hv, hχ, hcol⟩ := exists_isFormalValue_relabel hM
  refine ⟨_, φ, χ, hφ.transport hGF hFG M hF.2.2.1.2.1 (fun c x => ?_)
    (fun r r' => (hF.2.2.2 r r').1) hcol fun e he s hs q hq => ?_, hφ, hv, 1, 1, one_ne_zero,
    fun i x _ => ?_⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨_, isCrossPoint_of_planar hE hdraw h0 hF h1 hp, (hcross c p hp x hx).trans
      (Y.chart.apply_symm_apply _).symm⟩
  · obtain ⟨t, ht, e', he', t', ht', h, hdot⟩ := exists_edgeDot_of_planar hF he
    have hp : AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) t ∈ plainSupport X.diagram :=
      mem_iUnion₂.2 ⟨e, he, by
        rw [segment_eq_image_lineMap]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩⟩
    refine ⟨e', he', t', ht', ?_, hdot⟩
    rw [← h, ← show H 1 _ = Y.chart (ψ.toFun 1 _) from h1 (.inr hp)]
    obtain ⟨comp, u, hu⟩ := DrawingCode.exists_isTracing X.draws
    exact hplain _ hp q ((isOver_startMark hu he (Ioo_subset_Icc_self ht)).of_samePlace
      ((isOver_startMark hu he (Ioo_subset_Icc_self hs)).samePlace hq))
  · have hB : relabelChains ℤ M (relabelChains ℤ M.inverse (φ i (F.toFun i x))) =
        φ i (F.toFun i x) := LinearMap.congr_fun (relabelChains_inverse_comp M.inverse
      (mirrorDrawn Y).drawing.isPlanar_ofLinkDiagram
      (mirrorDrawn X).drawing.isPlanar_ofLinkDiagram) _
    rw [hχ]
    show (1 : ℤ) • (φ i (F.toFun i x) - ((1 : ℤˣ) : ℤ) • relabelChains ℤ M
      (relabelChains ℤ M.inverse (φ i (F.toFun i x)))) ∈ _
    rw [hB, Units.val_one, one_smul, one_smul, sub_self]
    exact zero_mem _

end KhRTwo

end
