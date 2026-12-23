/-
Proof of the upper bound of Coward and Lackenby on Reidemeister moves.
-/
import Canon.Diagram.MoveBound.Statements
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander
import Canon.Diagram.MoveBound.Proofs.Tower.AmbientHomeomorph
import Canon.Diagram.MoveBound.Proofs.Tower.CanonicalSlopes
import Canon.Diagram.MoveBound.Proofs.Tower.Decomposition
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Bound
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RetreatOrCompressor
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.Assembly
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.HyperbolicPieces
import Canon.Diagram.MoveBound.Proofs.Tower.LinkPicture
import Canon.Diagram.MoveBound.Proofs.Tower.Moves
import Canon.Diagram.MoveBound.Proofs.Tower.PieceGluing
import Canon.Diagram.MoveBound.Proofs.Tower.PieceModel
import Canon.Diagram.MoveBound.Proofs.Tower.Reduction
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandBinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Cut
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Induction
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SeifertFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitBinder
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPieces
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.Meridian
import Canon.Diagram.MoveBound.Proofs.Tower.SplitStep
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.Assembly
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.BoundedTorus
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Alexander
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassSurface
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Entry
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelLadder
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelStep
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.Assembly

/-!
# The bound of Coward and Lackenby on Reidemeister moves

The rows of the tower bound are composed: pictures by polygons, homeomorphisms of space between
them, split links from their parts, and exteriors cut into geometric pieces of bounded depth.

## Main results

* `Diagram.reidemeisterMoves_le_iteratedExp_proved`: the bound.
-/

open Set Reidemeister Canon LowDimensionalTopology LowDimensionalTopology.Tower LowDimensionalTopology.Tower.Exteriors
open LowDimensionalTopology.Tower.Tube
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3 Topology Canon.Chartwise
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy NormalSurfaces.Knottedness
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open scoped Manifold Topology

noncomputable section

namespace Diagram

-- space is charted by itself, as in the statement
attribute [local instance 10000] chartedSpaceSelf

/-- Proof of the upper bound of Coward and Lackenby on Reidemeister moves.

Route: the published proof turns a bound on Pachner moves, strengthened from Mijatović's, into a
bounded homeomorphism and then, by a trick of Alexander, into moves. Here bounded piecewise linear
homeomorphisms are built directly, and no Pachner move is counted. Diagrams become polygons
(`LowDimensionalTopology.Tower.exists_polygon_joinedWithin`) and polygons related by a bounded homeomorphism
of space give moves by slides of triangles (`LowDimensionalTopology.Tower.joinedWithin_of_isPLWithin`), in
place of Alexander's trick. For Hayashi's bound on split links stands a bounded splitting sphere
(`LowDimensionalTopology.Tower.exists_isPLWithin_of_unsplit_parts`), standard by
`LowDimensionalTopology.Tower.isStandardSphere_triangles`. The exterior is a bounded polyhedron
(`LowDimensionalTopology.Tower.Exteriors.exists_exteriors`). For the decomposition of Jaco, Shalen and
Johannson stands a bounded least family of tori (`LowDimensionalTopology.Tower.exists_minimal_tori`,
`LowDimensionalTopology.Tower.exists_geometric_pieces`) with bounded maps between them
(`LowDimensionalTopology.Tower.exists_pieces_homotopic`). For the triangulations of Seifert fibred pieces by
Mijatović stand cuts along bands down to one torus (`LowDimensionalTopology.Tower.exists_seifert_pieces`,
`LowDimensionalTopology.Tower.exists_matched_bands`), where a toral piece with one torus, the exterior of a
torus knot, is split into a solid torus and a cable space
(`LowDimensionalTopology.Tower.exists_matched_splits`) and a solid torus is filled along a meridian disc
(`LowDimensionalTopology.Tower.exists_pieces_solid_torus`). For his triangulations of the simple pieces,
with Haken's hierarchies and the fibre hypothesis that they need, stand maps of a hyperbolic piece
and its image to one model (`LowDimensionalTopology.Tower.exists_hyperbolicModel`) and an effective theorem
of Waldhausen along one hierarchy of the model (`LowDimensionalTopology.Tower.exists_pieces_of_waldhausen`,
`LowDimensionalTopology.Tower.exists_ladders_of_level`, `LowDimensionalTopology.Tower.exists_level_step`). Surfaces are
pulled back by maps instead of being matched up to isotopy, so the first one may be a fibre and
neither the surfaces of Culler and Shalen nor the bigons of Hass and Scott are needed. For the
bounds of Haken, Matveev and Mijatović on normal surfaces with a given boundary stands a bounded
disc beside a surface that compresses (`LowDimensionalTopology.Tower.exists_bounded_side_disc`). The count of
diagrams by Tutte and Welsh and the bound of Hass and Lagarias for the unknot are not used: the
exterior of the unknot is a solid torus, a piece with one torus. -/
theorem reidemeisterMoves_le_iteratedExp_proved {k : ℕ}
    (L₁ L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D₁ D₂ : PlaneDiagram k) (hD₁ : D₁.IsDiagramOf L₁) (hD₂ : D₂.IsDiagramOf L₂)
    (hc₁ : D₁.IsConnected) (hc₂ : D₂.IsConnected) (n : ℕ)
    (hn : D₁.crossingNumber + D₂.crossingNumber = n) (hpos : 0 < n) :
    (L₁.Equivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).PlaneIsotopic D₂) ∧
    (L₁.UnorientedEquivalent L₂ → ∃ m ≤ iteratedExp ((10 ^ 1000000) ^ n) n,
      ∃ E : Fin (m + 1) → PlaneDiagram k, E 0 = D₁ ∧
        (∀ i : Fin m, (E i.castSucc).ReidemeisterStep (E i.succ)) ∧
        (E (Fin.last m)).UnorientedPlaneIsotopic D₂) :=
  have hball := exists_straightened_ball isStandardSphere_triangles
  -- a variable, so that no tower of known height is ever evaluated
  have ⟨cT, hcT, hcT'⟩ : ∃ cT, 9 ≤ cT ∧ cT ≤ 1900 := ⟨9, le_rfl, by norm_num⟩
  have hcomp := fun (d : ℕ × List (List ℕ)) (hd : IsTetrahedronList d)
      (hm : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
      (_ : Manifold3.IsIrreducible (tetrahedraSpace d))
      (he : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
      (_ : DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d))))
      (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)) (h : IsStageData V)
      (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
        (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a))
      (c : ℕ) (Q : h.simplicialComplex.Pattern) (t : PatternedComplex.Point Q.count → Bool)
      (ht : Q.IsCoorientation t) (hc : Q.complexity ≤ c)
      (_ : ∀ e (i j : Fin (Q.count e)), Q.SameCurve ⟨e, i⟩ ⟨e, j⟩ → i = j) =>
    forall_retreat_or_exists_compressor (cT := cT) hcT hd hm he hV Q ht hc fun x hx hpl hR =>
      exists_bounded_side_disc hd hm he hV hx hpl ht hR
  have hband := exists_matched_bands (cT := cT) hcomp
  have hsplit := exists_matched_splits hband
  reidemeisterMoves_le_iteratedExp_of_rows
    (fun _ _ _ _ _ _ _ _ _ _ _ hm hm' hv hreg hw hreg' hh himg hE hE' =>
      joinedWithin_of_isPLWithin hm hm' hv hreg hw hreg' hh himg hE hE')
    (fun _ _ hA => exists_polygon_joinedWithin hA)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hv hreg hw _ hE hE' hAE hAE' hA hA' hL =>
      exists_homeomorph_isImage_of_pictures hv hreg hw hE hE' hAE hAE' hA hA' hL)
    (fun _ _ _ _ _ _ _ _ _ hv hw _ hi hparts =>
      exists_isPLWithin_of_unsplit_parts (fun T hi' hm hs hb hc hχ =>
        (isStandardSphere_triangles T hi' hm hs hb hc hχ).mono
          (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
        hv hw hi hparts)
    (fun _ _ _ _ _ v w _ hk he he' _ _ hiso hu =>
      Exteriors.exists_exteriors _ _ _ v w hk he he' hiso hu)
    (fun _ _ _ _ _ hM hM' hc hirr hman htor hg hgH =>
      exists_pieces_of_geometric_pieces (fun d P => HasDepthLE P d)
        (fun _ _ _ _ _ hM hM' hc hirr hman htor hg hgH =>
          exists_geometric_pieces (fun d P => HasDepthLE P d)
            (exists_minimal_tori (by norm_num) exists_bounded_torus) exists_pieces_homotopic
            (fun _ _ _ hM hconn hman hirr _ h _ hx => hasDepthLE_closure_component hM.isCompact
              hconn hman h.1 h.2.1 h.2.2.1 hx (hM.hasDepthLE hman hirr))
            hM hM' hc hirr hman htor hg hgH)
        (fun _ _ _ _ _ H hP hP' hconn hirr hman htor hd hS hg hgH =>
          exists_seifert_pieces (c := cT + 331 + 400 + (cT + 331 + 400) + 20) (by omega)
            (fun _ _ hP hconn _ hman htor hS => exists_isFibreClass hP hconn hman htor hS)
            (exists_pieces_one_torus
              (fun t N X X' h h' g hX hX' hN hm hc hγ hγ' =>
                have ⟨f, hf, hfc, hfb, hfg⟩ :=
                  exists_pieces_solid_torus hball t N X X' h h' g hX hX' hN hm hc hγ hγ'
                ⟨f, hf.mono (iteratedExp_le_iteratedExp (by omega) le_rfl), hfc, hfb, hfg⟩)
              (exists_pieces_toral hband (exists_pieces_solid_torus hball) hsplit))
            (fun d t N X h X' h' g hX hX' hN hm hdX hnc => by
              have hle : cT + 331 + 2 ≤ cT + 331 + 400 + (cT + 331 + 400) + 20 := by omega
              obtain ⟨t₁, N₁, X₁, h₁, X₁', h₁', g₁, ht, hl, hl', hN₁, hm₁, hd₁, hext⟩ :=
                exists_cut_levels hband d t N X h X' h' g hX hX' hN hm hdX hnc
              refine ⟨t₁, N₁, X₁, h₁, X₁', h₁', g₁, ht.trans
                (iteratedExp_le_iteratedExp hle le_rfl), hl, hl', hN₁, hm₁,
                hd₁, fun K f₁ hf₁ hc₁ hb₁ he₁ => ?_⟩
              obtain ⟨f, hf, hfc, hfb, hfg⟩ := hext K f₁ hf₁ hc₁ hb₁ he₁
              exact ⟨f, hf.mono (Nat.add_le_add_left
                (iteratedExp_le_iteratedExp hle le_rfl) K), hfc, hfb, hfg⟩)
            H hP hP' hconn hirr hman htor hd hS hg hgH)
        (exists_pieces_of_hyperbolic (fun d P => HasDepthLE P d)
          (fun d t N P g H hP hP' hc _ hman htor _ hS hg hgH =>
            exists_hyperbolicModel d t N P g H hP hP' hc hman htor hS hg hgH)
          (exists_pieces_of_waldhausen (fun d P => HasDepthLE P d)
            hball
            (exists_ladders_of_level (show 4210 ≤ 2 ^ 13 by norm_num)
              (fun d t N P g H n Y S F F' f f' Ψ Ψ' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
                  h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁ h₂₂ h₂₃ h₂₄ =>
                have ⟨s, m, ι, hs, hm, hι, hI⟩ := exists_isLevel_entry d t N P g H n Y S F F' f f'
                  Ψ Ψ' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁
                  h₂₂ h₂₃ h₂₄
                ⟨s, m, ι, hs.trans (iteratedExp_le_iteratedExp (by norm_num) le_rfl), hm, hι, hI⟩)
              (exists_level_step
                (fun _ _ hY hs hl hman hirr hemb hinc _ hzb hz _ _ hGz =>
                  exists_classSurface hcT' hY hs hl hman hirr hemb hinc hzb hz hGz hcomp)
                exists_pulled_cut))))
        hM hM' hc hirr hman htor hg hgH)
    L₁ L₂ D₁ D₂ hD₁ hD₂ hc₁ hc₂ n hn hpos

end Diagram
