/-
Lemmas only: the knot of a link is placed on the diagram of a grid with tubes and belts.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltTower
import Canon.Lemmas.ComparisonTheorems.HatHomology.BeltedRings
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.ArcPlacedForm
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersChain
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedChain
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GridPlaced
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.PlacedComponents
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedMoves

/-!
# The belted diagram of a link is a diagram of its knot

A link in the three-sphere with `m + 1` components becomes a knot in the connected sum of `m` copies
of `S² × S¹`.  A grid of the link gives a diagram of this knot: the torus diagram of the grid with
tubes at basepoints and `m` belts.  The further points are the old ones.

## Main results

* `ComparisonTheorems.HatHomology.exists_belted_tower`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open Canon FloerAnalysis FloerAnalysis.BP FloerAnalysis.Link Manifold3 FurtherNotions.KnotFloer
open FloerAnalysis.Grid (torusDiagram squareCentre squareCentre_inj squareCentre_notMem)
open _root_.Grid (Diagram)

variable {m n : ℕ} {G : Diagram n}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- **The belted diagram of a link.**  The torus diagram of a grid of a link with `m + 1`
components, with tubes at basepoints and `m` belts, is a diagram of the knot of the link. -/
theorem exists_belted_tower {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} (hn : n ≠ 0) (hG : G.Presents L)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (_ : CompactSpace Y) (_ : ConnectedSpace Y) (E R : PointedDiagram) (z : Finset R.Surface)
      (F : OpenPartialHomeomorph (torusDiagram G.transpose hn).Surface E.Surface)
      (T : BeltTower E R (z : Set R.Surface)), IsTubeSum F ∧ T.belts = m ∧ R.k = n ∧
        ((z : Set R.Surface) =
          range fun i => T.surface (F (squareCentre n i (G.transpose.X i)))) ∧
        IsPlacedAlong (M := ⟨Y, o.toOther⟩) K ⟨R, z⟩ := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  obtain ⟨comp, hc, U, e, hP⟩ := exists_isPlacedFor_gridColumns hn hG
  obtain ⟨hY, Q, V, e', hY', hd, hchain, hQ⟩ := exists_isBeltedChain hK hP hc
  have hcont := (K.isSmoothEmbedding_toCircle 0).isEmbedding.continuous
  obtain ⟨E, F, ⟨R, y, N⟩, hF, hround, hdiff⟩ := hchain.exists_isTubeSum fun i => by
    obtain ⟨i', hi'⟩ := Q.range_w.le (mem_range_self i)
    exact hi' ▸ exists_mem_component_of_isArcPlaced hQ i'
  have hz : range (gridColumns G hn).z = range fun i => squareCentre n i (G.transpose.X i) :=
    (G.O.symm.trans G.X).surjective.range_comp (gridPointed G.transpose hn).z
  have hsrc (i) : squareCentre n i (G.transpose.X i) ∈ F.source := by_contra fun hi => by
    obtain ⟨j, hj⟩ := hF.compl_source_subset hi
    obtain ⟨rfl, hj⟩ := squareCentre_inj hj
    exact G.transpose.O_ne_X j hj
  have hoff : F '' range (gridColumns G hn).z ⊆ (circleSet E.lower ∪ circleSet E.upper)ᶜ := by
    rw [hz]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ h
    exact squareCentre_notMem i (G.transpose.X i)
      (h.imp (hF.lower.mem_iff (hsrc i)).2 (hF.upper.mem_iff (hsrc i)).2)
  have hdE : n = E.d := by
    obtain ⟨σ, -⟩ := hF.lower.exists_equiv (gridColumns G hn).D.lower_disjoint E.lower_disjoint
    exact Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain ⟨⟨S, z, N'⟩, hsteps, hiso⟩ :=
    exists_beltSteps ((finite_range _).image _) (disjoint_left.2 hoff) hround
  obtain ⟨T, hTz, -⟩ :=
    exists_beltTower (hdE ▸ G.two_le_of_column ⟨0, Nat.pos_of_ne_zero hn⟩) hoff hsteps
  obtain ⟨e₁, h₁⟩ := hQ.of_areDiffeomorphic (MOV.areDiffeomorphic_symm hdiff)
  obtain ⟨e₂, h₂⟩ := h₁.of_isIsotopic hcont hiso
  lift z to Finset S.Surface using hTz.subst ((finite_range _).image _ |>.image _)
  have hzS : (z : Set S.Surface) =
      range fun i => T.surface (F (squareCentre n i (G.transpose.X i))) :=
    hTz.symm.trans ((image_image T.surface F _).trans ((congrArg _ hz).trans
      (range_comp' (fun x => T.surface (F x)) _).symm))
  refine ⟨hY, hY', E, S, z, F, T, hF, ?_, ?_, hzS, V, e₂, h₂⟩
  · obtain ⟨f, hf, -⟩ := hiso
    obtain ⟨g, hg, -⟩ := hdiff
    have h1 : R.d = S.d := MOV.d_eq_of_equiv f.toHomeomorph hf
    have h2 : R.d = Q.D.d := MOV.d_eq_of_equiv g.toHomeomorph hg.2.2.2
    have h3 : S.d = E.d + T.belts := T.d_eq
    have h4 : (gridColumns G hn).D.d = n := rfl
    omega
  · have hcard := IsPlacedAlong.card_eq (M := ⟨Y, o.toOther⟩) (L := K) (P := ⟨S, z⟩) ⟨V, e₂, h₂⟩
    rw [← hcard, ← ncard_coe_finset, hzS, ncard_range_of_injective, Nat.card_fin]
    exact fun i j h => (squareCentre_inj (F.injOn (hsrc i) (hsrc j) (T.surface.injective h))).1

end ComparisonTheorems.HatHomology
