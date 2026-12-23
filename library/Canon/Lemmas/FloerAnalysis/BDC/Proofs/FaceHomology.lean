/-
The homology of the faces of the cube of a code that carries the resolutions of a diagram.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.HatBridge
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.PartHomology
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeSquare
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverCode
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.StateCube
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkHomology

/-!
# The faces of the cube compute double covers

In a code that carries the resolutions of a diagram the states with given bits at some crossings
form a complex with the homology of the code in which these strips are resolved, so with the hat
Heegaard Floer homology of the double covers branched along a link that the resolution presents.
In particular the map of the whole cube squares to zero.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3.

## Main results

* `FloerAnalysis.BDC.CarriesResolutions.isHatHomology_face`: the homology of a face.
* `FloerAnalysis.BDC.CarriesResolutions.finrank_face_of_unlink`: its dimension for a trivial link.
* `FloerAnalysis.BDC.CarriesResolutions.cube_comp_self`: the map of the cube squares to zero.
-/

open Set Function Metric Manifold3 Diagram HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open CodeCells (CountsPolygons)
open Gadget (cubePos cubeMatrix rowMap countMatrix)

universe u

variable {E : PD} {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin g} {hc : IsDartCode edge circ} {P : Finset (Fin m × ZMod 4)}
  {o : E.Crossing → Fin m × ZMod 4} {L k N : E.Crossing → ℕ}

namespace CarriesResolutions

/-- **A face of the cube has the hat homology of the double covers** branched along a link that
the resolution presents. -/
theorem isHatHomology_face (H : CarriesResolutions E hc P o L k N) {S : Finset E.Crossing}
    {s : E.State} {R : PD}
    (hR : E.IsResolution (fun c => if c ∈ S then some (s c) else none) R) {oR : R.Orientation}
    {n : ℕ} (hn : 1 ≤ n) {Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hLk : R.IsDiagramOfSphere oR Lk) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hπ : IsDoubleBranchedCover π Lk.carrier) :
    IsHatHomology Y (differentialHomology (CubeComplex.part (cubePos H.strip)
      (rowMap (cubeMatrix H.strip H.dist)) {v | ∀ j ∈ S, v j = s j})) := by
  obtain ⟨m', e, he, hR', hr, hgood, hadm, ⟨Φ⟩⟩ :=
    Gadget.exists_part_homology_equiv H.strip H.dist H.rigid S s (H.meets S s)
  obtain ⟨Y', _, _, π', hπ', H₁, H₂, a, b, w, hd, hcode⟩ :=
    H.cover S s R hR oR Lk hLk e he hR' hr
  obtain ⟨Ψ⟩ := Gadget.nonempty_hatHomology_equiv
    (Gadget.isDartCode_deleteEdge (hc := hc) e hR' he) hgood (hadm H.admissible)
  exact isHatHomology_of_isDoubleBranchedCover hn Lk hπ' hπ
    ⟨g, H₁, H₂, a, b, w, m', _, _, _, hd, hcode, hgood.faces, hadm H.admissible,
      ⟨(Ψ.trans Φ).symm⟩⟩

/-- **A face that resolves to a trivial link has the dimension of its cover.** -/
theorem finrank_face_of_unlink (H : CarriesResolutions E hc P o L k N) (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (S : Finset E.Crossing) (s : E.State) (R : PD)
    (hR : E.IsResolution (fun c => if c ∈ S then some (s c) else none) R) (oR : R.Orientation)
    {r : ℕ} (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1))
    (hLk : R.IsDiagramOfSphere oR Lk) (hiso : Lk.IsotopicB (Knot.unlink (r + 1)).toSphere) :
    Module.finrank (ZMod 2) (differentialHomology (CubeComplex.part (cubePos H.strip)
      (rowMap (cubeMatrix H.strip H.dist)) {v | ∀ j ∈ S, v j = s j})) = 2 ^ r := by
  obtain ⟨m', e, he, hR', hr, -⟩ :=
    Gadget.exists_part_homology_equiv H.strip H.dist H.rigid S s (H.meets S s)
  obtain ⟨Y, _, _, π, hπ, -⟩ := H.cover S s R hR oR Lk hLk e he hR' hr
  exact finrank_eq_two_pow_of_unlink I hcounts hjoin hiso hπ
    (H.isHatHomology_face hR (Nat.succ_pos r) hLk Y π hπ)

/-- **The map of the cube squares to zero.** -/
theorem cube_comp_self (H : CarriesResolutions E hc P o L k N) (c₀ : E.Crossing)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J) :
    rowMap (cubeMatrix H.strip H.dist) ∘ₗ rowMap (cubeMatrix H.strip H.dist) = 0 := by
  classical
  obtain ⟨m', e, he, edge', P', hc', o', h', hdist', hr, hfar, hgood, hadm, rfl, -, hmem,
      hcube, -⟩ :=
    Gadget.exists_vertexCode H.strip H.dist (a := fun i => Gadget.pt hc (o i) (k i))
      (b := fun i => Gadget.pt hc (o i) 0) (fun _ => ⟨rfl, rfl⟩) H.rigid ∅ (fun _ => false)
      (H.meets _ _)
  have hR' : Gadget.MeetsCircles circ (range e) := hr ▸ H.meets _ _
  obtain rfl : edge' = Gadget.deleteEdge e hR' (hc := hc) := funext fun d =>
    Gadget.liftDart_injective he
      ((hfar d).trans (Gadget.lift_deleteEdge (hc := hc) e hR' d).symm)
  obtain ⟨oE⟩ := PD.nonempty_orientation E
  obtain ⟨n, L₀, hL₀⟩ := E.exists_isDiagramOf oE
  have hn : 1 ≤ n := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    exact (Fin.cast ((E.numComponents_eq_zero_iff).1 (hL₀.numComponents_eq.trans h0)).1 c₀).elim0
  obtain ⟨Y, _, _, π, hπ, H₁, H₂, a, b, w, hd, hcode⟩ :=
    H.cover ∅ (fun _ => false) E (by simpa using PD.IsResolution.done E) oE L₀.toSphere
      ⟨L₀, Knot.Link.IsotopicB.refl _, hL₀⟩ e he hR' hr
  obtain ⟨M, _, _, _, _, _, _, oM, ⟨f⟩⟩ := exists_smooth_cover hn L₀.toSphere hπ
  have hsq := (isDartCode_and_comp_self_of_homeomorph oM
    (fun D hD A => by
      obtain ⟨G, h1, h2, hG⟩ :=
        hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
      exact ⟨G, h1, h2, fun J hJ => (hG J hJ).2.2.1⟩)
    (fun D hD A => hcounts D A hD) (fun _ => CodeCells.indexOneDomainsArePolygons) f.symm hd hcode
    hgood.faces (hadm H.admissible)).2
  have hzero : rowMap (countMatrix hc' (Gadget.deleteBase hc e P)) ∘ₗ
      rowMap (countMatrix hc' (Gadget.deleteBase hc e P)) = 0 := LinearMap.ext fun v =>
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _).injective (by
      rw [LinearMap.comp_apply,
        Gadget.linearEquivFunOnFinite_rowMap_countMatrix hc' hgood (hadm H.admissible),
        Gadget.linearEquivFunOnFinite_rowMap_countMatrix hc' hgood (hadm H.admissible),
        LinearMap.zero_apply, map_zero]
      exact LinearMap.congr_fun hsq _)
  have hmat : countMatrix hc' (Gadget.deleteBase hc e P) *
      countMatrix hc' (Gadget.deleteBase hc e P) = 0 := Matrix.ext fun x y => by
    rw [← Gadget.rowMap_single_apply (countMatrix hc' _ * countMatrix hc' _), ← Gadget.rowMap_comp,
      hzero]
    rfl
  have hsurj : Surjective (Gadget.liftGen (circ := circ) he) := fun x =>
    (hmem x).2 fun j hj => absurd hj (Finset.notMem_empty j)
  have hmul : cubeMatrix H.strip H.dist * cubeMatrix H.strip H.dist = 0 := Matrix.ext fun x y => by
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    rw [Matrix.mul_apply, ← Fintype.sum_bijective (Gadget.liftGen he)
      ⟨Gadget.liftGen_injective he, hsurj⟩
      (fun z => cubeMatrix h' hdist' x z * cubeMatrix h' hdist' z y) _
      fun z => (congrArg₂ (· * ·) (hcube x z) (hcube z y)).symm,
      ← Matrix.mul_apply, Gadget.cubeMatrix_mul_self h' hdist' hmat]
    rfl
  rw [Gadget.rowMap_comp, hmul]
  simp [rowMap]

end CarriesResolutions

end FloerAnalysis.BDC

end
