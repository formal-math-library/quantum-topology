/-
No torsion in the knot Floer homology of a knot with a lens space surgery of slope at least two.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.AxisHomology
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.FibreInput
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.GridBridge
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.MiddleHooks
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowChoice
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowTop
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowTorsion
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.SignedKnotSquare
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.HatSignedEnds
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.FingerDoubling
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEnds
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels

/-!
# Integral knot Floer homology of lens space surgery knots has no torsion

A knot with a lens space surgery of slope `p ≥ 2` is fibred of genus `g` with `2 g + 2 ≤ p`, so
it has a narrow frame, on whose diagram the hooks and both axes of the signed full complex have
one dimension of homology modulo every prime.  So its levels, and hence the groups of its grids,
have no torsion (Ozsváth and Szabó, *On knot Floer homology and lens space surgeries*,
Theorem 1.2).

## Main results

* `FarFloer.LensSpace.isAddTorsionFree_gridHomology_of_lensSpace_surgery`
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Surgery FarFloer.Signs
open Manifold3
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.LensSpace

attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- **No torsion at a slope `p ≥ 2`**.

Route: the groups of all levels of the knot's diagram in the narrow frame have no torsion, since
at a shared path the axes and the middle hooks have rank one; the torus diagram of a grid carries
copies of these groups. -/
theorem isAddTorsionFree_gridHomology_of_lensSpace_surgery
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} {q : ℤ} (hp : 2 ≤ p)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    (hL : IsOrientedLensSpace p q oL) (h : M ≃ₜ L) (hh : oM.HomeomorphPreserves oL h)
    {n : ℕ} {G : Grid.Diagram n} (hG : G.Presents K) (S : Grid.SignAssignment n) (i : Fin n)
    (s e : ℤ) : IsAddTorsionFree (G.gridHomology ℤ S.sign {i} e fun _ => (s : ℚ)) := by
  obtain ⟨hgp, -, -, -, -, hfib⟩ := exists_fibreSurface_of_lensSpace_surgery hT hp hM hL h hh
  obtain ⟨Sf, _, _, _, _, F, hK, -, hsurg, hfar, Hb, H, hW, hC, hbase, hlong⟩ :=
    exists_narrow_frame_of_isFibred hfib hT
  have hbd : (-((2 * Knot.genus K : ℕ) : ℤ)) = 1 - ((2 * Knot.genus K + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [hbd] at hbase hlong
  -- the surgered manifold
  obtain ⟨hp0, π, hπ, -⟩ := id hL
  obtain ⟨eL, -⟩ := hπ.exists_homeomorph_lensSpace
  have := hπ.compactSpace
  have := hπ.connectedSpace
  have := hπ.t2Space (by omega)
  have := h.symm.compactSpace
  have := h.symm.t2Space
  have : ConnectedSpace M := h.symm.surjective.connectedSpace h.symm.continuous
  have hc : ∀ x : ℤ, (![x] : Fin 1 → ℤ) = fun _ => x := fun x =>
    funext fun i => by fin_cases i; rfl
  rw [hc, hc] at hM
  -- the knot's pair at one split
  let DP := (F.tripleW 0 0).pair 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  have : Subsingleton (Fin DP.k) := inferInstanceAs (Subsingleton (Fin 1))
  have hadm : DP.IsAdmissible :=
    (Diag.isRigid_of_isKnotDiagramOf_sphere K DP (fun _ => F.zPoint) (hK 0 0)).isAdmissible
  have hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) := by
    obtain ⟨Δ, hΔz, -, -⟩ := exists_split_data F (κ := Unit) (fun _ => 0) fun _ => 0
    obtain ⟨J, -, -, hJ⟩ := ((Δ ()).pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)
      ).exists_generic_near_complexStructure (holdsForGenericPath_regionDim_axes F (a := 0) (b := 0)
        hasSignedEnds Based.hasHatSignedEnds (hK 0 0) (Δ ()) (hΔz ())) Filter.univ_mem
    obtain ⟨o⟩ := nonempty_pointedOrientation ((Δ ()).pairData 0 2
      (show (0 : Fin 3) ≠ 2 by decide))
    exact (hJ o _ (isLevel_coreGrading F hW) 0 2).2.2
  -- the shared path of the middle hooks
  obtain ⟨Δ₀, hz₀, hchoice⟩ := exists_hook_path F hW hC hbase hlong hodd (n := p)
    (by omega)
    fun a b hab Δ hz lab hlab hlabodd r t E hE => by
      subst hab
      exact exists_middle_hook_eq_one hasSignedEnds Based.hasHatSignedEnds hW (hK a b) hfar hT hM
        (hsurg a b M oM hM)
        (hπ.isCoprime hp0) (eL.trans h.symm) Δ hz hlab hlabodd E hE
  set A := Δ₀.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)
  have hv := WindingFrame.isValid_knotDiagram hK 0 0
  obtain ⟨Mg, A', hMA⟩ := hv.exists_isRelativeGrading
  obtain ⟨Mgr, _, htf, hform⟩ := exists_levelGroups_of_hooks hK hW hbase rfl A (by
      have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      obtain ⟨U, hU, hUd, hUP⟩ := A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num)
        (by norm_num)
      exact ⟨U, hU, hUd, fun J hJ o R _ => signedKnotDifferential_comp_self o (0 : Fin 1)
        hMA.sub_two_mul_eq A (fun _ h => h) (by norm_num) (by norm_num) J.2.1 (hUP J hJ).2 R hadm
        (Signs.Degeneration.signedFull_eq_zero rfl A J.2.1 (hUP J hJ).2 (fun _ h => h) o)⟩)
    (by
      obtain ⟨U, hU, hUd, hUP⟩ := holdsForGenericPath_regionDim_axes F (a := 0) (b := 0)
        hasSignedEnds Based.hasHatSignedEnds (hK 0 0) Δ₀ hz₀
      exact ⟨U, hU, hUd, fun J hJ o L hL c l _ =>
        ⟨(hUP J hJ o L hL c l).1, (hUP J hJ o L hL c l).2.1⟩⟩)
    fun P hP => by
      obtain ⟨J, hJ, hPJ, hJhook⟩ := hchoice P hP
      refine ⟨J, hJ, hPJ, fun t ht o l _ => hJhook t ⟨ht.1.le, ?_⟩ o l⟩
      have := ht.2
      push_cast
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  exact isAddTorsionFree_gridHomology_of_knotDiagram
    (isKeptByRigidMoves_hasLevelGroups hasSignedEnds Based.hasHatSignedEnds)
    isDoubledByFingers_hasLevelGroups (D := DP) (fun _ => F.zPoint) rfl (hK 0 0) hadm hform htf hG
    S i s e

end FarFloer.LensSpace

end
