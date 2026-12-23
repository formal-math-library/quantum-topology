/-
The companion of the Conway knot from chains of checked states.
-/
import Canon.Knot.ConwayKnot.Proofs.Chain
import Canon.Lemmas.Kirby.DualHandles.StateChain
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.PolygonChain.Drawing
import Canon.Lemmas.Knot.PolygonChain.Linking

/-!
# From states to the companion

* `Knot.exists_trace_companion_of_relatedStates`: related states in end position, with a Conway
  knot at one end and nonzero Rasmussen invariant at the other, give the companion.
* `Knot.isConwayKnot_of_run`: a polygon that draws the code, moved by a checked run.
-/

open scoped Manifold ContDiff
open Kirby.DualHandles Knot.PolygonChain

namespace Knot

/-- A link rounding a state gives, by its component, a knot rounding that component alone. -/
theorem isRoundedBy_component {n : ℕ} {S : List (List IntPoint)}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hS : (realLink (stateLists n S)).Embedded)
    (hL : IsRoundedBy (realLink (stateLists n S)) L) (i : Fin n) :
    IsRoundedBy (realLink (stateLists 1 [S.getD i []])) (L.component i) := by
  have h := hL.sublink hS ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩
  convert h using 1
  · funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  · rfl

/-- **A Conway knot from a drawing and a checked run**: if the first polygon draws the code of the
Conway knot and is moved to the second by checked steps, the knots rounding a rotation of the
second are Conway knots. -/
theorem isConwayKnot_of_run {m : ℕ} {steps : List Step} {l₀ l l' : List IntPoint}
    (h₀ : IsValid [l₀]) {u : Fin (m + 1) → PolygonChain.Point}
    {A B : Fin conwayKnotDiagram.numCrossings → Fin (m + 1)}
    {ε : Fin conwayKnotDiagram.numCrossings → ℤˣ}
    (hD : Diagram.IntPolygon.Draws conwayKnotDiagram u A B ε)
    (hu : l₀.IsRotated (List.ofFn u)) (hrun : run steps [l₀] = some [l])
    (hrot : l.IsRotated l') {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l'])) K) : IsConwayKnot K.toSphere := by
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink
  have hS := embedded_of_isValid (n := 1) rfl h₀
  obtain ⟨L, hL⟩ := exists_isRoundedBy hS
  have hK' : IsRoundedBy (realLink (stateLists 1 [l])) K := hK.of_isRotated fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hrot.symm.map _
  have hiso := isotopicB_of_run (n := 1) (S := [l₀]) rfl hS hrun hL hK'
  rw [he] at hS hL
  obtain ⟨o, M, hM, hd⟩ := exists_isDiagramOfSphere_component hs hS (i := 0) hD hu hL
  refine ⟨o, M, ?_, hd⟩
  rw [← Link.toSphere_component] at hM
  have hc : L.component 0 = L := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [hc] at hM
  exact hiso.toSphere.symm.trans hM

/-- **The companion from related states.**  The first state is in end position with one square and
carries two parallels, of which the first is a Conway knot; checked steps in a finer unit move the
two to a generic position with linking number 0.  The second state is in end position with these
two as squares, and the component that was the square has nonzero Rasmussen invariant. -/
theorem exists_trace_companion_of_relatedStates {n : ℕ} {S T : List (List IntPoint)}
    (hR : RelatedStates n S T) {a : Fin n} {f : Fin 2 ↪ Fin n} {k : ℕ} {k' : Fin 2 → ℕ}
    {s s' : Bool} (hu : IsMeridians (stateLists (n + 1) S) [(a, k, s)])
    (hu' : IsMeridians (stateLists (n + 1) T) [(f 0, k' 0, s'), (f 1, k' 1, s')])
    (ha : ∀ j, f j ≠ a)
    {c : ℕ} (hc : 0 < c) {steps : List Step} {G : List (List IntPoint)}
    (hrun : run steps (scaleState c [S.getD ((f 0).succ : ℕ) [], S.getD ((f 1).succ : ℕ) []]) =
      some G)
    (hG : IsGeneric G) (hlk : crossingSum (G.getD 0 []) (G.getD 1 []) = 0)
    (hC : ∀ K, IsRoundedBy (realLink (stateLists 1 [S.getD ((f 0).succ : ℕ) []])) K →
      IsConwayKnot K.toSphere)
    (hK : ∀ K, IsRoundedBy (realLink (stateLists 1 [T.getD (a.succ : ℕ) []])) K →
      rasmussenInvariant K.toSphere ≠ 0) :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o' := by
  obtain ⟨r, hr, he⟩ := exists_realLink_eq_polyLink_scale hc
  obtain ⟨L, hL⟩ := exists_isRoundedBy hR.embedded_left
  obtain ⟨L', hL'⟩ := exists_isRoundedBy hR.embedded_right
  have hlink : L.linkingNumber (f 0).succ (f 1).succ = 0 := by
    have hS := hR.embedded_left
    let g : Fin 2 ↪ Fin (n + 1) := f.trans (Fin.succEmb n)
    have hpair : polyLink 2 r
        (scaleState c [S.getD ((f 0).succ : ℕ) [], S.getD ((f 1).succ : ℕ) []]) =
          fun j => polyLink (n + 1) r (scaleState c S) (g j) := by
      funext j
      rw [← congrFun (he 2 _) j, ← congrFun (he (n + 1) S) (g j)]
      fin_cases j <;> rfl
    have hL₀ := hL
    rw [he] at hS hL₀
    have hsub := hL₀.sublink hS g
    have hE : PolyLink.Embedded fun j => polyLink (n + 1) r (scaleState c S) (g j) :=
      ⟨fun k => hS.three_le _, fun k => hS.nodup _,
        fun k l hkl => hS.disjoint _ _ (g.injective.ne hkl),
        fun e ⟨k, he⟩ e' ⟨l, he'⟩ => hS.inter e ⟨g k, he⟩ e' ⟨g l, he'⟩⟩
    rw [← hpair] at hsub hE
    obtain ⟨hlen, hE', hclass⟩ := spec_of_run (n := 2) hr rfl hE hrun
    have h := linkingNumber_eq_crossingSum hr hlen hE' hG (hclass _ hsub)
      (i := (0 : Fin 2)) (j := 1) (by decide)
    rw [Link.linkingNumber_sublink] at h
    exact h.trans hlk
  exact exists_trace_companion_of_chain hu hu' ha hR.embedded_left hR.embedded_right hL hL'
    (hR.related L L' hL hL') hlink (hC _ (isRoundedBy_component hR.embedded_left hL _))
    (hK _ (isRoundedBy_component hR.embedded_right hL' _))

end Knot
