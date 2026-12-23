/-
The faces of an oriented surface read in the cyclic order of the cusps of its cover.
-/
import Canon.Lemmas.MarkedSurface.FaceMapSign
import Canon.Lemmas.FareySet.DiscCusp
import Canon.Lemmas.QuantumTrace.Orientation.FareyOrder

/-!
# Positive faces and the cyclic order of the cusps

Let a lifted ideal triangulation on a Farey set lie over a triangulation of the complement of the
marked points of an oriented surface, all of whose faces are positively oriented.  Then a face
map of any other triangulation is positively oriented exactly when the cusps at the vertices
`0`, `1`, `2` of a lift follow each other counterclockwise in the Farey set.  In particular the
cyclic order does not depend on the triangulation it was made from.

## Main results

* `FareySet.IdealTriangulation.isPositiveFaceMap_iff_sbtw`: the criterion.
* `FareySet.IdealTriangulation.isPositiveFaceMap_of_hasFaceLifts`: every triangulation of the
  cover has positively oriented faces below.
-/

open scoped Manifold Topology
open Filter Set Surface MarkedSurface

namespace Surface

variable {K : Type*} [TopologicalSpace K] {P : Set K} {F E : Type*}

/-- A face of a triangulation of the complement of some points, as a map to the whole space, is
injective on the open triangle. -/
theorem IdealTriangulation.injOn_val_faceMap (T : IdealTriangulation {x : K // x ∉ P} F E)
    (f : F) : InjOn (fun v => (T.faceMap f (complexTriangle v)).1) openComplexTriangle := by
  intro w hw w' hw' h
  have hcw := coe_complexTriangle hw.1 hw.2.1.le hw.2.2
  have hcw' := coe_complexTriangle hw'.1 hw'.2.1.le hw'.2.2
  have hpos : ∀ i, 0 < (complexTriangle w : Fin 3 → ℝ) i := fun i => by
    rw [hcw, ← planeToTriangle_planeToComplex_symm]
    exact planeToTriangle_pos_of_mem hw i
  have h4 : (complexTriangle w : Fin 3 → ℝ) = complexTriangle w' :=
    congrArg _ (T.eq_of_faceMap_eq_of_pos hpos (Subtype.ext h)).2
  rw [hcw, hcw'] at h4
  exact Complex.ext (congrFun h4 1) (congrFun h4 2)

end Surface

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S}
  {X : Type*} [TopologicalSpace X] {G C ι ι' : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G X] [SimplyConnectedSpace X] {p : X → {x : S // x ∉ P}}
  {cusp : C → Filter X} {n n' : ℕ}
  {lam : Surface.IdealTriangulation {x : S // x ∉ P} (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

/-- **Positivity is read in the cyclic order of the cusps.**  Let `T` lie over `lam`, whose
faces are positively oriented, and let a lift of the face `f'` of any triangulation `lam'` run
at the vertices `0`, `1`, `2` into three different cusps `c 0`, `c 1`, `c 2`.  Then the face is
positively oriented exactly when these follow each other counterclockwise. -/
theorem isPositiveFaceMap_iff_sbtw (T : IdealTriangulation G p cusp ι)
    (hπ : IsCornerMap G T.label lam.side π) (hL : HasFaceLifts p cusp T.label lam π)
    (hlam : ∀ f, IsPositiveFaceMap o fun x => (lam.faceMap f x).1)
    (lam' : Surface.IdealTriangulation {x : S // x ∉ P} (Fin n') ι') {f' : Fin n'}
    {L' : idealTriangle → X} (hL' : Continuous L') (hpL' : ∀ z, p (L' z) = lam'.faceMap f' z)
    {c : Fin 3 → C} (hc : Function.Injective c)
    (hlim : ∀ j, Tendsto L' (vertexFilter j) (cusp (c j))) :
    IsPositiveFaceMap o (fun x => (lam'.faceMap f' x).1) ↔ sbtw (c 0) (c 1) (c 2) := by
  obtain ⟨d, θ, hd, hdi, hd1, hdθ, hθ⟩ := T.exists_disc
  have hθi : ∀ i j, i ≠ j → θ (c i) ≠ θ (c j) := fun i j hij e =>
    hij (hc (angle_injective_of_sbtw_iff hθ T.exists_three e))
  obtain ⟨f, κ, W, w', hW, hWT, hw', hκc, hκi, hκT, heq, hiff⟩ :=
    lam.exists_localSign_change_iff_sbtw lam' hdi hd1
      (fun f x y hy => T.exists_lift_sbtw hπ hL hd hdθ hθ f x y hy) (f' := f') (L' := L')
      (θ' := fun j => θ (c j)) (hd.comp hL') hpL' (hθi 0 1 (by decide)) (hθi 1 2 (by decide))
      (hθi 0 2 (by decide)) fun j => (hdθ _).comp (hlim j)
  have hchange := isPositiveFaceMap_iff_localSign_change
    (φ' := fun x => (lam'.faceMap f' x).1) (hlam f)
    (continuous_subtype_val.comp (lam.continuous_faceMap f)) (lam.injOn_val_faceMap f)
    (continuous_subtype_val.comp (lam'.continuous_faceMap f')) (lam'.injOn_val_faceMap f')
    hW hWT hκc hκi hκT (fun w hw => congrArg Subtype.val (heq w hw)) hw'
  rw [hchange, hiff, hθ]

/-- **Every triangulation of the cover has positive faces below.**  If the triangulation `lam'`
has lifts of its faces to the corners of a second triangulation of the same cover, its faces are
positively oriented. -/
theorem isPositiveFaceMap_of_hasFaceLifts (T : IdealTriangulation G p cusp ι)
    (hπ : IsCornerMap G T.label lam.side π) (hL : HasFaceLifts p cusp T.label lam π)
    (hlam : ∀ f, IsPositiveFaceMap o fun x => (lam.faceMap f x).1)
    {lam' : Surface.IdealTriangulation {x : S // x ∉ P} (Fin n') ι'}
    {label' : Sym2 C → Option ι'} {π' : C × C × C → Fin n' × Fin 3}
    (hπ' : IsCornerMap G label' lam'.side π') (hL' : HasFaceLifts p cusp label' lam' π')
    (f' : Fin n') : IsPositiveFaceMap o fun x => (lam'.faceMap f' x).1 := by
  obtain ⟨v, x, y, hcor, hπc⟩ := hπ'.surj (f', 0)
  obtain ⟨L', hL'c, hL'p, hv, hx, hy⟩ := hL' v x y hcor
  rw [hπc] at hL'p hv hx hy
  refine (T.isPositiveFaceMap_iff_sbtw hπ hL hlam lam' (c := ![v, x, y]) hL'c hL'p ?_ ?_).2 hcor.1
  · intro i j h
    have h1 := hcor.ne_fst_snd
    have h2 := hcor.ne_snd_thd
    have h3 := hcor.ne_fst_thd
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by simp [h1, h2, h3, h1.symm,
      h2.symm, h3.symm])
  · intro j
    fin_cases j
    exacts [hv, hx, hy]

end IdealTriangulation

end FareySet
