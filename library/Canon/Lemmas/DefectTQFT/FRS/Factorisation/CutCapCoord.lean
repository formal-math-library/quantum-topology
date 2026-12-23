/-
The caps of a world sheet cut along a circle in the coordinates of their equatorial planes.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapCoord
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Retraction
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart

/-!
# Caps of a cut over their equatorial planes

The open caps glued into a world sheet cut along a circle are images of the open unit disc of the
plane by injective local diffeomorphisms, the poles the images of the origin, and small discs
around the poles have charts in which these coordinates are translated into the half plane.

## Main definitions

* `DefectTQFT.FRS.CircleCut.capDisc Y b w`: the point of a cap over `w`.

## Main results

* `DefectTQFT.FRS.CircleCut.isLocalDiffeomorphAt_capDisc`: the coordinates.
* `DefectTQFT.FRS.CircleCut.exists_capChart`: the charts around the poles.
-/

open CategoryTheory Set Function Metric
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The unit disc as a chart of the sphere. -/
theorem isLocalDiffeomorphAt_ofSpace_capPoint {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (ofSpace ∘ capPoint b) w := by
  have hs : ∀ {y}, y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → sqLength (capPoint b y) = 1 :=
    fun hy => (capPoint_mem hy).1.1
  have hc : ∀ {y}, y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ (ofSpace ∘ capPoint b) y := fun hy =>
    (contMDiffAt_ofSpace ((hs hy).symm ▸ one_pos)).comp _ (contDiffAt_capPoint hy).contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ((isOpen_ball.eventually_mem hw).mono fun y hy => hc hy)
    ?_
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (ofSpace ∘ capPoint b) w with hL
  have hinj : Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have heq : spacePoint ∘ (ofSpace ∘ capPoint b) =ᶠ[𝓝 w] capPoint b :=
      (isOpen_ball.eventually_mem hw).mono fun y hy => spacePoint_ofSpace (hs hy)
    have h : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (spacePoint ∘ (ofSpace ∘ capPoint b)) w v = 0 := by
      refine (mfderiv_comp_apply w (contMDiff_spacePoint.mdifferentiable (by simp) _)
        ((hc hw).mdifferentiableAt (by simp)) v).trans ?_
      exact (congrArg _ hv).trans (map_zero _)
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv] at h
    have h' := h.symm.trans (fderiv_capPoint hw v)
    ext k
    fin_cases k
    · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h').symm
    · exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h').symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ}
  {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}

namespace CircleCut

variable (Y : CircleCut X f ε i j i' j' φ φ')

/-- The point of a cap over the point `w` of the unit disc. -/
def capDisc (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) : Y.sheet.carrier :=
  Y.cap b (capPoint b w)

theorem capPoint_mem_sphereCap (hε : 0 < ε) {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) : capPoint b w ∈ sphereCap ε b :=
  hemisphere_subset_sphereCap hε b (capPoint_mem hw).1

theorem capDisc_zero (b : Bool) : Y.capDisc b 0 = Y.cap b (pole b) := by
  refine congrArg (Y.cap b) ?_
  cases b <;> simp [capPoint, pole, side]

theorem capDisc_eq_iff (hε : 0 < ε) {b c : Bool} {w w' : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) (hw' : w' ∈ ball 0 1) :
    Y.capDisc b w = Y.capDisc c w' ↔ b = c ∧ w = w' := by
  refine ⟨fun h => ?_, fun ⟨hb, hww⟩ => by rw [hb, hww]⟩
  obtain ⟨rfl, e⟩ := Y.cap_injective b c _ _ (capPoint_mem_sphereCap hε hw)
    (capPoint_mem_sphereCap hε hw') h
  exact ⟨rfl, capPoint_injective b e⟩

theorem injOn_capDisc (hε : 0 < ε) (b : Bool) : InjOn (Y.capDisc b) (ball 0 1) :=
  fun _ hw _ hw' h => ((Y.capDisc_eq_iff hε hw hw').1 h).2

theorem capDisc_mem_interior (hε : 0 < ε) {b : Bool} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) : Y.capDisc b w ∈ (𝓡∂ 2).interior Y.sheet.carrier :=
  (Y.cap_positive b _ (capPoint_mem_sphereCap hε hw)).1

/-- The coordinates of a cap are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_capDisc (hε : 0 < ε) (b : Bool) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (Y.capDisc b) w := by
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_ofSpace_capPoint hw)
      (Y.isLocalDiffeomorphAt_cap b (capPoint_mem_sphereCap hε hw))) ?_
  exact (isOpen_ball.eventually_mem hw).mono fun y hy =>
    congrArg (Y.cap b) (spacePoint_ofSpace (capPoint_mem hy).1.1)

/-- The germ of a new insertion in these coordinates. -/
theorem exists_bulkVec_capDisc (hε : 0 < ε) (b : Bool) :
    ∃ c > (0 : ℝ), tangentCoord (Y.sheet.bulkVec (Y.bulkEquiv (Sum.inr b))) =
      c • tangentCoord (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (Y.capDisc b) 0
        (EuclideanSpace.single 0 (-side b))) := by
  obtain ⟨c, hc, h⟩ := (Y.bulk_new b).2
  refine ⟨c, hc, h.trans ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 1 := mem_ball_self one_pos
  have e : capPoint b 0 = pole b := by cases b <;> simp [capPoint, pole, side]
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hm := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (g := Y.cap b) (f := capPoint b)
    ((hs.contMDiffAt (hO.mem_nhds (hsub (capPoint_mem_sphereCap hε h0)))).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0))
    ((contDiffAt_capPoint h0).contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    (EuclideanSpace.single 0 (-side b))
  have hv : fderiv ℝ (capPoint b) 0 (EuclideanSpace.single 0 (-side b)) =
      (-side b, (0 : ℝ), (0 : ℝ)) := by
    rw [fderiv_capPoint h0]
    simp
  erw [mfderiv_eq_fderiv, hv, e] at hm
  exact congrArg (c • ·) (congrArg tangentCoord hm.symm)

/-- **Charts around the poles**: the coordinates moved into the half plane. -/
theorem exists_capChart (hε : 0 < ε) (b : Bool) {s : ℝ} (hs : s ≤ 1) :
    ∃ e : OpenPartialHomeomorph Y.sheet.carrier (EuclideanHalfSpace 2),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y.sheet.carrier ∧
      e.source = Y.capDisc b '' ball 0 s ∧
      ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) s,
        e.extend (𝓡∂ 2) (Y.capDisc b w) = w + EuclideanSpace.single 0 2 :=
  DefectTQFT.exists_planeChart hs
    (fun w hw => Y.isLocalDiffeomorphAt_capDisc hε b (ball_subset_ball hs hw))
    ((Y.injOn_capDisc hε b).mono (ball_subset_ball hs))

end CircleCut

end DefectTQFT.FRS

end
