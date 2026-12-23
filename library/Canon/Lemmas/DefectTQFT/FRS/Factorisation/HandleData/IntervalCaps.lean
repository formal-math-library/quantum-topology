/-
The caps over the half-discs of an interval cut.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.IntervalLifts

/-!
# Caps of an interval cut

The lifts of the half-discs are disjoint embeddings of parts of the sphere; their hemispheres
cover exactly the points of the double which do not lie over the rest of the sheet, and the images
of the poles carry vertical vectors pointing upwards.

## Main results

* `DefectTQFT.FRS.IntervalCut.capLift_injective`: the caps are disjoint.
* `DefectTQFT.FRS.IntervalCut.notMem_rest_iff`: what the hemispheres cover.
* `DefectTQFT.FRS.IntervalCut.capLift_pole`: the vector at a pole.
-/

open CategoryTheory BordismB
open DefectTQFT.FlatDisc DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Over a hemisphere lies a closed half of the disc. -/
theorem planeLin_mem_discCap {r : ℝ} (hr : 0 < r) {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ hemisphere b) : planeLin (spacePoint (ofSpace p)) ∈ discCap r b := by
  refine ⟨planeLin_mem (ofSpace p), ?_⟩
  rw [FlatDisc.spacePoint_ofSpace (show sqLength p = 1 from hp.1)]
  exact lt_of_lt_of_le (neg_lt_zero.2 hr) (show 0 ≤ side b * p.2.2 from hp.2)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
  {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {E : Double Y.sheet}
  {c : Bool → S2 → E.surface.surface.carrier}
  (hc : ∀ b, ∀ u, planeLin (spacePoint u) ∈ discCap r b →
    (E.incl (c b u)).1 = Y.cap b (planeLin (spacePoint u)) ∧
      SignType.sign (E.incl (c b u)).2 = SignType.sign (flatSide u) ∧
      ContMDiffAt (𝓡 2) (𝓡 2) ∞ (c b) u ∧
      (ClosedOrientedManifold.sphere 2).orientation.PreservesAt E.surface.surface.orientation
        (c b) u)
include hc

/-- The caps are injective and disjoint. -/
theorem IntervalCut.capLift_injective {b b' : Bool} {u u' : S2}
    (hu : planeLin (spacePoint u) ∈ discCap r b) (hu' : planeLin (spacePoint u') ∈ discCap r b')
    (h : c b u = c b' u') : b = b' ∧ u = u' := by
  obtain ⟨h1, h2, -⟩ := hc b u hu
  obtain ⟨h1', h2', -⟩ := hc b' u' hu'
  obtain ⟨hb, hp⟩ := Y.cap_injective b b' _ _ hu hu'
    ((h1.symm.trans (congrArg (fun s => (E.incl s).1) h)).trans h1')
  exact ⟨hb, isDoubling_flatIncl.eq_of (congrArg flatPt hp)
    ((h2.symm.trans (congrArg (fun s => SignType.sign (E.incl s).2) h)).trans h2')⟩

/-- A point of the double is off the hemispheres exactly when it lies over the rest. -/
theorem IntervalCut.notMem_rest_iff (hf : IsIntervalCollar X f r M N)
    (s : E.surface.surface.carrier) : (E.incl s).1 ∉ Y.rest '' (f '' chord)ᶜ ↔
      ∃ b, ∃ p ∈ hemisphere b, c b (ofSpace p) = s := by
  constructor
  · intro hs
    obtain ⟨b, q, hq, he⟩ := (Y.cover (E.incl s).1).resolve_left fun ⟨x, hx, e⟩ => hs ⟨x, hx, e⟩
    have hq0 : 0 ≤ side b * q.2 := by
      by_contra hlt
      have habs : |q.2| < r := by
        have h1 : |side b * q.2| < r := abs_lt.2 ⟨hq.2, by linarith [not_le.1 hlt, hf.width.1]⟩
        cases b <;> simpa [side] using h1
      have hx : f q ∉ f '' chord := by
        rintro ⟨z, hz, hze⟩
        have hz' : z ∈ discStrip r := ⟨hz.1, by rw [hz.2, abs_zero]; exact hf.width.1⟩
        have := hf.injOn hz' ⟨hq.1, habs⟩ hze
        exact hlt (by rw [← this, hz.2, mul_zero])
      exact hs ⟨f q, hx, ((Y.overlap _ hx b q hq).2 ⟨not_le.1 hlt, rfl⟩).trans he⟩
    obtain ⟨u, hu1, hu2⟩ := isDoubling_flatIncl.exists_over (y := flatPt q)
      (σ := SignType.sign (E.incl s).2) (by
        rw [sign_eq_zero_iff, E.isDoubling.snd_eq_zero_iff, ← he, (Y.cap_positive b q hq).1,
          FlatDisc.mem_boundary_iff, flatCoord_flatPt hq.1])
    have hplane : planeLin (spacePoint u) = q :=
      ((flatCoord_flatProj u).symm.trans (congrArg flatCoord hu1)).trans (flatCoord_flatPt hq.1)
    refine ⟨b, spacePoint u, ⟨sqLength_spacePoint u, ?_⟩, ?_⟩
    · exact le_of_le_of_eq hq0
        (congrArg (fun z : ℝ × ℝ => side b * z.2) hplane).symm
    · rw [ofSpace_spacePoint]
      obtain ⟨h1, h2, -⟩ := hc b u (hplane ▸ hq)
      exact E.isDoubling.eq_of (h1.trans ((congrArg (Y.cap b) hplane).trans he))
        (h2.trans hu2)
  · rintro ⟨b, p, hp, rfl⟩ ⟨x, hx, e⟩
    have hmem := planeLin_mem_discCap hf.width.1 hp
    have h := ((Y.overlap x hx b _ hmem).1 (e.trans (hc b _ hmem).1)).1
    rw [FlatDisc.spacePoint_ofSpace (show sqLength p = 1 from hp.1)] at h
    exact absurd (show 0 ≤ side b * p.2.2 from hp.2) (not_le.2 h)

/-- At a pole the vector `(0, 1, 0)` goes to a vertical vector which points upwards. -/
theorem IntervalCut.capLift_pole (hf : IsIntervalCollar X f r M N) (b : Bool) :
    E.incl (c b (ofSpace (pole b))) = (Y.cap b (0, side b), 0) ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (c b (ofSpace (pole b)))
          (mfderiv (𝓡 2) (𝓡 2) (c b) (ofSpace (pole b))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) (0, 1, 0))) = 0 ∧
      0 < rateAlong (fun y => (E.incl y).2) (c b (ofSpace (pole b)))
          (mfderiv (𝓡 2) (𝓡 2) (c b) (ofSpace (pole b))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) (0, 1, 0))) := by
  set u := ofSpace (pole b) with hu_def
  have hq : sqLength (pole b) = 1 := by cases b <;> norm_num [pole, sqLength]
  have hp : pole b ∈ hemisphere b := ⟨hq, by cases b <;> norm_num [pole]⟩
  have hmem := planeLin_mem_discCap hf.width.1 hp
  obtain ⟨h1, h2, hcs, -⟩ := hc b u hmem
  have hplane : planeLin (spacePoint u) = (0, side b) := by
    rw [hu_def, FlatDisc.spacePoint_ofSpace hq]
    cases b <;> simp [planeLin, pole, side]
  have hside : flatSide u = 0 := by
    rw [hu_def, flatSide, FlatDisc.spacePoint_ofSpace hq]
    simp [sideLin, pole]
  set w : TangentSpace (𝓡 2) u := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (pole b) (0, 1, 0)
  have hw : spaceRate u w = (0, 1, 0) :=
    spaceRate_ofSpace hq (by simp [pole])
  have hV : ∀ᶠ y in 𝓝 u, planeLin (spacePoint y) ∈ discCap r b := by
    have ho : IsOpen {y : S2 | -r < side b * (planeLin (spacePoint y)).2} :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_snd.comp (planeLin.continuous.comp contMDiff_spacePoint.continuous)))
    exact (ho.eventually_mem hmem.2).mono fun y hy => ⟨planeLin_mem y, hy⟩
  have hφ : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (Y.cap b ∘ flatCoord) (flatProj u) :=
    Y.isLocalDiffeomorphAt_cap b hmem
  obtain ⟨-, -, hrate⟩ := isDoubling_flatIncl.lift_smooth E.isDoubling
    (g := c b) (φ := Y.cap b ∘ flatCoord) (s := u)
    (hV.mono fun y hy => ⟨(hc b y hy).1.trans (congrArg (Y.cap b) (flatCoord_flatProj y).symm),
      (hc b y hy).2.1⟩) hφ
  obtain ⟨a, ha, hrate⟩ := hrate hside
  refine ⟨Prod.ext (h1.trans (congrArg (Y.cap b) hplane)) (sign_eq_zero_iff.1 ?_), ?_, ?_⟩
  · rw [h2, hside, sign_zero]
  · have hd : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (E.incl y).1) (c b u) :=
      (contMDiff_fst.comp E.contMDiff_incl).mdifferentiableAt (by simp)
    refine (mfderiv_comp_apply u hd (hcs.mdifferentiableAt (by simp)) w).symm.trans ?_
    have he : (fun y => (E.incl y).1) ∘ c b =ᶠ[𝓝 u] (Y.cap b ∘ flatCoord) ∘ flatProj :=
      hV.mono fun y hy => (hc b y hy).1.trans (congrArg (Y.cap b) (flatCoord_flatProj y).symm)
    rw [he.mfderiv_eq]
    refine (mfderiv_comp_apply u (hφ.mdifferentiableAt (by simp))
      (contMDiff_flatProj.mdifferentiable (by simp) u) w).trans ?_
    have h0 : mfderiv (𝓡 2) (𝓡∂ 2) flatProj u w = 0 := eq_zero_of_flatDeriv (by
      rw [flatDeriv_flatProj, hw]
      simp [planeLin])
    rw [h0]
    exact map_zero _
  · refine lt_of_lt_of_eq (mul_pos ha ?_) (hrate w).symm
    show 0 < rateAlong flatSide u w
    rw [rateAlong_flatSide, hw]
    simp [sideLin]

end DefectTQFT.FRS

end
