/-
Ribbon mapping classes of a surface with banded points as extended morphisms.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Lemmas.Checks.BandedArcs
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# Ribbon mapping classes are extended morphisms

A banded point of a surface is a small oriented interval with a colour.  Its first end, with the
direction and the colour of the interval, is a marked point.  The diffeomorphisms which preserve the
banded points carry these marks over, and so do the stages of their isotopies.

## Main definitions and results

* `FurtherNotions.MarkedExtendedSurface.ofBandedPoints P`: the extended surface marked at the first ends
  of the banded points.
* `FurtherNotions.MarkedExtendedSurface.ofRibbonClass φ`: the extended morphism of an extended mapping
  class of the surface with banded points.
* `FurtherNotions.MarkedExtendedSurface.fst_ofRibbonClass_mul`: the classes compose.
-/

open BordismB Set StatementNotions WRT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.MarkedExtendedSurface

variable {S : ExtendedSurface} (P : BandedPoints S)

/-- The velocity of the interval number `i` at its first end. -/
def velocity (i : Fin P.count) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (P.interval i) (Icc (-1) 1) (-1) (1 : ℝ)

/-- It does not vanish. -/
theorem velocity_ne_zero (i : Fin P.count) : velocity P i ≠ 0 := fun h =>
  P.mfderivWithin_interval_ne_zero i (-1) (by simp) (ContinuousLinearMap.ext_ring h)

/-- The extended surface marked at the first ends of the banded points, with the directions and the
colours of their intervals. -/
def ofBandedPoints : MarkedExtendedSurface where
  toExtendedSurface := S
  points := Finset.univ.map ⟨fun i => P.interval i (-1), fun i j h =>
    (P.interval_injective i j (-1) (by simp) (-1) (by simp) h).1⟩
  ray p := rayOfNeZero ℝ (velocity P (Finset.mem_map.1 p.2).choose) (velocity_ne_zero P _)
  colour p := P.colour (Finset.mem_map.1 p.2).choose

variable {P}

/-- The marked points are the first ends of the intervals. -/
theorem mem_ofBandedPoints {x : S.surface.carrier} :
    x ∈ (ofBandedPoints P).points ↔ ∃ i, P.interval i (-1) = x :=
  Finset.mem_map.trans (exists_congr fun i => and_iff_right (Finset.mem_univ i))

/-- The colour and the direction at the first end of an interval. -/
theorem ofBandedPoints_apply {x : S.surface.carrier} (hx : x ∈ (ofBandedPoints P).points)
    {i : Fin P.count} (h : P.interval i (-1) = x) :
    (ofBandedPoints P).colour ⟨x, hx⟩ = P.colour i ∧
      ((ofBandedPoints P).ray ⟨x, hx⟩ : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) =
        rayOfNeZero ℝ (velocity P i) (velocity_ne_zero P i) := by
  have hi : (Finset.mem_map.1 hx).choose = i :=
    (P.interval_injective _ i (-1) (by simp) (-1) (by simp)
      ((Finset.mem_map.1 hx).choose_spec.2.trans h.symm)).1
  exact ⟨congrArg P.colour hi, by subst hi; rfl⟩

/-- A diffeomorphism which preserves the orientation and the banded points carries their first ends
over, with the directions and the colours. -/
theorem isMarkedDiffeo_ofBandedPoints (f : PreservingDiffeo P) :
    IsMarkedDiffeo (ofBandedPoints P) (ofBandedPoints P) f.1.1 := by
  obtain ⟨⟨f, hfo⟩, hf⟩ := f
  obtain ⟨σ, ψ, hc, hψ⟩ := (Checks.BandedArcs.isPreserved_iff P f).1 hf
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hend : ∀ i, P.interval (σ i) (-1) = f (P.interval i (-1)) := fun i => by
    rw [(hψ i).2.2.2.2 _ hm, (hψ i).2.2.1]
  refine isMarkedDiffeo_iff.2 ⟨hfo, fun x hx => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨i, rfl⟩ := mem_ofBandedPoints.1 hx
    refine mem_ofBandedPoints.2 ⟨σ.symm i, (f.symm_apply_apply _).symm.trans (congrArg f.symm ?_)⟩
    rw [← hend, σ.apply_symm_apply]
  · obtain ⟨i, rfl⟩ := mem_ofBandedPoints.1 hp
    have hp' : f (P.interval i (-1)) ∈ (ofBandedPoints P).points :=
      mem_ofBandedPoints.2 ⟨σ i, hend i⟩
    obtain ⟨c₁, r₁⟩ := ofBandedPoints_apply hp rfl
    obtain ⟨c₂, r₂⟩ := ofBandedPoints_apply hp' (hend i)
    refine ⟨hp', c₂.trans ((hc i).trans c₁.symm), r₂.trans ?_⟩
    refine Eq.trans ?_ (congrArg (Module.Ray.map _) r₁.symm)
    refine ((Manifold.map_mfderiv_rayOfNeZero_eq_iff f (by simp) (P.interval i (-1))
      (velocity_ne_zero P i) (velocity_ne_zero P (σ i))).2 ?_).symm
    obtain ⟨hs, hpos, h₀, h₁, he⟩ := hψ i
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) (-1) :=
      (uniqueDiffOn_Icc (by norm_num) _ hm).uniqueMDiffWithinAt
    have hd (j) : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (P.interval j) (Icc (-1) 1) (-1) :=
      (P.contMDiffOn_interval j _ hm).mdifferentiableWithinAt (by simp)
    have hψd : DifferentiableAt ℝ (ψ i) (-1) := hs.differentiable (by simp) _
    have e₁ := mfderiv_comp_mfderivWithin (-1) (f.contMDiff.mdifferentiableAt (by simp)) (hd i) hu
    have e₂ := mfderivWithin_comp_of_eq (hd (σ i))
      hψd.mdifferentiableAt.mdifferentiableWithinAt
      (fun t ht => Checks.BandedArcs.image_reparam hs hpos h₀ h₁ ▸ mem_image_of_mem _ ht) hu h₀
    have e : mfderiv (𝓡 2) (𝓡 2) f (P.interval i (-1)) (velocity P i) =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (P.interval (σ i)) (Icc (-1) 1) (-1)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ i) (Icc (-1) 1) (-1) (1 : ℝ)) :=
      DFunLike.congr_fun (e₁.symm.trans ((mfderivWithin_congr_of_mem he hm).trans e₂)) (1 : ℝ)
    have e' : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ i) (Icc (-1) 1) (-1) (1 : ℝ) =
        deriv (ψ i) (-1) • (1 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin, hψd.fderivWithin (uniqueDiffOn_Icc (by norm_num) _ hm),
        smul_eq_mul, mul_one]
      rfl
    have e'' : mfderiv (𝓡 2) (𝓡 2) f (P.interval i (-1)) (velocity P i) =
        deriv (ψ i) (-1) • velocity P (σ i) :=
      (e.trans (congrArg _ e')).trans (ContinuousLinearMap.map_smul
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (P.interval (σ i)) (Icc (-1) 1) (-1)) _ _)
    rw [e'']
    exact SameRay.sameRay_pos_smul_left _ (hpos _ hm)

/-- The extended morphism of an extended mapping class of the surface with banded points: the same
diffeomorphism and the same integer. -/
def ofRibbonClass (φ : RibbonExtendedClass P) :
    ExtendedMorphism (ofBandedPoints P) (ofBandedPoints P) :=
  (Quot.map (fun f => ⟨f.1.1, isMarkedDiffeo_ofBandedPoints f⟩) (fun _ _ ⟨F, hF, h₀, h₁⟩ =>
    ⟨fun t => ⟨(F t).1.1, isMarkedDiffeo_ofBandedPoints (F t)⟩, hF, h₀ ▸ rfl, h₁ ▸ rfl⟩) φ.1, φ.2)

/-- The class of a product is the composite of the classes. -/
theorem fst_ofRibbonClass_mul (g f : RibbonExtendedClass P) :
    (ofRibbonClass (g * f)).1 = (ofRibbonClass g).1.comp (ofRibbonClass f).1 := by
  obtain ⟨⟨g⟩, k⟩ := g
  obtain ⟨⟨f⟩, n⟩ := f
  rfl

end FurtherNotions.MarkedExtendedSurface
