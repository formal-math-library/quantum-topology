/-
Examples and marked points of the balls with one arc directed outwards.
-/
import Canon.FurtherNotions.SurfaceGluing.ArcBalls
import Canon.FurtherNotions.SurfaceGluing.ForkBalls

/-!
# Fillings by balls with one arc directed outwards

## Main results

* `FurtherNotions.SurfaceGluing.isOutwardArcBalls_iff`: their coordinates.
* `FurtherNotions.SurfaceGluing.exists_isOutwardArcBalls`: there are such balls for every finite family
  of colours.
* `FurtherNotions.SurfaceGluing.IsOutwardArcBalls.mark`: the marked points of their boundary.
* `FurtherNotions.SurfaceGluing.IsOutwardArcBalls.exists_coupon`: their coupons.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB DefectTQFT.FRS FurtherTheory.FRSGluing
open DefectTQFT.RoundSphere (S2 ofSpace)

noncomputable section

universe w v u

namespace FurtherNotions.SurfaceGluing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {e : ∀ i, U i ≅ (U' i)ᘁ} {B : DecoratedCobordism DecoratedSurface.empty H}

/-- The coupon is a sector about the centre of the ball. -/
theorem bentCoupon_eq_sector : bentCoupon = sector := by
  funext q
  rw [sector_eq]
  rfl

/-- The balls in terms of their coordinates. -/
theorem isOutwardArcBalls_iff :
    IsOutwardArcBalls k θ sphere e B ↔ B.weight = 0 ∧
      ∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (copairing k θ (e i))) sector B Ψ := by
  rw [← bentCoupon_eq_sector]
  exact ⟨fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h0, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- **The balls exist**, for every finite family of colours. -/
theorem exists_isOutwardArcBalls [Finite ι] (e : ∀ i, U i ≅ (U' i)ᘁ) :
    ∃ (H : DecoratedSurface C) (sphere : ι → S2 → H.surface.carrier)
      (B : DecoratedCobordism DecoratedSurface.empty H), IsSpheres sphere U U' ∧
        IsOutwardArcBalls k θ sphere e B := by
  obtain ⟨H, sphere, B, h, hB⟩ := exists_isBallReading U U' fun i => copairing k θ (e i)
  exact ⟨H, sphere, B, h, isOutwardArcBalls_iff.2 hB⟩

/-- **The marked points** of a surface that consists of the spheres are positive and at the poles,
of the colour `U' i` in the north and `U i` in the south. -/
theorem IsOutwardArcBalls.mark (h : IsOutwardArcBalls k θ sphere e B)
    (hs : ∀ y, ∃ i u, sphere i u = y) {m : MarkedPoint C H.surface} (hm : m ∈ H.marks) :
    m.positive = true ∧
      ∃ i b, m.pt = sphere i (ofSpace (pole b)) ∧ m.colour = if b then U' i else U i := by
  obtain ⟨_, _, R⟩ := isOutwardArcBalls_iff.1 h
  obtain ⟨h1, h2⟩ := R.isAxisReading.mark (Or.inl rfl) hs hm
  refine ⟨?_, h2⟩
  revert h1
  cases m.positive <;> norm_num [outward]

/-- **The coupons**: each ball has one, of the colour `λ̄`. -/
theorem IsOutwardArcBalls.exists_coupon (h : IsOutwardArcBalls k θ sphere e B) (i : ι) :
    ∃ w ∈ B.graph.figure.2, w.2 = Arrow.mk (copairing k θ (e i)) := by
  obtain ⟨_, _, R⟩ := isOutwardArcBalls_iff.1 h
  obtain ⟨w, hw, hi, -⟩ := R.exists_coupon i (ofSpace (pole true))
  exact ⟨w, hw, hi⟩

end FurtherNotions.SurfaceGluing

end
