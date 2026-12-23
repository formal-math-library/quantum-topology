/-
The inverse of the coordinates of a two-point disc.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.FlatDisc
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift

/-!
# The chart of a two-point disc

The coordinates of a two-point disc identify its sheet with the flat disc.  Their inverse is
smooth up to the circle and reverses nothing: pairs are positive when they turn clockwise.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.pt`: the point with the given coordinates.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.exists_diffeomorph`: the sheet is the flat disc.
* `DefectTQFT.FRS.TwoPointDisc.isPositivePair_iff`: positive pairs turn clockwise.
-/

open CategoryTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- The differential of the coordinates. -/
def rate {x : T.sheet.carrier} (v : TangentSpace (𝓡∂ 2) x) : ℝ × ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord x v

/-- The differential of the coordinates has no kernel. -/
theorem eq_zero_of_rate {x : T.sheet.carrier} {v : TangentSpace (𝓡∂ 2) x} (h : T.rate v = 0) :
    v = 0 := by
  by_contra hv
  obtain ⟨u, hu, -⟩ := exists_isPositivePair T.sheet.orientation x hv
  have h2 : (T.rate u).1 * (T.rate v).2 - (T.rate u).2 * (T.rate v).1 < 0 :=
    T.coord_positive x u v hu
  rw [h, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_zero, sub_zero] at h2
  exact lt_irrefl _ h2

theorem coord_mem (x : T.sheet.carrier) : T.coord x ∈ unitDisc :=
  T.coord_range ▸ mem_range_self x

/-- The sheet is the flat disc, the coordinates being the flat ones. -/
theorem exists_diffeomorph :
    ∃ g : FlatDisc.Carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ T.sheet.carrier,
      ∀ s, T.coord (g s) = FlatDisc.flatCoord s := by
  refine Manifold.exists_diffeomorph_comp_eq (J := 𝓘(ℝ, ℝ × ℝ)) (J' := 𝓘(ℝ, ℝ × ℝ))
    FlatDisc.contMDiff_flatCoord FlatDisc.flatCoord_injective (fun x v w h => ?_) T.coord_smooth
    T.coord_injective (fun x v w h => ?_) (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞) ?_
  · refine sub_eq_zero.1 (FlatDisc.eq_zero_of_flatDeriv ?_)
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) FlatDisc.flatCoord x (v - w) = 0
    rw [map_sub, h, sub_self]
  · refine sub_eq_zero.1 (T.eq_zero_of_rate ?_)
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord x (v - w) = 0
    rw [map_sub, h, sub_self]
  · rw [Diffeomorph.coe_refl, image_id, FlatDisc.range_flatCoord, T.coord_range]
    rfl

/-- The point of the sheet with the given coordinates, if they lie in the disc. -/
def pt (p : ℝ × ℝ) : T.sheet.carrier :=
  T.exists_diffeomorph.choose (FlatDisc.flatPt p)

theorem coord_pt {p : ℝ × ℝ} (hp : p ∈ unitDisc) : T.coord (T.pt p) = p :=
  (T.exists_diffeomorph.choose_spec _).trans (FlatDisc.flatCoord_flatPt hp)

theorem pt_coord (x : T.sheet.carrier) : T.pt (T.coord x) = x :=
  T.coord_injective (T.coord_pt (T.coord_mem x))

theorem injOn_pt : InjOn T.pt unitDisc := fun p hp q hq h => by
  rw [← T.coord_pt hp, h, T.coord_pt hq]

/-- The inverse of the coordinates is smooth up to the circle. -/
theorem contMDiffOn_pt : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ T.pt unitDisc :=
  T.exists_diffeomorph.choose.contMDiff.comp_contMDiffOn FlatDisc.contMDiffOn_flatPt

/-- The boundary is the circle. -/
theorem mem_boundary_iff (x : T.sheet.carrier) :
    x ∈ (𝓡∂ 2).boundary T.sheet.carrier ↔ (T.coord x).1 ^ 2 + (T.coord x).2 ^ 2 = 1 := by
  obtain ⟨g, hg⟩ := T.exists_diffeomorph
  obtain ⟨s, rfl⟩ := g.surjective x
  show g s ∈ (𝓡∂ 2).boundary T.sheet.carrier ↔ (T.coord (g s)).1 ^ 2 + (T.coord (g s)).2 ^ 2 = 1
  rw [hg, ← FlatDisc.mem_boundary_iff, ← mem_preimage,
    IsLocalDiffeomorph.preimage_boundary (by simp) g.isLocalDiffeomorph]

theorem mem_interior_iff (x : T.sheet.carrier) :
    x ∈ (𝓡∂ 2).interior T.sheet.carrier ↔ (T.coord x).1 ^ 2 + (T.coord x).2 ^ 2 < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_iff]
  exact ⟨fun h => lt_of_le_of_ne (T.coord_mem x) h, fun h => h.ne⟩

theorem pt_mem_interior {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1) :
    T.pt p ∈ (𝓡∂ 2).interior T.sheet.carrier := by
  rwa [mem_interior_iff, T.coord_pt hp.le]

theorem rate_smul {x : T.sheet.carrier} (c : ℝ) (v : TangentSpace (𝓡∂ 2) x) :
    T.rate (c • v) = c • T.rate v :=
  map_smul _ c v

/-- A pair is positive exactly when it turns clockwise in the coordinates. -/
theorem isPositivePair_iff {x : T.sheet.carrier} (u v : TangentSpace (𝓡∂ 2) x) :
    IsPositivePair T.sheet.orientation x u v ↔
      (T.rate u).1 * (T.rate v).2 - (T.rate u).2 * (T.rate v).1 < 0 := by
  refine ⟨T.coord_positive x u v, fun h => ?_⟩
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair T.sheet.orientation x
  by_contra hn
  rw [hσ, not_lt] at hn
  rcases hn.lt_or_eq with hn | hn
  · have h' : IsPositivePair T.sheet.orientation x v u := by
      rw [hσ, area_swap]
      linarith
    have := T.coord_positive x v u h'
    change (T.rate v).1 * (T.rate u).2 - (T.rate v).2 * (T.rate u).1 < 0 at this
    linarith
  · have ha : area (tangentCoord u) (tangentCoord v) = 0 :=
      (mul_eq_zero.1 hn).resolve_left hσ0
    obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℝ, (a, b) ≠ 0 ∧ a • u + b • v = 0 := by
      set p := tangentCoord u
      set q := tangentCoord v
      have ha' : p 0 * q 1 - p 1 * q 0 = 0 := ha
      by_cases hp : p = 0
      · exact ⟨1, 0, by simp, by simpa using (show u = 0 from hp)⟩
      by_cases h0 : p 0 = 0
      · have h1 : p 1 ≠ 0 := fun h1 => hp (PiLp.ext fun i => by fin_cases i <;> simp [h0, h1])
        have hq : q 0 = 0 := by
          simp only [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at ha'
          exact ha'.resolve_left h1
        refine ⟨q 1, -p 1, by simp [h1], show q 1 • p + -p 1 • q = 0 from PiLp.ext fun i => ?_⟩
        fin_cases i <;> simp [h0, hq]
        ring
      · refine ⟨q 0, -p 0, by simp [h0], show q 0 • p + -p 0 • q = 0 from PiLp.ext fun i => ?_⟩
        fin_cases i
        · simp
          ring
        · simp
          linarith
    have e : a • T.rate u + b • T.rate v = 0 := by
      have h1 : T.rate (a • u + b • v) = 0 := by rw [hz]; exact map_zero _
      rw [← T.rate_smul, ← T.rate_smul]
      exact (map_add _ _ _).symm.trans h1
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul] at e1 e2
    have k1 : a * ((T.rate u).1 * (T.rate v).2 - (T.rate u).2 * (T.rate v).1) = 0 := by
      linear_combination (T.rate v).2 * e1 - (T.rate v).1 * e2
    have k2 : b * ((T.rate u).1 * (T.rate v).2 - (T.rate u).2 * (T.rate v).1) = 0 := by
      linear_combination (T.rate u).1 * e2 - (T.rate u).2 * e1
    exact hab (Prod.ext ((mul_eq_zero.1 k1).resolve_right h.ne)
      ((mul_eq_zero.1 k2).resolve_right h.ne))

/-- The coordinates undo the differential of their inverse. -/
theorem rate_mfderiv_pt {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 < 1) (v : ℝ × ℝ) :
    T.rate (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p v) = v := by
  have hU : {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1} ∈ 𝓝 p :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p :=
    (((T.contMDiffOn_pt p hp.le).contMDiffAt
      (Filter.mem_of_superset hU fun q hq => le_of_lt (α := ℝ) hq))).mdifferentiableAt (by simp)
  have h := mfderiv_comp p (T.coord_smooth.mdifferentiableAt (by simp)) hd
  have hev : T.coord ∘ T.pt =ᶠ[𝓝 p] id :=
    Filter.eventually_of_mem hU fun q hq => T.coord_pt (le_of_lt (α := ℝ) hq)
  rw [hev.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

end DefectTQFT.FRS.TwoPointDisc

end
