/-
Additive degrees over the zero section of the resolved conifold.
-/
import Canon.Geometry.SkeinCount.Scheme.Proofs.Degree
import Canon.Lemmas.SkeinCount.ReversedCurve

/-!
# Additive degrees

An additive degree over the zero section is not negative on the classes of positive area only if the
area of every curve is a multiple of that of the zero section.

## Main result

* `StatementNotions.CurveArea.exists_area_eq_of_additive`: the areas, if there is such a degree.
-/

open AlgebraicTopology Set SkeinsOnBranes
open ContactCurves.SkeinScheme
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.CurveArea

attribute [local instance] SphereSurface.charts SphereSurface.surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
  [IsManifold (𝓡 6) ∞ X] {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm (𝓡 6) X}

/-- **The area of a curve** is at most its degree times the area of the zero section.  Otherwise
many copies of the curve, with copies of the zero section or of its reverse, have positive area and
negative degree. -/
theorem area_le_mul_of_additive (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    {B : BraneFamily (fun _ => σ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {s : ℝ}
    {d : B.RelativeClass →+ ℤ} (hd : d (B.absoluteClass 0 (JHolomorphic.sphereClass P)) = 1)
    (hpos : ∀ (A : B.RelativeClass) (v : Curve σ (range (B.map s))), v.HasClass B s A →
      0 < v.area σ → 0 ≤ d A)
    {u : NodalMap (EuclideanSpace ℝ (Fin 6)) X}
    (hb : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)))
    (hu : ∀ p, u.componentArea σ p ≠ 0) {A : B.RelativeClass} (hA : u.HasClass B s A) :
    u.area σ ≤ d A * (sphereCurve (contMDiff_zeroSection he hP hP')).area σ := by
  obtain ⟨a, hac, ha⟩ := exists_area_homs he hP hP' B
  obtain ⟨f, hf, hfP⟩ := exists_reverse_zeroSection he hP hP'
  set c := (sphereCurve (contMDiff_zeroSection he hP hP')).area σ
  have hc : 0 < c := area_zeroSection_pos he hP hP'
  by_contra! hlt
  -- enough copies of `u` make up for the area of one sphere
  obtain ⟨m, hm⟩ := exists_nat_gt (c / (u.area σ - d A * c))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hm
    exact hc.not_gt hm
  set Z := B.absoluteClass 0 (JHolomorphic.sphereClass P)
  obtain ⟨v, hv, hvA⟩ := NodalMap.exists_curve_add_nsmul hb hb hu hu hA hA k
  obtain ⟨w, hw⟩ : ∃ w : Curve σ (range (B.map s)),
      w.HasClass B s (A + k • A + (-(k + 1) * d A - 1) • Z) := by
    have hsph {g : OnePoint ℂ → X} (hg : ContMDiff (𝓡∂ 2) (𝓡 6) ∞ g) {A' : B.RelativeClass}
        (hg' : (sphereCurve hg).HasClass B s A') (h0 : a s A' ≠ 0) (j : ℕ) :
        ∃ w : Curve σ (range (B.map s)), w.HasClass B s (A + k • A + j • A') := by
      have hempty : MapsTo (sphereCurve hg).toFun ((𝓡∂ 2).boundary (OnePoint ℂ))
          (range (B.map s)) := by
        rw [SphereSurface.boundary_eq_empty]
        exact mapsTo_empty _ _
      have : ConnectedSpace (sphereCurve hg).carrier :=
        inferInstanceAs (ConnectedSpace (OnePoint ℂ))
      obtain ⟨w, -, hw⟩ := NodalMap.exists_curve_add_nsmul v.mapsTo_boundary hempty hv
        (fun p => ((NodalMap.componentArea_eq_area p).trans (ha s _ _ hg')).trans_ne h0) hvA hg' j
      exact ⟨w, hw⟩
    obtain ⟨j, hj | hj⟩ := Int.eq_nat_or_neg (-(k + 1) * d A - 1)
    · rw [hj, natCast_zsmul]
      refine hsph (contMDiff_zeroSection he hP hP') ?_ ((hac s).trans_ne hc.ne') j
      rw [show Z = B.absoluteClass s (JHolomorphic.sphereClass P) by rw [← absoluteClass_eq B 0 s]]
      exact hasClass_sphereCurve _ B s
    · rw [hj, neg_zsmul, natCast_zsmul, ← smul_neg]
      refine hsph hf ?_ (by rw [map_neg, hac]; exact neg_ne_zero.2 hc.ne') j
      rw [← map_neg, ← hfP, absoluteClass_eq B 0 s]
      exact hasClass_sphereCurve hf B s
  have h1 := hpos _ w hw (by
    rw [ha s _ _ hw, map_add, map_add, map_nsmul, map_zsmul, hac, ← ha s _ _ hA]
    simp only [nsmul_eq_mul, zsmul_eq_mul]
    push_cast at hm ⊢
    linarith)
  rw [map_add, map_add, map_nsmul, map_zsmul, hd] at h1
  simp only [nsmul_eq_mul, smul_eq_mul] at h1
  linarith

/-- **Additive degrees.**  If an additive degree over the zero section is not negative on the
classes of curves of positive area, then the area of every connected curve is an integral multiple
of the area of the zero section. -/
theorem exists_area_eq_of_additive (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    {B : BraneFamily (fun _ => σ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {s : ℝ}
    {d : B.RelativeClass →+ ℤ} (hd : d (B.absoluteClass 0 (JHolomorphic.sphereClass P)) = 1)
    (hpos : ∀ (A : B.RelativeClass) (v : Curve σ (range (B.map s))), v.HasClass B s A →
      0 < v.area σ → 0 ≤ d A)
    (u : Curve σ (range (B.map s))) [ConnectedSpace u.carrier] :
    ∃ n : ℤ, u.area σ = n * (sphereCurve (contMDiff_zeroSection he hP hP')).area σ := by
  obtain ⟨a, -, ha⟩ := exists_area_homs he hP hP' B
  obtain ⟨A, hA, -⟩ : ∃! A : B.RelativeClass, u.HasClass B s A :=
    FurtherNotions.SkeinCountTests.existsUnique_hasClass u.mapsTo_boundary
  have hA' : u.reverse.HasClass B s (-A) := hA.reverse
  by_cases h0 : u.area σ = 0
  · exact ⟨0, by simp [h0]⟩
  refine ⟨d A, le_antisymm (area_le_mul_of_additive he hP hP' hd hpos u.mapsTo_boundary
    (fun p => (NodalMap.componentArea_eq_area p).trans_ne h0) hA) ?_⟩
  have h1 : u.reverse.area σ = -u.area σ := by
    rw [ha s _ _ hA', map_neg, ha s _ _ hA]
  have : ConnectedSpace u.reverse.carrier := ‹ConnectedSpace u.carrier›
  have h2 := area_le_mul_of_additive he hP hP' hd hpos
    (NodalMap.mapsTo_boundary_reverse u.mapsTo_boundary)
    (fun p => (NodalMap.componentArea_eq_area p).trans_ne (h1.trans_ne (neg_ne_zero.2 h0))) hA'
  rw [h1, map_neg] at h2
  push_cast at h2
  linarith

end StatementNotions.CurveArea
