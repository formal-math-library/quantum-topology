/-
The degree of curves in the flat part of the resolved conifold, by their hits.
-/
import Canon.Lemmas.BareCurves.Degree.Classes
import Canon.Lemmas.BareCurves.Degree.FieldHits
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Path.FlatMap
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree

/-!
# The degree of curves in the flat part

The curves in the resolved conifold with boundary on the shifted conormal of a knot that stay in the
flat part have the degree that their hits with the sheets over the zero section of the cotangent
bundle say.

## Main results

* `BareCurves.isEmbedding_flatPoint`: the cotangent bundle is embedded.
* `BareCurves.IsFlatConormal.exists_isDegree`: the degree is the number of hits.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic KnotContact Manifold Metric Set SkeinCount
open Topology TopologicalSpace
open Homfly (Annulus.region)
open scoped RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The cotangent bundle of three-space, without its zero section, is embedded in the resolved
conifold. -/
theorem isEmbedding_flatPoint : IsEmbedding fun q : {q : Phase // q.2 ≠ 0} => flatPoint q := by
  obtain ⟨φ, hφ, hs, hi, ho, -⟩ := exists_flatMap ConifoldProduct.isSmoothEmbedding_embed
    ConifoldProduct.range_embed
  have h1 : IsOpenEmbedding fun q : {q : Phase // q.2 ≠ 0} => φ q :=
    .of_continuous_injective_isOpenMap hs.continuousOn.domRestrict
      (fun p q h => Subtype.ext (hi p.2 q.2 h)) fun O hO => by
        have h2 := ho _ ((isOpen_ne_fun continuous_snd
          continuous_const).isOpenEmbedding_subtypeVal.isOpenMap O hO) (by
            rintro _ ⟨q, -, rfl⟩
            exact q.2)
        rwa [image_image] at h2
  rw [← funext fun q : {q : Phase // q.2 ≠ 0} => hφ q q.2]
  exact ConifoldProduct.isSmoothEmbedding_embed.isEmbedding.comp h1.isEmbedding

/-- The covectors of length one at the origin lie over the sphere. -/
private theorem fst_flatPoint_zero {y : Space} (hy : ‖y‖ = 1) :
    (flatPoint (0, y)).1 = ![-y 2, -y 1, -y 0] := by
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_spherePoint 0
  obtain ⟨a, ha⟩ : ∃ a, a = ((!₂[-1, 0, 0, 0], (1 / 2 : ℝ) • !₂[0, y 0, y 1, y 2]) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) := ⟨_, rfl⟩
  have h1 : flatPoint (0, y) = conifoldMap a := by
    have h3 : spherePoint 0 = !₂[-1, 0, 0, 0] := (spherePoint_apply 0).trans (by simp)
    rw [flatPoint, hD.fderiv, hDu, h3, ha]
    congr 2
    ext i
    fin_cases i <;> simp <;> ring
  have h2 : ‖a.2‖ = 1 / 2 := by
    have h3 : ‖(!₂[0, y 0, y 1, y 2] : EuclideanSpace ℝ (Fin 4))‖ = ‖y‖ := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    rw [ha, norm_smul, h3, hy]
    norm_num
  have h3 : a ∈ cotangentSphere := by
    subst ha
    exact ⟨by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four],
      by simp [PiLp.inner_apply, Fin.sum_univ_four]⟩
  have h4 : a.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; norm_num)
  have h5 := sum_normSq_coneLift h3 h4
  have h6 : √(1 / 2) ≠ 0 := by positivity
  have h7 : √(1 / 2) * √(1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  rw [h1, conifoldMap_eq h3 h4]
  simp only [coneLift, columnLine] at h5 ⊢
  rw [h5]
  simp only [quadricMatrix, conePoint, h2, Fin.sum_univ_two]
  generalize √(1 / 2) = s at h6 h7
  subst ha
  ext i
  fin_cases i <;> simp [Complex.normSq_apply] <;> field_simp <;> ring

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {e : X → Coord} {i : thickening Annulus.region → X}

/-- A half turn of the sphere about the axis `(1, 0, 1)` is the end of a rotation. -/
private theorem exists_halfTurn : ∃ R : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
    Continuous (fun q : ℝ × (Fin 3 → ℝ) => R q.1 q.2) ∧ (∀ n, R 0 n = n) ∧
      (∀ n, R 1 n = ![n 2, -n 1, n 0]) ∧ ∀ t n, R t n ⬝ᵥ R t n = n ⬝ᵥ n := by
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  refine ⟨fun t n => ![(n 0 + n 2 + (n 0 - n 2) * Real.cos (Real.pi * t) -
      √2 * n 1 * Real.sin (Real.pi * t)) / 2,
    √2 / 2 * (n 0 - n 2) * Real.sin (Real.pi * t) + n 1 * Real.cos (Real.pi * t),
    (n 0 + n 2 - (n 0 - n 2) * Real.cos (Real.pi * t) +
      √2 * n 1 * Real.sin (Real.pi * t)) / 2], ?_, fun n => ?_, fun n => ?_, fun t n => ?_⟩
  · refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  · ext k
    fin_cases k <;> simp
  · ext k
    fin_cases k <;> simp <;> ring
  · have h := Real.cos_sq_add_sin_sq (Real.pi * t)
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    linear_combination ((n 0 - n 2) ^ 2 / 2 + n 1 ^ 2) * h +
      ((n 0 - n 2) ^ 2 / 4 + n 1 ^ 2 / 2) * Real.sin (Real.pi * t) ^ 2 * hs

omit [ChartedSpace E X] in
/-- Spheres over the zero section are homotopic to it. -/
private theorem sphereClass_eq (he : IsEmbedding e) (hr : range e = resolvedConifold)
    {P P' : OnePoint ℂ → X} (hP : Continuous P) (hP' : ∀ z, e (P' z) = (sphereVector z, 0))
    (h : ∀ z, (e (P z)).1 = ![sphereVector z 2, -sphereVector z 1, sphereVector z 0]) :
    sphereClass P = sphereClass P' := by
  obtain ⟨R, hR, hR0, hR1, hRn⟩ := exists_halfTurn
  have h1 (t : unitInterval) (z : OnePoint ℂ) : ∃ x, e x = ((e (P z)).1, (t : ℝ) • (e (P z)).2) :=
    hr.superset (scale_mem_resolvedConifold (hr.subset (mem_range_self _)) t)
  have h2 (t : unitInterval) (z : OnePoint ℂ) : ∃ x, e x = (R t (sphereVector z), 0) :=
    hr.superset ⟨(hRn t _).trans (sphereVector_mem z).1.1, Matrix.mul_zero _⟩
  choose H hH using h1
  choose G hG using h2
  have h3 : Continuous fun q : unitInterval × OnePoint ℂ => H q.1 q.2 := he.continuous_iff.2 <| by
    have h5 := he.continuous.comp hP
    have h6 : Continuous fun q : unitInterval × OnePoint ℂ =>
      ((e (P q.2)).1, (q.1 : ℝ) • (e (P q.2)).2) := by fun_prop
    exact h6.congr fun q => (hH q.1 q.2).symm
  have h4 : Continuous fun q : unitInterval × OnePoint ℂ => G q.1 q.2 := he.continuous_iff.2 <| by
    have h5 := continuous_sphereVector
    have h6 : Continuous fun q : unitInterval × OnePoint ℂ =>
      (R q.1 (sphereVector q.2), (0 : Fin 2 → Fin 2 → ℂ)) := by fun_prop
    exact h6.congr fun q => (hG q.1 q.2).symm
  have h5 : H 1 = P := funext fun z => he.injective (by simp [hH])
  have h6 : H 0 = G 1 := funext fun z => he.injective (by simp [hH, hG, h, hR1])
  have h7 : G 0 = P' := funext fun z => he.injective (by simp [hG, hP', hR0])
  rw [← h5, ← h7, ← sphereClass_eq_of_homotopy h3, h6]
  exact (sphereClass_eq_of_homotopy h4).symm

/-- **The degree is the number of hits** with the sheets over the zero section. -/
theorem IsFlatConormal.exists_isDegree (hK : IsFlatConormal E K b g N N' R h e i)
    {ξ : Space → Space} (hξ : Continuous ξ) {c : Space} (hc : c ≠ 0)
    (hξc : ∀ x, ∀ s ≤ (0 : ℝ), ξ x ≠ s • c) (hξK : ∀ t, ⟪ξ (K 0 t), deriv (K 0) t⟫ = 0) :
    ∃ d, IsDegree e i d ∧ ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [BorderedRiemannSurface S] [CompactSpace S] (u : S → X) (v : S → Phase) (A),
      HasClass (range i) u A → (∀ p, (v p).2 ≠ 0 ∧ e (u p) = flatPoint (v p)) →
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) v =
          (d A).2 := by
  have he := hK.isSmoothEmbedding.isEmbedding
  have hr := hK.range_eq
  -- the flat part, and the threefold in it
  let U : Opens Phase := ⟨{q | q.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩
  choose φ hφ using fun q : U => hr.superset (image_flatPoint.subset (mem_image_of_mem _ q.2)).1
  have hφe : IsEmbedding φ := he.of_comp_iff.1 (by
    rw [show e ∘ φ = fun q : U => flatPoint q from funext hφ]
    exact isEmbedding_flatPoint)
  have hj0 (x) := (inner_conormalPoint_zero hK.toIsConormalFrame x).2.2
  let j (m : thickening Annulus.region) : U :=
    ⟨conormalPoint K b g N N' 0 0 0 (torusCoord 0 m), fun h0 => (hK.shift_pos _).1.ne (by
      rw [← hj0 (torusCoord 0 m), h0, inner_zero_left])⟩
  have hφj (m) : φ (j m) = i m := he.injective ((hφ _).trans (hK.apply_eq m).symm)
  have hi : IsEmbedding i := by
    rw [← funext hφj]
    exact hφe.comp
      (IsEmbedding.subtypeVal.of_comp_iff.1 (isEmbedding_conormal hK.toIsConormalFrame))
  let f : C(U, X) := ⟨φ, hφe.continuous⟩
  have hf : MapsTo f (range j) (range i) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, (hφj m).symm⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (relativeHomology.map ℤ f (subset_univ (range j))
    (subset_univ (range i)) (mapsTo_univ _ _) hf 2).hom := ⟨_, rfl⟩
  have hL : MapsTo (ContinuousMap.id U) (range j) {q | ∀ s : ℝ, q.1.2 ≠ s • ξ q.1.1} := by
    rintro _ ⟨m, rfl⟩ s h0
    have h1 : (j m).1.1 = K 0 (torusCoord 0 m).1 := by simp [j, conormalPoint]
    have h2 := hj0 (torusCoord 0 m)
    rw [show (conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).2 = s • ξ (j m).1.1 from h0, h1,
      real_inner_smul_left, hξK, mul_zero] at h2
    exact (hK.shift_pos _).1.ne h2
  obtain ⟨r, hr'⟩ : ∃ r, r = (relativeHomology.map ℤ (ContinuousMap.id U) (subset_univ (range j))
    (subset_univ _) (mapsTo_univ _ _) hL 2).hom := ⟨_, rfl⟩
  -- both numbers agree on the generators
  obtain ⟨P, D, hP, hPz, hD, hDc, hgen⟩ :=
    exists_generators hK.toIsConormalFrame (fun _ => Iff.rfl) (j := j) fun _ => rfl
  obtain ⟨a, haP, ha⟩ := exists_hits_hom (U := U) (fun _ => Iff.rfl) hξ hc hξc
  obtain ⟨d, hd, hdD⟩ := SkeinCount.exists_isDegree he hr hi (f.continuous.comp_continuousOn hD)
    (fun t => by
      obtain ⟨h1, h2⟩ := hDc t
      exact ⟨h1, (congrArg φ h2).trans (hφj _)⟩) (a (r (discClass (range j) D)))
  have hdP : d ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅)
      (subset_univ (range i)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
        (sphereClass (f ∘ P))) = (0, 2) := by
    obtain ⟨k, hk⟩ := exists_torusHomotopyEquiv hi
    obtain ⟨P', hP', -⟩ := existsUnique_zeroSection he hr
    rw [← (hd.exists_basis hk hP').1, sphereClass_eq he hr (f.continuous.comp hP) hP'
      fun z => ?_]
    have h1 : sphereVector z ⬝ᵥ sphereVector z = 1 := (sphereVector_mem z).1.1
    rw [show e ((f ∘ P) z) = flatPoint (P z) from hφ _, hPz, fst_flatPoint_zero]
    · ext k
      fin_cases k <;> simp
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← h1]
      exact norm_sq_fibreVector _
  have key (B) : a (r B) = (d (F B)).2 := by
    obtain ⟨k, l, rfl⟩ := hgen B
    have h1 := map_discClass f hf hD fun z hz => by
      obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).1 (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨_, (hDc t).2.symm⟩
    have h2 := map_map_sphereClass f hf hP
    have h3 := map_map_sphereClass (ContinuousMap.id U) hL hP
    rw [← hF] at h1 h2
    rw [← hr'] at h3
    rw [← h2] at hdP
    have h4 : a (r _) = 2 := (congrArg a h3).trans (haP P hP hPz)
    simp [hdP, h4, h1, hdD]
  -- the curve as one of the flat part
  refine ⟨d, hd, fun S _ _ _ _ u v A hA huv => ?_⟩
  let w (p : S) : U := ⟨v p, (huv p).1⟩
  have hw : φ ∘ w = u := funext fun p => he.injective ((hφ _).trans (huv p).2.symm)
  obtain ⟨B, hB, -⟩ := existsUnique_hasClass (L := range j) (u := w)
    (hφe.continuous_iff.2 (hw ▸ hA.1)) fun p hp => by
      obtain ⟨m, hm⟩ := hA.2.1 hp
      exact ⟨m, hφe.injective ((hφj m).trans (hm.trans (congrFun hw p).symm))⟩
  have h1 : A = F B := (existsUnique_hasClass hA.1 hA.2.1).unique hA (hw ▸ hF ▸ hB.map f hf)
  exact (ha S w _ (hr' ▸ hB.map (ContinuousMap.id U) hL)).trans (h1 ▸ key B)

end BareCurves
