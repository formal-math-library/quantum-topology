/-
Tests for Deligne's weight filtration.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering.Sanity
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Sanity
import Canon.Braid.Arnold
import Canon.Lemmas.DeligneWeight.Comparison.LowWeights
import Canon.Lemmas.DeligneWeight.SheafForm.Existence
import Canon.Lemmas.DeligneWeight.SheafForm.Truncation
import Canon.Lemmas.DeligneWeight.Total.Cochain
import Canon.Lemmas.DeligneWeight.Total.WeightLE
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Agreement
import Canon.Models.FurtherTheory.ProjectiveWeights

/-!
# Tests for Deligne's weight filtration

* The cochains of a hypercovering are a complex, to which that of the variety maps, and those with
  values in the canonical truncations are a subcomplex.  So it does not matter which cocycle of a
  class is taken.
* The canonical truncation of the cochains of a space has its cohomology in the degrees up to `m`.
* A class of weight less than its degree vanishes on the smooth variety `U_0`, and for a nonsingular
  variety it is zero.
* `H¹` of the punctured line is not zero and has weight two.  In general no class of `H^i` has
  weight above `2 i`, and one of weight less than `2 i` is zero near the points at infinity.
* Each hypercovering by itself gives the weight filtration, and so does Deligne's construction with
  all the levels and the derived sections of the truncated complexes `R j_* ℚ`.
* A class of a projective variety has weight at most `k` exactly when it vanishes on every
  semi-simplicial smooth projective variety over it with at most `i - k` levels.  So its weights are
  at most `i`, and they are functorial.  All hypercoverings give the same weights.
* A smooth projective variety is pure.  The projective line has a class of degree and weight two.
* The triangle of lines in the plane is not pure: in degree one the class of its loop has weight
  zero.
* The weights of a union of smooth varieties with smooth intersections are read off from a
  hypercovering, the Čech nerve.
* On the cohomology with compact supports of a complex variety there is a weight filtration too,
  which for a projective variety is the present one.
-/

namespace FurtherNotions.DeligneWeightSanity

open AlgebraicTopology CategoryTheory Module Module.Grassmannian Simplicial Set Topology
open ComplexVariety (finitePoint collapse inclusion)

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i k : ℕ}

/-! ## The complex of a hypercovering -/

section Complex

variable {r : ℕ} (H : CompactifiedHypercovering X r)

/-- The cochains of a hypercovering are a complex. -/
theorem coboundary_coboundary (v : H.Cochain) : H.coboundary (H.coboundary v) = 0 :=
  H.coboundary_coboundary v

/-- The complex of the variety maps to it. -/
theorem coboundary_pullback (a : singularCochain M ℚ i) :
    H.coboundary (H.pullback i a) = H.pullback (i + 1) (singularCoboundary ℚ M ℚ i a) :=
  H.coboundary_pullback a

/-- The cochains with values in the canonical truncations are a subcomplex. -/
theorem coboundary_mem_truncation {m : ℤ} {w : H.Cochain} (hw : w ∈ H.truncation m) :
    H.coboundary w ∈ H.truncation m :=
  H.coboundary_mem_truncation hw

/-- It does not matter which cocycle of a class is taken. -/
theorem pullback_mem_iff {a a' : singularCocyclesB ℚ M ℚ i}
    (h : (Submodule.Quotient.mk a : singularCohomologyB ℚ M ℚ i) = Submodule.Quotient.mk a')
    {m : ℤ} : H.pullback i a ∈ H.truncation m ⊔ LinearMap.range H.coboundary ↔
      H.pullback i a' ∈ H.truncation m ⊔ LinearMap.range H.coboundary := by
  have h1 : a.1 - a'.1 ∈ (LinearMap.range H.coboundary).comap (H.pullback i) := by
    replace h := singularCohomologyB.mk_eq_mk_iff.1 h
    cases i with
    | zero =>
      rw [show a.1 - a'.1 = 0 from h]
      exact zero_mem _
    | succ i =>
      obtain ⟨f, hf⟩ := h
      exact ⟨H.pullback i f, (H.coboundary_pullback f).trans (congrArg _ hf)⟩
  have h2 := Submodule.add_mem_iff_right (x := a.1 - a'.1) (y := a'.1) _
    (Submodule.comap_mono (le_sup_right (a := H.truncation m)) h1)
  rwa [sub_add_cancel] at h2

/-- The canonical truncation of the cochains of a space has the same cohomology in the degrees up to
`m` and none in higher degrees. -/
theorem truncatedCochains_univ (S : Type) [TopologicalSpace S] (m : ℤ) (q : ℕ) :
    (q ≤ m → singularCocyclesB ℚ S ℚ q ≤ truncatedCochains univ m q) ∧
      (q < m → (truncatedCochains univ m q).map (singularCoboundary ℚ S ℚ q) =
        singularCoboundariesB ℚ S ℚ (q + 1)) ∧
      (m < q → truncatedCochains (S := S) univ m q = ⊥) := by
  refine ⟨fun h a ha => ?_, fun h => ?_, fun h => eq_bot_iff.2 fun a ha => funext fun σ =>
    (mem_truncatedCochains_of_gt_iff h).1 ha σ fun _ => mem_univ _⟩
  · obtain h | rfl := h.lt_or_eq
    · exact mem_truncatedCochains_of_lt h
    · exact mem_truncatedCochains_self_iff.2 fun σ _ => congrFun (mem_singularCocycles_iff.1 ha) σ
  · have h1 : truncatedCochains (S := S) univ m q = ⊤ :=
      eq_top_iff.2 fun a _ => mem_truncatedCochains_of_lt h
    rw [h1, Submodule.map_top]
    rfl

end Complex

/-- A class of `H^i` of weight less than `2 i` is zero near every point of the level `X_0`. -/
theorem exists_map_eq_zero {c : singularCohomologyB ℚ M ℚ i} (hc : c ∈ weightFiltration M X i k)
    (hk : k < 2 * i) (H : CompactifiedHypercovering X (i + 1)) (x : (H.levels.obj 0).points) :
    ∃ N ∈ 𝓝 x, singularCohomologyB.map ℚ ℚ i
      (⟨fun y => y.1.1.2, by fun_prop⟩ : C({y : H.openPart 0 // y.1.1 ∈ N}, M)) c = 0 := by
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_iInf _).1 hc H
  obtain ⟨w, ⟨N, hN, hw⟩, _, ⟨v, rfl⟩, hv⟩ := Submodule.mem_sup.1 ha
  refine ⟨N 0 x, hN 0 x, singularCohomologyB.mk_eq_zero_iff.2 ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    let f : C({y : H.openPart 0 // y.1.1 ∈ N 0 x}, H.openPart 0) := ⟨_, continuous_subtype_val⟩
    have h1 : w 0 0 (i + 1) (fun _ => x) + H.coboundary v 0 0 (i + 1) (fun _ => x) =
        singularCochainMap ℚ ℚ (i + 1) H.openPartMap a.1 :=
      (congrFun (congrFun (congrFun (congrFun hv 0) 0) (i + 1)) _).trans (H.pullback_same _ _)
    refine mem_singularCoboundaries_succ_iff.2
      ⟨singularCochainMap ℚ ℚ i f (v 0 0 i fun _ => x), funext fun σ => ?_⟩
    have h2 : w 0 0 (i + 1) (fun _ => x) (singularSimplexMap (i + 1) f σ) = 0 :=
      (mem_truncatedCochains_of_gt_iff (by simp; omega)).1 (hw 0 0 (i + 1) fun _ => x) _
        fun t _ => (SingularSimplex.toMap σ t).2
    have h3 := congrFun h1 (singularSimplexMap (i + 1) f σ)
    rw [H.coboundary_zero_zero, Pi.add_apply, h2, zero_add] at h3
    exact (congrFun (singularCochainMap_singularCoboundary ℚ ℚ i f
      (v 0 0 i fun _ => x)) σ).symm.trans h3

/-! ## Nonsingular varieties -/

open DeligneWeight DeligneWeight.LocalComplex in
/-- A class of weight less than its degree vanishes on the smooth variety `U_0`. -/
theorem map_openPartMap_eq_zero {c : singularCohomologyB ℚ M ℚ i}
    (hc : c ∈ weightFiltration M X i k) (h : k < i) (H : CompactifiedHypercovering X (i + 1)) :
    singularCohomologyB.map ℚ ℚ i H.openPartMap c = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ c
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt h)
  obtain ⟨z, -, hz⟩ := exists_sub_mem_of_mem_weightLE ((Submodule.mem_iInf _).1 hc H)
  rw [cochainEquiv_pullback] at hz
  let j : H.openPart 0 → (H.levels.obj 0).points := fun y => y.1.1
  have hj : Continuous j := continuous_fst.comp continuous_subtype_val
  let F := (singular (H.openPart 0) ℚ).pushforward j
  let a' := singularCochainMap ℚ ℚ (i + 1) H.openPartMap a.1
  have ha' : singularCoboundary ℚ _ ℚ (i + 1) a' = 0 :=
    (singularCochainMap_singularCoboundary ℚ ℚ (i + 1) H.openPartMap a.1).symm.trans
      ((congrArg _ (mem_singularCocycles_iff.1 a.2)).trans (map_zero _))
  let e : ∀ q, singularCochain (H.openPart 0) ℚ q := Pi.single (i + 1) a'
  have he : F.d e = 0 := by
    funext q
    rcases q with _ | q
    · rfl
    · refine (Pi.apply_single (fun q => singularCoboundary ℚ (H.openPart 0) ℚ q)
        (fun q => map_zero _) (i + 1) a' q).trans ?_
      rw [ha', Pi.single_zero]
      rfl
  let v : F.Cech := z 0
  have hs : (rationalLevels H).faceSum z 0 = 0 := rfl
  have h0 := FilteredLevels.mem_total_weight.1 hz 0
  simp only [Pi.sub_apply, Pi.single_eq_same, FilteredLevels.totalD_apply,
    hs, Fin.val_zero, pow_zero, one_smul, add_zero, Nat.cast_zero] at h0
  obtain ⟨N, hN, hw⟩ := h0
  -- on `U_0` the cocycle is a coboundary of the Čech complex
  obtain ⟨u, -, hu⟩ := exists_cechD_eq hj (w := F.cechConst e - F.cechD v)
    ⟨N, hN, fun b x => (mem_truncate_singular_of_neg (by omega)).1 (hw b x)⟩ (by
      rw [map_sub, F.cechD_cechD, cechD_cechConst, he, map_zero, sub_zero])
  have huv : F.cechD (u + v) = F.cechConst e := by rw [map_add, hu, sub_add_cancel]
  refine singularCohomologyB.mk_eq_zero_iff.2
    (show a' ∈ singularCoboundariesB ℚ _ ℚ (i + 1) from ?_)
  cases isEmpty_or_nonempty (H.levels.obj 0).points with
  | inl hX =>
    have := Function.isEmpty j
    rw [show a' = 0 from funext fun σ =>
      isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))]
    exact zero_mem _
  | inr hX =>
    obtain ⟨x⟩ := hX
    have hx : F.d ((u + v) 0 fun _ => x) = e := by
      have h1 := congrFun (congrFun huv 0) fun _ => x
      rw [cechD_apply, cechConst_zero] at h1
      simpa using h1
    exact mem_singularCoboundaries_succ_iff.2
      ⟨_, (congrFun hx (i + 1)).trans (Pi.single_eq_same _ _)⟩

/-- **The weights of `H^i` of a nonsingular variety are at least `i`.**  The variety is given with a
smooth compactification `P`, which maps to the one-point compactification. -/
theorem weightFiltration_of_nonsingular {P : SmoothProjectiveVariety} (ε : C(P.points, OnePoint M))
    (hε : X.IsRegularOver ε) (hD : IsNormalCrossing (ε ⁻¹' {OnePoint.infty}))
    (hsurj : ∀ x : M, ∃ y, ε y = x) (hinj : ∀ y y', ε y = ε y' → ε y ≠ OnePoint.infty → y = y')
    (h : k < i) : weightFiltration M X i k = ⊥ := by
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot ℚ).2 ?_
  let H := CompactifiedHypercovering.constant P ε hε hD hsurj hinj (i + 1)
  have := X.t2Space
  have := ComplexVarietySanity.locallyCompactSpace X
  have := P.isZariskiClosed.compactSpace
  have hcl : IsClosed ({y | ε y.1 = y.2} : Set (P.points × M)) :=
    isClosed_eq (ε.continuous.comp continuous_fst) (OnePoint.continuous_coe.comp continuous_snd)
  have hp : IsProperMap fun y : {y : P.points × M // ε y.1 = y.2} => y.1.2 :=
    isProperMap_snd_of_compactSpace.comp hcl.isClosedEmbedding_subtypeVal.isProperMap
  have hb : Function.Bijective H.openPartMap :=
    ⟨fun y y' hy => Subtype.ext (Prod.ext (hinj _ _ (y.2.trans ((congrArg _ hy).trans y'.2.symm))
      (y.2.trans_ne (OnePoint.coe_ne_infty _))) hy), fun x => (hsurj x).elim fun y hy =>
        ⟨⟨(y, x), hy⟩, rfl⟩⟩
  let e : H.openPart 0 ≃ₜ M :=
    (Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed hp.continuous hp.isClosedMap
  have h0 := congrArg (singularCohomologyB.map ℚ ℚ i (e.symm : C(M, H.openPart 0)))
    (map_openPartMap_eq_zero hc h H)
  have h1 : H.openPartMap.comp (e.symm : C(M, H.openPart 0)) = .id M :=
    ContinuousMap.ext fun x => e.apply_symm_apply x
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h1,
    singularCohomologyB.map_id, LinearMap.id_apply] at h0

/-! ## The punctured line -/

/-- The circle of radius `ε` around the puncture. -/
noncomputable def smallCircle {ε : ℝ} (hε : 0 < ε) : C(Circle, {z : ℂ // z ≠ 0}) where
  toFun w := ⟨ε * w, mul_ne_zero (Complex.ofReal_ne_zero.2 hε.ne') (Circle.coe_ne_zero w)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem map_smallCircle_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (singularCohomologyB.map ℚ ℚ 1 (smallCircle hε)) := by
  have hpos (t : unitInterval) (z : {z : ℂ // z ≠ 0}) :
      0 < 1 - (t : ℝ) + t * (ε * ‖(z : ℂ)‖⁻¹) := by
    have hz : 0 < ε * ‖(z : ℂ)‖⁻¹ := mul_pos hε (inv_pos.2 (norm_pos_iff.2 z.2))
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h]
      simpa using hz
    · nlinarith [t.2.1, mul_nonneg t.2.1 hz.le]
  have hH : (ContinuousMap.id {z : ℂ // z ≠ 0}).Homotopic
      ((smallCircle hε).comp Braid.puncturedPlaneRetraction) := ⟨{
    toFun x := ⟨((1 - (x.1 : ℝ) + x.1 * (ε * ‖(x.2 : ℂ)‖⁻¹) : ℝ) : ℂ) * x.2,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1 x.2).ne') x.2.2⟩
    continuous_toFun := by
      have h1 : Continuous fun x : unitInterval × {z : ℂ // z ≠ 0} => ‖(x.2 : ℂ)‖⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun x => norm_ne_zero_iff.2 x.2.2
      exact Continuous.subtype_mk (by fun_prop) _
    map_zero_left z := by simp
    map_one_left z := Subtype.ext (by
      show ((1 - 1 + 1 * (ε * ‖(z : ℂ)‖⁻¹) : ℝ) : ℂ) * z = ε * ((z : ℂ) / ‖(z : ℂ)‖)
      push_cast
      ring) }⟩
  refine Function.LeftInverse.injective
    (g := singularCohomologyB.map ℚ ℚ 1 Braid.puncturedPlaneRetraction) fun c => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_eq_of_homotopic ℚ ℚ 1 hH, singularCohomologyB.map_id,
    LinearMap.id_apply]

/-- `H¹` of the punctured line is not zero. -/
theorem exists_ne_zero : ∃ c : singularCohomologyB ℚ {z : ℂ // z ≠ 0} ℚ 1, c ≠ 0 := by
  refine ⟨singularCohomologyB.map ℚ ℚ 1 Braid.puncturedPlaneRetraction
    ((singularCohomologyOneCircle ℚ ℚ).symm 1), fun h => ?_⟩
  have e : Braid.puncturedPlaneRetraction.comp Braid.puncturedPlaneInclusion =
      ContinuousMap.id Circle := by
    ext w
    show (w : ℂ) / ‖(w : ℂ)‖ = w
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  replace h := congrArg (singularCohomologyB.map ℚ ℚ 1 Braid.puncturedPlaneInclusion) h
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e, singularCohomologyB.map_id,
    LinearMap.id_apply, map_zero, LinearEquiv.symm_apply_eq, map_zero] at h
  exact one_ne_zero h

/-- No class of `H^i` has weight above `2 i`. -/
theorem weightFiltration_of_two_mul_le (X : ComplexVariety M) (h : 2 * i ≤ k) :
    weightFiltration M X i k = ⊤ := by
  refine eq_top_iff.2 fun c _ => mem_weightFiltration_iff.2 fun H => ?_
  obtain ⟨a, rfl⟩ := singularCohomologyB.exists_mk_eq c
  refine ⟨a, fun _ _ => univ, rfl, fun _ _ => Filter.univ_mem, fun z hz g _ => ?_⟩
  rw [show z 0 0 i = 0 from by_contra fun h0 => ?_, map_zero]
  have := (hz.1 0 0 i h0).2
  simp at this
  omega

/-- `H¹` of the punctured line, which is not zero, has weight two. -/
theorem weightFiltration_puncturedLine :
    weightFiltration _ ComplexVariety.puncturedLine 1 1 = ⊥ ∧
      weightFiltration _ ComplexVariety.puncturedLine 1 2 = ⊤ := by
  refine ⟨eq_bot_iff.2 fun c hc => ?_, weightFiltration_of_two_mul_le _ le_rfl⟩
  -- a small circle around the puncture lies in a neighbourhood of the end `0`
  obtain ⟨N, hN, hc⟩ := exists_map_eq_zero hc one_lt_two (.puncturedLine 2) (finitePoint 0)
  have := ComplexVariety.continuous_finitePoint.continuousAt.preimage_mem_nhds hN
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
  have hmem (w : Circle) : finitePoint (smallCircle hε w) ∈ N :=
    h (mem_closedBall_zero_iff.2 (by simp [smallCircle, abs_of_pos hε, Circle.norm_coe]))
  let s : C(Circle, {y : (CompactifiedHypercovering.puncturedLine 2).openPart 0 // y.1.1 ∈ N}) :=
    ⟨fun w => ⟨⟨(inclusion (smallCircle hε w), smallCircle hε w),
      ComplexVariety.collapse_inclusion _⟩, hmem w⟩, Continuous.subtype_mk (Continuous.subtype_mk
        ((ComplexVariety.isOpenEmbedding_inclusion.continuous.prodMk continuous_id).comp
          (smallCircle hε).continuous) _) _⟩
  refine (Submodule.mem_bot ℚ).2 (map_smallCircle_injective hε ?_)
  rw [map_zero, ← map_zero (singularCohomologyB.map ℚ ℚ 1 s), ← hc, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp]
  rfl

/-! ## Deligne's construction -/

section Agreement

open ComparisonTheorems.DeligneWeight FurtherNotions.DeligneWeight

/-- **Each hypercovering gives the weight filtration**: the classes of weight at most `k` on one
hypercovering are those on all of them. -/
theorem weightFiltration_eq_weightLE (H : CompactifiedHypercovering X (i + 1)) :
    weightFiltration M X i k = H.weightLE k :=
  have : Nonempty (CompactifiedHypercovering X (i + 1)) := ⟨H⟩
  (iInf_congr fun E => weightLE_eq E H k).trans iInf_const

/-- **Agreement with Deligne's construction**: with all the levels of a smooth hypercovering, and
the derived sections of the truncated complexes `R j_* ℚ` on the compactifications, the classes of
weight at most `k` are the same, and there are such hypercoverings. -/
theorem weightFiltration_eq_smoothHypercovering :
    Nonempty (SmoothHypercovering X) ∧ ∀ S : SmoothHypercovering X,
      weightFiltration M X i k = S.weightFiltration i k :=
  ⟨nonempty_smoothHypercovering X, fun S =>
    (weightFiltration_eq_weightLE (S.truncate (i + 1))).trans
      (congrArg (fun F : IncreasingFiltration ℚ _ => F k) (weightFiltration_truncate S))⟩

end Agreement

/-! ## Projective varieties -/

section Projective

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (hZ : IsZariskiClosedPair Z)

/-- **The weights of a projective variety.**  A class has weight at most `k` exactly when it
vanishes on every semi-simplicial smooth projective variety over `Z` with at most `i - k` levels. -/
theorem mem_weightFiltration_ofPair_iff {c : singularCohomologyB ℚ Z ℚ i} :
    c ∈ weightFiltration Z hZ i k ↔
      ∀ r ≤ i - k, ∀ D : SmoothTruncation Z r,
        singularCohomologyB.map ℚ ℚ i D.realisationMap c = 0 := by
  rw [weightFiltration_ofPair]
  change c ∈ ⨅ _, _ ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]

/-- All hypercoverings of a projective variety give the same classes of weight at most `k`. -/
theorem mem_weightFiltration_ofPair_iff_pullback_mem {hZ : IsZariskiClosedPair Z}
    (H : CompactifiedHypercovering (ComplexVariety.ofPair hZ) (i + 1))
    {c : singularCohomologyB ℚ Z ℚ i} {a : singularCocyclesB ℚ Z ℚ i}
    (ha : Submodule.Quotient.mk a = c) : c ∈ weightFiltration Z hZ i k ↔
      H.pullback i a ∈ H.truncation (k - i) ⊔ LinearMap.range H.coboundary := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a', h', ha'⟩ := (Submodule.mem_iInf _).1 h H
    exact (pullback_mem_iff H (ha'.trans ha.symm)).1 h'
  · obtain ⟨N, hN, h⟩ := CompactifiedHypercovering.exists_vanishesAbove h
    rw [weightFiltration_ofPair]
    exact (isWeightLE_iff H k _).1 ⟨a, N, ha, hN, h⟩

omit [FiniteDimensional ℂ V] in
/-- A truncation without levels has no cohomology. -/
theorem eq_zero_of_isEmpty {D : SmoothTruncation Z 0}
    (c : singularCohomologyB ℚ D.Realisation ℚ i) : c = 0 := by
  have := WeightFiltrationSanity.isEmpty_realisation D
  obtain ⟨a, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact congrArg _ (Subtype.ext (funext fun σ =>
    isEmptyElim (SingularSimplex.toMap σ (stdSimplex.vertex 0))))

/-- The weights of `H^i` of a projective variety are at most `i`. -/
theorem weightFiltration_ofPair_of_le (h : i ≤ k) :
    weightFiltration Z hZ i k = ⊤ := by
  refine eq_top_iff.2 fun c _ => (mem_weightFiltration_ofPair_iff hZ).2 fun r hr D => ?_
  obtain rfl : r = 0 := by omega
  exact eq_zero_of_isEmpty _

/-- Weights are functorial. -/
theorem map_weightFiltration_le {V' : Type} [AddCommGroup V'] [Module ℂ V']
    [FiniteDimensional ℂ V'] {a' b' : ℕ} {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')}
    (g : C(Z, Z')) (hg : IsRegularPairMap Z Z' g) (hZ : IsZariskiClosedPair Z)
    (hZ' : IsZariskiClosedPair Z') (i k : ℕ) :
    (weightFiltration Z' hZ' i k).map (singularCohomologyB.map ℚ ℚ i g) ≤
      weightFiltration Z hZ i k := by
  rintro _ ⟨c, hc, rfl⟩
  refine (mem_weightFiltration_ofPair_iff hZ).2 fun r hr D => ?_
  let D' : SmoothTruncation Z' r :=
    { D with
      toBase := fun p => g ∘ D.toBase p
      isRegular_toBase := fun p => PairVarietySanity.isRegularPairMap_comp (D.isRegular_toBase p) hg
      continuous_toBase := fun p => g.continuous.comp (D.continuous_toBase p)
      toBase_face := fun p hp i x => congrArg g (D.toBase_face p hp i x) }
  have hD : g.comp D.realisationMap = D'.realisationMap := by
    ext u : 1
    exact Quot.inductionOn u fun _ => rfl
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hD]
  exact (mem_weightFiltration_ofPair_iff hZ').1 hc r hr D'

end Projective

/-- A smooth projective variety is pure. -/
theorem weightFiltration_smooth (S : SmoothProjectiveVariety) (h : k < i) :
    weightFiltration S.points S.isZariskiClosed i k = ⊥ := by
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot ℚ).2 ?_
  obtain ⟨e, he⟩ := WeightFiltrationSanity.realisation_single S
  let s : C(S.points, (WeightFiltrationSanity.constant S 1).Realisation) := e.symm
  have h1 := (mem_weightFiltration_ofPair_iff S.isZariskiClosed).1 hc 1 (by omega)
    (WeightFiltrationSanity.constant S 1)
  have h2 : (WeightFiltrationSanity.constant S 1).realisationMap.comp s = .id _ :=
    ContinuousMap.ext fun x => (congrFun he (e.symm x)).symm.trans (e.apply_symm_apply x)
  have h3 := congrArg (singularCohomologyB.map ℚ ℚ i s) h1
  rwa [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h2,
    singularCohomologyB.map_id, LinearMap.id_apply] at h3

/-- The projective line is pure in degree two, where its cohomology is not zero: nothing has weight
one or less and something has weight two. -/
theorem weightFiltration_projectiveLine :
    weightFiltration (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))
        (isZariskiClosedPair_univ 2 1 0) 2 1 = ⊥ ∧
      weightFiltration (univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0))
        (isZariskiClosedPair_univ 2 1 0) 2 2 ≠ ⊥ := by
  refine ⟨weightFiltration_smooth CompactifiedHypercovering.projectiveLine one_lt_two, ?_⟩
  rw [weightFiltration_ofPair_of_le _ le_rfl]
  have := nontrivial_singularCohomology_two_projectiveLine
  exact top_ne_bot

/-- The triangle of lines in the plane is not pure: the class of its loop has weight `0`. -/
theorem loopClass_mem : WeightFiltrationSanity.loopClass ∈
    weightFiltration triangle isZariskiClosedPair_triangle 1 0 := by
  refine (mem_weightFiltration_ofPair_iff _).2 fun r hr D => ?_
  rcases r with _ | r
  · exact eq_zero_of_isEmpty _
  obtain rfl : r = 0 := by omega
  choose L hL using fun p => WeightFiltrationSanity.exists_lift_of_smooth (D.obj p)
    ⟨D.toBase p, D.continuous_toBase p⟩ (D.isRegular_toBase p)
  let L' : C(D.Realisation, ℝ) := ⟨Quot.lift (fun u => L u.1 u.2.1)
      (fun u v h => by obtain ⟨p, hp, -⟩ := h; exact absurd hp (by omega)),
    continuous_quot_lift _
      (continuous_sigma fun p => (L p).continuous.comp continuous_fst)⟩
  have hcomp : Triangle.toCircle.comp D.realisationMap = Circle.exp.comp L' := by
    ext u : 1
    induction u using Quot.ind with | mk u => ?_
    exact (hL u.1 u.2.1).symm
  have := subsingleton_singularCohomology_one ℚ ℝ ℚ
  rw [WeightFiltrationSanity.loopClass, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    hcomp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ 1 Circle.exp _) 0, map_zero]

/-- **The weights of a union of smooth varieties.**  When all the intersections of the closed
varieties `Z i` are nonsingular, a class of their union has weight at most `k` exactly when it
vanishes on the levels `p < i - k` of the Čech nerve, whose level `p` is the disjoint union of the
intersections of `p + 1` of them. -/
theorem weightFiltration_eq_ker_cechNerve {n a m : ℕ}
    {Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
    (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k)))
    {lab : ∀ p : ℕ, (Fin (p + 1) → Fin m) → Grassmannian ℂ (Fin n → ℂ) 1}
    (hlab : ∀ p, Function.Injective (lab p)) (i k : ℕ) :
    weightFiltration (⋃ i, Z i) (FurtherTheory.isZariskiClosedPair_iUnion hZ) i k =
      LinearMap.ker (singularCohomologyB.map ℚ ℚ i
        (FurtherTheory.cechNerve hZ hZ' hlab (i - k)).realisationMap) := by
  rw [weightFiltration_ofPair]
  exact FurtherTheory.weightFiltration_eq_ker_cechNerve hZ hZ' hlab i k

section Scheme

open AlgebraicGeometry

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ} {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

variable (Z) in
/-- A homeomorphism from the complex points of a scheme `X` to a projective variety `Z` under which
the regular maps of smooth projective varieties to `X` and to `Z` correspond. -/
structure PointsEquiv extends analyticPoints (Over.mk π) ≃ₜ Z where
  /-- The regular maps correspond. -/
  isRegular_iff (S : SmoothProjectiveVariety) (f : S.points → analyticPoints (Over.mk π)) :
    Continuous f → (FurtherTheory.IsRegularToOnePoint π S (fun x => (f x : OnePoint _)) ↔
      IsRegularPairMap S.points Z fun x => toFun (f x))

/-- The weight filtration on the cohomology with compact supports of a scheme is that of `Z`, if its
complex points are those of the projective variety `Z`. -/
theorem compactSupportWeightFiltration_eq [FiniteDimensional ℂ V] [IsSeparated π]
    [LocallyOfFiniteType π] [QuasiCompact π] [T2Space (analyticPoints (Over.mk π))]
    (hZ : IsZariskiClosedPair Z) (e : PointsEquiv π Z) (i : ℕ) :
    ∃ κ : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i ≃ₗ[ℚ]
        singularCohomologyB ℚ Z ℚ i,
      (∀ c, κ c = singularCohomologyB.map ℚ ℚ i
        ⟨fun z => (e.symm z : OnePoint _), OnePoint.continuous_coe.comp e.symm.continuous⟩
          (FurtherTheory.compactSupportToOnePoint _ i c)) ∧
      ∀ k c, c ∈ FurtherTheory.compactSupportWeightFiltration π i k ↔
        κ c ∈ weightFiltration Z hZ i k := by
  have := hZ.compactSpace
  have : CompactSpace (analyticPoints (Over.mk π)) := e.symm.compactSpace
  refine ⟨.ofBijective _ (FurtherTheory.bijective_map_compactSupportToOnePoint e.toHomeomorph i),
    fun _ => rfl, fun k c => ?_⟩
  rw [FurtherTheory.compactSupportWeightFiltration_eq_comap π e.toHomeomorph hZ e.isRegular_iff,
    weightFiltration_ofPair]
  rfl

end Scheme

end FurtherNotions.DeligneWeightSanity
