/-
The signs of the triangles of a `C¹` triangulated oriented surface.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.Lemmas.DefectTQFT.RTDefect.OrderingSwap
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Triangulation.SurfaceEdgeSides

/-!
# Signs of triangles

In a `C¹` triangulated oriented surface every listing of a triangle has exactly one sign, that of
its affine parametrisation.  A cyclic shift keeps it, an exchange reverses it, and the two
triangles at an edge, listed from the same end of it, have opposite signs.

## Main results

* `DefectTQFT.RTDefect.hasSimplexSign_iff_preservesAt`: the sign read from the parametrisation.
* `DefectTQFT.RTDefect.exists_hasSimplexSign`, `DefectTQFT.RTDefect.hasSimplexSign_inj`.
* `DefectTQFT.RTDefect.HasSimplexSign.rotate`, `DefectTQFT.RTDefect.HasSimplexSign.swap`.
* `DefectTQFT.RTDefect.HasSimplexSign.opposite`: the two triangles at an edge.
* `DefectTQFT.RTDefect.exists_tail_head`: the triangles before and after the ribbon of an edge.
-/

open Set Filter Topology Module TriangulationB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.RTDefect

/-- A map with a smooth left inverse near its image has injective differentials. -/
theorem injective_mfderiv_of_retraction {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {ι : M → EuclideanSpace ℝ (Fin N)}
    {U : Set (EuclideanSpace ℝ (Fin N))} {r : EuclideanSpace ℝ (Fin N) → M}
    (hι : ContMDiff (𝓡 n) (𝓡 N) ∞ ι) (hU : IsOpen U) (hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U)
    (hmem : ∀ x, ι x ∈ U) (hinv : ∀ x, r (ι x) = x) (y : M) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 N) ι y) := by
  refine Function.LeftInverse.injective (g := mfderiv (𝓡 N) (𝓡 n) r (ι y)) fun v => ?_
  have h := mfderiv_comp y ((hr.contMDiffAt (hU.mem_nhds (hmem y))).mdifferentiableAt (by simp))
    (hι.mdifferentiableAt (by simp))
  have he : mfderiv (𝓡 n) (𝓡 n) (r ∘ ι) y = ContinuousLinearMap.id ℝ _ := by
    rw [show r ∘ ι = id from funext hinv]
    exact mfderiv_id
  rw [he] at h
  exact (DFunLike.congr_fun h v).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) 1 M] {T : TriangulationB M} (hT : T.IsOfClass (𝓡 2) 1)
  {o : Manifold.Orientation (𝓡 2) M} {a b c : Fin T.numVertices} {ε : ℤˣ}

/-- A point of the open simplex of the plane, by its coordinates. -/
theorem mem_openSimplex_two {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ openSimplex 2 ↔ 0 < q 0 ∧ 0 < q 1 ∧ q 0 + q 1 < 1 := by
  change (∀ i, 0 < q i) ∧ ∑ i, q i < 1 ↔ _
  simp [Fin.forall_fin_two, Fin.sum_univ_two, and_assoc]

/-- The open simplex of the plane is inside the corner triangle. -/
theorem cornerTriangle_mem_nhds_of_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ openSimplex 2) :
    cornerTriangle ∈ 𝓝 q :=
  cornerTriangle_mem_nhds (mem_openSimplex_two.1 hq).1 (mem_openSimplex_two.1 hq).2.1
    (mem_openSimplex_two.1 hq).2.2

/-- The middle of the open simplex of the plane. -/
theorem quarter_mem_openSimplex : (!₂[1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ openSimplex 2 :=
  mem_openSimplex_two.2 ⟨by simp, by simp, by norm_num⟩

/-- The open simplex of the plane is connected. -/
theorem isPreconnected_openSimplex_two :
    IsPreconnected (openSimplex 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Convex.isPreconnected fun x hx y hy r s hr hs hrs => ?_
  obtain ⟨hx0, hx1, hx2⟩ := mem_openSimplex_two.1 hx
  obtain ⟨hy0, hy1, hy2⟩ := mem_openSimplex_two.1 hy
  refine mem_openSimplex_two.2 ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain hr0 | hr0 := hr.eq_or_lt
  · subst hr0
    obtain rfl : s = 1 := by linarith
    simp [hy0, hy1, hy2]
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith

include hT in
/-- The parametrisation of a triangle has bijective differentials inside. -/
theorem bijective_mfderiv_triangleMap (ht : T.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ openSimplex 2) :
    Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (T.triangleMap a b c) q) := by
  have hnhds := cornerTriangle_mem_nhds_of_mem hq
  have h := injective_mfderivWithin_triangleMap hT ht (mem_of_mem_nhds hnhds)
  rw [mfderivWithin_of_mem_nhds hnhds] at h
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 2) (𝓡 2) (T.triangleMap a b c) q).toLinearMap
  exact ⟨h, (LinearMap.injective_iff_surjective (f := A)).1 h⟩

include hT in
/-- The parametrisation of a triangle is `C¹` inside. -/
theorem contMDiffAt_triangleMap (ht : T.IsTriangle a b c) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ openSimplex 2) : ContMDiffAt (𝓡 2) (𝓡 2) 1 (T.triangleMap a b c) q :=
  (contMDiffOn_triangleMap hT ht).contMDiffAt (cornerTriangle_mem_nhds_of_mem hq)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M] in
/-- The vertices of a listing. -/
theorem image_vecCons_three (a b c : Fin T.numVertices) :
    Finset.univ.image ![a, b, c] = {a, b, c} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M] in
/-- A listing without repetition of a face with three vertices is a triangle. -/
theorem isTriangle_of_listing (hinj : Function.Injective ![a, b, c])
    (hs : Finset.univ.image ![a, b, c] ∈ T.faces) : T.IsTriangle a b c :=
  ⟨fun h => absurd (hinj (a₁ := 0) (a₂ := 1) h) (by decide),
    fun h => absurd (hinj (a₁ := 0) (a₂ := 2) h) (by decide),
    fun h => absurd (hinj (a₁ := 1) (a₂ := 2) h) (by decide), image_vecCons_three a b c ▸ hs⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M] in
/-- The affine parametrisation of a simplex, written in coordinates. -/
theorem toHomeomorph_map_barycentric (ht : T.IsTriangle a b c)
    (hs : Finset.univ.image ![a, b, c] ∈ T.faces) (t : openSimplex 2) :
    T.toHomeomorph ⟨stdSimplex.map ![a, b, c] (barycentric t),
      T.complex.map_mem_realization ![a, b, c] hs
        (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) (barycentric t)⟩ =
      T.triangleMap a b c t := by
  have hmem := mem_of_mem_nhds (cornerTriangle_mem_nhds_of_mem t.2)
  refine T.ext_coord fun l => ?_
  rw [coord_triangleMap ht hmem]
  simp only [coord, Homeomorph.symm_apply_apply, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_three]
  have hb : barycentric t 0 = 1 - t.1 0 - t.1 1 ∧ barycentric t 1 = t.1 0 ∧
      barycentric t 2 = t.1 1 := by
    refine ⟨?_, rfl, rfl⟩
    change 1 - ∑ i, t.1 i = _
    rw [Fin.sum_univ_two]
    ring
  have := ht.ne_ab
  have := ht.ne_ac
  have := ht.ne_bc
  simp [hb, trianglePoint, triangleDir, Pi.single_apply, eq_comm]
  split_ifs <;> first | (subst_vars; contradiction) | ring

/-- A listing of a triangle has the sign of its affine parametrisation. -/
theorem hasSimplexSign_iff_preservesAt (ht : T.IsTriangle a b c) (hT : T.IsOfClass (𝓡 2) 1) :
    HasSimplexSign T o ![a, b, c] ε ↔ ∀ q ∈ openSimplex 2,
      (Manifold.Orientation.euclidean 2).PreservesAt (if ε = 1 then o else -o)
        (T.triangleMap a b c) q := by
  have hs : Finset.univ.image ![a, b, c] ∈ T.faces := (image_vecCons_three a b c).symm ▸ ht.mem
  have hval : ∀ t : openSimplex 2, MDifferentiableAt (𝓡 2) (𝓡 2) Subtype.val t := fun t =>
    (contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero
  have hP : ∀ t : openSimplex 2, MDifferentiableAt (𝓡 2) (𝓡 2) (T.triangleMap a b c) (t : _) :=
    fun t => (contMDiffAt_triangleMap hT ht t.2).mdifferentiableAt one_ne_zero
  constructor
  · rintro ⟨-, hs', F, hF, hpres⟩ q hq
    have hFe : F = T.triangleMap a b c ∘ Subtype.val := funext fun t =>
      (hF t).trans (toHomeomorph_map_barycentric ht hs' t)
    have h := hpres ⟨q, hq⟩
    rw [hFe] at h
    exact ((Manifold.Orientation.euclidean 2).restrictOpens_preserves (openSimplex 2)
      ⟨q, hq⟩).of_comp_right h (hP ⟨q, hq⟩) (hval _)
  · intro h
    refine ⟨?_, hs, T.triangleMap a b c ∘ Subtype.val, fun t =>
      (toHomeomorph_map_barycentric ht hs t).symm, fun t => ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> first
        | rfl
        | exact absurd hxy ht.ne_ab | exact absurd hxy ht.ne_ac | exact absurd hxy ht.ne_bc
        | exact absurd hxy.symm ht.ne_ab | exact absurd hxy.symm ht.ne_ac
        | exact absurd hxy.symm ht.ne_bc
    · exact (h t t.2).comp ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _ t)
        (hP t) (hval t)

include hT

/-- Every listing of a triangle has a sign. -/
theorem exists_hasSimplexSign (ht : T.IsTriangle a b c) :
    ∃ ε, HasSimplexSign T o ![a, b, c] ε := by
  set P := T.triangleMap a b c
  set eu := Manifold.Orientation.euclidean 2
  have hor : ∀ q ∈ openSimplex 2, eu.PreservesAt o P q ∨ eu.PreservesAt (-o) P q := fun q hq =>
    eu.preservesAt_or_neg o (bijective_mfderiv_triangleMap hT ht hq)
  by_contra! hcon
  obtain ⟨q, hq, hq'⟩ : ∃ q ∈ openSimplex 2, ¬ eu.PreservesAt o P q := by
    by_contra! h
    exact hcon 1 ((hasSimplexSign_iff_preservesAt ht hT).2 fun q hq => by
      rw [if_pos rfl]
      exact h q hq)
  obtain ⟨q', hq1, hq1'⟩ : ∃ q ∈ openSimplex 2, ¬ eu.PreservesAt (-o) P q := by
    by_contra! h
    exact hcon (-1) ((hasSimplexSign_iff_preservesAt ht hT).2 fun q hq => by
      rw [if_neg (by decide)]
      exact h q hq)
  have hopen : ∀ o', IsOpen {q | q ∈ openSimplex 2 ∧ eu.PreservesAt o' P q} := fun o' =>
    isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [(openSimplex 2).isOpen.mem_nhds hx.1,
        hx.2.eventually (contMDiffAt_triangleMap hT ht hx.1)] with y hy hy'
      exact ⟨hy, hy'⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_openSimplex_two _ _ (hopen o) (hopen (-o))
    (fun x hx => (hor x hx).imp (⟨hx, ·⟩) (⟨hx, ·⟩)) ⟨q', hq1, hq1, (hor q' hq1).resolve_right hq1'⟩
    ⟨q, hq, hq, (hor q hq).resolve_left hq'⟩
  exact hx.2.not_neg hx'.2

/-- A listing of a triangle has one sign only. -/
theorem hasSimplexSign_inj (ht : T.IsTriangle a b c) {ε' : ℤˣ}
    (h : HasSimplexSign T o ![a, b, c] ε) (h' : HasSimplexSign T o ![a, b, c] ε') : ε = ε' := by
  have h1 := (hasSimplexSign_iff_preservesAt ht hT).1 h _ quarter_mem_openSimplex
  have h2 := (hasSimplexSign_iff_preservesAt ht hT).1 h' _ quarter_mem_openSimplex
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · rfl
  · exact absurd (by simpa using h2) (by simpa using h1.not_neg)
  · exact absurd (by simpa using h1) (by simpa using h2.not_neg)
  · rfl

/-- Shifting a listing cyclically keeps the sign. -/
theorem HasSimplexSign.rotate (ht : T.IsTriangle a b c) (h : HasSimplexSign T o ![a, b, c] ε) :
    HasSimplexSign T o ![b, c, a] ε := by
  have ht' : T.IsTriangle b c a := ⟨ht.ne_bc, ht.ne_ab.symm, ht.ne_ac.symm, by
    convert ht.mem using 1
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight !₂[-1, 1] +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[-1, 0]
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q => !₂[1, 0] + L q
  have hA : ∀ q, A q 0 = 1 - q 0 - q 1 ∧ A q 1 = q 0 := fun q => by
    simp [A, L]
    ring
  have hAd : ∀ q, HasFDerivAt A L q := fun q => L.hasFDerivAt.const_add _
  have hmem : ∀ q ∈ openSimplex 2, A q ∈ openSimplex 2 := fun q hq => by
    obtain ⟨h0, h1, h2⟩ := mem_openSimplex_two.1 hq
    exact mem_openSimplex_two.2 ⟨by rw [(hA q).1]; linarith, by rw [(hA q).2]; exact h0,
      by rw [(hA q).1, (hA q).2]; linarith⟩
  refine (hasSimplexSign_iff_preservesAt ht' hT).2 fun q hq => ?_
  have heq : T.triangleMap b c a =ᶠ[𝓝 q] T.triangleMap a b c ∘ A := by
    filter_upwards [(openSimplex 2).isOpen.mem_nhds hq] with z hz
    have hz' := mem_of_mem_nhds (cornerTriangle_mem_nhds_of_mem hz)
    have hAz := mem_of_mem_nhds (cornerTriangle_mem_nhds_of_mem (hmem z hz))
    refine T.ext_coord fun l => ?_
    rw [coord_triangleMap ht' hz', Function.comp_apply, coord_triangleMap ht hAz]
    simp [trianglePoint, triangleDir, (hA z).1, (hA z).2, Pi.single_apply]
    split_ifs <;> ring
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ heq.symm
  refine ((hasSimplexSign_iff_preservesAt ht hT).1 h _ (hmem q hq)).comp ?_
    ((contMDiffAt_triangleMap hT ht (hmem q hq)).mdifferentiableAt one_ne_zero)
    (hAd q).differentiableAt.mdifferentiableAt
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, (hAd q).fderiv,
    show (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
      fun j => (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) (EuclideanSpace.single j (1 : ℝ)) from rfl,
    Manifold.Orientation.basisFun_det_apply_single,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, L]

omit hT in
/-- Exchanging the last two vertices reverses the sign. -/
theorem HasSimplexSign.swap (h : HasSimplexSign T o ![a, b, c] ε) :
    HasSimplexSign T o ![a, c, b] (-ε) := by
  have he : ![a, c, b] ∘ Equiv.swap (Fin.succ (0 : Fin 2)) (Fin.succ (1 : Fin 2)) = ![a, b, c] :=
    funext fun x => by fin_cases x <;> rfl
  unfold HasSimplexSign at h ⊢
  rw [← he] at h
  have h' := isPositiveOrdering_neg_of_comp_swap (by decide) h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h'
  · simpa [Manifold.Orientation.neg_neg] using h'

/-- The two triangles at an edge, listed from the same end of it, have opposite signs. -/
theorem HasSimplexSign.opposite [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
    {c' : Fin T.numVertices} (ht : T.IsTriangle a b c) (ht' : T.IsTriangle a b c') (hne : c ≠ c')
    (h : HasSimplexSign T o ![a, b, c] ε) : HasSimplexSign T o ![a, b, c'] (-ε) := by
  obtain ⟨ε', h'⟩ := exists_hasSimplexSign hT ht' (o := o)
  suffices ε' ≠ ε by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
    all_goals first | exact absurd rfl this | simpa using h'
  rintro rfl
  set o' := if ε' = 1 then o else -o
  have hP := (hasSimplexSign_iff_preservesAt ht hT).1 h
  have hP' := (hasSimplexSign_iff_preservesAt ht' hT).1 h'
  set q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  set m := T.triangleMap a b c q₀ with hm
  have : Nonempty M := ⟨m⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction (n := 2) (M := M)
  have hd := injective_mfderiv_of_retraction hι hU hr hmem hinv
  have hι1 : ContMDiff (𝓡 2) (𝓡 N) 1 ι := hι.of_le (by simp)
  obtain ⟨D, hDc, hD⟩ := exists_triangleDifferential hT ht hι1 hd
  obtain ⟨D', hD'c, hD'⟩ := exists_triangleDifferential hT ht' hι1 hd
  have hq₀ := mem_cornerTriangle_half
  obtain ⟨he, w, hw, hw'⟩ := exists_opposite_side hι1 hU (hr.of_le (by simp)) hmem hinv ht ht' hne
    (hD _ hq₀).1 (hD' _ hq₀).1 (hD _ hq₀).2.1 (hD' _ hq₀).2.1
  change D' q₀ _ = D q₀ _ at he
  change D' q₀ _ = D q₀ _ at hw'
  obtain ⟨Λ₀, hΛ₀⟩ := LinearMap.exists_leftInverse_of_injective (D q₀).toLinearMap
    (LinearMap.ker_eq_bot.2 (hD _ hq₀).2.1)
  set Λ := Λ₀.toContinuousLinearMap
  have hΛ : ∀ v, Λ (D q₀ v) = v := fun v => LinearMap.congr_fun hΛ₀ v
  set g : M → EuclideanSpace ℝ (Fin 2) := Λ ∘ ι with hg
  have hgC : ContMDiff (𝓡 2) (𝓡 2) 1 g := Λ.contDiff.contMDiff.comp hι1
  have hgd : ∀ {k}, T.IsTriangle a b k → ∀ {L : EuclideanSpace ℝ (Fin 2) → _},
      (∀ q ∈ cornerTriangle, HasFDerivWithinAt (ι ∘ T.triangleMap a b k) (L q) cornerTriangle q) →
      ∀ q ∈ openSimplex 2, HasFDerivAt (g ∘ T.triangleMap a b k) (Λ.comp (L q)) q :=
    fun hk _ hL q hq => Λ.hasFDerivAt.comp q ((hL q (mem_of_mem_nhds
      (cornerTriangle_mem_nhds_of_mem hq))).hasFDerivAt (cornerTriangle_mem_nhds_of_mem hq))
  -- the map to the plane is a chart at the middle
  have hgbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) g m) := by
    have h1 : mfderiv (𝓡 2) (𝓡 2) g m =
        (Λ : EuclideanSpace ℝ (Fin N) →L[ℝ] _).comp (mfderiv (𝓡 2) (𝓡 N) ι m) := by
      rw [hg,
        mfderiv_comp m Λ.differentiableAt.mdifferentiableAt (hι1.mdifferentiableAt one_ne_zero),
        mfderiv_eq_fderiv, Λ.fderiv]
      rfl
    let G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡 2) g m).toLinearMap
    have hG : Function.Surjective G := fun v => by
      refine ⟨mfderivWithin (𝓡 2) (𝓡 2) (T.triangleMap a b c) cornerTriangle q₀ v, ?_⟩
      have h2 := hΛ v
      rw [(hD _ hq₀).2.2] at h2
      change mfderiv (𝓡 2) (𝓡 2) g m _ = v
      rw [h1]
      exact h2
    exact ⟨(LinearMap.injective_iff_surjective (f := G)).2 hG, hG⟩
  -- the determinants near the middle
  let dd : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)) → ℝ := fun L =>
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      fun i => Λ.comp L (EuclideanSpace.single i (1 : ℝ))
  have hdd : ∀ L, dd L = Λ (L !₂[1, 0]) 0 * Λ (L !₂[0, 1]) 1 -
      Λ (L !₂[0, 1]) 0 * Λ (L !₂[1, 0]) 1 := fun L => by
    have e0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp
    have e1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp
    simp [dd, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, e0, e1]
  have hddc : Continuous dd := by
    simp only [funext hdd]
    fun_prop
  have hpos : ∀ᶠ q in 𝓝[cornerTriangle] q₀, 0 < dd (D q) :=
    ((hddc.continuousAt.tendsto).comp (hDc q₀ hq₀)).eventually_const_lt
      (show 0 < dd (D q₀) by simp [hdd, hΛ])
  have hneg : ∀ᶠ q in 𝓝[cornerTriangle] q₀, dd (D' q) < 0 :=
    ((hddc.continuousAt.tendsto).comp (hD'c q₀ hq₀)).eventually_lt_const
      (show dd (D' q₀) < 0 by simp [hdd, he, hw', hΛ, hw])
  have hne₀ : (𝓝[(openSimplex 2 : Set _)] q₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine mem_closure_of_tendsto (f := fun t : ℝ => (!₂[1 / 2 - t, t] : EuclideanSpace ℝ (Fin 2)))
      (b := 𝓝[>] 0) ?_ ?_
    · have hc : Continuous fun t : ℝ => (!₂[1 / 2 - t, t] : EuclideanSpace ℝ (Fin 2)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun a => by fin_cases a <;> simp <;> fun_prop)
      simpa [q₀] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      exact mem_openSimplex_two.2 ⟨by simp; linarith [ht.2], by simpa using ht.1, by simp; norm_num⟩
  have hle : 𝓝[(openSimplex 2 : Set _)] q₀ ≤ 𝓝[cornerTriangle] q₀ :=
    nhdsWithin_mono _ fun z hz => mem_of_mem_nhds (cornerTriangle_mem_nhds_of_mem hz)
  have hPm : ∀ {k}, T.IsTriangle a b k → T.triangleMap a b k q₀ = m →
      Tendsto (T.triangleMap a b k) (𝓝[cornerTriangle] q₀) (𝓝 m) := fun hk hkm => by
    have := (contMDiffOn_triangleMap hT hk).continuousOn q₀ hq₀
    rwa [ContinuousWithinAt, hkm] at this
  have hm' : T.triangleMap a b c' q₀ = m := by
    have h1 := triangleMap_edge_eq ht ht' (t := 1 / 2) (by norm_num)
    have h2 : ((1 / 2 : ℝ) • !₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = q₀ := by
      refine PiLp.ext fun l => ?_
      fin_cases l <;> simp [q₀]
    rwa [h2] at h1
  rcases o'.preservesAt_or_neg (Manifold.Orientation.euclidean 2) hgbij with hgo | hgo
  · obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := ((((hPm ht' hm').eventually (hgo.eventually hgC.contMDiffAt)).and
      hneg).filter_mono hle |>.and eventually_mem_nhdsWithin).exists
    have h1 := hq1.comp (hP' q hq) (hgC.mdifferentiableAt one_ne_zero)
      ((contMDiffAt_triangleMap hT ht' hq).mdifferentiableAt one_ne_zero)
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      (hgd ht' (fun z hz => (hD' z hz).1) q hq).fderiv] at h1
    exact lt_asymm h1 hq2
  · obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := ((((hPm ht rfl).eventually (hgo.eventually hgC.contMDiffAt)).and
      hpos).filter_mono hle |>.and eventually_mem_nhdsWithin).exists
    have h1 := hq1.comp (hP q hq) (hgC.mdifferentiableAt one_ne_zero)
      ((contMDiffAt_triangleMap hT ht hq).mdifferentiableAt one_ne_zero)
    refine h1.not_neg ?_
    rw [Manifold.Orientation.neg_neg, Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      (hgd ht (fun z hz => (hD z hz).1) q hq).fderiv]
    exact hq2

/-- At an edge from `a` to `b` there is one triangle on the right, where the listing `a, b, k` is
positive, and one on the left, where it is negative. -/
theorem exists_tail_head [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (hab : a ≠ b)
    (he : ({a, b} : Finset _) ∈ T.faces) :
    ∃ k k', k ≠ k' ∧ T.IsTriangle a b k ∧ T.IsTriangle a b k' ∧
      HasSimplexSign T o ![a, b, k] 1 ∧ HasSimplexSign T o ![a, b, k'] (-1) ∧
      ∀ u, T.IsTriangle a b u → u = k ∨ u = k' := by
  obtain ⟨k, k', hne, h, h', hall⟩ := exists_isTriangle_pair hab he
  obtain ⟨ε, hε⟩ := exists_hasSimplexSign hT h (o := o)
  have hε' := hε.opposite hT h h' hne
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨k, k', hne, h, h', hε, hε', hall⟩
  · exact ⟨k', k, hne.symm, h', h, by simpa using hε', hε, fun u hu => (hall u hu).symm⟩

end DefectTQFT.RTDefect

end
