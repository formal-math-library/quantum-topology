/-
The two sides of a simply connected flat surface.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Bridge.Proofs.Surface.Submanifold
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels
import Canon.Manifold3.Hierarchy.Proofs.First.EdgeSides
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Canon.Manifold3.Hierarchy.Proofs.StageSound.FlatSurface

/-!
# Sides of a simply connected flat surface

Two flat discs through one point are equally far, by their levels, from every point that their
tetrahedra share.  So at each point one linear function of the weights reads the levels of all
discs there up to a sign each, and the flat surface is a proper submanifold with no choice of
sides made beforehand.  If it is simply connected it is two-sided, which gives sides of the discs.

## Main results

* `LowDimensionalTopology.Tower.exists_linear_sides`: the function at a point.
* `LowDimensionalTopology.Tower.exists_isEdgeSideChoice_of_simplyConnected`: the sides.
-/

open Set Function Topology Filter AbstractSimplicialComplex NormalSurface NormalSurfaces
open NormalSurfaces.Retriangulate NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ}

/-- The level at an affine combination. -/
theorem discLevel_combination {t : Fin m} {k : Fin 7} {a a' c : ℝ} (ha : a + a' = 1)
    (y z : Fin 4 → ℝ) :
    discLevel x t k (a • y + a' • z) - c =
      a * (discLevel x t k y - c) + a' * (discLevel x t k z - c) := by
  simp only [discLevel_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination c * ha

/-- Discs through one point are equally far from a common point, measured by their levels. -/
theorem abs_offset_eq (hx : IsLabelledNumbers V x) {t t' : Fin m}
    {v v' u u' : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = placeMap V t' v')
    (hu : placeMap V t u = placeMap V t' u') {k k' : Fin 7} {j j' : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (hj' : j' < x (t', k'.castLE (by norm_num)))
    (hlev : discLevel x t k v - (j + 1) = 0) (hlev' : discLevel x t' k' v' - (j' + 1) = 0) :
    |discLevel x t k u - (j + 1)| = |discLevel x t' k' u' - (j' + 1)| := by
  set A := discLevel x t k u - (j + 1)
  set A' := discLevel x t' k' u' - (j' + 1)
  set ε : ℝ := 1 / (2 * (|A| + |A'| + 1)) with hε
  have hS : 0 < |A| + |A'| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hε2 : ε * (|A| + |A'| + 1) = 1 / 2 := by rw [hε]; field_simp
  have hε1 : ε ≤ 1 := by nlinarith [abs_nonneg A, abs_nonneg A']
  -- the points a little way along from the common point
  let toward : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun v u =>
    ⟨(1 - ε) • (v : Fin 4 → ℝ) + ε • (u : Fin 4 → ℝ),
      convex_stdSimplex ℝ (Fin 4) v.2 u.2 (sub_nonneg.2 hε1) hε0.le (sub_add_cancel 1 ε)⟩
  have hlevel : discLevel x t k (toward v u) - (j + 1) = ε * A := by
    refine (discLevel_combination (sub_add_cancel 1 ε) _ _).trans ?_
    rw [hlev, mul_zero, zero_add]
  have hlevel' : discLevel x t' k' (toward v' u') - (j' + 1) = ε * A' := by
    refine (discLevel_combination (sub_add_cancel 1 ε) _ _).trans ?_
    rw [hlev', mul_zero, zero_add]
  have hplace : placeMap V t (toward v u) = placeMap V t' (toward v' u') := by
    show placeMap V t ((1 - ε) • _ + ε • _) = placeMap V t' ((1 - ε) • _ + ε • _)
    simp only [map_add, map_smul, hv, hu]
  have hsmall : ε * |A| < 1 / 2 ∧ ε * |A'| < 1 / 2 := by
    constructor <;> nlinarith [abs_nonneg A, abs_nonneg A']
  have hR : ∀ r ∈ {r : ℝ | |r| = ε * |A|}, |r| < 1 / 2 := fun r hr =>
    (hr : |r| = _).trans_lt hsmall.1
  obtain ⟨l, i, hi, hl⟩ := (hx.mem_flatBand_iff (fun r hr => by simpa using hr) hR hplace).2
    ⟨k, j, hj, (congrArg abs hlevel).trans (by rw [abs_mul, abs_of_pos hε0])⟩
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hi hj' (hR _ hl) (by
    rw [hlevel', abs_mul, abs_of_pos hε0]
    exact hsmall.2)
  have h : |ε * A'| = ε * |A| := by rw [← hlevel']; exact hl
  rw [abs_mul, abs_of_pos hε0] at h
  exact (mul_left_cancel₀ hε0.ne' h).symm

/-- **One linear function reads the levels at a point.**  At a point of the flat discs it is,
up to a sign in each tetrahedron there, the offset from the disc through the point. -/
theorem exists_linear_sides (hx : IsLabelledNumbers V x) {p : tetrahedraSpace d}
    (hp : p ∈ flatSet V x) :
    ∃ L : (Fin (d.1 + 1) → ℝ) →L[ℝ] ℝ, ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ) →
        (∀ b, L (Pi.single (V t b) 1) ≠ 0) ∧ ∃ (k : Fin 7) (j : ℕ) (σ : ℝ),
          j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k v - (j + 1) = 0 ∧ |σ| = 1 ∧
          ∀ u : stdSimplex ℝ (Fin 4), L (placeMap V t u) = σ * (discLevel x t k u - (j + 1)) := by
  classical
  have hV := hx.label_injective
  let At := {q : Fin m × stdSimplex ℝ (Fin 4) // placeMap V q.1 q.2 = (p : Fin (d.1 + 1) → ℝ)}
  choose K J hJ hlev using fun q : At => exists_disc_of_mem_flatSet hx hp q.2
  let A : At → Fin 4 → ℝ := fun q b => discWeight x q.1.1 (K q) b - (J q + 1)
  have hA : ∀ q b, A q b ≠ 0 := fun q b => discWeight_sub_ne_zero hx (hJ q) b
  -- at two common corners the offsets have one product
  have hprod : ∀ (q q' : At) b b' c c', V q.1.1 b = V q'.1.1 b' → V q.1.1 c = V q'.1.1 c' →
      A q b * A q c = A q' b' * A q' c' := by
    intro q q' b b' c c' hb hc
    let mid : Fin 4 → Fin 4 → stdSimplex ℝ (Fin 4) := fun b c =>
      ⟨(1 / 2 : ℝ) • Pi.single b 1 + (1 / 2 : ℝ) • Pi.single c 1,
        convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c)
          (by norm_num) (by norm_num) (by norm_num)⟩
    have hcorner : ∀ (q : At) b,
        discLevel x q.1.1 (K q) (Pi.single b 1) - (J q + 1) = A q b := fun q b => by
      simp [discLevel_eq_sum, Pi.single_apply, A]
    have hmid : ∀ (q : At) b c,
        discLevel x q.1.1 (K q) (mid b c) - (J q + 1) = 1 / 2 * (A q b + A q c) := fun q b c => by
      refine (discLevel_combination (by norm_num) _ _).trans ?_
      rw [hcorner, hcorner, mul_add]
    have hsingle : ∀ (t : Fin m) b, placeMap V t (Pi.single b 1) = Pi.single (V t b) 1 :=
      fun t b => by simp [placeMap, Pi.single_apply]
    have hsum : ∀ b b' c c', V q.1.1 b = V q'.1.1 b' → V q.1.1 c = V q'.1.1 c' →
        |A q b + A q c| = |A q' b' + A q' c'| := fun b b' c c' hb hc => by
      have h := abs_offset_eq hx (q.2.trans q'.2.symm) (u := mid b c) (u' := mid b' c')
        (show placeMap V _ ((1 / 2 : ℝ) • _ + _) = placeMap V _ ((1 / 2 : ℝ) • _ + _) by
          simp only [map_add, map_smul, hsingle, hb, hc])
        (hJ q) (hJ q') (hlev q) (hlev q')
      rw [hmid, hmid, abs_mul, abs_mul] at h
      exact mul_left_cancel₀ (by norm_num) h
    have e₁ := congrArg (· ^ 2) (hsum b b' c c' hb hc)
    have e₂ := congrArg (· ^ 2) (hsum b b' b b' hb hb)
    have e₃ := congrArg (· ^ 2) (hsum c c' c c' hc hc)
    simp only [sq_abs] at e₁ e₂ e₃
    linarith
  -- a corner of the face of the point is in every tetrahedron there
  obtain ⟨t₀, v₀, -, hv₀⟩ := id hp
  let q₀ : At := ⟨(t₀, v₀), hv₀⟩
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b, (v₀ : Fin 4 → ℝ) b ≠ 0 by rw [coord_sum]; exact one_ne_zero)
  have hbase : ∀ q : At, ∃ b, V q.1.1 b = V t₀ b₀ := fun q =>
    (exists_label_of_ne_zero hV (hv₀.trans q.2.symm) hb₀).imp fun _ h => h.1
  choose base hbase using hbase
  have hc : |A q₀ b₀| ≠ 0 := abs_ne_zero.2 (hA q₀ b₀)
  let w : Fin (d.1 + 1) → ℝ := fun i =>
    if h : ∃ (q : At) (b : Fin 4), V q.1.1 b = i then
      A h.choose h.choose_spec.choose * A h.choose (base h.choose) / |A q₀ b₀| else 0
  have hw : ∀ (q : At) b, w (V q.1.1 b) = A q b * A q (base q) / |A q₀ b₀| := fun q b => by
    have h : ∃ (q' : At) (c : Fin 4), V q'.1.1 c = V q.1.1 b := ⟨q, b, rfl⟩
    simp only [w, dif_pos h]
    rw [hprod _ q _ b _ (base q) h.choose_spec.choose_spec ((hbase _).trans (hbase q).symm)]
  refine ⟨∑ i, w i • ContinuousLinearMap.proj i, fun t v hv => ?_⟩
  set q : At := ⟨(t, v), hv⟩
  have hwt : ∀ b, w (V t b) = A q b * A q (base q) / |A q₀ b₀| := hw q
  refine ⟨fun b => ?_, K q, J q, A q (base q) / |A q₀ b₀|, hJ q, hlev q, ?_, fun u => ?_⟩
  · simp [Pi.single_apply, hwt, hA, hc]
  · have h := hprod q q₀ (base q) b₀ (base q) b₀ (hbase q) (hbase q)
    rw [abs_div, abs_abs, div_eq_one_iff_eq hc]
    exact abs_eq_iff_mul_self_eq.2 h
  · rw [discLevel_eq_sum, show ((J q : ℝ) + 1) = ∑ b, (u : Fin 4 → ℝ) b * (J q + 1) by
      rw [← Finset.sum_mul, coord_sum, one_mul], ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hplace : placeMap V t u = ∑ b, (u : Fin 4 → ℝ) b • Pi.single (V t b) (1 : ℝ) := by
      simp [placeMap]
    rw [hplace, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hwt, A, q]
    ring

/-- **A simply connected flat surface has sides.** -/
theorem exists_isEdgeSideChoice_of_simplyConnected {d : ℕ × List (List ℕ)}
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hd : IsTetrahedronList d)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hS : IsCompact (flatSet V x))
    [SimplyConnectedSpace (flatSet V x)] :
    ∃ ν, IsEdgeSideChoice V x ν := by
  classical
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  have hV := hx.label_injective
  have := hM.t2Space
  have := hM.1
  have hX : (tetraSpan V).space = tetrahedraSpace d := by
    rw [hspace, space_tetraSetComplex]
    exact iUnion_congr fun t => (image_placeMap_eq_closedFace hV t).symm
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    (hM.toOther.of_homeomorph (Homeomorph.setCongr hX.symm))
  have hsub : TopManifold.IsProperSubmanifold 3 2 (flatSet V x) := by
    refine ⟨by norm_num, hS.isClosed, fun p hp => ?_⟩
    obtain ⟨L, hL⟩ := exists_linear_sides hx hp
    have hmap : ∀ u ∈ (tetraSpan V).space, Canon.vertexMap (tetraSpan V) L u = L u := fun u hu => by
      obtain ⟨f, hf, huf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hu
      exact Canon.vertexMap_eq_affine hf huf (g := L.toContinuousAffineMap) fun v _ => rfl
    have hp0 : L p = 0 := by
      obtain ⟨t, v, -, hv⟩ := id hp
      obtain ⟨-, k, j, σ, -, h0, -, hu⟩ := hL t v hv
      rw [← hv, hu, h0, mul_zero]
    refine hasFlatChartAt_or_hasBoundaryChartAt_level hX hK hPL (P := L) (x := p) ?_ ?_ ?_
    · exact (hmap _ (hX.symm.subset p.2)).trans hp0
    · -- the corners of the face of the point are in the tetrahedra there
      rintro _ ⟨s, -, rfl⟩ ⟨μ, hμ, -, hsum⟩ _ hi
      obtain ⟨i, his, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨t, v, -, hv⟩ := id hp
      have hpi : (p : Fin (d.1 + 1) → ℝ) i = μ (Canon.unitVertex i) := by
        rw [← hsum, Finset.sum_map, Finset.sum_apply, Finset.sum_eq_single_of_mem i his]
        · show μ _ * (Pi.single i 1 : Fin (d.1 + 1) → ℝ) i = μ _
          simp
        · intro l _ hl
          show μ _ * (Pi.single l 1 : Fin (d.1 + 1) → ℝ) i = 0
          simp [hl.symm]
      obtain ⟨b, rfl⟩ : ∃ b, V t b = i := by
        by_contra! hno
        exact (hμ _ (Finset.mem_map_of_mem _ his)).ne' (by
          rw [← hpi, ← hv, placeMap_apply_of_notMem _ _ hno])
      exact (hL t v hv).1 b
    · have hnear : ∀ᶠ q : tetrahedraSpace d in 𝓝 p, |L q| < 1 / 2 :=
        (isOpen_lt (L.continuous.comp continuous_subtype_val).abs continuous_const).mem_nhds
          (show |L p| < 1 / 2 by rw [hp0]; norm_num)
      filter_upwards [hnear, eventually_forall_mem_image_placeMap (V := V) p] with q hq hqp
      obtain ⟨t, u, -, hu⟩ := by simpa only [hspace, mem_iUnion, mem_image] using q.2
      obtain ⟨v, -, hv⟩ := hqp t ⟨u, mem_univ _, hu⟩
      obtain ⟨-, k, j, σ, hj, -, hσ, hLu⟩ := hL t v hv
      rw [hmap _ (hX.symm.subset q.2), ← hu, hLu]
      rw [← hu, hLu, abs_mul, hσ, one_mul] at hq
      rw [mul_eq_zero, or_iff_right (fun e => by simp [e] at hσ)]
      refine ⟨fun hqS => ?_, fun h0 => ⟨t, u, ⟨k, j, hj, mem_singleton_iff.2 h0⟩, hu⟩⟩
      obtain ⟨k', j', hj', h'⟩ := exists_disc_of_mem_flatSet hx hqS hu
      obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (by rw [h']; norm_num) hq
      exact h'
  exact exists_isEdgeSideChoice_of_isTwoSided hd hlab hx
    (isTwoSided_of_simplyConnected hM.toOther hS
      (Canon.isProperlyEmbeddedSurface_of_charts hS.isClosed fun p hp =>
        hsub.exists_middleLevelChart hp)).toManifold3

end LowDimensionalTopology.Tower
