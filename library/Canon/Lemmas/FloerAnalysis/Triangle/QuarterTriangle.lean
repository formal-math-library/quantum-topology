/-
The one holomorphic triangle on a quarter of the unit disc, its multiplicities and its index.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterDisc
import Canon.Lemmas.FloerAnalysis.Triangle.RoundTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.TriangleTurning
import Canon.Lemmas.HeegaardFloer.MaslovTransport

/-!
# The holomorphic triangle on the quarter disc

In the first symmetric product of the plane, with the three arcs of `QuarterDisc` and the complex
structure, there is exactly one holomorphic triangle connecting `0`, `i` and `1`, over all classes.
Its multiplicity vanishes outside the quarter and not inside, and every class has Maslov index
zero.  So its class avoids basepoints outside the quarter and no basepoint inside.

## Main results

* `FloerAnalysis.QuarterDisc.exists_wFree_quarterTriangle`,
  `FloerAnalysis.QuarterDisc.not_isWFree_inside`, `FloerAnalysis.QuarterDisc.eq_quarterTriangle`,
  `FloerAnalysis.QuarterDisc.isTriangleIndex_iff`.
-/

noncomputable section

namespace FloerAnalysis

namespace QuarterDisc

open Complex Metric Set Filter Topology HeegaardFloer HeegaardFloer.PlaneModel
open HeegaardFloer.ModelDisk TriangleModel
open scoped Manifold ContDiff Real

/-- The complex structure of the symmetric product, at every point of the triangle. -/
def complexFamily : ℂ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ => StandardDisk.smulI 0

/-- A connected set off the boundary values that leaves the image of a holomorphic map of the
disc misses it altogether. -/
theorem disjoint_image_of_escape {g : ℂ → ℂ} {A C : Set ℂ}
    (hc : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hA : ∀ z : ℂ, ‖z‖ = 1 → g z ∈ A) (hC : IsPreconnected C) (hCA : Disjoint C A)
    (hesc : ∃ q ∈ C, q ∉ g '' closedBall 0 1) :
    Disjoint C (g '' closedBall 0 1) := by
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ C → g z ∈ g '' ball 0 1 := fun z hz h =>
    mem_image_of_mem g (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne
      fun e => Set.disjoint_left.1 hCA h (hA z e)))
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
  · have h := EqOn.of_subset_closure (g := fun _ => w) hw hc continuousOn_const
      ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    rw [Set.disjoint_left]
    rintro _ hp ⟨z, hz, rfl⟩
    refine Set.disjoint_left.1 hCA hp ?_
    rw [h hz, ← h (mem_closedBall_zero_iff.2 norm_one.le)]
    exact hA 1 norm_one
  · rw [Set.disjoint_left]
    rintro _ hp ⟨z, hz, rfl⟩
    obtain ⟨q, hqC, hq⟩ := hesc
    obtain ⟨r, -, hr, hr'⟩ := hC _ _ (ho _ Subset.rfl isOpen_ball)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed.isOpen_compl
      (fun r hr => (em (r ∈ g '' closedBall 0 1)).imp
        (fun ⟨y, hy, e⟩ => e ▸ hball y hy (e.symm ▸ hr)) id)
      ⟨_, hp, hball z hz hp⟩ ⟨q, hqC, hq⟩
    exact hr' (image_mono ball_subset_closedBall hr)

/-- The points off the quarter, the axes and the circle. -/
def outside : Set ℂ := (quarter ∪ {u | u.re = 0} ∪ {u | u.im = 0} ∪ sphere 0 1)ᶜ

theorem compl_quarter_subset_closure : quarterᶜ ⊆ closure outside := by
  have hre : Dense {u : ℂ | u.re = 0}ᶜ := by
    refine interior_eq_empty_iff_dense_compl.1 ?_
    rw [show {u : ℂ | u.re = 0} = Complex.re ⁻¹' {0} from rfl, Complex.interior_preimage_re,
      interior_singleton, preimage_empty]
  have him : Dense {u : ℂ | u.im = 0}ᶜ := by
    refine interior_eq_empty_iff_dense_compl.1 ?_
    rw [show {u : ℂ | u.im = 0} = Complex.im ⁻¹' {0} from rfl, Complex.interior_preimage_im,
      interior_singleton, preimage_empty]
  have hs : Dense (sphere (0 : ℂ) 1)ᶜ :=
    interior_eq_empty_iff_dense_compl.1 (interior_sphere 0 one_ne_zero)
  have hd : Dense ({u : ℂ | u.re = 0}ᶜ ∩ {u : ℂ | u.im = 0}ᶜ ∩ (sphere (0 : ℂ) 1)ᶜ) :=
    (hre.inter_of_isOpen_left him
      (isClosed_eq continuous_re continuous_const).isOpen_compl).inter_of_isOpen_left hs
      ((isClosed_eq continuous_re continuous_const).isOpen_compl.inter
        (isClosed_eq continuous_im continuous_const).isOpen_compl)
  refine (hd.open_subset_closure_inter isCompact_quarter.isClosed.isOpen_compl).trans
    (closure_mono ?_)
  intro u hu
  simp only [outside, mem_compl_iff, mem_inter_iff, mem_union, not_or] at hu ⊢
  tauto

theorem notMem_arcs {p : ℂ} (hp : p ∈ outside) : p ∉ realArc ∪ imagArc ∪ roundArc := by
  simp only [outside, mem_compl_iff, mem_union, not_or, mem_ofPred_eq,
    mem_sphere_zero_iff_norm] at hp
  rintro ((h | h) | h)
  exacts [hp.1.2 h.1, hp.1.1.2 h.1, hp.2 h.1]

/-- From a point outside a connected set off the arcs leads to infinity, in the vertical strip
spanned by the point and the unit disc. -/
theorem exists_escape {p : ℂ} (hp : p ∈ outside) :
    ∃ C : Set ℂ, p ∈ C ∧ IsPreconnected C ∧ Disjoint C (realArc ∪ imagArc ∪ roundArc) ∧
      (∀ R : ℝ, ∃ q ∈ C, R < ‖q‖) ∧ ∀ q ∈ C, q.re ∈ Icc (min (-1) p.re) (max 1 p.re) := by
  have hpA := notMem_arcs hp
  simp only [outside, mem_compl_iff, mem_union, not_or, mem_ofPred_eq,
    mem_sphere_zero_iff_norm] at hp
  obtain ⟨⟨⟨hpq, hre⟩, him⟩, hn⟩ := hp
  -- a vertical ray from `c`, joined to a convex set
  have key : ∀ (T : Set ℂ) (c : ℂ), p ∈ T → c ∈ T → Convex ℝ T → c.re ≠ 0 → c.im ≠ 0 →
      (∀ u ∈ T, u.re ∈ Icc (min (-1) p.re) (max 1 p.re) ∧
        u ∉ realArc ∪ imagArc ∪ roundArc) →
      (∀ t : ℝ, 1 < t → (⟨c.re, t * c.im⟩ : ℂ) ∉ roundArc) →
      ∃ C : Set ℂ, p ∈ C ∧ IsPreconnected C ∧ Disjoint C (realArc ∪ imagArc ∪ roundArc) ∧
        (∀ R : ℝ, ∃ q ∈ C, R < ‖q‖) ∧ ∀ q ∈ C, q.re ∈ Icc (min (-1) p.re) (max 1 p.re) := by
    intro T c hpT hcT hT hcr hci hTd hray
    have hcont : Continuous fun t : ℝ => (⟨c.re, t * c.im⟩ : ℂ) :=
      (by fun_prop : Continuous fun t : ℝ => (c.re : ℂ) + (t * c.im : ℝ) * I).congr fun t =>
        (Complex.mk_eq_add_mul_I _ _).symm
    refine ⟨T ∪ (fun t : ℝ => (⟨c.re, t * c.im⟩ : ℂ)) '' Ici 1, Or.inl hpT,
      IsPreconnected.union c hcT ⟨1, self_mem_Ici, by simp⟩ hT.isPreconnected
        (isPreconnected_Ici.image _ hcont.continuousOn), ?_, fun R => ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro u (hu | ⟨t, ht, rfl⟩)
      · exact (hTd u hu).2
      · rcases (mem_Ici.1 ht).eq_or_lt with rfl | h1
        · simpa using (hTd c hcT).2
        rintro ((h | h) | h)
        exacts [mul_ne_zero (zero_lt_one.trans h1).ne' hci h.1, hcr h.1, hray t h1 h]
    · refine ⟨_, Or.inr ⟨max 1 ((|R| + 1) / |c.im|), mem_Ici.2 (le_max_left _ _), rfl⟩, ?_⟩
      refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
      rw [abs_mul, abs_of_pos (zero_lt_one.trans_le (le_max_left 1 _))]
      have := (div_le_iff₀ (abs_pos.2 hci)).1 (le_max_right 1 ((|R| + 1) / |c.im|))
      linarith [le_abs_self R]
    · rintro q (hq | ⟨t, -, rfl⟩)
      exacts [(hTd q hq).1, (hTd c hcT).1]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · -- the open disc: the quadrant of the point
    have hs : ∀ r : ℝ, r ≠ 0 → ∃ x : ℝ, x ^ 2 = 1 / 4 ∧ 0 < x * r ∧ (r < 0 → x = -(1 / 2)) := by
      intro r hr
      rcases lt_or_gt_of_ne hr with h | h
      · exact ⟨-(1 / 2), by norm_num, by linarith, fun _ => rfl⟩
      · exact ⟨1 / 2, by norm_num, by linarith, fun h' => by linarith⟩
    obtain ⟨x, hx2, hx, hx0⟩ := hs p.re hre
    obtain ⟨y, hy2, hy, hy0⟩ := hs p.im him
    refine key (ball 0 1 ∩ ({u | 0 < u.re * p.re} ∩ {u | 0 < u.im * p.im})) ⟨x, y⟩
      ⟨mem_ball_zero_iff.2 hlt, mul_self_pos.2 hre, mul_self_pos.2 him⟩
      ⟨mem_ball_zero_iff.2 ?_, hx, hy⟩
      ((convex_ball 0 1).inter ((convex_halfSpace_gt ⟨fun _ _ => by simp [add_mul],
        fun _ _ => by simp [mul_assoc]⟩ 0).inter (convex_halfSpace_gt
          ⟨fun _ _ => by simp [add_mul], fun _ _ => by simp [mul_assoc]⟩ 0)))
      (left_ne_zero_of_mul hx.ne') (left_ne_zero_of_mul hy.ne') (fun u hu => ⟨?_, ?_⟩)
      fun t ht h => ?_
    · rw [Complex.norm_def, Real.sqrt_lt' one_pos, normSq_apply]
      simp only
      linarith
    · have h := abs_lt.1 ((abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu.1))
      exact ⟨(min_le_left _ _).trans h.1.le, h.2.le.trans (le_max_left _ _)⟩
    · rintro ((h | h) | h)
      exacts [left_ne_zero_of_mul hu.2.2.ne' h.1, left_ne_zero_of_mul hu.2.1.ne' h.1,
        (mem_ball_zero_iff.1 hu.1).ne h.1]
    · have h1 : -(1 / 4) < x := h.2.1
      have h2 : -(1 / 4) < t * y := h.2.2
      refine hpq ⟨hlt.le, not_lt.1 fun h0 => ?_, not_lt.1 fun h0 => ?_⟩
      · linarith [hx0 h0]
      · rw [hy0 h0] at h2
        linarith
  · refine key {p} p rfl rfl (convex_singleton p) hre him (fun u hu => ?_) fun t ht h => ?_
    · rw [mem_singleton_iff.1 hu]
      exact ⟨⟨min_le_right _ _, le_max_right _ _⟩, hpA⟩
    · have h1 : normSq (⟨p.re, t * p.im⟩ : ℂ) = 1 := by rw [normSq_eq_norm_sq, h.1, one_pow]
      have h2 : 1 < normSq p := by rw [normSq_eq_norm_sq]; exact one_lt_pow₀ hgt two_ne_zero
      rw [normSq_apply] at h1 h2
      simp only at h1
      nlinarith [mul_self_pos.2 him, mul_pos (sub_pos.2 ht) (mul_self_pos.2 him)]

/-! ### The triangle -/

/-- The family of one arc has it as its union. -/
theorem iUnion_single (A : Set ℂ) : (⋃ j, single A j) = A := iUnion_const A

theorem pairwise_quarter : Pairwise (Function.onFun Disjoint fun _ : Fin 1 => quarter) :=
  fun i j h => absurd (Subsingleton.elim i j) h

theorem isTriangleRegion_single :
    ∀ _ : Fin 1, IsTriangleRegion quarter (⋃ j, single realArc j)
      ((⋃ j, single imagArc j) ∪ ⋃ j, single roundArc j) toDisc fromDisc := by
  intro
  rw [iUnion_single, iUnion_single, iUnion_single]
  exact isTriangleRegion

/-- The triangle exists, is holomorphic and misses the points off the quarter. -/
theorem exists_quarterTriangle :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1))
      (h : IsWhitneyTriangle (torus (single realArc)) (torus (single imagArc))
        (torus (single roundArc)) (pt 0) (pt I) (pt 1) u),
      (∀ z, u z = pt (fromDisc z)) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (single realArc)) (torus (single imagArc))
          (torus (single roundArc)) (pt 0) (pt I) (pt 1)) ∧
      ∀ p : ℂ, p ∉ quarter → IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (single realArc)) (torus (single imagArc))
          (torus (single roundArc)) (pt 0) (pt I) (pt 1)) 0 := by
  have hm : ∀ z : ℂ, ‖z‖ = 1 →
      (0 ≤ z.re → fromDisc z ∈ realArc) ∧ (z.re ≤ 0 → z.im ≤ 0 → fromDisc z ∈ imagArc) ∧
        (z.re ≤ 0 → 0 ≤ z.im → fromDisc z ∈ roundArc) := fun z hz => fromDisc_mem_arcs hz
  obtain ⟨v0, vI, v1⟩ := fromDisc_vertices
  obtain ⟨u, h, hu, hmem, hmult⟩ := exists_smallTriangle (Φ := fun _ => toDisc)
    (Ψ := fun _ => fromDisc)
    (fun z h1 h2 => (mk_mem_torus_single_iff _).2 ((hm z h1).1 h2))
    (fun z h1 h2 h3 => (mk_mem_torus_single_iff _).2 ((hm z h1).2.1 h2 h3))
    (fun z h1 h2 h3 => (mk_mem_torus_single_iff _).2 ((hm z h1).2.2 h2 h3))
    (x := pt 0) (y := pt I) (v := pt 1) (by rw [v0]; rfl) (by rw [vI]; rfl) (by rw [v1]; rfl)
    isTriangleRegion_single
  exact ⟨u, h, hu, hmem, fun p hp => hmult p fun _ => hp⟩

/-- **Uniqueness in all classes.** -/
theorem eq_quarterTriangle
    {ψ : TriangleClass (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ) (z) :
    u z = pt (fromDisc z) := by
  obtain ⟨h, -, hsm, hhol⟩ := hu
  obtain ⟨g, rfl⟩ := exists_eq_symDisk u
  set G : ℂ → ℂ := diskExtension g
  have hGc : ContinuousOn G (closedBall 0 1) := MaslovTransport.continuousOn_diskExtension g
  have hGd : DifferentiableOn ℂ G (ball 0 1) := fun y hy => by
    have hy' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (diskExtension (symDisk g)) y :=
      mdifferentiableAt_iff_target.2
        ⟨(MultiplicityUnique.continuousOn_diskExtension _).continuousAt
            (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall),
          mdifferentiableAt_iff_differentiableAt.2
            (StandardDisk.differentiableAt_chartAt_comp ⟨hsm, hhol⟩ hy (mem_chart_source _ _))⟩
    have h1 := (planeSym.symm.mdifferentiable one_ne_zero _).comp y hy'
    have h2 : (planeSym.symm ∘ diskExtension (symDisk g)) = fun t _ => G t := by
      funext t k
      rw [Function.comp_apply, symDisk, MaslovTransport.diskExtension_comp,
        diskExtension_planeDisk]
      exact congrFun (planeSym.symm_apply_apply (fun _ => G t)) k
    rw [h2, mdifferentiableAt_iff_differentiableAt] at h1
    exact (differentiableAt_pi.1 h1 0).differentiableWithinAt
  have hGe : ∀ t : closedBall (0 : ℂ) 1, G t = g t := fun t => dif_pos t.2
  have hedge : ∀ t : ℂ, ‖t‖ = 1 → G t ∈ realArc ∪ imagArc ∪ roundArc := fun t ht => by
    have htb : t ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ht.le
    rw [hGe ⟨t, htb⟩]
    have hT : ∀ A, symDisk g ⟨t, htb⟩ ∈ torus (single A) → g ⟨t, htb⟩ ∈ A := fun A hA =>
      (mk_mem_torus_single_iff _).1 (symDisk_apply g _ ▸ hA)
    rcases le_total 0 t.re with h1 | h1
    · exact Or.inl (Or.inl (hT _ (h.2.2.2.1 ⟨t, htb⟩ ht h1)))
    rcases le_total t.im 0 with h2 | h2
    · exact Or.inl (Or.inr (hT _ (h.2.2.2.2.1 ⟨t, htb⟩ ht h1 h2)))
    · exact Or.inr (hT _ (h.2.2.2.2.2 ⟨t, htb⟩ ht h1 h2))
  obtain ⟨v0, vI, v1⟩ := fromDisc_vertices
  refine eq_productTriangle (d := 1) (K := fun _ => quarter) (Φ := fun _ => toDisc)
    (Ψ := fun _ => fromDisc) (fun _ => isTriangleRegion) pairwise_quarter ⟨hsm, hhol⟩
    ?_ ?_ ?_ (D := outside) ?_ ?_ z
  · intro t h1 h2 p hp
    simpa [iUnion_single] using mem_iUnion_of_mem_points (h.2.2.2.1 t h1 h2) hp
  · intro t h1 h2 p hp
    rcases le_total (t : ℂ).im 0 with h3 | h3
    · exact Or.inl (by simpa [iUnion_single] using
        mem_iUnion_of_mem_points (h.2.2.2.2.1 t h1 h2 h3) hp)
    · exact Or.inr (by simpa [iUnion_single] using
        mem_iUnion_of_mem_points (h.2.2.2.2.2 t h1 h2 h3) hp)
  · intro t ht
    rcases ht with ht | ht | ht
    · rw [h.1 t ht, ht, v0]; rfl
    · rw [h.2.1 t ht, ht, vI]; rfl
    · rw [h.2.2.1 t ht, ht, v1]; rfl
  · rw [iUnion_const]
    exact compl_quarter_subset_closure
  · intro t ht p hp hmem
    rw [symDisk_apply, pt] at hmem
    obtain ⟨-, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hmem
    obtain ⟨C, hpC, hC, hCA, hbig, -⟩ := exists_escape hp
    obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      hGc).isBounded.exists_norm_le
    obtain ⟨q, hq, hqR⟩ := hbig R
    exact Set.disjoint_left.1 (disjoint_image_of_escape hGc hGd hedge hC hCA
      ⟨q, hq, fun hq' => (hR q hq').not_gt hqR⟩) hpC ⟨t, t.2, (hGe t).trans hk⟩

/-! ### The index -/

/-- A diffeomorphism carries the index of a triangle. -/
theorem hasTriangleIndex_comp {d : ℕ} {X X' : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [TopologicalSpace X']
    [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']
    (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X') {q : (Fin d → ℂ) → X}
    {a b c : Fin d → Set ℂ} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ}
    (h : HasTriangleIndex q a b c x y v u μ) :
    HasTriangleIndex (Φ ∘ q) a b c (Φ x) (Φ y) (Φ v) ((Φ.toHomeomorph : C(X, X')).comp u) μ := by
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, ha, hc, hb, hx, hy, hv, hμ⟩ := h
  exact ⟨_, ϑa, ϑb, ϑc, Θx, Θy, Θv, MaslovTransport.isTrivialization_comp Φ hΨ,
    MaslovTransport.isBoundaryAngle_comp Φ ha, MaslovTransport.isBoundaryAngle_comp Φ hc,
    MaslovTransport.isBoundaryAngle_comp Φ hb, MaslovTransport.isCornerAngle_comp Φ hx,
    MaslovTransport.isCornerAngle_comp Φ hy, MaslovTransport.isCornerAngle_comp Φ hv, hμ⟩

/-- A curve through a point of an open set is, reparametrised, a curve in it. -/
theorem isTangentVector_inter {B U : Set ℂ} {γ : ℝ → ℂ} {τ : ℂ} (hU : IsOpen U)
    (hγ : Continuous γ) (hd : HasDerivAt γ τ 0) (hB : ∀ t, γ t ∈ B) (h0 : γ 0 ∈ U) :
    IsTangentVector (B ∩ U) (γ 0) τ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hU.preimage hγ) 0 h0
  set r : ℝ → ℝ := fun t => δ / 2 * Real.sin (t / (δ / 2))
  have hr : HasDerivAt r 1 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const (δ / 2)).sin.const_mul (δ / 2)).congr_deriv ?_
    simp [hδ.ne']
  have hr0 : r 0 = 0 := by simp [r]
  refine isTangentVector_plane_iff.2 ⟨γ ∘ r, by simp [hr0], fun t => ⟨hB _, hsub ?_⟩,
    (hγ.comp (by fun_prop)).continuousAt, ?_⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith [Real.abs_sin_le_one (t / (δ / 2))]
  · simpa using hd.scomp_of_eq (0 : ℝ) hr hr0.symm

theorem arc_eq_inter :
    realArc = {u : ℂ | u.im = 0} ∩ re ⁻¹' Ioo (-(1 / 4)) (5 / 4) ∧
      imagArc = {u : ℂ | u.re = 0} ∩ im ⁻¹' Ioo (-(1 / 4)) (5 / 4) ∧
      roundArc = {u : ℂ | ‖u‖ = 1} ∩ (re ⁻¹' Ioi (-(1 / 4)) ∩ im ⁻¹' Ioi (-(1 / 4))) :=
  ⟨rfl, rfl, rfl⟩

theorem isTangentVector_realArc_iff {p τ : ℂ} (hp : p ∈ realArc) :
    IsTangentVector realArc p τ ↔ ∃ r : ℝ, τ = r * 1 := by
  refine ⟨fun ⟨γ, h0, hγ, hc, hd⟩ => (PlaneTriangle.isTangentVector_horizontal_iff hp.1).1
    ⟨γ, h0, fun t => (hγ t).1, hc, hd⟩, ?_⟩
  rintro ⟨r, rfl⟩
  have h := isTangentVector_inter (B := {u : ℂ | u.im = 0})
    (U := re ⁻¹' Ioo (-(1 / 4)) (5 / 4)) (γ := fun t => p + (t : ℂ) * (r * 1))
    (isOpen_Ioo.preimage continuous_re) (by fun_prop)
    (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      ((r : ℂ) * 1)).const_add p)
    (fun t => by simp [hp.1]) (by simpa using hp.2)
  rw [ofReal_zero, zero_mul, add_zero, ← arc_eq_inter.1] at h
  rwa [mul_one]

theorem isTangentVector_imagArc_iff {p τ : ℂ} (hp : p ∈ imagArc) :
    IsTangentVector imagArc p τ ↔ ∃ r : ℝ, τ = r * I := by
  refine ⟨fun ⟨γ, h0, hγ, hc, hd⟩ => (PlaneTriangle.isTangentVector_vertical_iff hp.1).1
    ⟨γ, h0, fun t => (hγ t).1, hc, hd⟩, ?_⟩
  rintro ⟨r, rfl⟩
  have h := isTangentVector_inter (B := {u : ℂ | u.re = 0})
    (U := im ⁻¹' Ioo (-(1 / 4)) (5 / 4)) (γ := fun t => p + (t : ℂ) * (r * I))
    (isOpen_Ioo.preimage continuous_im) (by fun_prop)
    (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      ((r : ℂ) * I)).const_add p)
    (fun t => by simp [hp.1]) (by simpa using hp.2)
  rw [ofReal_zero, zero_mul, add_zero, ← arc_eq_inter.2.1] at h
  exact h

theorem isTangentVector_roundArc_iff {p τ : ℂ} (hp : p ∈ roundArc) :
    IsTangentVector roundArc p τ ↔ ∃ r : ℝ, τ = r * (I * p) := by
  refine ⟨fun ⟨γ, h0, hγ, hc, hd⟩ => (isTangentVector_sphere_iff hp.1).1
    ⟨γ, h0, fun t => mem_sphere_zero_iff_norm.2 (hγ t).1, hc, hd⟩, ?_⟩
  rintro ⟨r, rfl⟩
  have h := isTangentVector_inter (B := {u : ℂ | ‖u‖ = 1})
    (U := re ⁻¹' Ioi (-(1 / 4)) ∩ im ⁻¹' Ioi (-(1 / 4)))
    (γ := fun t => p * Complex.exp ((t : ℂ) * (r * I)))
    ((isOpen_Ioi.preimage continuous_re).inter (isOpen_Ioi.preimage continuous_im))
    (by fun_prop) (τ := r * (I * p))
    (((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((r : ℂ) * I)).cexp).const_mul
      p).congr_deriv (by simp; ring))
    (fun t => by simp [← mul_assoc, ← ofReal_mul, hp.1]) (by simpa using hp.2)
  rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← arc_eq_inter.2.2] at h
  exact h

/-- The corner angles are three right angles. -/
theorem corner_iff :
    (∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single realArc) (single imagArc)
        (fun _ => (0 : ℂ)) Θ ↔ Θ = π / 2) ∧
    (∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single imagArc) (single roundArc)
        (fun _ => I) Θ ↔ Θ = π / 2) ∧
    ∀ Θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single realArc) (single roundArc)
        (fun _ => (1 : ℂ)) Θ ↔ Θ = π / 2 := by
  have h0a : (0 : ℂ) ∈ realArc := by norm_num [realArc]
  have h0b : (0 : ℂ) ∈ imagArc := by norm_num [imagArc]
  have hIb : I ∈ imagArc := by norm_num [imagArc]
  have hIc : I ∈ roundArc := by norm_num [roundArc]
  have h1a : (1 : ℂ) ∈ realArc := by norm_num [realArc]
  have h1c : (1 : ℂ) ∈ roundArc := by norm_num [roundArc]
  refine ⟨fun Θ => ?_, fun Θ => ?_, fun Θ => ?_⟩ <;> unfold single
  · rw [isCornerAngle_iff_of h0a (fun τ => isTangentVector_realArc_iff h0a)
      (fun τ => isTangentVector_imagArc_iff h0b) (by simp), lineAngle_one_I]
  · rw [isCornerAngle_iff_of (vb := 1) hIb (fun τ => isTangentVector_imagArc_iff hIb)
      (fun τ => (isTangentVector_roundArc_iff hIc).trans
        ⟨fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩,
          fun ⟨r, h⟩ => ⟨-r, by rw [h, I_mul_I]; simp⟩⟩)
      (by simp), lineAngle_I_one]
  · rw [isCornerAngle_iff_of (vb := I * 1) h1a (fun τ => isTangentVector_realArc_iff h1a)
      (fun τ => isTangentVector_roundArc_iff h1c) (by simp), mul_one, lineAngle_one_I]

/-- A point of the round arc is not on the negative real axis. -/
theorem mem_slitPlane_of_roundArc {p : ℂ} (hp : p ∈ roundArc) : p ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  have := normSq_eq_norm_sq p
  rw [hp.1, normSq_apply, h.2] at this
  nlinarith [hp.2.1, h.1]

/-- The edges of a plane triangle on the arcs. -/
theorem plane_edges {g : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : IsWhitneyTriangle (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1) (symDisk g)) :
    (∀ t ∈ Icc (-(π / 2)) (π / 2), g (circlePt t) ∈ realArc) ∧
      (∀ t ∈ Icc (π / 2) π, g (circlePt t) ∈ roundArc) ∧
      (∀ t ∈ Icc π (3 * π / 2), g (circlePt t) ∈ imagArc) ∧
      g (circlePt (π / 2)) = 1 ∧ g (circlePt π) = I := by
  have hT : ∀ {A z}, symDisk g z ∈ torus (single A) → g z ∈ A := fun {A z} hA =>
    (mk_mem_torus_single_iff _).1 (symDisk_apply g z ▸ hA)
  have hpt : ∀ {z p}, symDisk g z = pt p → g z = p := fun {z p} e => by
    rw [symDisk_apply] at e
    exact congrFun (TorusModel.mk_injective e) 0
  obtain ⟨-, hy, hv, ha, hb, hc⟩ := h
  refine ⟨fun t ht => hT (ha _ (norm_circlePt t) ?_), fun t ht => hT (hc _ (norm_circlePt t) ?_ ?_),
    fun t ht => hT (hb _ (norm_circlePt t) ?_ ?_), hpt (hv _ coe_circlePt_pi_div_two),
    hpt (hy _ (by rw [coe_circlePt, Complex.exp_pi_mul_I]))⟩
  · rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc ht
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  · rw [im_circlePt]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2
  · rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  · rw [im_circlePt]
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - π) (by linarith [ht.1])
      (by linarith [ht.2, Real.pi_pos])
    rw [Real.sin_sub_pi] at h
    linarith

/-- **The index is zero**, for every class with these vertices and from every representative. -/
theorem hasTriangleIndex_iff {g : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : IsWhitneyTriangle (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1) (symDisk g)) {μ : ℤ} :
    HasTriangleIndex SymmetricProductSpace.mk (single realArc) (single imagArc) (single roundArc)
      (pt 0) (pt I) (pt 1) (symDisk g) μ ↔ μ = 0 := by
  obtain ⟨hA, hC, hB, hv, hy⟩ := plane_edges h
  set gc : ℝ → ℝ := fun t => π + 2 * (g (circlePt t)).arg with hgc
  have hgcc : ContinuousOn gc (Icc (π / 2) π) :=
    continuousOn_const.add (continuousOn_const.mul fun t ht =>
      ContinuousWithinAt.comp (g := Complex.arg) (t := univ)
        (continuousAt_arg (mem_slitPlane_of_roundArc (hC t ht))).continuousWithinAt
        (g.continuous.comp continuous_circlePt).continuousWithinAt (mapsTo_univ _ _))
  have hsq : ∀ t ∈ Icc (π / 2) π, (I * g (circlePt t)) ^ 2 = Complex.exp (gc t * I) := by
    intro t ht
    set p := g (circlePt t)
    have e := Complex.norm_mul_exp_arg_mul_I p
    rw [(hC t ht).1, ofReal_one, one_mul] at e
    rw [hgc, show ((π + 2 * p.arg : ℝ) : ℂ) * I = (π : ℂ) * I + (2 : ℕ) * (p.arg * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul, e]
    linear_combination p ^ 2 * Complex.I_sq
  have hinc : gc π - gc (π / 2) = π := by
    simp only [hgc, hv, hy, Complex.arg_I, Complex.arg_one]
    ring
  obtain ⟨c0, cI, c1⟩ := corner_iff
  constructor
  · intro hμ
    have h' := hasTriangleIndex_comp planeSym.symm hμ
    have e1 : (planeSym.symm : _ → Fin 1 → ℂ) ∘ SymmetricProductSpace.mk =
        fun p : Fin 1 → ℂ => p := by
      rw [← planeSym_comp]
      funext p
      exact planeSym.symm_apply_apply p
    have e2 : ∀ p : ℂ, planeSym.symm (pt p) = fun _ => p := fun p => congrFun e1 _
    have e3 : (planeSym.symm.toHomeomorph : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp
        (symDisk g) = planeDisk g :=
      ContinuousMap.ext fun z => planeSym.symm_apply_apply (planeDisk g z)
    rw [e1, e2, e2, e2, e3] at h'
    obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hϑa, hϑc, hϑb, hx', hy', hv', he⟩ := h'
    have hsum := TriangleTurning.increase_eq_of_isBoundaryAngle hΨ hϑa hϑc hϑb
      (va := fun _ => 1) (vc := fun t => I * g (circlePt t)) (vb := fun _ => I)
      (ga := fun _ => 0) (gc := gc) (gb := fun _ => π) continuousOn_const hgcc continuousOn_const
      (fun t ht => ⟨fun τ hτ => (isTangentVector_realArc_iff (hA t ht)).1 hτ, by simp⟩)
      (fun t ht => ⟨fun τ hτ => (isTangentVector_roundArc_iff (hC t ht)).1 hτ, hsq t ht⟩)
      (fun t ht => ⟨fun τ hτ => (isTangentVector_imagArc_iff (hB t ht)).1 hτ, by simp⟩)
    rw [hinc] at hsum
    rw [(c0 Θx).1 hx', (cI Θy).1 hy', (c1 Θv).1 hv', hsum] at he
    have : (μ : ℝ) = 0 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  · rintro rfl
    have hb : ∀ {A : Set ℂ} {t₀ t₁ : ℝ} {v : ℝ → ℂ} {ϑ : ℝ → ℝ},
        ContinuousOn ϑ (Icc t₀ t₁) → (∀ t ∈ Icc t₀ t₁, g (circlePt t) ∈ A ∧
          IsTangentVector A (g (circlePt t)) (v t) ∧ v t ^ 2 = Complex.exp (ϑ t * I)) →
        IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (single A) (planeDisk g)
          (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ ϑ := by
      intro A t₀ t₁ v ϑ hc hAll
      refine ⟨hc, fun t _ => g (circlePt t), fun t _ => v t, v, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hAll t ht
      have hn : ‖v t‖ ^ 2 = 1 := by rw [← norm_pow, h3, Complex.norm_exp_ofReal_mul_I]
      refine ⟨?_, fun k => ?_, ?_, fun h0 => ?_, ?_⟩
      · rw [diskExtension_planeDisk, diskExtension_exp]
      · rw [Subsingleton.elim k 0]; exact ⟨h1, h2⟩
      · exact ((det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (Complex.exp (t * I))
          (fun _ => g (circlePt t)) fun _ => v t).trans (by simp [scalar])).symm
      · rw [h0] at hn; simp at hn
      · rw [hn, ofReal_one, one_mul]; exact h3
    have hplane : HasTriangleIndex (fun p : Fin 1 → ℂ => p) (single realArc) (single imagArc)
        (single roundArc) (fun _ => (0 : ℂ)) (fun _ => I) (fun _ => (1 : ℂ)) (planeDisk g) 0 := by
      refine ⟨fun _ => ContinuousLinearMap.id ℂ _, fun _ => 0, fun _ => π, gc, π / 2, π / 2,
        π / 2, (isTrivialization_iff _ _).2 fun z _ => ⟨⟨ContinuousLinearMap.id ℂ _, by simp⟩,
          continuousWithinAt_const⟩,
        hb (v := fun _ => 1) continuousOn_const fun t ht => ⟨hA t ht,
          (isTangentVector_realArc_iff (hA t ht)).2 ⟨1, by simp⟩, by simp⟩,
        hb (v := fun t => I * g (circlePt t)) hgcc fun t ht => ⟨hC t ht,
          (isTangentVector_roundArc_iff (hC t ht)).2 ⟨1, by simp⟩, hsq t ht⟩,
        hb (v := fun _ => I) continuousOn_const fun t ht => ⟨hB t ht,
          (isTangentVector_imagArc_iff (hB t ht)).2 ⟨1, by simp⟩, by simp⟩,
        (c0 _).2 rfl, (cI _).2 rfl, (c1 _).2 rfl, ?_⟩
      rw [hinc]
      push_cast
      ring
    have h' := hasTriangleIndex_comp planeSym hplane
    have e2 : ∀ p : ℂ, planeSym (fun _ : Fin 1 => p) = pt p := fun p =>
      CoefficientDiffeomorph.plane_apply 1 _
    rw [planeSym_comp, e2, e2, e2] at h'
    exact h'

/-- Every class of triangles on the arcs has index zero and no other. -/
theorem isTriangleIndex_iff
    (ψ : TriangleClass (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1)) (μ : ℤ) :
    IsTriangleIndex (single realArc) (single imagArc) (single roundArc) ψ μ ↔ μ = 0 := by
  induction ψ using Quot.ind with
  | _ u =>
  obtain ⟨u, hu⟩ := u
  constructor
  · rintro ⟨u', hu', -, hμ⟩
    obtain ⟨g, rfl⟩ := exists_eq_symDisk u'
    exact (hasTriangleIndex_iff hu').1 hμ
  · intro hμ
    obtain ⟨g, rfl⟩ := exists_eq_symDisk u
    exact ⟨_, hu, rfl, (hasTriangleIndex_iff hu).2 hμ⟩

/-! ### Basepoints -/

/-- Basepoints outside are avoided by the class of the triangle. -/
theorem exists_wFree_quarterTriangle {k : ℕ} {w : Fin k → ℂ} (hw : ∀ i, w i ∈ outside) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1))
      (ψ : TriangleClass (torus (single realArc)) (torus (single imagArc))
        (torus (single roundArc)) (pt 0) (pt I) (pt 1)),
      (∀ z : closedBall (0 : ℂ) 1, u z = pt (fromDisc z)) ∧ IsWFreeTriangle w ψ ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ := by
  obtain ⟨u, h, hu, hmem, hmult⟩ := exists_quarterTriangle
  refine ⟨u, _, hu, fun i n => ?_, hmem⟩
  have h0 := hmult (w i) fun hq => hw i (Or.inl (Or.inl (Or.inl hq)))
  refine ⟨fun hn => ?_, fun e => e ▸ h0⟩
  have hoff := notMem_arcs (hw i)
  simp only [mem_union, not_or] at hoff
  exact isTriangleMultiplicity_unique (fun _ => ⟨hoff.1.1, hoff.1.2, hoff.2⟩) hn h0

/-- A basepoint inside the quarter is met by every holomorphic triangle. -/
theorem not_isWFree_inside {k : ℕ} {w : Fin k → ℂ} {i : Fin k} (hw : w i ∈ openQuarter)
    {ψ : TriangleClass (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)}
    (hmod : u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ) : ¬ IsWFreeTriangle w ψ := by
  intro hψ
  have huv := eq_quarterTriangle hmod
  obtain ⟨h, rfl, hsm, hhol⟩ := hmod
  obtain ⟨f, hf, hcls, hn⟩ := (hψ i 0).2 rfl
  have hoff : w i ∉ realArc ∪ imagArc ∪ roundArc := by
    rintro ((e | e) | e)
    exacts [hw.2.2.ne' e.1, hw.2.1.ne' e.1, hw.1.ne e.1]
  simp only [mem_union, not_or] at hoff
  have hP : ∀ f, IsWhitneyTriangle (torus (single realArc)) (torus (single imagArc))
      (torus (single roundArc)) (pt 0) (pt I) (pt 1) f →
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        f z ∉ SymmetricProductSpace.mk '' {q : Fin 1 → ℂ | ∃ j, q j = w i} := by
    rintro f hf z h1 ⟨q, ⟨j, hj⟩, hq⟩
    rw [Subsingleton.elim j 0] at hj
    rcases le_total 0 (z : ℂ).re with h2 | h2
    · exact hoff.1.1 (hj ▸ (mk_mem_torus_single_iff q).1 (hq ▸ hf.2.2.2.1 z h1 h2))
    rcases le_total (z : ℂ).im 0 with h3 | h3
    · exact hoff.1.2 (hj ▸ (mk_mem_torus_single_iff q).1 (hq ▸ hf.2.2.2.2.1 z h1 h2 h3))
    · exact hoff.2 (hj ▸ (mk_mem_torus_single_iff q).1 (hq ▸ hf.2.2.2.2.2 z h1 h2 h3))
  have hq : w i ∈ quarter := ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  have hz : toDisc (w i) ∈ closedBall (0 : ℂ) 1 := toDisc_mem hq
  refine (Polygon.nonneg_of_homotopicWith (J := complexFamily) isOpen_univ (subset_univ _)
    (fun _ _ _ _ _ => rfl) hsm (fun z hz _ => hhol z hz) hP
    ((Polygon.triangleClass_mk_eq_iff ⟨f, hf⟩ ⟨u, h⟩).1 hcls) hn).2 rfl ⟨_, hz⟩
    ⟨fun _ => w i, ⟨0, rfl⟩, ?_⟩
  rw [huv, fromDisc_toDisc hq]
  rfl

end QuarterDisc

end FloerAnalysis
