/-
Tests and examples for the based loops of the standard surface and for the cobordisms presented
by bottom-top tangles.
-/
import Canon.AlgebraicTopology.HomologySphere.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Linking
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceBoundary
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurfaceLoops
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.DoubleHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsTopChange
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique

/-!
# Tests for presentations of cobordisms by tangles

The based loops have the windings of the meridian and parallel classes and their commutators
multiply to the boundary of `F_g`; every tangle presents a cobordism, whose bottom handles carry these loops to meridians and longitudes; presentation is
invariant, the cube is presented by the empty tangle, and the framing is remembered.
-/

noncomputable section

namespace FiniteTypeFoundations.BottomTopTanglePresentsSanity

open Set Topology AlgebraicTopology Windings HandleTwist
open scoped unitInterval Real

variable {g f : ℕ}

/-- **Value.**  A quarter turn after the front of the left foot `αᵢ` is at the outer point of that
foot, left of it. -/
theorem alphaLoop_sense (i : Fin g) (s : I) (hs : (s : ℝ) = 5 / 16) :
    (alphaLoop i s : Space) = handlePoint i (-(1 / 3)) 0 0 := by
  simp [alphaLoop, Path.trans_apply, hs]
  norm_num
  show handleTubePoint i ((1 : I) : ℝ) (2 * π * (1 / 4)) = _
  rw [show 2 * π * (1 / 4) = π / 2 by ring]
  simp [handleTubePoint]
  norm_num

/-- **Value.**  `βᵢ` is at the front of the right foot, then on the front of the top of the
handle, then at the front of the left foot. -/
theorem betaLoop_sense (i : Fin g) :
    (∀ s : I, (s : ℝ) = 1 / 4 → (betaLoop i s : Space) = handlePoint i (1 / 4) (-(1 / 12)) 0) ∧
    (∀ s : I, (s : ℝ) = 3 / 8 →
      (betaLoop i s : Space) = handlePoint i 0 (-(1 / 12)) (1 / 4)) ∧
    ∀ s : I, (s : ℝ) = 1 / 2 → (betaLoop i s : Space) = handlePoint i (-(1 / 4)) (-(1 / 12)) 0 := by
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · simp [betaLoop, Path.trans_apply, hs]
    norm_num
    simp [footFront, handlePoint, pairPoint]
  · simp [betaLoop, Path.trans_apply, hs]
    norm_num
    show handleTubePoint i (1 / 2) 0 = _
    rw [handleTubePoint, show π * (1 / 2) = π / 2 by ring]
    simp
  · simp [betaLoop, Path.trans_apply, hs]
    norm_num
    simp [footFront, handlePoint, pairPoint]

/-- **Property.**  The class of `αᵢ` has the windings around and along every handle of the
meridian class, and that of `βᵢ` those of the parallel class; these windings separate the
combinations of meridians and parallels. -/
theorem loops_windings (k i : Fin g) :
    winding (angleMap k) (loopClassInt (alphaLoop i)) = winding (angleMap k) (meridianClass i) ∧
    winding (alongMap k) (loopClassInt (alphaLoop i)) = winding (alongMap k) (meridianClass i) ∧
    winding (angleMap k) (loopClassInt (betaLoop i)) = winding (angleMap k) (parallelClass i) ∧
    winding (alongMap k) (loopClassInt (betaLoop i)) = winding (alongMap k) (parallelClass i) := by
  simp [core_alphaLoop, along_alphaLoop, core_betaLoop, along_betaLoop, core_meridianClass,
    along_meridianClass, core_parallelClass, along_parallelClass]

/-- **Value.**  The loops are essential and different: `αᵢ` winds once around its core, `βᵢ`
does not. -/
theorem loops_values (i : Fin g) :
    winding (angleMap i) (loopClassInt (alphaLoop i)) = 1 ∧
    winding (angleMap i) (loopClassInt (betaLoop i)) = 0 ∧
    winding (alongMap i) (loopClassInt (betaLoop i)) = -1 := by
  simp [core_alphaLoop, core_betaLoop, along_betaLoop]

/-- **Property.**  The classes of `αᵢ` and `βᵢ` are the classes of the meridian and the parallel,
so the first span `A_g`, the kernel into the handlebody, and the second span `B_g`, the kernel
into the cube with tunnels. -/
theorem loops_classes (g : ℕ) :
    (∀ i : Fin g, loopClassInt (alphaLoop i) = meridianClass i ∧
      loopClassInt (betaLoop i) = parallelClass i) ∧
    Submodule.span ℤ (range fun i : Fin g => loopClassInt (alphaLoop i)) = surfaceLagrangian g ∧
    Submodule.span ℤ (range fun i : Fin g => loopClassInt (betaLoop i)) =
      LinearMap.ker (firstHomologyMap (tunnelInclusion g)) := by
  have key : ∀ x y : firstHomology (standardSurface g),
      (∀ k, winding (angleMap k) x = winding (angleMap k) y ∧
        winding (alongMap k) x = winding (alongMap k) y) → x = y := fun x y h => by
    rw [eq_winding_combination x, eq_winding_combination y,
      Finset.sum_congr rfl fun k _ => congrArg (· • meridianClass k) (h k).1,
      Finset.sum_congr rfl fun k _ => congrArg (· • parallelClass k) (h k).2]
  have hα : ∀ i : Fin g, loopClassInt (alphaLoop i) = meridianClass i := fun i =>
    key _ _ fun k => ⟨(loops_windings k i).1, (loops_windings k i).2.1⟩
  have hβ : ∀ i : Fin g, loopClassInt (betaLoop i) = parallelClass i := fun i =>
    key _ _ fun k => ⟨(loops_windings k i).2.2.1, (loops_windings k i).2.2.2⟩
  refine ⟨fun i => ⟨hα i, hβ i⟩, ?_, ?_⟩
  · simp only [hα]
    refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun i =>
      firstHomologyMap_handlebodyInclusion_meridianClass i)) fun x hx => ?_
    rw [eq_winding_combination x]
    simp only [fun i => mem_surfaceLagrangian_iff.1 hx i]
    simp only [zero_smul, Finset.sum_const_zero, sub_zero]
    exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  · simp only [hβ]
    exact (ker_tunnelInclusion g).symm

/-- **Convention.**  `αᵢ · βᵢ = +1`: the two circles representing the classes of `αᵢ` and `βᵢ`
meet only on the top of handle `i`, where the velocity of the first, that of the second and the
normal out of the handlebody make a positive basis of three-space. -/
theorem loops_intersection (i : Fin g) :
    ∃ vα vβ : Space, HasDerivAt (meridianPoint i) vα 0 ∧
      HasDerivAt (parallelPoint i) vβ (π / 2) ∧ meridianPoint i 0 = parallelPoint i (π / 2) ∧
      0 < Matrix.det !![vα 0, vβ 0, 0; vα 1, vβ 1, 0; vα 2, vβ 2, 1] ∧
      (∀ θ φ : ℝ, meridianPoint i θ = parallelPoint i φ →
        meridianPoint i θ = meridianPoint i 0) := by
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have key : ∀ (c : ℝ → Space) (v : Space) (x : ℝ),
      (∀ k, HasDerivAt (fun t => c t k) (v k) x) → HasDerivAt c v x := fun c v x h =>
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt
      x (hasDerivAt_pi.2 h)
  refine ⟨!₂[0, 1 / 12, 0], !₂[-(2 / (3 * ((g : ℝ) + 1))), 0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · refine key _ _ _ fun k => ?_
    fin_cases k
    · simpa [meridianPoint, handlePoint] using hasDerivAt_const (0 : ℝ) _
    · simpa [meridianPoint, handlePoint] using (Real.hasDerivAt_sin 0).div_const 12
    · simpa [meridianPoint, handlePoint] using ((Real.hasDerivAt_cos 0).div_const 12).const_add (1 / 4 : ℝ)
  · have hpos : ∀ᶠ φ in nhds (π / 2), 0 ≤ Real.sin φ / 3 :=
      ((Real.continuous_sin.div_const 3).continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < Real.sin (π / 2) / 3 by simp))).mono fun φ h => h.le
    have e : parallelPoint i =ᶠ[nhds (π / 2)] fun φ =>
        handlePoint i (Real.cos φ / 3) 0 (Real.sin φ / 3) :=
      hpos.mono fun φ h => by rw [parallelPoint, min_eq_left h, max_eq_right h]
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    refine key _ _ _ fun k => ?_
    fin_cases k
    · have h := ((((Real.hasDerivAt_cos (π / 2)).div_const 3).const_add
        (((i : ℕ) : ℝ) + 1)).const_mul 2).div_const ((g : ℝ) + 1) |>.sub_const 1
      rw [Real.sin_pi_div_two] at h
      have h' := h.congr_deriv (g' := -(2 / (3 * ((g : ℝ) + 1)))) (by field_simp)
      simpa [handlePoint] using h'
    · simpa [handlePoint] using hasDerivAt_const (π / 2) (0 : ℝ)
    · simpa [handlePoint] using (Real.hasDerivAt_sin (π / 2)).div_const 3
  · simp [meridianPoint, parallelPoint]
    norm_num
  · rw [Matrix.det_fin_three]
    simp
    positivity
  · intro θ φ h
    have hy : Real.sin θ / 12 = min 0 (Real.sin φ / 3) := congrArg (fun q : Space => q 1) h
    have hz : 1 / 4 + Real.cos θ / 12 = max 0 (Real.sin φ / 3) := congrArg (fun q : Space => q 2) h
    have hx := congrArg (fun q : Space => handleCoord g i q) h
    simp [meridianPoint, parallelPoint, handleCoord_handlePoint] at hx
    have hc := Real.neg_one_le_cos θ
    have hm : 0 ≤ Real.sin φ / 3 := by
      by_contra hneg
      rw [max_eq_left (le_of_not_ge hneg)] at hz
      linarith
    rw [min_eq_left hm] at hy
    rw [max_eq_right hm] at hz
    have hs : Real.sin θ = 0 := by linarith
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h1 | h1
    · simp [meridianPoint, hs, h1]
    · rw [h1] at hz
      have := Real.sin_sq_add_cos_sq φ
      rw [show Real.cos φ = 0 by linarith, show Real.sin φ = 1 / 2 by linarith] at this
      norm_num at this

/-- **Value.**  The boundary relation `∂F_g = [α₁, β₁] ⋯ [α_g, β_g]` holds in `π₁(F_g, *)` for the
rim of the square run from `*` first to the left, so clockwise seen from above; here `[a, b]` is
`a b a⁻¹ b⁻¹` and the left factor is run first. -/
theorem loops_boundary (g : ℕ) :
    Path.Homotopic.Quotient.mk (SurfaceBoundary.rimLoop g) =
      (List.finRange g).foldl (fun p i => p.trans (Path.Homotopic.Quotient.mk
        ((((alphaLoop i).trans (betaLoop i)).trans (alphaLoop i).symm).trans (betaLoop i).symm)))
        (Path.Homotopic.Quotient.refl (surfaceBasepoint g)) :=
  SurfaceBoundary.mk_rimLoop g

/-- **Value.**  The rim passes the four corners in the order left front, left back, right back,
right front. -/
theorem loops_boundary_corners (g : ℕ) :
    (∀ s : I, (s : ℝ) = 1 / 4 → (SurfaceBoundary.rimLoop g s : Space) = !₂[-1, -1, 0]) ∧
    (∀ s : I, (s : ℝ) = 1 / 2 → (SurfaceBoundary.rimLoop g s : Space) = !₂[-1, 1, 0]) ∧
    (∀ s : I, (s : ℝ) = 3 / 4 → (SurfaceBoundary.rimLoop g s : Space) = !₂[1, 1, 0]) ∧
    ∀ s : I, (s : ℝ) = 7 / 8 → (SurfaceBoundary.rimLoop g s : Space) = !₂[1, -1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · intro s hs
    simp [SurfaceBoundary.rimLoop, Path.trans_apply, hs]
    norm_num
    simp [SurfaceBoundary.corner]

/-- **Example.**  Every tangle presents a cobordism; so do the unknotted bottom tangles with
every framing. -/
theorem exists_presents_twisted :
    ∀ n : ℤ, ∃ M : Cobordism 0 1, (twistedBottomTangle n).Presents M :=
  fun n => BottomTopTangle.exists_presents (twistedBottomTangle n)

/-- **Value.**  The unknotted top component presents a cobordism in which `α` bounds and `β`
generates, as in the cube with one handle `C₀¹`: its longitude bounds in its exterior, which the
half turn of the cube carries to that of the unknotted bottom component. -/
theorem presents_top_homology {M : Cobordism 1 0} (h : unknottedTopTangle.Presents M) :
    firstHomologyMap M.top (loopClassInt (alphaLoop 0)) = 0 ∧
      ∀ x : firstHomology M.carrier,
        ∃! n : ℤ, x = n • firstHomologyMap M.top (loopClassInt (betaLoop 0)) := by
  set T := twistedBottomTangle 0
  set T' := unknottedTopTangle
  let a : ArcIndex 1 0 := .inl 0
  have hd : ∀ p, twistDisc 0 p = p := fun p =>
    Prod.ext rfl (Subtype.ext (by simp [twistDisc]))
  have htube : ∀ p, cubeTurn (bottomArc (twistDisc 0 p)) = cubeTurn (bottomArc p) := fun p =>
    by rw [hd]
  have hmem : ∀ x : ↥standardCube, x ∈ T.exterior → cubeTurn x ∈ T'.exterior := by
    intro x hx h'
    obtain ⟨b, p, hp, e⟩ := mem_iUnion.1 h'
    refine hx (mem_iUnion.2 ⟨theArc, p, hp, ?_⟩)
    exact (congrArg bottomArc (hd p)).trans (((cubeTurn_cubeTurn (bottomArc p)).symm.trans
      (congrArg cubeTurn e)).trans (cubeTurn_cubeTurn x))
  let F : C(T.exterior, T'.exterior) :=
    ⟨fun x => ⟨cubeTurn x.val, hmem x.val x.2⟩,
      (cubeTurn.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have happ : ∀ e t, F (T.approach theArc e t) = T'.approach a e t := by
    intro e t
    refine Subtype.ext ?_
    show cubeTurn (cubeParam _) = cubeParam _
    refine Subtype.ext (PiLp.ext fun k => ?_)
    have hy : (-1 : ℝ) + (t : ℝ) * (11 / 12) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hx : (t : ℝ) * theArc.endX e ∈ Icc (-1 : ℝ) 1 ∧ (t : ℝ) * a.endX e ∈ Icc (-1 : ℝ) 1 := by
      have := t.2.1; have := t.2.2
      cases e <;> simp [a, ArcIndex.endX, ArcIndex.rightEnd, pairPoint] <;>
        constructor <;> constructor <;> nlinarith
    fin_cases k <;>
      simp [cubeTurn, cubeParam, coe_facePoint, hx.1.1, hx.1.2, hx.2.1, hx.2.2, hy.1, hy.2,
        faceHeight, ArcIndex.isTop, a]
    cases e <;> simp [ArcIndex.endX, ArcIndex.rightEnd, pairPoint] <;> ring
  have hlong : T'.exteriorClass (T'.longitude a) = 0 := by
    have h0 : T.exteriorClass (T.longitude theArc) = 0 :=
      (twistedBottomTangle_longitude 0).trans (zero_zsmul _)
    have e : firstHomologyMap F (T.exteriorClass (T.longitude theArc)) =
        T'.exteriorClass (T'.longitude a) :=
      firstHomologyMap_loopClassInt_of_forall F fun s => by
        simp only [BottomTopTangle.longitude, Path.trans_apply, Path.symm_apply]
        split_ifs
        · exact happ _ _
        · exact Subtype.ext (htube _)
        · exact happ _ _
    rw [← e, h0, map_zero]
  obtain ⟨J, hJ, -⟩ := h.exists_map
  have hinj : Function.Injective (firstHomologyMap (J : C(M.carrier, T'.exterior))) :=
    Function.LeftInverse.injective
      (g := firstHomologyMap (J.symm : C(T'.exterior, M.carrier)))
      (firstHomologyMap_leftInverse J.symm_apply_apply)
  refine ⟨hinj ((hJ a).1.trans (hlong.trans (map_zero _).symm)), fun x => ?_⟩
  have hT : T'.toCobordism.IsHomologyCube :=
    have : ContractibleSpace cubeCobordism.carrier :=
      convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
    hasHomologyOfPoint_of_contractibleSpace ℤ cubeCobordism.carrier
  obtain ⟨n, hn⟩ := T'.exists_sum_meridians
    (BottomTopTangle.subsingleton_of_isHomologyCube hT one_ne_zero) (firstHomologyMap J x)
  have hsum : ∀ m : ArcIndex 1 0 → ℤ, ∀ c : ArcIndex 1 0 → firstHomology M.carrier,
      ∑ b, m b • c b = m a • c a := fun m c => by simp [a, Fintype.sum_sum_type]
  refine ⟨n a, hinj ?_, fun m hm => ?_⟩
  · rw [hn, map_zsmul]
    simp [Fintype.sum_sum_type, a, ← (hJ (.inl 0)).2, Cobordism.meridianClass]
  · refine sub_eq_zero.1 (h.meridianClass_independent hT (fun b => m - n b) ?_ a)
    rw [hsum]
    show (m - n a) • _ = 0
    rw [sub_zsmul, add_neg_eq_zero]
    refine hm.symm.trans (hinj ?_)
    rw [hn, map_zsmul]
    simp [Fintype.sum_sum_type, a, ← (hJ (.inl 0)).2]

/-- **Example.**  The unknotted top component presents a cobordism from `F_1` to the square, in
which the meridian `α` of `F_1` bounds. -/
theorem exists_presents_top : ∃ M : Cobordism 1 0, unknottedTopTangle.Presents M ∧
    firstHomologyMap M.top (loopClassInt (alphaLoop 0)) = 0 :=
  (BottomTopTangle.exists_presents unknottedTopTangle).imp fun _ h =>
    ⟨h, (presents_top_homology h).1⟩

/-- **Property.**  A presented cobordism is homeomorphic to the exterior of the tangle. -/
theorem presents_carrier {T : BottomTopTangle g f} {M : Cobordism g f} (h : T.Presents M) :
    Nonempty (M.carrier ≃ₜ T.exterior) := by
  obtain ⟨j, hj, hr, -⟩ := h
  exact ⟨hj.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- **Property.**  A bottom handle sends `αᵢ` to the meridian and `βᵢ` to the longitude of the
`i`-th bottom component. -/
theorem presents_bottom_loops {T : BottomTopTangle g f} {M : Cobordism g f} (h : T.Presents M) :
    ∃ j : C(M.carrier, T.carrier), IsEmbedding j ∧ range j = T.exterior ∧ ∀ i s,
      j (M.bottom (alphaLoop i s)) = T.meridian (.inr i) s ∧
      j (M.bottom (betaLoop i s)) = T.longitude (.inr i) s := by
  obtain ⟨j, hj, hr, -, hflat, htube, -, -⟩ := h
  refine ⟨j, hj, hr, fun i s => ?_⟩
  have happ : ∀ e t, j (M.bottom (footApproach i (!e) t)) = T.approach (.inr i) e t := by
    intro e t
    let x : ℝ := (t : ℝ) * pairPoint f i (!e)
    let y : ℝ := -1 + (t : ℝ) * (11 / 12)
    have hx : |x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (abs_nonneg _) (abs_pairPoint_le i _)
    have hy : -1 ≤ y ∧ y ≤ -(1 / 12) :=
      ⟨by simp only [y]; linarith [t.2.1], by simp only [y]; linarith [t.2.2]⟩
    rw [hflat (footApproach i (!e) t) ⟨_, frontPoint_mem (n := 0) hx hy.1 hy.2⟩ rfl]
    refine congrArg T.param (Subtype.ext ?_)
    show (!₂[x, y, 0] : Space) - vertical = (facePoint false x y : Space)
    rw [coe_facePoint _ (abs_le.1 hx) ⟨hy.1, by linarith⟩]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [vertical, faceHeight]
  constructor
  · simp only [alphaLoop, BottomTopTangle.meridian, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact happ true _
    · exact htube i 1 _ _ rfl
    · exact happ true _
  · simp only [betaLoop, BottomTopTangle.longitude, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact happ false _
    · refine (htube i _ 0 _ rfl).trans ?_
      simp [TubeDomain.of, BottomTopTangle.parallel]
    · exact happ true _

/-- **Property.**  Equivalent tangles present the same cobordisms. -/
theorem presents_of_equivalent {T T' : BottomTopTangle g f} {M : Cobordism g f}
    (h : T.Equivalent T') (hM : T.Presents M) : T'.Presents M := by
  obtain ⟨F, hp, -, ht⟩ := h
  obtain ⟨j, hj, hr, hs, hflat, htube, htop, hloops⟩ := hM
  have hext : ∀ x, F x ∈ T'.exterior ↔ x ∈ T.exterior := fun x => by
    simp only [BottomTopTangle.exterior, BottomTopTangle.openTube, mem_compl_iff, mem_iUnion,
      mem_image, ← ht, F.injective.eq_iff]
  have hdug : ∀ top x, F x ∈ T'.dugFace top ↔ x ∈ T.dugFace top := fun top x => by
    simp only [BottomTopTangle.dugFace, mem_union, mem_inter_iff, mem_iUnion, mem_image, hext,
      ← hp, ← ht, F.injective.eq_iff]
  have happ : ∀ a e t, F (T.approach a e t) = T'.approach a e t := fun a e t => hp _
  refine ⟨(F : C(T.carrier, T'.carrier)).comp j, F.isEmbedding.comp hj, ?_, fun p => ?_,
    fun q q' e => ?_, fun i t θ q e => ?_, ?_, fun i => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := F.surjective y
    rw [hext, ← hr]
    simp
  · show F (j (M.side p)) = _
    rw [hs]
    exact hp _
  · show F (j (M.bottom q)) = _
    rw [hflat q q' e]
    exact hp _
  · show F (j (M.bottom q)) = _
    rw [htube i t θ q e]
    exact ht _ _
  · ext y
    obtain ⟨x, rfl⟩ := F.surjective y
    rw [hdug, ← htop]
    simp
  · have hl : ∀ s, F (T.longitude (.inl i) s) = T'.longitude (.inl i) s := by
      intro s
      simp only [BottomTopTangle.longitude, Path.trans_apply, Path.symm_apply]
      split_ifs <;> first | exact happ _ _ _ | exact ht _ _
    have hm : ∀ s, F (T.meridian (.inl i) s) = T'.meridian (.inl i) s := by
      intro s
      simp only [BottomTopTangle.meridian, Path.trans_apply, Path.symm_apply]
      split_ifs <;> first | exact happ _ _ _ | exact ht _ _
    obtain ⟨⟨A, a0, a1, ae, amem⟩, ⟨B, b0, b1, be, bmem⟩⟩ := hloops i
    exact ⟨⟨(F : C(T.carrier, T'.carrier)).comp A, fun s => congrArg F (a0 s),
        fun s => (congrArg F (a1 s)).trans (hl s),
        fun t => ⟨(congrArg F (ae t).1).trans (hp _), (congrArg F (ae t).2).trans (hp _)⟩,
        fun p => (hdug _ _).2 (amem p)⟩,
      ⟨(F : C(T.carrier, T'.carrier)).comp B, fun s => congrArg F (b0 s),
        fun s => (congrArg F (b1 s)).trans (hm s),
        fun t => ⟨(congrArg F (be t).1).trans (hp _), (congrArg F (be t).2).trans (hp _)⟩,
        fun p => (hdug _ _).2 (bmem p)⟩⟩

/-- **Property.**  A tangle presents with a cobordism every equivalent one. -/
theorem presents_congr {T : BottomTopTangle g f} {M M' : Cobordism g f} (h : M.Equivalent M')
    (hM : T.Presents M) : T.Presents M' := by
  obtain ⟨G, hG, -⟩ := h
  obtain ⟨j, hj, hr, hs, hflat, htube, htop, hloops⟩ := hM
  have key : ∀ q, j (G.symm (M'.param q)) = j (M.param q) := fun q => by
    rw [← hG, G.symm_apply_apply]
  refine ⟨j.comp (G.symm : C(M'.carrier, M.carrier)), hj.comp G.symm.isEmbedding, ?_,
    fun p => (key _).trans (hs p), fun q q' e => (key _).trans (hflat q q' e),
    fun i t θ q e => (key _).trans (htube i t θ q e), ?_, fun i => ?_⟩
  · rw [← hr]
    exact G.symm.surjective.range_comp _
  · rw [← htop]
    exact congrArg range (funext fun x => key _)
  · obtain ⟨⟨A, a0, a1, ae, amem⟩, ⟨B, b0, b1, be, bmem⟩⟩ := hloops i
    exact ⟨⟨A, fun s => (a0 s).trans (key _).symm, a1, ae, amem⟩,
      ⟨B, fun s => (b0 s).trans (key _).symm, b1, be, bmem⟩⟩

/-- **Property.**  A tangle without components presents its own cobordism. -/
theorem presents_of_empty (T : BottomTopTangle 0 0) : T.Presents T.toCobordism := by
  have hext : T.exterior = univ := by simp [BottomTopTangle.exterior]
  refine ⟨ContinuousMap.id _, IsEmbedding.id, by simp [hext], fun _ => rfl,
    fun q q' e => ?_, fun i => i.elim0, ?_, fun i => i.elim0⟩
  · rw [show q' = q from Subtype.ext e]
    rfl
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine Or.inl ⟨⟨modelTop 0 0 x, ?_, rfl⟩, hext ▸ mem_univ _⟩
      show ((x : Space) + vertical) 2 = 1
      rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨i, -⟩
      · simp [vertical, h]
      · exact i.elim0
    · rintro (⟨⟨q, hq, rfl⟩, -⟩ | hy)
      · have hb : |(q : Space) 0| ≤ 1 ∧ |(q : Space) 1| ≤ 1 := by
          rcases modelSurface_cases' q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
          · obtain ⟨c0, c1, -⟩ := coe_modelTop (f := 0) x
            rw [c0, c1]; exact ⟨x.2.1, x.2.2.1⟩
          · exact ⟨(le_max_left _ _).trans y.2.1.le, (le_max_right _ _).trans y.2.1.le⟩
          · obtain ⟨c0, c1, -⟩ := coe_modelBottom (g := 0) x
            rw [c0, c1]; exact ⟨x.2.1, x.2.2.1⟩
        refine ⟨squarePoint ((q : Space) 0) ((q : Space) 1), congrArg T.param (Subtype.ext ?_)⟩
        refine (coe_facePoint true (abs_le.1 hb.1) (abs_le.1 hb.2)).trans ?_
        refine PiLp.ext fun k => ?_
        fin_cases k <;> simp [faceHeight, (show (q : Space) 2 = faceHeight true from hq)]
      · obtain ⟨a, -, -⟩ := mem_iUnion₂.1 hy
        exact isEmptyElim a

/-- **Example.**  The cube is presented by the empty tangle. -/
theorem emptyTangle_presents : emptyTangle.Presents cubeCobordism :=
  presents_of_empty emptyTangle

/-- **Counterexample.**  Not every cobordism of squares is presented by the empty tangle in the
cube. -/
theorem exists_not_presents : ∃ B : Cobordism 0 0, ¬ emptyTangle.Presents B := by
  obtain ⟨B, hB⟩ := exists_not_isHomologyCube
  refine ⟨B, fun h => hB ?_⟩
  obtain ⟨e⟩ := presents_carrier h
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
  exact (hasHomologyOfPoint_congr ℤ (e.trans ((Homeomorph.setCongr
    (show emptyTangle.exterior = univ by simp [BottomTopTangle.exterior])).trans
      (Homeomorph.Set.univ _)))).2 (hasHomologyOfPoint_of_contractibleSpace ℤ cubeCobordism.carrier)

/-- **Counterexample.**  Unknotted bottom tangles with different framings present no common
cobordism. -/
theorem twisted_presents_common_iff (m n : ℤ) :
    (∃ M : Cobordism 0 1, (twistedBottomTangle m).Presents M ∧
      (twistedBottomTangle n).Presents M) ↔ m = n := by
  refine ⟨?_, fun h => h ▸ (exists_presents_twisted m).imp fun M hM => ⟨hM, hM⟩⟩
  rintro ⟨M, hm, hn⟩
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace ⟨0, by simp [standardCube]⟩
  have hL : ∀ k, (twistedBottomTangle k).IsLinkingMatrix fun _ _ => k :=
    fun k => (twistedBottomTangle_isLinkingMatrix_iff k _).2 rfl
  exact congrFun (congrFun ((hL m).eq_of_presents (hL n)
    (hasHomologyOfPoint_of_contractibleSpace ℤ cubeCobordism.carrier) hm hn) theArc) theArc

/-- **Property.**  A tangle without top components presents one cobordism up to equivalence. -/
theorem presents_unique {T : BottomTopTangle 0 f} {M : Cobordism 0 f} (h : T.Presents M)
    (M' : Cobordism 0 f) : T.Presents M' ↔ M.Equivalent M' :=
  ⟨fun h' => h.equivalent h', fun e => presents_congr e h⟩

/-- **Property.**  For every `g` two cobordisms presented by one tangle differ only in the top
parametrisation, by a homeomorphism of `F_g` fixed on the rim which acts as the identity on
`π₁(F_g, *)`; an isotopy of it to the identity relative to the rim makes them equivalent. -/
theorem presents_unique_of_isotopy {T : BottomTopTangle g f} {M M' : Cobordism g f}
    (h : T.Presents M) (h' : T.Presents M') :
    ∃ (φ : standardSurface g ≃ₜ standardSurface g)
      (hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → φ x = x),
      (∀ a, FundamentalGroup.mapOfEq (φ : C(standardSurface g, standardSurface g))
        (hrim (surfaceBasepoint g) (by simp [surfaceBasepoint])) a = a) ∧
      ((∃ W : C(I × standardSurface g, standardSurface g), (∀ x, W (0, x) = x) ∧
          (∀ x, W (1, x) = φ x) ∧ (∀ s, Function.Bijective fun x => W (s, x)) ∧
          ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x) →
        M.Equivalent M') :=
  h.exists_topChange h'

/-- **Convention.**  A tangle which presents the identity has the linking matrix of the identity
tangle: each top component links the bottom one of the same number once positively, and nothing
else links. -/
theorem presents_identity_linking {T : BottomTopTangle g g}
    (h : T.Presents (Cobordism.identity g)) (hT : T.toCobordism.IsHomologyCube)
    {L : Matrix (ArcIndex g g) (ArcIndex g g) ℤ} (hL : T.IsLinkingMatrix L) :
    L = fun a b => if a = Sum.swap b then 1 else 0 := by
  have hswap : ∀ b : ArcIndex g g, (Cobordism.identity g).longitudeClass b =
      (Cobordism.identity g).meridianClass (Sum.swap b) := by
    rintro (i | i)
    · exact LinearMap.congr_fun (Cobordism.firstHomologyMap_identity_ends g).2.2 _
    · exact (LinearMap.congr_fun (Cobordism.firstHomologyMap_identity_ends g).2.2 _).symm
  ext a b
  refine sub_eq_zero.1
    (h.meridianClass_independent hT (fun c => L c b - if c = Sum.swap b then 1 else 0) ?_ a)
  rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) _, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, add_neg_eq_zero, ← hL.classes h b, hswap b,
    Finset.sum_eq_single_of_mem (Sum.swap b) (Finset.mem_univ _)
      fun c _ hc => by rw [if_neg hc, zero_zsmul], if_pos rfl, one_zsmul]

/-- **Value.**  The identity of `F_g` is presented by a tangle in a homology cube whose `i`-th
top component links the `i`-th bottom one once positively, nothing else linking: that is the
linking matrix of the identity tangle. -/
theorem exists_presents_identity (g : ℕ) :
    ∃ T : BottomTopTangle g g, T.toCobordism.IsHomologyCube ∧
      T.Presents (Cobordism.identity g) ∧
      T.IsLinkingMatrix fun a b => if a = Sum.swap b then 1 else 0 := by
  obtain ⟨T, hT, hM⟩ := (Cobordism.isLagrangian_identity g).exists_presents_isHomologyCube
  obtain ⟨L, hL, -⟩ := T.existsUnique_isLinkingMatrix hT
  exact ⟨T, hT, hM, presents_identity_linking hM hT hL ▸ hL⟩

end FiniteTypeFoundations.BottomTopTanglePresentsSanity

end
