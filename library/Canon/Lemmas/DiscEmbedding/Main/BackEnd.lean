/-
First stages from collared discs with geometric dual spheres.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Complement
import Canon.Lemmas.DiscEmbedding.Dual.GenericFamily
import Canon.Lemmas.DiscEmbedding.Main.CoreFamily
import Canon.Lemmas.DiscEmbedding.Main.FirstStageInput
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# First stages of collared discs

A tube family of discs and spheres, the sphere `a` meeting the discs once, in the disc `a`, and
missing the collars, gives, if the discs cross one another with zero counts, paired
discs attached to the half collars with dual spheres.  Their thickenings at the circles are those
of the shrunk discs, the fibre of some discs conjugated so that all preserve orientation.

## Main results

* `DiscEmbedding.exists_preservesAt_sheetFlip`: the orientations of shrunk discs.
* `DiscEmbedding.exists_isFirstStageInput`: shrunk discs are the input of first stages.
* `DiscEmbedding.exists_pairedDiscs_of_isCollared`: the first stages.
* `DiscEmbedding.exists_firstStages`: collars and first stages with simply connected complement.
-/

open Set Metric Function Filter Module Manifold OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open Plumbing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*}

/-- A local diffeomorphism of `ℂ × ℂ` preserves orientation after a conjugation of the fibres. -/
theorem exists_preservesAt_sheetFlip (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) {G : ℂ × ℂ → M}
    (hG : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G)
    (hb : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) G p)) :
    ∃ b : Bool, ∀ p,
      (squareOrientation oc).PreservesAt o (G ∘ Prod.map id (sheetFlip b)) p := by
  have hloc : ∀ p ∈ (univ : Set (ℂ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ G p :=
    fun p _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hG q) (hb p)
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (squareOrientation oc) o
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) isPreconnected_univ hloc with h | h
  · exact ⟨true, fun p => h p (mem_univ _)⟩
  · refine ⟨false, fun p => ?_⟩
    have hd : HasFDerivAt (Prod.map id (sheetFlip false) : ℂ × ℂ → ℂ × ℂ)
        ((ContinuousLinearMap.id ℝ ℂ).prodMap Complex.conjCLE.toContinuousLinearMap) p := by
      refine (hasFDerivAt_id p.1).prodMap p ?_
      exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
    refine preservesAt_comp_of_det_neg (h _ (mem_univ _)) ?_ hd.differentiableAt
      ((hG _).mdifferentiableAt (by simp))
    rw [hd.fderiv]
    show LinearMap.det (LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (Complex.conjAe.toLinearMap)) < 0
    rw [LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
    norm_num

variable [T2Space M] [Finite ι] {f : ι → Plane → M} {F : ι → Plane × Plane → M}
  {g : ι → TwoSphere → M} {G : ι → TwoSphere × Plane → M} {δ : ℝ}

/-- **The input of the first stages**: thickened discs with transverse double points, attached
to `X`, and spheres off `X` which meet them once. -/
structure IsFirstStageInput (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : ι → ℂ × ℂ → M) (X : Set M)
    (g : ι → TwoSphere → M) (c : ι → TwoSphere) (y : ι → ℂ) : Prop where
  /-- The thickened discs are smooth. -/
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (h i)
  /-- They lie in the interior. -/
  mem_interior : ∀ i q, h i q ∈ (𝓡∂ 4).interior M
  /-- They preserve orientation. -/
  preservesAt : ∀ i q, (squareOrientation oc).PreservesAt o (h i) q
  /-- The double points of the cores are inside. -/
  norm_lt : ∀ z ∈ coincidences h, ‖z.1.2‖ < 1
  /-- They are transverse. -/
  transverse : ∀ z ∈ coincidences h, Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4)
    (fun x => h z.1.1 (x, 0)) (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2)
  /-- There are no triple points. -/
  unique : ∀ z ∈ coincidences h, ∀ z' ∈ coincidences h, z.1 = z'.1 → z.2 = z'.2
  /-- The cores are attached to `X`. -/
  attached : ∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, h i (x, 0) ∈ X ↔ ‖x‖ = 1
  /-- The spheres are smooth. -/
  sphere_contMDiff : ∀ i, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (g i)
  /-- They lie in the interior off `X`. -/
  sphere_mem : ∀ i a, g i a ∈ (𝓡∂ 4).interior M \ X
  /-- Each meets its disc. -/
  apply_eq : ∀ i, h i (y i, 0) = g i (c i)
  /-- The point is inside. -/
  sphere_norm_lt : ∀ i, ‖y i‖ < 1
  /-- It is the only one. -/
  sphere_unique : ∀ i a j, ∀ x ∈ closedBall (0 : ℂ) 1,
    h j (x, 0) = g i a → a = c i ∧ j = i ∧ x = y i
  /-- The meeting is transverse. -/
  sphere_transverse : ∀ i, Surjective (sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4)
    (fun x => h i (x, 0)) (g i) (y i) (c i))

omit [T2Space M] in
/-- The cores of the input are the discs after the shrinking. -/
theorem apply_shrunkDisc_core {F : Plane × Plane → M} {f : Plane → M}
    (hF : Manifold.IsNormalThickening f F) (hδ : 0 < δ) (hδ1 : δ < 1) (b : Bool) (x : ℂ) :
    (shrunkDisc F δ ∘ Prod.map id (sheetFlip b)) (x, 0) = shrunkDisc F δ (x, 0) ∧
      (shrunkDisc F δ ∘ Prod.map id (sheetFlip b)) (x, 0) = f (shrinkDisc δ x) := by
  have h0 : sheetFlip b 0 = 0 := by cases b <;> simp [sheetFlip]
  refine ⟨by simp [h0], ?_⟩
  show F (shrinkDisc δ x, toPlane (sheetFlip b 0)) = _
  rw [h0, map_zero]
  exact hF.apply_zero _
    (mem_closedBall_zero_iff.2 ((norm_shrinkDisc_lt hδ1 x).le.trans (by linarith)))

omit [T2Space M] [Finite ι] in
/-- **Collared discs are the input of first stages** once the fibres of some are conjugated: the
sphere `a` meets the discs once, in the disc `a`, and misses the collars. -/
theorem exists_isFirstStageInput (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : IsTubeFamily f F g G)
    (hC : IsCollared F δ) (havoid : ∀ i b a, ∀ p ∈ rimBlock δ, F i p ≠ g b a)
    (hc : HasSimpleCrossings f g) (hdiag : ∀ c ∈ crossings f g, c.1.1 = c.2.1)
    (hone : ∀ a, ∃! c, c ∈ crossings f g ∧ c.1.1 = a)
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) :
    ∃ (b : ι → Bool) (c : ι → TwoSphere) (y : ι → ℂ), IsFirstStageInput o oc
      (fun i => shrunkDisc (F i) δ ∘ Prod.map id (sheetFlip (b i))) (collarUnion F δ) g c y := by
  have hd0 := hC.pos
  have hd1 := hC.lt_one
  choose b hb using fun i => exists_preservesAt_sheetFlip o oc
    (contMDiff_shrunkDisc (h.disc i) hd0 hd1) (bijective_mfderiv_shrunkDisc (h.disc i) hd0 hd1)
  set hh : ι → ℂ × ℂ → M := fun i => shrunkDisc (F i) δ ∘ Prod.map id (sheetFlip (b i)) with hhh
  have hsf : ∀ c, ContDiff ℝ ∞ (sheetFlip c) := fun c => by
    cases c
    · exact Complex.conjCLE.contDiff
    · exact contDiff_id
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (hh i) := fun i =>
    (contMDiff_shrunkDisc (h.disc i) hd0 hd1).comp (contDiff_id.prodMap (hsf (b i))).contMDiff
  have hzero : ∀ i (x : ℂ), hh i (x, 0) = shrunkDisc (F i) δ (x, 0) := fun i x =>
    (apply_shrunkDisc_core (h.disc i) hd0 hd1 (b i) x).1
  have hcore : ∀ i (x : ℂ), hh i (x, 0) = f i (shrinkDisc δ x) := fun i x =>
    (apply_shrunkDisc_core (h.disc i) hd0 hd1 (b i) x).2
  choose c hc' hcu using hone
  have hcf : ∀ a, c a ∈ crossings f g ∧ (c a).1.1 = a ∧ (c a).2.1 = a := fun a =>
    ⟨(hc' a).1, (hc' a).2, ((hdiag _ (hc' a).1).symm.trans (hc' a).2)⟩
  have hin : ∀ a, ‖(c a).1.2‖ < 1 - δ / 2 := fun a => by
    by_contra hle
    push Not at hle
    obtain ⟨hmem, h1, h2⟩ := hcf a
    refine havoid a a (c a).2.2 ((c a).1.2, 0)
      ⟨by show 1 - δ ≤ ‖(c a).1.2‖; linarith, mem_closedBall_zero_iff.1 hmem.1,
        by simpa using hd0.le⟩ ?_
    rw [(h.disc a).apply_zero _ hmem.1]
    have := hmem.2
    rwa [h1, h2] at this
  choose y hy' hyx using fun a => exists_shrinkDisc_eq hd0 hd1 (hin a)
  have hy : ∀ a, ‖y a‖ < 1 := fun a => (hy' a).lt_of_ne fun h1 => by
    have h2 := hin a
    rw [← hyx a, shrinkDisc_of_norm_eq_one hd0 hd1 h1, norm_smul, LinearIsometryEquiv.norm_map,
      h1, mul_one, Real.norm_of_nonneg (by linarith)] at h2
    exact h2.false
  exact ⟨b, fun a => (c a).2.2, y,
    { contMDiff := hsmooth
      mem_interior := fun i q => shrunkDisc_mem_interior (h.disc i) hd0 hd1 _
      preservesAt := hb
      norm_lt := fun _ hz => norm_lt_one_of_mem_coincidences hC h.disc hzero hz
      transverse := fun _ hz => surjective_of_mem_coincidences hC h.disc hgen hzero hz
      unique := fun _ hz _ hz' he => eq_of_mem_coincidences hC h.disc hgen hzero hz hz' he
      attached := fun i x hx => by
        show hh i (x, 0) ∈ _ ↔ _
        rw [hzero]
        exact hC.shrunkDisc_mem_collarUnion_iff i (mem_closedBall_zero_iff.1 hx)
          (by simpa using (half_pos hd0).le)
      sphere_contMDiff := (fun a => by
        rw [show g a = fun x => G a (x, 0) from funext fun x => (h.core a x).symm]
        exact (h.sphere a).contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
      sphere_mem := (fun a x => ⟨h.core a x ▸ (h.sphere a).mem_interior _, fun hX => by
        obtain ⟨i, q, hq, hqe⟩ := mem_iUnion.1 hX
        exact havoid i a x q (rimBlock_half_subset hd0.le hq) hqe⟩)
      apply_eq := (fun a => by
        show hh a (y a, 0) = _
        rw [hcore, hyx]
        obtain ⟨hmem, h1, h2⟩ := hcf a
        have := hmem.2
        rwa [h1, h2] at this)
      sphere_norm_lt := hy
      sphere_unique := (fun a x j z hz he => by
        change hh j (z, 0) = g a x at he
        rw [hcore] at he
        have hmem : ((j, shrinkDisc δ z), (a, x)) ∈ crossings f g :=
          ⟨mem_closedBall_zero_iff.2 ((norm_shrinkDisc_lt hd1 z).le.trans (by linarith)), he⟩
        obtain rfl : j = a := hdiag _ hmem
        have hu := hcu j _ ⟨hmem, rfl⟩
        refine ⟨congrArg (fun q => q.2.2) hu, rfl, injective_shrinkDisc hd0 hd1 ?_⟩
        rw [hyx]
        exact congrArg (fun q => q.1.2) hu)
      sphere_transverse := (fun a w => by
        obtain ⟨hmem, h1, h2⟩ := hcf a
        obtain ⟨⟨u, v⟩, huv⟩ := hc.transverse _ hmem w
        rw [sumDeriv_apply] at huv
        set s : ℂ → Plane := shrinkDisc δ with hs
        have hsd : DifferentiableAt ℝ s (y a) :=
          (contDiff_fst.comp (contDiff_shrinkMap δ)).comp
            (contDiff_id.prodMk (contDiff_const (c := (0 : ℂ)))) |>.differentiable (by simp) _
        have hsb : Surjective (fderiv ℝ s (y a)) := fun u' => by
          obtain ⟨q, hq⟩ := (bijective_fderiv_shrinkMap hd0 hd1 (y a, 0)).2 (u', 0)
          refine ⟨q.1, ?_⟩
          have hd : HasFDerivAt (shrinkMap δ)
              ((fderiv ℝ s (y a)).prodMap toPlane.toContinuousLinearEquiv.toContinuousLinearMap)
              (y a, 0) := hsd.hasFDerivAt.prodMap (y a, 0)
                toPlane.toContinuousLinearEquiv.hasFDerivAt
          rw [hd.fderiv] at hq
          exact congrArg Prod.fst hq
        have hfd : MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f a) (s (y a)) := by
          rw [hyx]
          exact ((isTubeOn_of_isNormalThickening (h.disc a)).contMDiffOn_core.contMDiffAt
            (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
              (lt_trans (hin a) (by linarith)))) ball_subset_closedBall)).mdifferentiableAt
                (by simp)
        obtain ⟨u', hu'⟩ := hsb (show Plane from u)
        refine ⟨(u', v), ?_⟩
        show sumDeriv 𝓘(ℝ, ℂ) (𝓡 2) (𝓡∂ 4) (fun x => hh a (x, 0)) (g a) (y a) (c a).2.2 (u', v) = w
        rw [sumDeriv_apply, ← huv, show (fun x => hh a (x, 0)) = f a ∘ s from funext (hcore a),
          mfderiv_comp _ hfd hsd.mdifferentiableAt, mfderiv_eq_fderiv]
        rw [h1, h2]
        refine congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) => a + b) ?_ rfl
        show (show EuclideanSpace ℝ (Fin 4) from
          mfderiv (𝓡 2) (𝓡∂ 4) (f a) (s (y a)) (fderiv ℝ s (y a) u')) = _
        rw [hu']
        have hpt : ∀ {q q' : Plane}, q = q' → ∀ u : Plane,
            (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 2) (𝓡∂ 4) (f a) q u) =
              mfderiv (𝓡 2) (𝓡∂ 4) (f a) q' u := by
          rintro q q' rfl u
          rfl
        exact hpt (hyx a) u) }⟩

/-- **The first stages of collared discs.** If the sphere `a` meets the discs once, in the disc
`a`, and misses the collars, and the discs cross transversely with zero counts, there are paired
discs attached to the half collars with dual spheres. -/
theorem exists_pairedDiscs_of_isCollared (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : IsTubeFamily f F g G)
    (hC : IsCollared F δ) (havoid : ∀ i b a, ∀ p ∈ rimBlock δ, F i p ≠ g b a)
    (hc : HasSimpleCrossings f g) (hdiag : ∀ c ∈ crossings f g, c.1.1 = c.2.1)
    (hone : ∀ a, ∃! c, c ∈ crossings f g ∧ c.1.1 = a)
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hlam : ∀ a c, a ≠ c → intersectionNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o
      (f a ∘ univUnitBall) (f c ∘ univUnitBall) = 0)
    (hmu : ∀ a, selfIntersectionNumber (Orientation.euclidean 2) o (f a ∘ univUnitBall) = 0) :
    ∃ (b : ι → Bool) (P : PairedDiscs (𝓡∂ 4) M ι) (p : ι → TwoSphere), P.radius ≤ δ / 4 ∧
      P.AttachedTo (collarUnion F δ) ∧
      P.PreservesOrientation (_root_.Orientation.prod oc oc) o ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ →
        P.toFun i (x, v) = shrunkDisc (F i) δ (x, sheetFlip (b i) v)) ∧
      (∀ i, P.disc i = (fun x => shrunkDisc (F i) δ (x, 0)) '' closedBall 0 1) ∧
      ∀ i, ∃ x, P.IsDualSphere (collarUnion F δ) i (g i) (p i) x := by
  obtain ⟨b, c, y, H⟩ := exists_isFirstStageInput o oc h hC havoid hc hdiag hone hgen
  have hzero := fun i x => (apply_shrunkDisc_core (h.disc i) hC.pos hC.lt_one (b i) x).1
  obtain ⟨P, hPr, hPX, hPo, ⟨r', hr', hrim⟩, hdisc, hdual, -⟩ := exists_pairedDiscs_isDualSphere
    (o := o) (oc := oc) (r₀ := δ / 4) (by linarith [hC.pos])
    (fun i => (H.contMDiff i).contMDiffOn) (fun i q _ => H.mem_interior i q)
    (fun i q _ => H.preservesAt i q) H.norm_lt H.transverse H.unique
    (lab := fun z => (z.1.1, z.2.1)) (σ := Prod.swap) (fun _ _ he => Prod.ext_iff.1 he)
    (fun _ _ => rfl)
    (fun a => by
      simpa [Prod.ext_iff] using finsum_coreSign_eq_zero hC h.disc hzero o oc hlam hmu a.1 a.2)
    H.attached H.sphere_contMDiff H.sphere_mem H.apply_eq H.sphere_norm_lt H.sphere_unique
    H.sphere_transverse
  refine ⟨b, P, c, hPr, hPX, hPo, ⟨r', hr', fun i x v hx => hrim i x v hx⟩, fun i => ?_, hdual⟩
  rw [hdisc i]
  simp only [hzero]

/-- **Collars and first stages.** A tube family whose spheres are geometric duals of the discs,
the discs crossing with zero counts, in a manifold with simply connected interior, has collars and
first stages with dual spheres, the complement of the half collars simply connected. -/
theorem exists_firstStages (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (h : IsTubeFamily f F g G)
    (hM : IsSimplyConnected ((𝓡∂ 4).interior M))
    (hc : HasSimpleCrossings f g) (hdiag : ∀ c ∈ crossings f g, c.1.1 = c.2.1)
    (hone : ∀ a, ∃! c, c ∈ crossings f g ∧ c.1.1 = a)
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hlam : ∀ a c, a ≠ c → intersectionNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o
      (f a ∘ univUnitBall) (f c ∘ univUnitBall) = 0)
    (hmu : ∀ a, selfIntersectionNumber (Orientation.euclidean 2) o (f a ∘ univUnitBall) = 0) :
    ∃ (δ : ℝ) (b : ι → Bool) (P : PairedDiscs (𝓡∂ 4) M ι) (p : ι → TwoSphere),
      IsCollared F δ ∧ P.radius ≤ δ / 4 ∧ P.AttachedTo (collarUnion F δ) ∧
      IsSimplyConnected ((𝓡∂ 4).interior M \ collarUnion F δ) ∧
      P.PreservesOrientation (_root_.Orientation.prod oc oc) o ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ →
        P.toFun i (x, v) = shrunkDisc (F i) δ (x, sheetFlip (b i) v)) ∧
      ∀ i, ∃ x, P.IsDualSphere (collarUnion F δ) i (g i) (p i) x := by
  have hg : ∀ a, Continuous (g a) := fun a => by
    rw [show g a = fun x => G a (x, 0) from funext fun x => (h.core a x).symm]
    exact (h.sphere a).contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hC, hoff⟩ := exists_isCollared (f := f) (F := F)
    (fun i x hx y hy he => (h.rim i x hx i y hy he).2)
    (fun i j hij => disjoint_left.2 fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ =>
      hij (h.rim i x hx j y hy (hxe.trans hye.symm)).1)
    h.disc (X := ⋃ a, range (g a))
    (isClosed_iUnion_of_finite fun a => (isCompact_range (hg a)).isClosed)
    (iUnion_subset fun a => range_subset_iff.2 fun x => h.core a x ▸ (h.sphere a).mem_interior _)
  obtain ⟨b, P, p, h1, h2, ho, h3, -, h5⟩ := exists_pairedDiscs_of_isCollared o oc h hC
    (fun i a x q hq he => hoff i q hq (mem_iUnion.2 ⟨a, x, he.symm⟩)) hc hdiag hone hgen hlam hmu
  exact ⟨δ, b, P, p, hC, h1, h2, hC.isSimplyConnected_interior_diff_collarUnion h.disc hM,
    ho, h3, h5⟩

end DiscEmbedding
