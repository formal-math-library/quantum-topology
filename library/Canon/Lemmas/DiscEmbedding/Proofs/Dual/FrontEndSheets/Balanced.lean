/-
General position for discs and framed spheres whose sheet numbers are those of dual families.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEnd
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.FreshSheets
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetDuals

/-!
# Balanced tube families by sheets

Discs and framed spheres are lifted to a quotient covering.  For small vectors the pushoffs of the
spheres have with the discs the sheet numbers of dual spheres and with the cores none.  Translates
of the spheres along their fibres are in general position with the discs, and sliding along the
fibres shows that their sheet numbers are the same.  A regular homotopy then makes the family
generic; the lifts follow and no sheet number changes.

## Main results

* `DiscEmbedding.sheetNumber_pushoffs_eq`, `DiscEmbedding.sheetNumber_disc_pushoff_eq`: slides
  along the fibres keep the sheet numbers.
* `DiscEmbedding.exists_balancedTubeFamily_of_sheets`: the balanced tube family with lifts.
-/

open Set Function Filter Metric Topology Module Manifold
open Manifold.Orientation (euclidean)
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A framed sphere sliding along a straight line of its fibres. -/
private theorem contMDiff_slide (g : FramedImmersedSphere M) (a a' : Plane) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞
      fun q : ℝ × TwoSphere => g.toFun (q.2, a + q.1 • (a' - a)) :=
  g.contMDiff.comp (contMDiff_snd.prodMk
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.comp contMDiff_fst))

variable [T2Space M] {E : Type*} [TopologicalSpace E] {p : E → M}
  {G : Type*} [Group G] [MulAction G E] {o : Manifold.Orientation (𝓡∂ 4) M}

/-- **Two pushoffs keep their count on a sheet** when they slide along the fibres. -/
theorem sheetNumber_pushoffs_eq (hp : IsQuotientCoveringMap p G) (g g' : FramedImmersedSphere M)
    {gl gl' : TwoSphere × Plane → E} (hgl : Continuous gl) (hgl' : Continuous gl')
    (hl : ∀ q, p (gl q) = g.toFun q) (hl' : ∀ q, p (gl' q) = g'.toFun q) (a a' b b' : Plane)
    (x : G)
    (htr₀ : ∀ u w, gl (u, a) = x • gl' (w, b) → Surjective
      (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (g.pushoff a) (g'.pushoff b) u w))
    (htr₁ : ∀ u w, gl (u, a') = x • gl' (w, b') → Surjective
      (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) (g.pushoff a') (g'.pushoff b') u w)) :
    sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g.pushoff a) (g'.pushoff b)
        (fun u => gl (u, a)) (fun w => gl' (w, b)) x =
      sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g.pushoff a') (g'.pushoff b')
        (fun u => gl (u, a')) (fun w => gl' (w, b')) x := by
  have he := sheetNumber_spheres_eq_of_homotopy (o := o) hp
    (isSphereTube_translate (isSphereTube_toFun g) a')
    (isSphereTube_translate (isSphereTube_toFun g') b) (contMDiff_slide g a a')
    (contMDiff_slide g' b b') (fun u => by simp) (fun u => by simp)
    (Hl := fun q => gl (q.2, a + q.1 • (a' - a))) (Hl' := fun q => gl' (q.2, b + q.1 • (b' - b)))
    (hgl.comp (by fun_prop)) (hgl'.comp (by fun_prop)) (fun q => hl _) (fun q => hl' _) x
    (fun u w h => by simpa [FramedImmersedSphere.pushoff] using! htr₀ u w (by simpa using h))
    (fun u w h => by simpa [FramedImmersedSphere.pushoff] using! htr₁ u w (by simpa using h))
  simpa [FramedImmersedSphere.pushoff] using! he

/-- **A disc and a pushoff keep their count on a sheet** when the pushoff slides along the
fibres. -/
theorem sheetNumber_disc_pushoff_eq (hp : IsQuotientCoveringMap p G) {f : Plane → M}
    {F : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F) {fl : Plane → E}
    (hfl : ContinuousOn fl (closedBall 0 1))
    (hlift : ∀ z ∈ closedBall (0 : Plane) 1, p (fl z) = f z) (g : FramedImmersedSphere M)
    {gl : TwoSphere × Plane → E} (hgl : Continuous gl) (hl : ∀ q, p (gl q) = g.toFun q)
    (b b' : Plane) (x : G)
    (htr₀ : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ univUnitBall) (g.pushoff b))
    (htr₁ : Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ univUnitBall) (g.pushoff b')) :
    sheetNumber (euclidean 2) (sphereOrientation 2) o (f ∘ univUnitBall) (g.pushoff b)
        (fl ∘ univUnitBall) (fun w => gl (w, b)) x =
      sheetNumber (euclidean 2) (sphereOrientation 2) o (f ∘ univUnitBall) (g.pushoff b')
        (fl ∘ univUnitBall) (fun w => gl (w, b')) x := by
  have hUc : ∀ w, univUnitBall w ∈ closedBall (0 : Plane) 1 := fun w =>
    ball_subset_closedBall (univUnitBall_mem_ball w)
  have he := (IsDiscMotion.refl hF).sheetNumber_sphere_eq hp hF hF hfl hlift hfl hlift
    (fun _ _ => rfl) (isSphereTube_translate (isSphereTube_toFun g) b) (contMDiff_slide g b b')
    (fun w => by simp) (fun q => g.mem_interior _)
    (Hgl := fun q => gl (q.2, b + q.1 • (b' - b))) (hgl.comp (by fun_prop)) (fun q => hl _) o x
    (fun u w h => by
      simpa [FramedImmersedSphere.pushoff] using! htr₀ u w (by
        show f (univUnitBall u) = g.toFun (w, b)
        rw [← hlift _ (hUc u), h, hp.map_smul, hl]
        simp))
    (fun u w h => by
      simpa [FramedImmersedSphere.pushoff] using! htr₁ u w (by
        show f (univUnitBall u) = g.toFun (w, b')
        rw [← hlift _ (hUc u), h, hp.map_smul, hl]
        simp))
  simpa [FramedImmersedSphere.pushoff] using! he

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Off the sheet `1` a lift meets its translate in two points. -/
private theorem ne_of_sheet (hp : IsQuotientCoveringMap p G) {A : Type*} {φl : A → E} {x : G}
    (hx : x ≠ 1) {u w : A} (he : φl u = x • φl w) : u ≠ w := by
  rintro rfl
  have := hp.isCancelSMul
  exact hx (IsCancelSMul.right_cancel _ _ (φl u) (he.symm.trans (one_smul G _).symm))

open scoped Classical in
/-- **The balanced tube family by sheets**: discs and framed spheres whose small pushoffs have the
sheet numbers of dual families move by regular homotopies to a generic tube family with lifts,
the discs keeping theirs on the rims, and with the same sheet numbers. -/
theorem exists_balancedTubeFamily_of_sheets {ι : Type*} [Finite ι]
    (hp : IsQuotientCoveringMap p G) (o : Manifold.Orientation (𝓡∂ 4) M) (f : ι → Plane → M)
    (F : ι → Plane × Plane → M) (g : ι → FramedImmersedSphere M)
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j =>
      Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    {fl : ι → Plane → E} {gl : ι → TwoSphere × Plane → E}
    (hfl : ∀ i, ContinuousOn (fl i) (closedBall 0 1))
    (hlift : ∀ i, ∀ z ∈ closedBall (0 : Plane) 1, p (fl i z) = f i z)
    (hgl : ∀ j, Continuous (gl j)) (hlifts : ∀ j q, p (gl j q) = (g j).toFun q)
    (hfg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ univUnitBall) ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (euclidean 2) (sphereOrientation 2) o (f i ∘ univUnitBall)
        ((g j).pushoff v) (fl i ∘ univUnitBall) (fun u => gl j (u, v)) x =
          if i = j ∧ x = 1 then 1 else 0)
    (hgg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g i).core
        ((g j).pushoff v) (fun u => gl i (u, 0)) (fun u => gl j (u, v)) x = 0)
    (hμ : ∀ i, (∑ᶠ q : TwoSphere × TwoSphere,
      if q.1 ≠ q.2 ∧ gl i (q.1, 0) = gl i (q.2, 0) then
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o
          (g i).core (g i).core q.1 q.2 else 0) = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (T' : ι → TwoSphere × Plane → M) (fl' : ι → Plane → E) (gl' : ι → TwoSphere → E),
      IsTubeFamily f' F' g' T' ∧ (∀ i, IsRescaledNearRim (F i) (F' i)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g' univ ∧
      HasSimpleCrossings f' g' ∧ (∀ i, ContinuousOn (fl' i) (closedBall 0 1)) ∧
      (∀ i, ∀ z ∈ closedBall (0 : Plane) 1, p (fl' i z) = f' i z) ∧
      (∀ i, ∀ z ∈ Metric.sphere (0 : Plane) 1, fl' i z = fl i z) ∧
      (∀ j, Continuous (gl' j)) ∧ (∀ j y, p (gl' j y) = g' j y) ∧
      (∀ i j (x : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f' i ∘ univUnitBall)
        (g' j) (fl' i ∘ univUnitBall) (gl' j) x = if i = j ∧ x = 1 then 1 else 0) ∧
      ∀ i j (x : G), sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g' i) (g' j)
        (gl' i) (gl' j) x = 0 := by
  have hUc : ∀ w, univUnitBall w ∈ closedBall (0 : Plane) 1 := fun w =>
    ball_subset_closedBall (univUnitBall_mem_ball w)
  have hpush : ∀ j v u, p (gl j (u, v)) = (g j).pushoff v u := fun j v u => hlifts j _
  have hpush₀ : ∀ j u, p (gl j (u, 0)) = (g j).core u := fun j u => hlifts j _
  -- the counts in the manifold
  have hfgM : ∀ i j, (g j).HasIntersectionNumber o (euclidean 2) (f i ∘ univUnitBall)
      (if i = j then 1 else 0) := fun i j => (hfg i j).mono fun v hv => ⟨hv.1, by
    rw [intersectionNumber_eq_of_sheets hp (φ := f i ∘ univUnitBall) (φl := fl i ∘ univUnitBall)
      (ψl := fun u => gl j (u, v)) (fun w => hlift i _ (hUc w)) (hpush j v) ?_
      (fun x hx => by rw [hv.2, if_neg fun hh => hx hh.2]), hv.2]
    · simp
    refine ((finite_setOf_disc_eq (hf i) (g j) hv.1).1.preimage
      (f := fun q : Plane × TwoSphere => (univUnitBall q.1, q.2)) fun q _ q' _ he =>
        Prod.ext (univUnitBall.injOn (mem_univ _) (mem_univ _) (Prod.mk.inj he).1)
          (Prod.mk.inj he).2).subset fun q hq =>
      ⟨hUc _, (intersectionSign_ne_zero_iff.1 hq).1⟩⟩
  have hggM : ∀ i j, (g j).HasIntersectionNumber o (sphereOrientation 2) (g i).core 0 :=
    fun i j => (hgg i j).mono fun v hv => ⟨hv.1, by
      rw [intersectionNumber_eq_of_sheets hp (φl := fun u => gl i (u, 0))
        (ψl := fun u => gl j (u, v)) (hpush₀ i) (hpush j v) ?_ (fun x _ => hv.2 x), hv.2]
      exact (Transverse.finite_setOf_eq (contMDiff_pushoff (g i) 0) (contMDiff_pushoff (g j) v)
        hv.1 (by simp)).subset fun q hq => (intersectionSign_ne_zero_iff.1 hq).1⟩
  have hμM : ∀ i, selfIntersectionNumber (sphereOrientation 2) o (g i).core = 0 := fun i => by
    have hoff : ∀ x : G, x ≠ 1 → sheetNumber (sphereOrientation 2) (sphereOrientation 2) o
        (g i).core (g i).core (fun u => gl i (u, 0)) (fun u => gl i (u, 0)) x = 0 := fun x hx => by
      obtain ⟨w, hwt, hw⟩ := (hgg i i).exists
      exact (sheetNumber_pushoffs_eq hp (g i) (g i) (hgl i) (hgl i) (hlifts i) (hlifts i) 0 0 0 w x
        (fun u u' he => (g i).doublePoints.2 u (mem_univ _) u' (mem_univ _)
          (ne_of_sheet hp hx (φl := fun z => gl i (z, 0)) he)
          (by have := congrArg p he; rwa [hp.map_smul, hlifts, hlifts] at this))
        (fun u u' he => hwt u u' (by
          have := congrArg p he
          rwa [hp.map_smul, hlifts, hlifts] at this))).trans (hw x)
    have hone : sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g i).core (g i).core
        (fun u => gl i (u, 0)) (fun u => gl i (u, 0)) (1 : G) = 0 := by
      refine (finsum_congr fun q => ?_).trans (hμ i)
      rw [one_smul]
      by_cases hq : q.1 = q.2
      · simp [hq, intersectionSign_diag]
      · simp [hq]
    have := (intersectionNumber_self (oA := sphereOrientation 2) (oN := o) (by simp)
      (g i).core).symm.trans ((intersectionNumber_eq_of_sheets hp (hpush₀ i) (hpush₀ i)
        ((finite_doublePoints (g i) o).subset fun q hq => ⟨fun he => hq (by
          show intersectionSign _ _ _ _ _ q.1 q.2 = 0
          rw [he, intersectionSign_diag]), (intersectionSign_ne_zero_iff.1 hq).1⟩) hoff).trans
        hone)
    omega
  -- translates in general position and their sheet numbers
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨s, hsv, hself, hds, hss⟩ := exists_generalSpheres o (fun k => f (e.symm k))
    (fun k => g (e.symm k)) (fun k => hf _)
    (fun i j => by simpa [e.symm.injective.eq_iff] using hfgM (e.symm i) (e.symm j))
    (fun i j => hggM _ _) (fun k => hμM _)
  obtain ⟨v, hv⟩ : ∃ v : ι → Plane, ∀ i q,
      (s (e i)).toFun q = (g i).toFun (q.1, q.2 + v i) := by
    choose v hv using hsv
    exact ⟨fun i => v (e i), fun i q => by simpa using hv (e i) q⟩
  have hcore : ∀ i, (s (e i)).core = (g i).pushoff (v i) := fun i => funext fun u =>
    (hv i (u, 0)).trans (by simp [FramedImmersedSphere.pushoff])
  have hds1 : ∀ i j, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ univUnitBall)
      ((g j).pushoff (v j)) := fun i j => by
    rw [← hcore j]
    simpa using (hds (e i) (e j)).1
  have hmidD : ∀ i j (x : G), sheetNumber (euclidean 2) (sphereOrientation 2) o
      (f i ∘ univUnitBall) ((g j).pushoff (v j)) (fl i ∘ univUnitBall) (fun u => gl j (u, v j)) x =
        if i = j ∧ x = 1 then 1 else 0 := fun i j x => by
    obtain ⟨w, hwt, hw⟩ := (hfg i j).exists
    exact (sheetNumber_disc_pushoff_eq hp (hF i) (hfl i) (hlift i) (g j) (hgl j) (hlifts j)
      w (v j) x hwt (hds1 i j)).symm.trans (hw x)
  have hss1 : ∀ i j (x : G), (i = j → x ≠ 1) → ∀ u u',
      gl i (u, v i) = x • gl j (u', v j) → Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4)
        ((g i).pushoff (v i)) ((g j).pushoff (v j)) u u') := fun i j x hx u u' he => by
    have hM : (g i).pushoff (v i) u = (g j).pushoff (v j) u' := by
      have := congrArg p he
      rwa [hp.map_smul, hlifts, hlifts] at this
    rw [← hcore i, ← hcore j] at hM ⊢
    rcases eq_or_ne i j with rfl | hij
    · exact (s (e i)).doublePoints.2 u (mem_univ _) u' (mem_univ _)
        (ne_of_sheet hp (hx rfl) (φl := fun z => gl i (z, v i)) he) hM
    · exact (hss (e i) (e j) (e.injective.ne hij)).1 u u' hM
  have hmidS : ∀ i j (x : G), (i = j → x ≠ 1) → sheetNumber (sphereOrientation 2)
      (sphereOrientation 2) o ((g i).pushoff (v i)) ((g j).pushoff (v j))
      (fun u => gl i (u, v i)) (fun u => gl j (u, v j)) x = 0 := fun i j x hx => by
    obtain ⟨w, hwt, hw⟩ := (hgg i j).exists
    exact (sheetNumber_pushoffs_eq hp (g i) (g j) (hgl i) (hgl j) (hlifts i) (hlifts j)
      0 (v i) w (v j) x (fun u u' he => hwt u u' (by
        have := congrArg p he
        rwa [hp.map_smul, hlifts, hlifts] at this)) (hss1 i j x hx)).symm.trans (hw x)
  -- general position and the lifts
  have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1} := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy (he : f i x = f j y)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdisj hij) (mem_image_of_mem _ hx)
        (he.symm ▸ mem_image_of_mem _ hy)
    exact Prod.ext rfl ((hf i).injOn_sphere hx hy he)
  have h₀ : IsTubeFamily f F (fun i => (s (e i)).core) fun i => (s (e i)).toFun :=
    ⟨hF, fun j => isSphereTube_toFun _, fun _ _ => rfl, fun i x hx i' x' hx' he =>
      Prod.ext_iff.1 (hrim (x₁ := (i, x)) hx (x₂ := (i', x')) hx' he)⟩
  obtain ⟨f', F', g', T', hF', hres, hhf, hT', hcore', hhg, hgenf, hgeng, hc, -⟩ :=
    exists_generic_position hF hrim (fun j => isSphereTube_toFun (s (e j))) fun j x => rfl
  have hfix : ∀ i, EqOn (f' i) (f i) (Metric.sphere 0 1) := fun i x hx => by
    obtain ⟨K, -, hK, heq⟩ := (hhf i).exists_eqOn_compl
    exact heq fun hxK => (mem_ball.1 (hK hxK)).ne (Metric.mem_sphere.1 hx)
  have hfam : IsTubeFamily f' F' g' T' := ⟨hF', hT', hcore', fun i x hx i' x' hx' he =>
    Prod.ext_iff.1 (hrim (x₁ := (i, x)) hx (x₂ := (i', x')) hx'
      (by rwa [hfix i hx, hfix i' hx'] at he))⟩
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have := hloc.isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  have hlc : ∀ j, Continuous fun u => gl j (u, v j) := fun j =>
    (hgl j).comp (continuous_id.prodMk continuous_const)
  have hlcore : ∀ j u, p (gl j (u, v j)) = (s (e j)).core u := fun j u => by
    rw [hcore j]
    exact hlifts j _
  obtain ⟨fl', -, hflh, -, hflc', hf', -, -⟩ := h₀.exists_lift_homotopies hp.isCoveringMap hd
    hhf hhg hfl hlift hlc hlcore
  have hrim' : ∀ i, ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' i x = fl i x := fun i x hx => by
    obtain ⟨K, -, hK, hEq⟩ := (hflh i).exists_eqOn_compl
    exact hEq fun hxK => (mem_ball.1 (hK hxK)).ne (Metric.mem_sphere.1 hx)
  choose H hH hH0 hH1 hint using fun j =>
    (hhg j).exists_sphereMotion fun x => (s (e j)).mem_interior (x, 0)
  choose Hl hHlc hHl hHl0 using fun j => exists_continuous_lift hp.isCoveringMap
    (hH j).continuous (hlc j) fun u => (hlcore j u).trans (hH0 j u).symm
  have hH0' : ∀ j, (fun u => H j (0, u)) = (g j).pushoff (v j) := fun j =>
    funext fun u => (hH0 j u).trans (congrFun (hcore j) u)
  have hH1' : ∀ j, (fun u => H j (1, u)) = g' j := fun j => funext (hH1 j)
  have hHl0' : ∀ j, (fun u => Hl j (0, u)) = fun u => gl j (u, v j) := fun j => funext (hHl0 j)
  have hl' : ∀ j y, p (Hl j (1, y)) = g' j y := fun j y => (hHl j _).trans (hH1 j y)
  -- the sheet numbers stay
  have hoff : ∀ i j (x : G), (i = j → x ≠ 1) → sheetNumber (sphereOrientation 2)
      (sphereOrientation 2) o (g' i) (g' j) (fun u => Hl i (1, u)) (fun u => Hl j (1, u))
      x = 0 := fun i j x hx => by
    have he := sheetNumber_spheres_eq_of_homotopy (o := o) hp (hT' i)
      (isSphereTube_toFun (s (e j))) (hH i) (hH j) (fun u => (hH1 i u).trans (hcore' i u).symm)
      (hH0 j) (hHlc i) (hHlc j) (hHl i) (hHl j) x
      (fun u u' he => by
        rw [congrFun (hHl0' i) u, congrFun (hHl0' j) u'] at he
        rw [hH0', hH0']
        exact hss1 i j x hx u u' he)
      (fun u u' he => by
        rw [hH1', hH1']
        refine hgeng.transverse i u (mem_univ _) j u' (mem_univ _) (fun hh => ?_) ?_
        · obtain ⟨rfl, hu⟩ := Prod.mk.inj hh
          exact ne_of_sheet hp (hx rfl) (φl := fun z => Hl i (1, z)) he hu
        · rw [← hl', he, hp.map_smul, hl'])
    rw [hH0', hH0', hH1', hH1', hHl0', hHl0'] at he
    exact he.symm.trans (hmidS i j x hx)
  refine ⟨f', F', g', T', fl', fun j u => Hl j (1, u), hfam, hres, hgenf, hgeng, hc, hflc', hf',
    hrim', fun j => (hHlc j).comp (continuous_const.prodMk continuous_id), hl',
    fun i j x => ?_, fun i j x => ?_⟩
  · obtain ⟨D, K, hD⟩ := (hhf i).exists_discMotion (hF i)
    have he := hD.sheetNumber_sphere_eq hp (hF i) (hF' i) (hfl i) (hlift i) (hflc' i) (hf' i)
      (hrim' i) (isSphereTube_toFun (s (e j))) (hH j) (hH0 j) (hint j) (hHlc j) (hHl j) o x
      (fun u w he => by
        rw [hH0']
        refine hds1 i j u w ?_
        show f i (univUnitBall u) = _
        rw [← hlift i _ (hUc u), he, hp.map_smul, hHl, ← congrFun (hH0' j) w])
      (fun u w he => by
        rw [hH1']
        refine hc.transverse_discMap (hF' i) j u w ?_
        show f' i (univUnitBall u) = _
        rw [← hf' i _ (hUc u), he, hp.map_smul, hl'])
    rw [hH0', hH1', hHl0'] at he
    exact he.symm.trans (hmidD i j x)
  · by_cases hx : i = j → x ≠ 1
    · exact hoff i j x hx
    push Not at hx
    obtain ⟨rfl, rfl⟩ := hx
    have hgen : IsGenericFamilyOn (𝓡 2) (fun b u => T' b (u, 0)) univ := by
      rw [show (fun b u => T' b (u, 0)) = g' from funext fun b => funext (hcore' b)]
      exact hgeng
    have hfin : (support fun q : TwoSphere × TwoSphere => intersectionSign
        (sphereOrientation 2) (sphereOrientation 2) o (g' i) (g' i) q.1 q.2).Finite := by
      refine ((finite_doublePairs_sphere hT' hgen).preimage
        (f := fun q : TwoSphere × TwoSphere => ((i, q.1), (i, q.2))) fun q _ q' _ he =>
        Prod.ext (Prod.mk.inj (Prod.mk.inj he).1).2 (Prod.mk.inj (Prod.mk.inj he).2).2).subset
        fun q hq => ⟨fun he => ?_, ?_⟩
      · exact hq (show intersectionSign _ _ _ _ _ q.1 q.2 = 0 by
          rw [(Prod.mk.inj he).2, intersectionSign_diag])
      · rw [hcore', hcore']
        exact (intersectionSign_ne_zero_iff.1 hq).1
    have h0 : selfIntersectionNumber (sphereOrientation 2) o (g' i) = 0 :=
      (selfIntersectionNumber_sphere_eq_of_homotopic o (isSphereTube_toFun (s (e i)))
        (fun x => rfl) (hT' i) (hcore' i) (hhg i)
        (fun x y hxy he => (s (e i)).doublePoints.2 x (mem_univ _) y (mem_univ _) hxy he)
        fun x y hxy he => hgeng.transverse i x (mem_univ _) i y (mem_univ _)
          (fun h => hxy (Prod.ext_iff.1 h).2) he).symm.trans (hself (e i)).2
    rw [← intersectionNumber_eq_of_sheets hp (hl' i) (hl' i) hfin
      (fun x hx => hoff i i x fun _ => hx), intersectionNumber_self (by simp), h0, mul_zero]

end DiscEmbedding
