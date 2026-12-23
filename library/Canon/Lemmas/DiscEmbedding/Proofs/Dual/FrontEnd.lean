/-
Discs with algebraically dual spheres become a tube family in general position.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericPosition
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndInvariance

/-!
# The balanced tube family

Generic discs with thickenings and framed immersed spheres which are algebraically dual to them
are moved by regular homotopies into one tube family: both families are generic, they cross
simply, the discs keep the count one with their own sphere and zero with the others, and the
spheres keep vanishing intersection and self-intersection numbers.  The spheres are first
translated along their framings, so that their numbers are signed counts, and then all surfaces
are put in general position, which preserves the counts.

## Main results

* `DiscEmbedding.exists_balancedTubeFamily`: the balanced family.
-/

open Set Function Filter Metric Module Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

omit [T2Space M] in
/-- A framed immersed sphere is a sphere tube. -/
theorem isSphereTube_toFun (g : Manifold.FramedImmersedSphere M) : IsSphereTube g.toFun :=
  ⟨g.contMDiff, g.bijective_mfderiv, g.mem_interior⟩

/-- **The balanced tube family**: discs with algebraically dual framed spheres move by regular
homotopies to a tube family in general position with the same counts. -/
theorem exists_balancedTubeFamily {ι : Type*} [Finite ι] [DecidableEq ι]
    (o : Manifold.Orientation (𝓡∂ 4) M) (f : ι → Plane → M) (F : ι → Plane × Plane → M)
    (g : ι → Manifold.FramedImmersedSphere M)
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j =>
      Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g i).core = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (G' : ι → TwoSphere × Plane → M),
      IsTubeFamily f' F' g' G' ∧ (∀ i, IsRescaledNearRim (F i) (F' i)) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧ IsGenericFamilyOn (𝓡 2) g' univ ∧
      HasSimpleCrossings f' g' ∧
      (∀ a b, Manifold.intersectionNumber (Manifold.Orientation.euclidean 2)
        (Manifold.sphereOrientation 2) o (f' a ∘ univUnitBall) (g' b) = if a = b then 1 else 0) ∧
      (∀ a b, a ≠ b → Manifold.intersectionNumber (Manifold.sphereOrientation 2)
        (Manifold.sphereOrientation 2) o (g' a) (g' b) = 0) ∧
      ∀ b, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g' b) = 0 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨s, -, hself, hds, hss⟩ := exists_generalSpheres o (fun k => f (e.symm k))
    (fun k => g (e.symm k)) (fun k => hf _)
    (fun i j => by simpa [e.symm.injective.eq_iff] using hfg (e.symm i) (e.symm j))
    (fun i j => hgg _ _) (fun k => hμ _)
  have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ Metric.sphere 0 1} := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy (he : f i x = f j y)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdisj hij) (mem_image_of_mem _ hx)
        (he.symm ▸ mem_image_of_mem _ hy)
    exact Prod.ext rfl ((hf i).injOn_sphere hx hy he)
  obtain ⟨f', F', g', G', hF', hres, hhf, hG', hcore', hhg, hgenf, hgeng, hc, -⟩ :=
    exists_generic_position (g := fun i => (s (e i)).core) (G := fun i => (s (e i)).toFun)
      hF hrim (fun j => isSphereTube_toFun _) fun j x => rfl
  have hfix : ∀ i, EqOn (f' i) (f i) (Metric.sphere 0 1) := fun i x hx => by
    obtain ⟨K, -, hK, heq⟩ := (hhf i).exists_eqOn_compl
    exact heq fun hxK => (mem_ball.1 (hK hxK)).ne (Metric.mem_sphere.1 hx)
  have hfam : IsTubeFamily f' F' g' G' := ⟨hF', hG', hcore', fun i x hx i' x' hx' he =>
    Prod.ext_iff.1 (hrim (x₁ := (i, x)) hx (x₂ := (i', x')) hx'
      (by rwa [hfix i hx, hfix i' hx'] at he))⟩
  refine ⟨f', F', g', G', hfam, hres, hgenf, hgeng, hc, fun a b => ?_, fun a b hab => ?_,
    fun b => ?_⟩
  · have h := hds (e a) (e b)
    simp only [Equiv.symm_apply_apply] at h
    exact (intersectionNumber_discSphere_eq_of_homotopic o (hF a) (hF' a) (hhf a)
      (isSphereTube_toFun (s (e b))) (fun x => rfl) (hhg b) h.1
      (hc.transverse_discMap (hF' a) b)).symm.trans (h.2.1.trans (by simp))
  · have h := hss (e a) (e b) (e.injective.ne hab)
    exact (intersectionNumber_spheres_eq_of_homotopic o (isSphereTube_toFun (s (e a)))
      (fun x => rfl) (hG' a) (hcore' a) (isSphereTube_toFun (s (e b))) (fun x => rfl) (hhg a)
      (hhg b) h.1 (hgeng.transverse_spheres hab)).symm.trans h.2.1
  · exact (selfIntersectionNumber_sphere_eq_of_homotopic o (isSphereTube_toFun (s (e b)))
      (fun x => rfl) (hG' b) (hcore' b) (hhg b)
      (fun x y hxy he => (s (e b)).doublePoints.2 x (mem_univ _) y (mem_univ _) hxy he)
      fun x y hxy he => hgeng.transverse b x (mem_univ _) b y (mem_univ _)
        (fun h => hxy (Prod.ext_iff.1 h).2) he).symm.trans (hself (e b)).2

end DiscEmbedding
