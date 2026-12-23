/-
A pushoff of one sphere of a family which meets the family simply.
-/
import Canon.Lemmas.DiscEmbedding.Dual.GenericFamily
import Canon.Lemmas.DiscEmbedding.Dual.PairSum
import Canon.Lemmas.Manifold.TubeIntersection.Self

/-!
# Fresh pushoffs

In a family of generic thickened discs and sphere tubes crossing simply, with the counts of
algebraically dual spheres, almost every small pushoff of one sphere is a further sphere crossing
everything simply, with the counts of the sphere.

## Main definitions and results

* `DiscEmbedding.IsFreshSphere`: what is asked of the further sphere.
* `DiscEmbedding.exists_freshPushoff`: a small pushoff is one.
-/

open Set Function Filter Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

open scoped Classical in
/-- A sphere `k` crossing the discs `f` and the spheres `g` transversely and simply, with
transverse double points off all of them, and with the counts of a dual sphere of the disc `c`. -/
structure IsFreshSphere (o : Manifold.Orientation (𝓡∂ 4) M) (f : ι → Plane → M)
    (g : ι → TwoSphere → M) (k : TwoSphere → M) (c : ι) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ k
  /-- It avoids the double points of the discs. -/
  disc_double : ∀ y d, ∀ x ∈ closedBall (0 : Plane) 1, ∀ e, ∀ w ∈ closedBall (0 : Plane) 1,
    f d x = k y → f e w = k y → d = e ∧ x = w
  /-- It avoids the double points of the spheres. -/
  sphere_double : ∀ y b z b' z', g b z = k y → g b' z' = k y → b = b' ∧ z = z'
  /-- It avoids the crossings. -/
  crossing : ∀ y d, ∀ x ∈ closedBall (0 : Plane) 1, ∀ b z, f d x = k y → g b z ≠ k y
  /-- Its double points are off the discs. -/
  double_disc : ∀ y y', y ≠ y' → k y = k y' → ∀ d, ∀ x ∈ closedBall (0 : Plane) 1, f d x ≠ k y
  /-- Its double points are off the spheres. -/
  double_sphere : ∀ y y', y ≠ y' → k y = k y' → ∀ b z, g b z ≠ k y
  /-- It has no triple points. -/
  encard_le : ∀ p, (k ⁻¹' {p}).encard ≤ 2
  /-- It meets the discs inside. -/
  mem_ball : ∀ y d, ∀ x ∈ closedBall (0 : Plane) 1, f d x = k y → x ∈ ball (0 : Plane) 1
  /-- It meets the discs transversely. -/
  disc_sign : ∀ y d, ∀ x ∈ ball (0 : Plane) 1, f d x = k y →
    intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f d) k x y ≠ 0
  /-- It meets the spheres transversely. -/
  sphere_sign : ∀ y b z, g b z = k y →
    intersectionSign (sphereOrientation 2) (sphereOrientation 2) o (g b) k z y ≠ 0
  /-- It meets itself transversely. -/
  double_sign : ∀ y y', y ≠ y' → k y = k y' →
    intersectionSign (sphereOrientation 2) (sphereOrientation 2) o k k y y' ≠ 0
  /-- It meets the discs finitely often. -/
  disc_finite : ∀ d, {p : Plane × TwoSphere | p.1 ∈ closedBall 0 1 ∧ f d p.1 = k p.2}.Finite
  /-- It meets the spheres finitely often. -/
  sphere_finite : ∀ b, {p : TwoSphere × TwoSphere | g b p.1 = k p.2}.Finite
  /-- It has finitely many double points. -/
  double_finite : {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ k p.1 = k p.2}.Finite
  /-- Its counts with the discs are those of a dual sphere. -/
  disc_count : ∀ d, intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
    (f d ∘ OpenPartialHomeomorph.univUnitBall) k = if d = c then 1 else 0
  /-- Its counts with the spheres vanish. -/
  sphere_count : ∀ b,
    intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o (g b) k = 0
  /-- Its count with itself vanishes. -/
  double_count : intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o k k = 0

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- The closed unit disc is covered by the squeezed plane except for its rim. -/
theorem exists_univUnitBall_eq {x : Plane} (hx : x ∈ ball (0 : Plane) 1) :
    ∃ u : Plane, OpenPartialHomeomorph.univUnitBall u = x :=
  let ⟨u, _, hu⟩ := bijOn_univUnitBall.surjOn hx; ⟨u, hu⟩

/-- A thickened disc is smooth on the open disc. -/
theorem contMDiffOn_ball_of_isNormalThickening {φ : Plane → M} {Φ : Plane × Plane → M}
    (h : Manifold.IsNormalThickening φ Φ) :
    ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ φ (ball (0 : Plane) 1) :=
  (isTubeOn_of_isNormalThickening h).contMDiffOn_core.mono ball_subset_closedBall

/-- A thickened disc through the squeeze is smooth. -/
theorem contMDiff_comp_univUnitBall {φ : Plane → M} {Φ : Plane × Plane → M}
    (h : Manifold.IsNormalThickening φ Φ) :
    ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (φ ∘ OpenPartialHomeomorph.univUnitBall) :=
  (contMDiffOn_ball_of_isNormalThickening h).comp_contMDiff
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff
    fun u => bijOn_univUnitBall.mapsTo (mem_univ u)

variable [T2Space M] {f : ι → Plane → M} {F : ι → Plane × Plane → M} {g : ι → TwoSphere → M}
  {G : ι → TwoSphere × Plane → M}

omit [T2Space M] in
/-- The sign of a transverse pair is not zero. -/
private theorem sign_ne_zero {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [FiniteDimensional ℝ EA] {HA : Type*} [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
    [IsManifold IA ∞ A] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [FiniteDimensional ℝ EB] {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
    {o : Manifold.Orientation (𝓡∂ 4) M} {φ : A → M} {ψ : B → M} {a : A} {b : B}
    (hd : finrank ℝ EA + finrank ℝ EB = 4) (he : φ a = ψ b)
    (hs : Surjective (sumDeriv IA IB (𝓡∂ 4) φ ψ a b)) :
    intersectionSign oA oB o φ ψ a b ≠ 0 :=
  (surjective_sumDeriv_iff_intersectionSign_ne_zero oA oB o (hd.trans (by simp)) he).1 hs

open scoped Classical in
/-- **A fresh sphere.**  Some small pushoff of the sphere `c` is one. -/
theorem exists_freshPushoff [Finite ι] (o : Manifold.Orientation (𝓡∂ 4) M)
    (h : IsTubeFamily f F g G) (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hg : IsGenericFamilyOn (𝓡 2) g univ) (hc : HasSimpleCrossings f g)
    (hlam : ∀ a b, intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
      (f a ∘ OpenPartialHomeomorph.univUnitBall) (g b) = if a = b then 1 else 0)
    (hgg : ∀ a b, a ≠ b →
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o (g a) (g b) = 0)
    (hmu : ∀ b, selfIntersectionNumber (sphereOrientation 2) o (g b) = 0) (c : ι) :
    ∃ v : Plane, IsFreshSphere o f g (fun y => G c (y, v)) c := by
  have hcore : ∀ b, (fun y => G b (y, 0)) = g b := fun b => funext (h.core b)
  have heven : Even (finrank ℝ Plane * finrank ℝ Plane) := ⟨2, by simp⟩
  have hgs : ∀ b, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (g b) := fun b => by
    rw [← hcore b]
    exact (h.sphere b).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hgd : ∀ b, HasTransverseDoublePointsOn (𝓡 2) (g b) univ := fun b => by
    refine ⟨fun p => ?_, fun x _ y _ hxy he => hg.transverse b x (mem_univ _) b y (mem_univ _)
      (fun hh => hxy (congrArg Prod.snd hh)) he⟩
    rw [univ_inter]
    refine (encard_le_encard_of_injOn (f := fun y => (b, y))
      (t := {z : ι × TwoSphere | z.2 ∈ (univ : Set TwoSphere) ∧ g z.1 z.2 = p})
      (fun y hy => ⟨mem_univ _, hy⟩)
      fun y _ z _ he => congrArg Prod.snd he).trans (hg.encard_le p)
  let Gc : FramedImmersedSphere M := ⟨G c, (h.sphere c).contMDiff, (h.sphere c).bijective_mfderiv,
    (h.sphere c).mem_interior, by rw [hcore c]; exact hgd c⟩
  have hGc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Plane)) (𝓡∂ 4) ∞ (G c) := fun p =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => (h.sphere c).contMDiff y) ((h.sphere c).bijective_mfderiv p)
  have hGcore : Gc.core = g c := hcore c
  -- the closed set the double points of the pushoff avoid
  set C : Set M := (⋃ d, f d '' closedBall 0 1) ∪ ⋃ b : {b // b ≠ c}, range (g b.1) with hCdef
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun d =>
    ((isCompact_closedBall (0 : Plane) 1).image_of_continuousOn
      (isTubeOn_of_isNormalThickening (h.disc d)).contMDiffOn_core.continuousOn).isClosed).union
    (isClosed_iUnion_of_finite fun b : {b // b ≠ c} =>
      (isCompact_range (hgs b.1).continuous).isClosed)
  have hgC : ∀ x y, x ≠ y → Gc.core x = Gc.core y → Gc.core x ∉ C := by
    intro x y hxy he hmem
    simp only [FramedImmersedSphere.core, FramedImmersedSphere.pushoff, Gc, h.core] at he hmem
    rcases hmem with hmem | hmem
    · obtain ⟨d, z, hz, hzx⟩ := mem_iUnion.1 hmem
      exact hxy (congrArg Prod.snd (hc.sphere_unique ((d, z), (c, x)) ⟨hz, hzx⟩ c y he.symm)).symm
    · obtain ⟨⟨b, hb⟩, z, hz⟩ := mem_iUnion.1 hmem
      rcases eq_or_eq_of_encard_le (hg.encard_le (g c x)) (u := (c, x)) (v := (c, y)) (w := (b, z))
        ⟨mem_univ _, rfl⟩ ⟨mem_univ _, he.symm⟩ ⟨mem_univ _, hz⟩
        (fun hh => hxy (congrArg Prod.snd hh)) with hh | hh <;>
        exact hb (congrArg Prod.fst hh)
  have hself := eventually_pushoff Gc o hC hgC
  -- its double points are off its core
  obtain ⟨U, hU, hdU, hUinj⟩ := exists_nhds_diagonal Gc
  have hoff : ∀ᶠ v in 𝓝 (0 : Plane), ∀ q ∈ (univ : Set TwoSphere) ×ˢ Uᶜ, v ≠ 0 →
      ¬(g c q.1 = G c (q.2.1, v) ∧ G c (q.2.1, v) = G c (q.2.2, v)) := by
    refine (isCompact_univ.prod hU.isClosed_compl.isCompact).eventually_forall_of_forall_eventually
      ?_
    rintro ⟨z, y, y'⟩ ⟨-, hyy⟩
    have hne : y ≠ y' := fun he => hyy (he ▸ hdU y)
    have hcont := (h.sphere c).contMDiff.continuous
    have hgc := (hgs c).continuous
    by_cases he : g c z = G c (y, 0) ∧ G c (y, 0) = G c (y', 0)
    · rw [h.core c, h.core c] at he
      have hz : z = y ∨ z = y' := by
        rcases eq_or_eq_of_encard_le (hg.encard_le (g c y)) (u := (c, y)) (v := (c, y'))
          (w := (c, z)) ⟨mem_univ _, rfl⟩ ⟨mem_univ _, he.2.symm⟩ ⟨mem_univ _, he.1⟩
          (fun hh => hne (congrArg Prod.snd hh)) with hh | hh
        exacts [Or.inl (congrArg Prod.snd hh), Or.inr (congrArg Prod.snd hh)]
      rcases hz with rfl | rfl
      · obtain ⟨W, hW, hWinj⟩ := exists_injOn Gc (z, 0)
        have h1 : ∀ᶠ r : Plane × TwoSphere × TwoSphere × TwoSphere in 𝓝 (0, z, z, y'),
            (r.2.1, (0 : Plane)) ∈ W ∧ (r.2.2.1, r.1) ∈ W :=
          ((continuous_snd.fst.prodMk continuous_const).continuousAt.eventually_mem hW).and
            ((continuous_snd.snd.fst.prodMk continuous_fst).continuousAt.eventually_mem hW)
        exact h1.mono fun r hr hr0 hh => hr0 (congrArg Prod.snd (hWinj hr.1 hr.2
          (show G c (r.2.1, 0) = G c (r.2.2.1, r.1) by rw [h.core c]; exact hh.1))).symm
      · obtain ⟨W, hW, hWinj⟩ := exists_injOn Gc (z, 0)
        have h1 : ∀ᶠ r : Plane × TwoSphere × TwoSphere × TwoSphere in 𝓝 (0, z, y, z),
            (r.2.1, (0 : Plane)) ∈ W ∧ (r.2.2.2, r.1) ∈ W :=
          ((continuous_snd.fst.prodMk continuous_const).continuousAt.eventually_mem hW).and
            ((continuous_snd.snd.snd.prodMk continuous_fst).continuousAt.eventually_mem hW)
        exact h1.mono fun r hr hr0 hh => hr0 (congrArg Prod.snd (hWinj hr.1 hr.2
          (show G c (r.2.1, 0) = G c (r.2.2.2, r.1) by
            rw [h.core c]; exact hh.1.trans hh.2))).symm
    · have hcl : IsClosed {r : Plane × TwoSphere × TwoSphere × TwoSphere |
          g c r.2.1 = G c (r.2.2.1, r.1) ∧ G c (r.2.2.1, r.1) = G c (r.2.2.2, r.1)} :=
        (isClosed_eq (hgc.comp continuous_snd.fst)
          (hcont.comp (continuous_snd.snd.fst.prodMk continuous_fst))).inter
        (isClosed_eq (hcont.comp (continuous_snd.snd.fst.prodMk continuous_fst))
          (hcont.comp (continuous_snd.snd.snd.prodMk continuous_fst)))
      exact mem_of_superset (hcl.isOpen_compl.mem_nhds (x := ((0 : Plane), z, y, y')) he)
        fun r hr _ => hr
  -- the discs
  have hdisc : ∀ d, ∀ᶠ v in 𝓝 (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f d ∘ OpenPartialHomeomorph.univUnitBall)
          (fun y => G c (y, v)) ∧
        intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
            (f d ∘ OpenPartialHomeomorph.univUnitBall) (fun y => G c (y, v)) =
          if d = c then 1 else 0 := by
    intro d
    set e := (OpenPartialHomeomorph.univUnitBall (E := Plane))
    have hfc := (isTubeOn_of_isNormalThickening (h.disc d)).contMDiffOn_core.continuousOn
    set D : Set (Plane × TwoSphere × Plane) := closedBall 0 1 ×ˢ (univ ×ˢ closedBall 0 1)
    have hD : IsCompact D :=
      (isCompact_closedBall _ _).prod (isCompact_univ.prod (isCompact_closedBall _ _))
    set P : Set (Plane × TwoSphere × Plane) := D ∩ {p | f d p.1 = G c (p.2.1, p.2.2)}
    have hP : IsCompact P := by
      have hcont : ContinuousOn (fun p : Plane × TwoSphere × Plane =>
          (f d p.1, G c (p.2.1, p.2.2))) D :=
        (hfc.comp continuousOn_fst fun p hp => hp.1).prodMk
          ((h.sphere c).contMDiff.continuous.comp continuous_snd).continuousOn
      exact hD.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed hD.isClosed isClosed_diagonal) inter_subset_left
    have hPb : Prod.fst '' P ⊆ e.target := by
      rintro _ ⟨p, hp, rfl⟩
      rw [OpenPartialHomeomorph.univUnitBall_target]
      by_contra hnb
      have hs : p.1 ∈ sphere (0 : Plane) 1 := mem_sphere.2
        (le_antisymm (mem_closedBall.1 hp.1.1) (not_lt.1 fun hlt => hnb (mem_ball.2 hlt)))
      have hb := ((h.disc d).mem_boundary_iff p.1 hp.1.1 0).2 hs
      rw [(h.disc d).apply_zero p.1 hp.1.1, hp.2] at hb
      exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4))
        ((h.sphere c).mem_interior _) hb
    obtain ⟨r, hr⟩ := ((hP.image continuous_fst).image_of_continuousOn
      (e.continuousOn_symm.mono hPb)).isBounded.subset_closedBall (0 : Plane)
    have hmem : ∀ v, ‖v‖ ≤ 1 → ∀ u y, f d (e u) = G c (y, v) → ‖u‖ ≤ r := by
      intro v hv u y he
      have hu : e.symm (e u) = u := e.left_inv (mem_univ u)
      rw [← hu]
      exact mem_closedBall_zero_iff.1 (hr ⟨e u, ⟨(e u, y, v), ⟨⟨ball_subset_closedBall
        (bijOn_univUnitBall.mapsTo (mem_univ u)), mem_univ _, mem_closedBall_zero_iff.2 hv⟩,
        he⟩, rfl⟩, rfl⟩)
    have h0 := eventually_intersectionNumber_pushoff_eq (oA := Manifold.Orientation.euclidean 2)
      (oB := sphereOrientation 2) (oN := o) (v₀ := (0 : Plane)) hGc
      (contMDiff_comp_univUnitBall (h.disc d)) (isCompact_closedBall (0 : Plane) (r + 1))
      isCompact_univ
      ((eventually_norm_le (δ := 1) (w := (0 : Plane)) (by simp) fun u hu => hmem u hu).mono
        fun v hv u y he => ⟨mem_closedBall_zero_iff.2 (by linarith [hv u y he]), mem_univ y⟩)
      (fun u y he => ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.2
        (by linarith [hmem 0 (by simp) u y he])), by simp⟩)
      (fun u y he => by
        rw [hcore c]
        rw [comp_apply] at he
        replace he := he.trans (h.core c y)
        have hb := bijOn_univUnitBall.mapsTo (mem_univ u)
        refine (surjective_sumDeriv_iff_intersectionSign_ne_zero
          (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (by simp)
          (show (f d ∘ e) u = g c y from he)).2 ?_
        rw [intersectionSign_comp_univUnitBall
          (mdifferentiableAt_of_isNormalThickening (h.disc d) hb)
          ((hgs c).mdifferentiableAt (by simp))]
        exact sign_ne_zero (by simp) he
          (hc.transverse ((d, e u), (c, y)) ⟨ball_subset_closedBall hb, he⟩))
    exact h0.mono fun v hv => ⟨hv.1, hv.2.trans (by rw [hcore c, hlam])⟩
  -- the spheres
  have hsph : ∀ b, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g b) (fun y => G c (y, v)) ∧
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
          (g b) (fun y => G c (y, v)) = 0 := by
    intro b
    rcases eq_or_ne b c with rfl | hb
    · refine (eventually_intersectionNumber_pushoff_self (oA := sphereOrientation 2) (oN := o) hGc
        (h.core b) isCompact_univ (fun _ _ _ _ => ⟨by simp, by simp⟩)
        (fun x y hxy he => sign_ne_zero (by simp) he ((hgd b).2 x (mem_univ _) y (mem_univ _)
          hxy he)) (.of_forall fun _ _ _ _ => ⟨mem_univ _, mem_univ _⟩)).mono
        fun v hv => ⟨hv.1, hv.2.trans ?_⟩
      have hs := hmu b
      rw [selfIntersectionNumber_eq_finsum_mem] at hs
      have h2 := two_dvd_finsum_intersectionSign_pair (by simp) (sphereOrientation 2) o (g b)
      rw [finsum_mem_offDiag] at h2
      have heq : ∑ᶠ p ∈ {p : TwoSphere × TwoSphere | p.1 ≠ p.2},
          intersectionSign (sphereOrientation 2) (sphereOrientation 2) o (g b) (g b) p.1 p.2 =
          ∑ᶠ p ∈ {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ g b p.1 = g b p.2},
          intersectionSign (sphereOrientation 2) (sphereOrientation 2) o (g b) (g b) p.1 p.2 :=
        finsum_mem_inter_support_eq' _ _ _ fun p hp => ⟨fun h1 => ⟨h1,
          (intersectionSign_ne_zero_iff.1 hp).1⟩, fun h1 => h1.1⟩
      rw [heq] at h2
      obtain ⟨q, hq⟩ := h2
      refine hq.trans ?_
      have h' : (0 : ℤ) = 2 * q / 2 := hs.symm.trans (congrArg (· / 2) hq)
      omega
    · refine nhdsWithin_le_nhds ((eventually_transverse_pushoff Gc o ((hgs b).of_le (by simp))
        fun x y he => ?_).mono fun v hv => ⟨fun z y he => ?_, ?_⟩)
      · rw [hGcore] at he ⊢
        exact hg.transverse c x (mem_univ _) b y (mem_univ _)
          (fun hh => hb (congrArg Prod.fst hh).symm) he
      · rw [sumDeriv_swap]
        exact (hv.1 y z he.symm).comp (LinearEquiv.prodComm ℝ Plane Plane).surjective
      · rw [intersectionNumber_swap (sphereOrientation 2) (sphereOrientation 2) o
          (fun y => G c (y, v)) (g b), heven.neg_one_pow, one_mul]
        refine hv.2.trans ?_
        rw [hGcore]
        exact hgg c b hb.symm
  -- the finitely many points to avoid
  set T : Set M := ((fun p : (ι × Plane) × (ι × Plane) => f p.1.1 p.1.2) ''
      {p | p.1.2 ∈ closedBall 0 1 ∧ p.2.2 ∈ closedBall 0 1 ∧ p.1 ≠ p.2 ∧
        f p.1.1 p.1.2 = f p.2.1 p.2.2}) ∪
    ((fun p : (ι × TwoSphere) × (ι × TwoSphere) => G p.1.1 (p.1.2, 0)) ''
      {p | p.1 ≠ p.2 ∧ G p.1.1 (p.1.2, 0) = G p.2.1 (p.2.2, 0)}) ∪
    ((fun p : (ι × Plane) × (ι × TwoSphere) => f p.1.1 p.1.2) '' crossings f g)
  have hT : T.Countable := by
    have hrim : InjOn (fun z : ι × Plane => f z.1 z.2) {z | z.2 ∈ sphere 0 1} :=
      fun z hz w hw he => Prod.ext_iff.2 (h.rim z.1 z.2 hz w.1 w.2 hw he)
    have hgen : IsGenericFamilyOn (𝓡 2) (fun j x => G j (x, 0)) univ := by
      rw [funext hcore]
      exact hg
    exact ((((finite_doublePairs_disc h.disc hrim hf).image _).union
      ((finite_doublePairs_sphere h.sphere hgen).image _)).union (hc.finite.image _)).countable
  have hall : ∀ᶠ v in 𝓝[≠] (0 : Plane), (v ≠ 0) ∧
      (HasTransverseDoublePointsOn (𝓡 2) (Gc.pushoff v) univ ∧
        {p : TwoSphere × TwoSphere | p.1 ≠ p.2 ∧ Gc.pushoff v p.1 = Gc.pushoff v p.2}.Finite ∧
        selfIntersectionNumber (sphereOrientation 2) o (Gc.pushoff v) =
          selfIntersectionNumber (sphereOrientation 2) o Gc.core ∧
        ∀ x y, x ≠ y → Gc.pushoff v x = Gc.pushoff v y → Gc.pushoff v x ∉ C) ∧
      (∀ p ∈ U, Gc.pushoff v p.1 = Gc.pushoff v p.2 → p.1 = p.2) ∧
      (∀ q ∈ (univ : Set TwoSphere) ×ˢ Uᶜ, v ≠ 0 →
        ¬(g c q.1 = G c (q.2.1, v) ∧ G c (q.2.1, v) = G c (q.2.2, v))) ∧
      (∀ d, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f d ∘ OpenPartialHomeomorph.univUnitBall)
          (fun y => G c (y, v)) ∧
        intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
            (f d ∘ OpenPartialHomeomorph.univUnitBall) (fun y => G c (y, v)) =
          if d = c then 1 else 0) ∧
      ∀ b, Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g b) (fun y => G c (y, v)) ∧
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
          (g b) (fun y => G c (y, v)) = 0 :=
    eventually_mem_nhdsWithin.and ((hself.filter_mono nhdsWithin_le_nhds).and
      ((hUinj.filter_mono nhdsWithin_le_nhds).and ((hoff.filter_mono nhdsWithin_le_nhds).and
        (((eventually_all.2 hdisc).filter_mono nhdsWithin_le_nhds).and
          (eventually_all.2 hsph)))))
  obtain ⟨v, ⟨hv0, ⟨hkd, hkfin, hkmu, hkC⟩, hkU, hkoff, hkf, hkg⟩, hvT⟩ :=
    exists_notMem_of_eventually hall (countable_setOf_pushoff_mem Gc hT)
  refine ⟨v, ?_⟩
  have havoid : ∀ y, G c (y, v) ∉ T := fun y hy => hvT ⟨y, hy⟩
  have hks : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ fun y => G c (y, v) :=
    (h.sphere c).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hball : ∀ y d, ∀ x ∈ closedBall (0 : Plane) 1, f d x = G c (y, v) →
      x ∈ ball (0 : Plane) 1 := fun y d x hx he => by
    by_contra hnb
    have hs : x ∈ sphere (0 : Plane) 1 := mem_sphere.2
      (le_antisymm (mem_closedBall.1 hx) (not_lt.1 fun hlt => hnb (mem_ball.2 hlt)))
    have hb := ((h.disc d).mem_boundary_iff x hx 0).2 hs
    rw [(h.disc d).apply_zero x hx, he] at hb
    exact disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4))
      ((h.sphere c).mem_interior _) hb
  refine
    { contMDiff := hks
      disc_double := fun y d x hx e w hw he he' => ?_
      sphere_double := fun y b z b' z' he he' => ?_
      crossing := fun y d x hx b z he he' => havoid y (Or.inr
        ⟨((d, x), (b, z)), ⟨hx, he.trans he'.symm⟩, he⟩)
      double_disc := fun y y' hne he d x hx hfx => hkC y y' hne he
        (Or.inl (mem_iUnion.2 ⟨d, x, hx, hfx⟩))
      double_sphere := fun y y' hne he b z hgz => ?_
      encard_le := fun p => (le_of_eq (congrArg encard (univ_inter _).symm)).trans (hkd.1 p)
      mem_ball := hball
      disc_sign := fun y d x hx he => ?_
      sphere_sign := fun y b z he => sign_ne_zero (by simp) he ((hkg b).1 z y he)
      double_sign := fun y y' hne he => sign_ne_zero (by simp) he
        (hkd.2 y (mem_univ _) y' (mem_univ _) hne he)
      disc_finite := fun d => ?_
      sphere_finite := fun b => Transverse.finite_setOf_eq ((hgs b).of_le (by simp))
        (hks.of_le (by simp)) (hkg b).1 (by simp)
      double_finite := hkfin
      disc_count := fun d => (hkf d).2
      sphere_count := fun b => (hkg b).2
      double_count := ?_ }
  · by_contra hne
    exact havoid y (Or.inl (Or.inl ⟨((d, x), (e, w)), ⟨hx, hw, fun hh => hne
      (Prod.ext_iff.1 hh), he.trans he'.symm⟩, he⟩))
  · by_contra hne
    exact havoid y (Or.inl (Or.inr ⟨((b, z), (b', z')), ⟨fun hh => hne (Prod.ext_iff.1 hh), by
      simp only [h.core]; exact he.trans he'.symm⟩, by simp only [h.core]; exact he⟩))
  · rcases eq_or_ne b c with rfl | hb
    · exact hkoff (z, y, y') ⟨mem_univ _, fun hU' => hne (hkU (y, y') hU' he)⟩ hv0 ⟨hgz, he⟩
    · exact hkC y y' hne he (Or.inr (mem_iUnion.2 ⟨⟨b, hb⟩, z, hgz⟩))
  · obtain ⟨u, rfl⟩ := exists_univUnitBall_eq hx
    rw [← intersectionSign_comp_univUnitBall
      (mdifferentiableAt_of_isNormalThickening (h.disc d) hx) (hks.mdifferentiableAt (by simp))]
    exact sign_ne_zero (by simp) he ((hkf d).1 u y he)
  · set e := (OpenPartialHomeomorph.univUnitBall (E := Plane))
    set S : Set (Plane × TwoSphere) := {p | p.1 ∈ closedBall 0 1 ∧ f d p.1 = G c (p.2, v)}
    have hS : IsCompact S := by
      have hcont : ContinuousOn (fun p : Plane × TwoSphere => (f d p.1, G c (p.2, v)))
          (closedBall 0 1 ×ˢ univ) :=
        ((isTubeOn_of_isNormalThickening (h.disc d)).contMDiffOn_core.continuousOn.comp
          continuousOn_fst fun p hp => hp.1).prodMk
            (hks.continuous.comp continuous_snd).continuousOn
      have hcl := hcont.preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_univ) isClosed_diagonal
      refine ((isCompact_closedBall _ _).prod isCompact_univ).of_isClosed_subset ?_
        fun p hp => ⟨hp.1, mem_univ _⟩
      convert hcl using 1
      ext p
      simp [S]
    have hsub : Prod.fst '' S ⊆ e.target := by
      rintro _ ⟨p, hp, rfl⟩
      rw [OpenPartialHomeomorph.univUnitBall_target]
      exact hball p.2 d p.1 hp.1 hp.2
    have hL := ((hS.image continuous_fst).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).prod (isCompact_univ (X := TwoSphere))
    refine ((Transverse.finite_inter_of_isCompact
      ((contMDiff_comp_univUnitBall (h.disc d)).of_le (by simp)) (hks.of_le (by simp)) (hkf d).1
      (by simp) hL).image fun p => (e p.1, p.2)).subset fun p hp => ⟨(e.symm p.1, p.2), ?_, ?_⟩
    · refine ⟨⟨⟨p.1, ⟨p, hp, rfl⟩, rfl⟩, mem_univ _⟩, ?_⟩
      show f d (e (e.symm p.1)) = G c (p.2, v)
      rw [e.right_inv (hsub ⟨p, hp, rfl⟩)]
      exact hp.2
    · exact Prod.ext (e.right_inv (hsub ⟨p, hp, rfl⟩)) rfl
  · rw [intersectionNumber_self (by simp), show selfIntersectionNumber (sphereOrientation 2) o
      (fun y => G c (y, v)) = 0 from hkmu.trans (hGcore ▸ hmu c), mul_zero]

end DiscEmbedding
