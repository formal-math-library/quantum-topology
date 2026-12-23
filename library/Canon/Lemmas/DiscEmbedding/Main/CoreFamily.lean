/-
The double points of a family of collared discs shrunk into the interior.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.DiscEmbedding.Main.FirstStageInput
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SelfIntersection

/-!
# The core family of collared discs

A generic family of discs with normal thickenings is shrunk by its collars into the interior.  All
double points of the discs lie inside the inner edges of the collars, so the shrunk cores have the
same double points: they cross transversely inside the discs, without triple points, and the signed
count of the crossings of two of them is read off the open discs parametrised by the plane.  So it
vanishes if the intersection numbers and self-intersection numbers of those do.

## Main results

* `DiscEmbedding.norm_lt_one_of_mem_coincidences`, `DiscEmbedding.surjective_of_mem_coincidences`,
  `DiscEmbedding.eq_of_mem_coincidences`: the shape of the double points.
* `DiscEmbedding.finsum_coreSign_eq_zero`: their balance.
-/

open Set Metric Function Filter Module Manifold OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open Plumbing

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1

/-- The shrunk disc in the parameter of the open disc by the plane. -/
def planeParam (δ : ℝ) (x : ℂ) : P₂ := univUnitBall.symm (shrinkDisc δ x)

variable {δ : ℝ}

/-- The shrunk disc is inside the unit disc. -/
theorem shrinkDisc_mem_ball (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℂ) :
    shrinkDisc δ x ∈ ball (0 : P₂) 1 :=
  mem_ball_zero_iff.2 ((norm_shrinkDisc_lt hδ1 x).trans (by linarith))

/-- The parameter of the shrunk point. -/
theorem univUnitBall_planeParam (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℂ) :
    univUnitBall (planeParam δ x) = shrinkDisc δ x :=
  univUnitBall.right_inv (by rw [univUnitBall_target]; exact shrinkDisc_mem_ball hδ hδ1 x)

/-- The shrinking is smooth. -/
theorem contDiff_shrinkDisc (δ : ℝ) : ContDiff ℝ ∞ (shrinkDisc δ) :=
  (contDiff_univUnitBall.comp (toPlane.toContinuousLinearEquiv.contDiff.const_smul _)).const_smul _

/-- The parameter is smooth. -/
theorem contDiff_planeParam (hδ : 0 < δ) (hδ1 : δ < 1) : ContDiff ℝ ∞ (planeParam δ) :=
  contDiffOn_univUnitBall_symm.comp_contDiff (contDiff_shrinkDisc δ) (shrinkDisc_mem_ball hδ hδ1)

/-- The differential of the shrinking is bijective. -/
theorem bijective_fderiv_shrinkDisc (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℂ) :
    Bijective (fderiv ℝ (shrinkDisc δ) x) := by
  set g : P₂ → P₂ := fun v => (1 - δ / 4) • univUnitBall (rimFactor δ • v)
  have hgd : DifferentiableAt ℝ g (toPlane x) :=
    (((contDiff_univUnitBall (n := 1)).comp ((contDiff_id (E := P₂)).const_smul _)).const_smul
      _).differentiable one_ne_zero _
  rw [show fderiv ℝ (shrinkDisc δ) x = _ from
    (hgd.hasFDerivAt.comp x toPlane.toContinuousLinearEquiv.hasFDerivAt).fderiv]
  exact (bijective_fderiv_smul_univUnitBall (by linarith) (rimFactor_pos hδ hδ1).ne' _).comp
    toPlane.bijective

/-- The differential of the parameter is bijective. -/
theorem bijective_fderiv_planeParam (hδ : 0 < δ) (hδ1 : δ < 1) (x : ℂ) :
    Bijective (fderiv ℝ (planeParam δ) x) := by
  have he : fderiv ℝ (shrinkDisc δ) x =
      (fderiv ℝ (univUnitBall (E := P₂)) (planeParam δ x)).comp (fderiv ℝ (planeParam δ) x) := by
    rw [← fderiv_comp x ((contDiff_univUnitBall (n := 1)).differentiable one_ne_zero _)
      ((contDiff_planeParam hδ hδ1).differentiable (by simp) x)]
    exact congrArg (fderiv ℝ · x) (funext (univUnitBall_planeParam hδ hδ1)).symm
  have hinj : Injective (fderiv ℝ (planeParam δ) x) := fun a b hab =>
    (bijective_fderiv_shrinkDisc hδ hδ1 x).1
      (by simp only [he, ContinuousLinearMap.comp_apply, hab])
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (planeParam δ) x : ℂ →ₗ[ℝ] P₂))
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- The parameter is one to one. -/
theorem injective_planeParam (hδ : 0 < δ) (hδ1 : δ < 1) : Injective (planeParam δ) := fun x y h =>
  injective_shrinkDisc hδ hδ1 (by
    rw [← univUnitBall_planeParam hδ hδ1 x, h, univUnitBall_planeParam hδ hδ1 y])

/-- The shrunk unit disc fills the disc of radius `1 - δ / 2`. -/
theorem exists_shrinkDisc_eq (hδ : 0 < δ) (hδ1 : δ < 1) {w : P₂} (hw : ‖w‖ < 1 - δ / 2) :
    ∃ x : ℂ, ‖x‖ ≤ 1 ∧ shrinkDisc δ x = w := by
  have hc := rimFactor_pos hδ hδ1
  have ha : 0 < 1 - δ / 4 := by linarith
  set w' : P₂ := (1 - δ / 4)⁻¹ • w
  have hw' : w' ∈ (univUnitBall (E := P₂)).target := by
    rw [univUnitBall_target, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
      inv_mul_lt_one₀ ha]
    linarith
  set x : ℂ := toPlane.symm ((rimFactor δ)⁻¹ • univUnitBall.symm w')
  have hsx : shrinkDisc δ x = w := by
    simp only [shrinkDisc, x, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hc.ne',
      univUnitBall.right_inv hw', w', smul_inv_smul₀ ha.ne']
  refine ⟨x, not_lt.1 fun h1 => ?_, hsx⟩
  have key : ∀ z : ℂ, ‖shrinkDisc δ z‖ =
      (1 - δ / 4) * (rimFactor δ * ‖z‖ / √(1 + (rimFactor δ * ‖z‖) ^ 2)) := fun z => by
    rw [shrinkDisc_eq, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by positivity)]
    ring
  have h2 : ‖shrinkDisc δ (1 : ℂ)‖ = 1 - δ / 2 := by
    rw [shrinkDisc_of_norm_eq_one hδ hδ1 (by simp), norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by linarith)]
    simp
  rw [← hsx, ← h2, key, key, norm_one, mul_one] at hw
  refine hw.not_ge (mul_le_mul_of_nonneg_left ?_ ha.le)
  set c := rimFactor δ
  have ht : c ≤ c * ‖x‖ := le_mul_of_one_le_right hc.le h1.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow _ (√_), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [pow_le_pow_left₀ hc.le ht 2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} {f : ι → P₂ → M} {F : ι → P₂ × P₂ → M}
  {h : ι → ℂ × ℂ → M}

/-- A point of a thin collar of a disc is no double point. -/
theorem IsCollared.eq_of_disc_eq (hC : IsCollared F δ)
    (hF : ∀ i, IsNormalThickening (f i) (F i)) {i j : ι} {u v : P₂} (hu : 1 - δ ≤ ‖u‖)
    (hu1 : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (he : f i u = f j v) : i = j ∧ u = v := by
  rw [← (hF i).apply_zero u (mem_closedBall_zero_iff.2 hu1),
    ← (hF j).apply_zero v (mem_closedBall_zero_iff.2 hv)] at he
  obtain ⟨h1, h2⟩ := hC.eq_of_apply_eq i j (u, 0) ⟨hu, hu1, by simp [hC.pos.le]⟩ (v, 0) hv
    (by simp [hC.pos.le]) he
  exact ⟨h1, congrArg Prod.fst h2⟩

/-- The cores are the discs after the shrinking. -/
theorem core_eq (hC : IsCollared F δ) (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) (i : ι) :
    (fun x => h i (x, 0)) = f i ∘ shrinkDisc δ :=
  funext fun x => by
    rw [hcore i x, shrunkDisc, comp_apply, shrinkMap, map_zero]
    exact (hF i).apply_zero _ (ball_subset_closedBall (shrinkDisc_mem_ball hC.pos hC.lt_one x))

/-- A pair of the cores is a pair of the discs. -/
theorem of_mem_coincidences (hC : IsCollared F δ) (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) {z : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ coincidences h) :
    f z.1.1 (shrinkDisc δ z.1.2) = f z.2.1 (shrinkDisc δ z.2.2) ∧
      (z.1.1, shrinkDisc δ z.1.2) ≠ (z.2.1, shrinkDisc δ z.2.2) := by
  refine ⟨?_, fun he => hz.1 ?_⟩
  · have h1 := congrFun (core_eq hC hF hcore z.1.1) z.1.2
    have h2 := congrFun (core_eq hC hF hcore z.2.1) z.2.2
    exact h1.symm.trans (hz.2.2.2.trans h2)
  · exact Prod.ext (congrArg Prod.fst he :)
      (injective_shrinkDisc hC.pos hC.lt_one (congrArg Prod.snd he :))

/-- **Double points are inside the discs.** -/
theorem norm_lt_one_of_mem_coincidences (hC : IsCollared F δ)
    (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) {z : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ coincidences h) : ‖z.1.2‖ < 1 := by
  refine hz.2.1.lt_of_ne fun h1 => (of_mem_coincidences hC hF hcore hz).2 ?_
  have hn : ‖shrinkDisc δ z.1.2‖ = 1 - δ / 2 := by
    rw [shrinkDisc_of_norm_eq_one hC.pos hC.lt_one h1, norm_smul, LinearIsometryEquiv.norm_map,
      h1, mul_one, Real.norm_of_nonneg (by linarith [hC.lt_one])]
  obtain ⟨hij, hxy⟩ := hC.eq_of_disc_eq hF (by linarith [hC.pos]) (by linarith [hC.pos])
    (mem_ball_zero_iff.1 (shrinkDisc_mem_ball hC.pos hC.lt_one z.2.2)).le
    (of_mem_coincidences hC hF hcore hz).1
  exact Prod.ext hij hxy

/-- **Double points are transverse.** -/
theorem surjective_of_mem_coincidences (hC : IsCollared F δ)
    (hF : ∀ i, IsNormalThickening (f i) (F i)) (hgen : IsGenericFamilyOn (𝓡 2) f D₂)
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) {z : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ coincidences h) :
    Surjective (sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (𝓡∂ 4)
      (fun x => h z.1.1 (x, 0)) (fun x => h z.2.1 (x, 0)) z.1.2 z.2.2) := by
  obtain ⟨he, hne⟩ := of_mem_coincidences hC hF hcore hz
  have hb := shrinkDisc_mem_ball hC.pos hC.lt_one
  have hs := hgen.transverse _ _ (ball_subset_closedBall (hb z.1.2)) _ _
    (ball_subset_closedBall (hb z.2.2)) hne he
  rw [core_eq hC hF hcore, core_eq hC hF hcore]
  have hd : ∀ (i : ι) (x u : ℂ), (show EuclideanSpace ℝ (Fin 4) from
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (f i ∘ shrinkDisc δ) x u) =
        mfderiv (𝓡 2) (𝓡∂ 4) (f i) (shrinkDisc δ x) (fderiv ℝ (shrinkDisc δ) x u) := fun i x u => by
    rw [mfderiv_comp x (mdifferentiableAt_of_isNormalThickening (hF i) (hb x))
      ((contDiff_shrinkDisc δ).differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  intro y
  obtain ⟨⟨a, b⟩, hab⟩ := hs y
  obtain ⟨a', ha⟩ := (bijective_fderiv_shrinkDisc hC.pos hC.lt_one z.1.2).2 a
  obtain ⟨b', hb'⟩ := (bijective_fderiv_shrinkDisc hC.pos hC.lt_one z.2.2).2 b
  refine ⟨(a', b'), ?_⟩
  rw [← hab, sumDeriv_apply, sumDeriv_apply]
  exact congrArg₂ (fun p q : EuclideanSpace ℝ (Fin 4) => p + q)
    ((hd _ _ _).trans (by rw [ha])) ((hd _ _ _).trans (by rw [hb']))

/-- **There are no triple points.** -/
theorem eq_of_mem_coincidences (hC : IsCollared F δ) (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hgen : IsGenericFamilyOn (𝓡 2) f D₂)
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) {z z' : (ι × ℂ) × (ι × ℂ)}
    (hz : z ∈ coincidences h) (hz' : z' ∈ coincidences h) (he : z.1 = z'.1) : z.2 = z'.2 := by
  obtain ⟨h1, hne⟩ := of_mem_coincidences hC hF hcore hz
  obtain ⟨h2, hne'⟩ := of_mem_coincidences hC hF hcore hz'
  rw [← he] at h2 hne'
  have hb : ∀ q : ι × ℂ, (q.1, shrinkDisc δ q.2).2 ∈ D₂ := fun q =>
    ball_subset_closedBall (shrinkDisc_mem_ball hC.pos hC.lt_one q.2)
  rcases eq_or_eq_of_encard_le (hgen.encard_le _) (u := (z.1.1, shrinkDisc δ z.1.2))
    (v := (z.2.1, shrinkDisc δ z.2.2)) (w := (z'.2.1, shrinkDisc δ z'.2.2))
    ⟨hb z.1, rfl⟩ ⟨hb z.2, h1.symm⟩ ⟨hb z'.2, h2.symm⟩ hne with h3 | h3
  · exact absurd h3.symm hne'
  · exact Prod.ext (congrArg Prod.fst h3 :).symm
      (injective_shrinkDisc hC.pos hC.lt_one (congrArg Prod.snd h3 :).symm)

/-- The sign of a pair of cores, read in the planes. -/
theorem coreSign_eq_intersectionSign (hC : IsCollared F δ)
    (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (z : (ι × ℂ) × (ι × ℂ)) :
    coreSign o oc h z = intersectionSign (Orientation.euclidean 2) (Orientation.euclidean 2) o
      (f z.1.1 ∘ univUnitBall) (f z.2.1 ∘ univUnitBall) (planeParam δ z.1.2)
        (planeParam δ z.2.2) := by
  have hcore' : ∀ i, (fun x => h i (x, 0)) = (f i ∘ univUnitBall) ∘ planeParam δ := fun i => by
    rw [core_eq hC hF hcore]
    exact funext fun x => congrArg (f i) (univUnitBall_planeParam hC.pos hC.lt_one x).symm
  have hd : ∀ i (q : P₂), MDifferentiableAt (𝓡 2) (𝓡∂ 4) (f i ∘ univUnitBall) q := fun i q =>
    (mdifferentiableAt_of_isNormalThickening (hF i) (w := univUnitBall q)
      (univUnitBall_target (E := P₂) ▸ univUnitBall.map_source (mem_univ q))).comp q
        ((contDiff_univUnitBall (n := 1)).differentiable one_ne_zero q).mdifferentiableAt
  have hp : ∀ x : ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (planeParam δ) x := fun x =>
    ((contDiff_planeParam hC.pos hC.lt_one).differentiable (by simp) x).mdifferentiableAt
  have hloc : ∀ x ∈ (univ : Set ℂ), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeParam δ) x :=
    fun x _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => (contDiff_planeParam hC.pos hC.lt_one).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_planeParam hC.pos hC.lt_one x)
  rw [coreSign, hcore', hcore']
  rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel 𝓘(ℝ, ℂ) oc)
    (Orientation.euclidean 2) (by simp : (1 : WithTop ℕ∞) ≤ ∞) isPreconnected_univ hloc with
    hs | hs
  · exact intersectionSign_comp o (hs _ (mem_univ _)) (hs _ (mem_univ _)) (hp _) (hp _) (hd _ _)
      (hd _ _)
  · rw [intersectionSign_comp o (hs _ (mem_univ _)) (hs _ (mem_univ _)) (hp _) (hp _) (hd _ _)
      (hd _ _), intersectionSign_neg_left, intersectionSign_neg_right, neg_neg]

/-- The crossings of two shrunk cores with a property of their parameters are the crossings of
the open discs in the planes with that property. -/
theorem finsum_coreSign_eq (hC : IsCollared F δ) (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))) (i k : ι) (Q : P₂ × P₂ → Prop) :
    ∑ᶠ z ∈ {z | z ∈ coincidences h ∧ z.1.1 = i ∧ z.2.1 = k ∧
        Q (planeParam δ z.1.2, planeParam δ z.2.2)}, coreSign o oc h z =
      ∑ᶠ p ∈ {p : P₂ × P₂ |
          (i, p.1) ≠ (k, p.2) ∧ f i (univUnitBall p.1) = f k (univUnitBall p.2) ∧ Q p},
        intersectionSign (Orientation.euclidean 2) (Orientation.euclidean 2) o
          (f i ∘ univUnitBall) (f k ∘ univUnitBall) p.1 p.2 := by
  set G : P₂ × P₂ → ℤ := fun p => intersectionSign (Orientation.euclidean 2)
    (Orientation.euclidean 2) o (f i ∘ univUnitBall) (f k ∘ univUnitBall) p.1 p.2
  set T : Set (P₂ × P₂) :=
    {p | (i, p.1) ≠ (k, p.2) ∧ f i (univUnitBall p.1) = f k (univUnitBall p.2) ∧ Q p}
  have hmem : ∀ q : P₂, univUnitBall q ∈ ball (0 : P₂) 1 := fun q =>
    univUnitBall_target (E := P₂) ▸ univUnitBall.map_source (mem_univ q)
  have hin : ∀ p ∈ T, ‖univUnitBall p.1‖ < 1 - δ / 2 ∧ ‖univUnitBall p.2‖ < 1 - δ / 2 := by
    intro p ⟨hne, he, _⟩
    constructor <;> by_contra hlt <;> push Not at hlt
    · obtain ⟨h1, h2⟩ := hC.eq_of_disc_eq hF (by linarith [hC.pos])
        (mem_ball_zero_iff.1 (hmem p.1)).le (mem_ball_zero_iff.1 (hmem p.2)).le he
      exact hne (Prod.ext h1 (univUnitBall.injOn (mem_univ _) (mem_univ _) h2))
    · obtain ⟨h1, h2⟩ := hC.eq_of_disc_eq hF (by linarith [hC.pos])
        (mem_ball_zero_iff.1 (hmem p.2)).le (mem_ball_zero_iff.1 (hmem p.1)).le he.symm
      exact hne (Prod.ext h1.symm (univUnitBall.injOn (mem_univ _) (mem_univ _) h2).symm)
  have hbij : BijOn (fun z : (ι × ℂ) × (ι × ℂ) => (planeParam δ z.1.2, planeParam δ z.2.2))
      {z | z ∈ coincidences h ∧ z.1.1 = i ∧ z.2.1 = k ∧
        Q (planeParam δ z.1.2, planeParam δ z.2.2)} T := by
    refine ⟨?_, ?_, ?_⟩
    · rintro z ⟨hz, rfl, rfl, hQ⟩
      obtain ⟨he, hne⟩ := of_mem_coincidences hC hF hcore hz
      simp only [T, mem_ofPred_eq, univUnitBall_planeParam hC.pos hC.lt_one]
      refine ⟨fun h' => hne (Prod.ext (congrArg Prod.fst h' :) ?_), he, hQ⟩
      simpa only [univUnitBall_planeParam hC.pos hC.lt_one] using
        congrArg (fun q : ι × P₂ => univUnitBall q.2) h'
    · intro z hz z' hz' he
      exact Prod.ext
        (Prod.ext (hz.2.1.trans hz'.2.1.symm)
          (injective_planeParam hC.pos hC.lt_one (congrArg Prod.fst he :)))
        (Prod.ext (hz.2.2.1.trans hz'.2.2.1.symm)
          (injective_planeParam hC.pos hC.lt_one (congrArg Prod.snd he :)))
    · rintro p hp
      obtain ⟨hne, he, hQ⟩ := hp
      obtain ⟨x, hx, hxe⟩ := exists_shrinkDisc_eq hC.pos hC.lt_one (hin p ⟨hne, he, hQ⟩).1
      obtain ⟨y, hy, hye⟩ := exists_shrinkDisc_eq hC.pos hC.lt_one (hin p ⟨hne, he, hQ⟩).2
      have hpx : planeParam δ x = p.1 := by
        rw [planeParam, hxe, univUnitBall.left_inv (mem_univ _)]
      have hpy : planeParam δ y = p.2 := by
        rw [planeParam, hye, univUnitBall.left_inv (mem_univ _)]
      refine ⟨((i, x), (k, y)), ⟨⟨fun h' => hne ?_, hx, hy, ?_⟩, rfl, rfl,
        by rwa [hpx, hpy]⟩, Prod.ext hpx hpy⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        rw [← hpx, ← hpy]
      · have h1 := congrFun (core_eq hC hF hcore i) x
        have h2 := congrFun (core_eq hC hF hcore k) y
        simp only [comp_apply, hxe, hye] at h1 h2
        exact h1.trans (he.trans h2.symm)
  exact finsum_mem_eq_of_bijOn (g := G) _ hbij fun z hz => by
    rw [coreSign_eq_intersectionSign hC hF hcore, hz.2.1, hz.2.2.1]

/-- A sum over a set outside of which the summand vanishes, off the diagonal or not. -/
theorem finsum_mem_eq_finsum_of_forall {α : Type*} {T : Set α} {G G' : α → ℤ}
    (h1 : ∀ p ∈ T, G' p = G p) (h0 : ∀ p ∉ T, G' p = 0) : ∑ᶠ p ∈ T, G p = ∑ᶠ p, G' p := by
  classical
  refine finsum_congr fun p => ?_
  rw [finsum_eq_if]
  split_ifs with hT
  · exact (h1 p hT).symm
  · exact (h0 p hT).symm

/-- **The crossings balance** when the intersection numbers and the self-intersection numbers of
the open discs vanish. -/
theorem finsum_coreSign_eq_zero (hC : IsCollared F δ) (hF : ∀ i, IsNormalThickening (f i) (F i))
    (hcore : ∀ i x, h i (x, 0) = shrunkDisc (F i) δ (x, 0)) (o : Manifold.Orientation (𝓡∂ 4) M)
    (oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)))
    (hlam : ∀ a c, a ≠ c → intersectionNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o
      (f a ∘ univUnitBall) (f c ∘ univUnitBall) = 0)
    (hmu : ∀ a, selfIntersectionNumber (Orientation.euclidean 2) o (f a ∘ univUnitBall) = 0)
    (i k : ι) :
    ∑ᶠ z ∈ {z | z ∈ coincidences h ∧ z.1.1 = i ∧ z.2.1 = k}, coreSign o oc h z = 0 := by
  classical
  have hall := finsum_coreSign_eq hC hF hcore o oc i k fun _ => True
  simp only [and_true] at hall
  rw [hall]
  by_cases hik : i = k
  · subst hik
    have h2 := two_dvd_finsum_intersectionSign_pair (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      (Orientation.euclidean 2) o (f i ∘ univUnitBall)
    have h0 := hmu i
    rw [selfIntersectionNumber] at h0
    refine (finsum_mem_eq_finsum_of_forall (G' := fun p : P₂ × P₂ => if p.1 = p.2 then 0 else
      intersectionSign (Orientation.euclidean 2) (Orientation.euclidean 2) o
        (f i ∘ univUnitBall) (f i ∘ univUnitBall) p.1 p.2) ?_ ?_).trans ?_
    · exact fun p hp => if_neg fun e : p.1 = p.2 => hp.1 (congrArg (Prod.mk i) e)
    · intro p hp
      by_cases e : p.1 = p.2
      · exact if_pos e
      · exact (if_neg e).trans (intersectionSign_of_ne (f := f i ∘ univUnitBall)
          (g := f i ∘ univUnitBall) (a := p.1) (b := p.2)
          fun e' => hp ⟨fun h' => e (congrArg Prod.snd h' :), e'⟩)
    · have key : ∀ S : ℤ, 2 ∣ S → S / 2 = 0 → S = 0 := fun S hd h => by omega
      refine key _ ?_ ?_
      · convert h2
      · convert h0
  · refine (finsum_mem_eq_finsum_of_forall (fun p _ => rfl) fun p hp => ?_).trans (hlam i k hik)
    exact intersectionSign_of_ne (f := f i ∘ univUnitBall) (g := f k ∘ univUnitBall) (a := p.1)
      (b := p.2) fun e' => hp ⟨fun h' => hik (congrArg Prod.fst h' :), e'⟩

end DiscEmbedding
