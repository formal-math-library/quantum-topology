/-
Tests for the multilinear maps of skeins given by disjoint embeddings.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Homfly.AnnulusSkein
import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.Annulus.CoreCircle
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.Homfly.EmptinessForm
import Canon.Lemmas.Homfly.PlaneValue.ClosedBraid
import Canon.Lemmas.Homfly.Satellite.TorusTubeValue
import Canon.Lemmas.Homfly.TorusPlethysm.SatelliteDescent
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Tests for the maps of skeins given by embeddings

The identity gives the identity, the empty family gives the empty diagram, the value on links is
the union of the images with all scalars taken out, and it is not zero. No argument is lost: a
circle in the second place shows next to an empty link in the first, two circles in the two halves
of the annulus differ from one, and each argument is carried by its own map.  With a fixed diagram
over a disjoint piece in the second place the map is a wiring without arcs.  Maps compose, so
`(K * T) * Q = K * (T * Q)`; along the tubes of the torus knots the core goes to the cable diagrams
`T_m^n` with their torus framing, and the tube of `τ = F_1^1` adds a full twist.  A satellite of
`T(m, n)` multiplies the number of strands by `m`, and the closures of the idempotents of the Hecke
algebras are eigenvectors of `τ`.
-/

namespace Homfly.SkeinPushMapSanity

noncomputable section

open Set Manifold

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

lemma isEmbeddingFamily_id (F : Set ℂ) : IsEmbeddingFamily (fun _ => F) F ![id] := by
  refine ⟨fun i => ?_, fun i p _ => ?_, fun i j p _ q _ e => ?_, fun i => ?_⟩
  · fin_cases i
    exact contDiffOn_id
  · fin_cases i
    exact Manifold.Orientation.preservesAt_id _ _
  · fin_cases i
    fin_cases j
    exact ⟨rfl, e⟩
  · fin_cases i
    exact mapsTo_id _

/-- The identity of a surface gives the identity of its skein. -/
theorem identity {F : Set ℂ} (a : ClosedSkein F x v z) :
    ClosedSkein.pushMap (isEmbeddingFamily_id F) x v z ![a] = a := by
  induction a using ClosedSkein.induction_mk with
  | zero => exact MultilinearMap.map_coord_zero _ 0 rfl
  | add a b ha hb =>
    have e : ∀ c : ClosedSkein F x v z, Function.update ![a] 0 c = ![c] :=
      fun c => funext fun i => by fin_cases i; simp
    rw [← e, MultilinearMap.map_update_add, e, e, ha, hb]
  | smul r D =>
    have e : ![r • ClosedSkein.mk x v z D] = fun _ : Fin 1 => r • ClosedSkein.mk x v z D :=
      funext fun i => by fin_cases i; rfl
    rw [e, MultilinearMap.map_smul_univ, ClosedSkein.pushMap_mk, Fin.prod_univ_one]
    congr 1
    refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
    refine ((isEmbeddingFamily_id F).points_pushUnion fun _ => D.2).trans ?_
    ext q
    simp [pushPoints]

/-- The family without maps gives the empty diagram. -/
theorem no_maps {F F' : Set ℂ}
    {E : Fin 0 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (P : Fin 0 → ClosedSkein F x v z) :
    ClosedSkein.pushMap hE x v z P = ClosedSkein.mk x v z (ClosedLink.empty F') := by
  rw [show P = fun i => ClosedSkein.mk x v z ((fun i => i.elim0 : Fin 0 → ClosedLink F) i) from
    funext fun i => i.elim0, ClosedSkein.pushMap_mk]
  refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
  refine (hE.points_pushUnion fun i => i.elim0).trans ?_
  simp [FramedCurves.points, ClosedLink.empty]

/-- Empty links go to the empty link, with no factor. -/
theorem empty_patterns {F F' : Set ℂ} {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) :
    ClosedSkein.pushMap hE x v z (fun _ => ClosedSkein.mk x v z (ClosedLink.empty F)) =
      ClosedSkein.mk x v z (ClosedLink.empty F') := by
  rw [ClosedSkein.pushMap_mk]
  refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
  refine (hE.points_pushUnion fun _ => (ClosedLink.empty F).2).trans ?_
  simp [FramedCurves.points, ClosedLink.empty]

/-- On multiples of links it is the multiple, by the product of the scalars, of the class of the
union of the images. -/
theorem value {F F' : Set ℂ} {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (r : Fin k → R) (D : Fin k → ClosedLink F) :
    ClosedSkein.pushMap hE x v z (fun i => r i • ClosedSkein.mk x v z (D i)) =
      (∏ i, r i) • ClosedSkein.mk x v z (hE.push D) := by
  rw [MultilinearMap.map_smul_univ, ClosedSkein.pushMap_mk]

/-- For `v = x` and `z = x⁻¹ - x` it does not vanish on links. -/
theorem nonzero [Nontrivial R] (hv : v = x) (hz : z = (↑x⁻¹ : R) - x) {F F' : Set ℂ} {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (D : Fin k → ClosedLink F) :
    ClosedSkein.pushMap hE x v z (fun i => ClosedSkein.mk x v z (D i)) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x v z F' hv hz
  intro h
  have := congrArg φ h
  rw [ClosedSkein.pushMap_mk, hφ, map_zero] at this
  exact one_ne_zero this

/-- Value.  On links it is the class of any link whose framed points are those of the images of
all the links, each under its own map. -/
theorem value_points {F F' : Set ℂ} {k : ℕ}
    {E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (D : Fin k → ClosedLink F) (L : ClosedLink F')
    (hL : L.1.points = ⋃ i, pushPoints (E i) '' (D i).1.points) :
    ClosedSkein.pushMap hE x v z (fun i => ClosedSkein.mk x v z (D i)) =
      ClosedSkein.mk x v z L := by
  rw [ClosedSkein.pushMap_mk]
  refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
  refine (hE.points_pushUnion fun i => (D i).2).trans ?_
  rw [hL]

/-- Non-example.  An empty link in the outer half does not hide a circle in the inner one. -/
theorem second_kept [Nontrivial R] :
    ClosedSkein.pushMap Annulus.isEmbeddingFamily_halves x 1 z
        (fun i => ClosedSkein.mk x 1 z (![ClosedLink.empty Annulus.region, Annulus.coreCircle] i)) ≠
      ClosedSkein.mk x 1 z (ClosedLink.empty Annulus.region) := by
  obtain ⟨φ, hφ⟩ := exists_emptinessForm x 1 z Annulus.region inv_one
  intro h
  have h' := congrArg φ h
  have hne : (Annulus.isEmbeddingFamily_halves.push
      ![ClosedLink.empty Annulus.region, Annulus.coreCircle]).1.points ≠ ∅ := by
    intro e
    obtain ⟨q, hq⟩ := Annulus.coreCircle_points_nonempty
    have he := (Annulus.isEmbeddingFamily_halves.points_pushUnion fun i =>
      (![ClosedLink.empty Annulus.region, Annulus.coreCircle] i).2).symm.trans e
    exact (Set.ext_iff.1 he (pushPoints Annulus.innerHalf q)).1 (by
      refine Set.mem_iUnion.2 ⟨1, ?_⟩
      exact Set.mem_image_of_mem _ hq)
  rw [ClosedSkein.pushMap_mk, hφ, hφ, if_neg hne,
    if_pos ((AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩)] at h'
  exact one_ne_zero h'.symm

/-- A wiring without arcs: for disjoint pieces `F` and `G` of `F'` and a fixed diagram `P` over
`G`, a link over `F` goes to its union with `P`. -/
theorem wiring {F G F' : Set ℂ} (hE : IsEmbeddingFamily ![F, G] F' ![id, id]) (D : ClosedLink F)
    (P : ClosedLink G) (L : ClosedLink F') (hL : L.1.points = D.1.points ∪ P.1.points) :
    ClosedSkein.pushMap hE x v z
        (Fin.cons (ClosedSkein.mk x v z D) (Fin.cons (ClosedSkein.mk x v z P) finZeroElim)) =
      ClosedSkein.mk x v z L := by
  let T : ∀ i, ClosedLink (![F, G] i) := Fin.cons D (Fin.cons P finZeroElim)
  have e : (Fin.cons (ClosedSkein.mk x v z D) (Fin.cons (ClosedSkein.mk x v z P) finZeroElim) :
      ∀ i, ClosedSkein (![F, G] i) x v z) = fun i => ClosedSkein.mk x v z (T i) :=
    funext fun i => by fin_cases i <;> rfl
  rw [e, ClosedSkein.pushMap_mk]
  refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
  refine (hE.points_pushUnion fun i => (T i).2).trans ?_
  rw [hL]
  ext q
  have e0 : T 0 = D := rfl
  have e1 : T 1 = P := rfl
  simp [Fin.exists_fin_two, pushPoints, e0, e1]
  constructor <;> rintro (h | h)
  · obtain ⟨a, b, c, h, rfl⟩ := h; exact Or.inl h
  · obtain ⟨a, b, c, h, rfl⟩ := h; exact Or.inr h
  · exact Or.inl ⟨q.1, q.2.1, q.2.2, h, rfl⟩
  · exact Or.inr ⟨q.1, q.2.1, q.2.2, h, rfl⟩

/-- The first argument goes through the first map: beside an empty link, a link under an
inclusion of surfaces is that link in the larger one, wherever the second map goes. -/
theorem first_in_first_place : ∀ {R : Type} [CommRing R] (x v : Rˣ) (z : R) {F F' : Set ℂ}
    {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' ![id, e]) (D : ClosedLink F) (L : ClosedLink F'),
    L.1 = D.1 →
      ClosedSkein.pushMap hE x v z
          (fun i => ClosedSkein.mk x v z (![D, ClosedLink.empty F] i)) =
        ClosedSkein.mk x v z L := by
  intro R _ x v z F F' e hE D L hL
  refine value_points x v z hE _ L ?_
  have he : (ClosedLink.empty F).1.points = ∅ := by
    simp [ClosedLink.empty, FramedCurves.points]
  rw [hL]
  ext q
  simp [Fin.exists_fin_two, pushPoints, he]
  exact ⟨fun h => ⟨q.1, q.2.1, q.2.2, h, rfl⟩, fun ⟨_, _, _, h, e⟩ => e ▸ h⟩

/-- The value in the plane of the closure of straight strands. -/
lemma planeValue_straight {K : Type} [Field K] (x v s : Kˣ)
    (hz : IsUnit ((s : K) - (s : K)⁻¹)) (hv : (v : K) ^ 2 ≠ 1) (n : ℕ) :
    planeValue x v hz (Annulus.braidClosure x v ((s : K) - (s : K)⁻¹) (1 : Braid.BraidGroup n)) =
      circleValue v s ^ n := by
  obtain ⟨D, hD⟩ := Quot.exists_rep (AnnulusLoop.braidClass (F := Annulus.region)
    AnnulusLoop.mem_interior_region_of (1 : Braid.BraidGroup n))
  rw [← Annulus.mk_eq_braidClosure x v _ hD, planeValue_mk]
  refine (planeInvariant_of_mk_eq_braidClass x v s hz hv AnnulusLoop.mem_interior_region_of _
    hD).trans ?_
  rw [skeinTrace_apply, map_one, map_one, HeckeAlgebraB.Induced.family_one, mul_one]

/-- Two non-empty arguments.  The core circle in both halves of the annulus is two circles, the
closure of two straight strands, and it differs from the core circle in one half alone: for
`v = s = 2` their values in the plane are `1` and `-1`. -/
theorem two_cores : ∀ (u : ℚˣ), (u : ℚ) = 2 →
    ClosedSkein.pushMap Annulus.isEmbeddingFamily_halves 1 u ((u : ℚ) - (u : ℚ)⁻¹)
        ![ClosedSkein.mk _ _ _ Annulus.coreCircle, ClosedSkein.mk _ _ _ Annulus.coreCircle] =
      Annulus.braidClosure 1 u ((u : ℚ) - (u : ℚ)⁻¹) (1 : Braid.BraidGroup 2) ∧
    ClosedSkein.pushMap Annulus.isEmbeddingFamily_halves 1 u ((u : ℚ) - (u : ℚ)⁻¹)
        ![ClosedSkein.mk _ _ _ Annulus.coreCircle, ClosedSkein.mk _ _ _ Annulus.coreCircle] ≠
      ClosedSkein.mk 1 u ((u : ℚ) - (u : ℚ)⁻¹) Annulus.coreCircle := by
  intro u hu
  have hz : IsUnit ((u : ℚ) - (u : ℚ)⁻¹) := isUnit_iff_ne_zero.2 (by rw [hu]; norm_num)
  have hv : (u : ℚ) ^ 2 ≠ 1 := by rw [hu]; norm_num
  have h : ClosedSkein.pushMap Annulus.isEmbeddingFamily_halves 1 u ((u : ℚ) - (u : ℚ)⁻¹)
      ![ClosedSkein.mk _ _ _ Annulus.coreCircle, ClosedSkein.mk _ _ _ Annulus.coreCircle] =
      Annulus.braidClosure 1 u ((u : ℚ) - (u : ℚ)⁻¹) (1 : Braid.BraidGroup 2) := by
    rw [← Annulus.braidClosure_one_strand]
    refine (Annulus.mul_braidClosure _ _ _ (1 : Braid.BraidGroup 1) 1).trans ?_
    rw [map_one, map_one, mul_one]
  refine ⟨h, fun e => ?_⟩
  have h2 := congrArg (planeValue 1 u hz) (h.symm.trans e)
  rw [← Annulus.braidClosure_one_strand, planeValue_straight 1 u u hz hv,
    planeValue_straight 1 u u hz hv] at h2
  norm_num [circleValue, hu] at h2

/-- The field goes with the differential.  An embedding of the thickened annulus that turns it
once about the core takes the core with the vertical field to `x v⁻¹` times itself. -/
theorem full_twist :
    ∃ (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hE : IsEmbeddingFamily (fun _ => Annulus.region) Annulus.region fun _ : Fin 1 => E),
      ∀ {R : Type} [CommRing R] (x v : Rˣ) (z : R),
        ClosedSkein.pushMap hE x v z (fun _ => ClosedSkein.mk x v z Annulus.coreCircle) =
          ((x : R) * ↑v⁻¹) • ClosedSkein.mk x v z Annulus.coreCircle := by
  refine ⟨_, isEmbeddingFamily_torusTube (m := 1) (n := 1) one_pos isCoprime_one_left,
    fun x v z => ?_⟩
  have := Braid.BraidGroup.subsingleton_of_le_one (n := 1) le_rfl
  rw [← Annulus.braidClosure_one_strand, (Annulus.isTorusKnotTube_torusTube one_pos
    isCoprime_one_left).pushMap_braidClosure one_pos isCoprime_one_left _ x v z
      (1 : Braid.BraidGroup 1)]
  simp [Subsingleton.elim (_ : Braid.BraidGroup (1 * 1)) 1]

/-- Composition: along composite maps a tuple goes where the two maps send it in turn; for
satellites, `(K * T) * Q = K * (T * Q)`. -/
theorem composition {n : ℕ} {F : Fin n → Set ℂ} {G F' : Set ℂ}
    {E : Fin n → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily F G E) (hg : IsEmbeddingFamily (fun _ => G) F' fun _ : Fin 1 => g)
    (hgE : IsEmbeddingFamily F F' fun i => g ∘ E i) (P : ∀ i, ClosedSkein (F i) x v z) :
    ClosedSkein.pushMap hgE x v z P =
      ClosedSkein.pushMap hg x v z fun _ => ClosedSkein.pushMap hE x v z P := by
  classical
  have key : ∀ D : ∀ i, ClosedLink (F i),
      ClosedSkein.pushMap hgE x v z (fun i => ClosedSkein.mk x v z (D i)) =
        ClosedSkein.pushMap hg x v z fun _ =>
          ClosedSkein.pushMap hE x v z fun i => ClosedSkein.mk x v z (D i) := by
    intro D
    rw [ClosedSkein.pushMap_mk, ClosedSkein.pushMap_mk hE,
      ClosedSkein.pushMap_mk hg x v z fun _ => hE.push D]
    refine ClosedSkein.mk_congr (AnnulusLoop.mk_eq_of_points_eq ?_)
    refine (hgE.points_pushUnion fun i => (D i).2).trans
      (((hg.points_pushUnion fun _ => (hE.push D).2).trans (iUnion_const _)).trans ?_).symm
    show pushPoints g '' (pushUnion E fun i => (D i).1).points = _
    rw [hE.points_pushUnion fun i => (D i).2, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    refine image_congr fun q hq => ?_
    have hq' := IsEmbeddingFamily.fst_mem_thickening (D i).2 hq
    simp [pushPoints, fderiv_comp q.1 (hg.differentiableAt 0 (hE.mapsTo i hq'))
      (hE.differentiableAt i hq')]
  let L := ((MultilinearMap.ofSubsingleton R _ (ClosedSkein F' x v z) (0 : Fin 1)).symm
    (ClosedSkein.pushMap hg x v z)).compMultilinearMap (ClosedSkein.pushMap hE x v z)
  have hL : ∀ Q, L Q = ClosedSkein.pushMap hg x v z fun _ => ClosedSkein.pushMap hE x v z Q :=
    fun _ => rfl
  choose f hf using fun i => ClosedSkein.proj_surjective (F i) x v z (P i)
  have hP : P = fun i => ∑ a ∈ (f i).support, f i a • ClosedSkein.mk x v z a.out := by
    funext i
    rw [← hf i]
    conv_lhs => rw [← Finsupp.sum_single (f i), Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finsupp.smul_single_one, map_smul]
    exact congrArg (fun b => f i a • ClosedSkein.proj (F i) x v z (Finsupp.single b 1))
      (Quot.out_eq a).symm
  rw [← hL, hP, MultilinearMap.map_sum_finset, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, hL, key]

/-- The cable diagram: any tube of the torus knot `T(m, n)` takes the core to
`(x v⁻¹) ^ n` times the closure of the `n`-th power of the `m`-cycle. -/
theorem cable {m : ℕ} {d : ℤ} {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Annulus.IsTorusKnotTube m d E) (hm : 0 < m) (hmd : IsCoprime (m : ℤ) d)
    (hE : IsEmbeddingFamily (fun _ => Annulus.region) Annulus.region fun _ : Fin 1 => E) :
    ClosedSkein.pushMap hE x v z (fun _ => ClosedSkein.mk x v z Annulus.coreCircle) =
      (((x * v⁻¹) ^ d : Rˣ) : R) • Annulus.braidClosure x v z (Braid.torusBraid m d) := by
  rw [← Annulus.braidClosure_one_strand, h.pushMap_braidClosure hm hmd hE x v z
    (1 : Braid.BraidGroup 1)]
  have key : ∀ (N : ℕ) (hN : 1 ≤ N), N = m →
      (((x * v⁻¹) ^ (d * (1 : ℕ)) : Rˣ) : R) • Annulus.braidClosure x v z
          (Braid.torusBraid N ((1 : ℕ) * d) * SkeinAlgebra.castBraid hN 1) =
        (((x * v⁻¹) ^ d : Rˣ) : R) • Annulus.braidClosure x v z (Braid.torusBraid m d) := by
    rintro N hN rfl
    simp
  exact key (m * 1) _ (mul_one m)

/-- `T_m^1 = x v⁻¹ A_m`: the fixed tube of `T(m, 1)` takes the core to one positive curl times
the closed `m`-cycle. -/
theorem cable_one {m : ℕ} (hm : 0 < m) :
    ClosedSkein.pushMap (isEmbeddingFamily_torusTube (n := 1) hm isCoprime_one_right) x v z
        (fun _ => ClosedSkein.mk x v z Annulus.coreCircle) =
      ((x : R) * ↑v⁻¹) • Annulus.braidClosure x v z
        ((List.finRange (m - 1)).map Braid.BraidGroup.σ).prod := by
  rw [cable x v z (Annulus.isTorusKnotTube_torusTube hm isCoprime_one_right) hm
    isCoprime_one_right]
  simp [Braid.torusBraid]

/-- The field goes with the differential: the tube of `τ = F_1^1` takes the core with the
vertical field to `x v⁻¹` times itself. -/
theorem tau :
    ClosedSkein.pushMap (isEmbeddingFamily_torusTube (m := 1) (n := 1) one_pos isCoprime_one_left)
        x v z (fun _ => ClosedSkein.mk x v z Annulus.coreCircle) =
      ((x : R) * ↑v⁻¹) • ClosedSkein.mk x v z Annulus.coreCircle := by
  rw [cable x v z (Annulus.isTorusKnotTube_torusTube one_pos isCoprime_one_left) one_pos
    isCoprime_one_left, ← Annulus.braidClosure_one_strand]
  simp [Braid.torusBraid]

/-- So it moves the core: for `x = 1`, `v = s = 2` the values in the plane are `-1 / 2` and
`-1`. -/
theorem tau_ne : ∀ (u : ℚˣ), (u : ℚ) = 2 →
    ClosedSkein.pushMap (isEmbeddingFamily_torusTube (m := 1) (n := 1) one_pos isCoprime_one_left)
        1 u ((u : ℚ) - (u : ℚ)⁻¹) (fun _ => ClosedSkein.mk _ _ _ Annulus.coreCircle) ≠
      ClosedSkein.mk 1 u ((u : ℚ) - (u : ℚ)⁻¹) Annulus.coreCircle := by
  intro u hu e
  have hz : IsUnit ((u : ℚ) - (u : ℚ)⁻¹) := isUnit_iff_ne_zero.2 (by rw [hu]; norm_num)
  have hv : (u : ℚ) ^ 2 ≠ 1 := by rw [hu]; norm_num
  have h2 := congrArg (planeValue 1 u hz) ((tau 1 u _).symm.trans e)
  rw [← Annulus.braidClosure_one_strand, map_smul, planeValue_straight 1 u u hz hv] at h2
  norm_num [circleValue, hu] at h2

/-- The grading: a satellite of the torus knot `T(m, n)` by braids closed up on `l` strands is one
by braids closed up on `m l` strands. -/
theorem grading {m : ℕ} {n : ℤ} {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Annulus.IsTorusKnotTube m n E) (hm : 0 < m) (hmn : IsCoprime (m : ℤ) n)
    (hE : IsEmbeddingFamily (fun _ => Annulus.region) Annulus.region fun _ : Fin 1 => E) {l : ℕ}
    {P : ClosedSkein Annulus.region x v z} (hP : P ∈ Annulus.closureSpan x v z l) :
    ClosedSkein.pushMap hE x v z (fun _ => P) ∈ Annulus.closureSpan x v z (m * l) := by
  let L := (MultilinearMap.ofSubsingleton R (ClosedSkein Annulus.region x v z)
    (ClosedSkein Annulus.region x v z) (0 : Fin 1)).symm (ClosedSkein.pushMap hE x v z)
  suffices Annulus.closureSpan x v z l ≤ (Annulus.closureSpan x v z (m * l)).comap L from this hP
  refine Submodule.span_le.2 ?_
  rintro _ ⟨β, rfl⟩
  show ClosedSkein.pushMap hE x v z (fun _ => Annulus.braidClosure x v z β) ∈
    Annulus.closureSpan x v z (m * l)
  rw [h.pushMap_braidClosure hm hmn hE]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The eigenvalues of `τ = F_1^1`: for independent `v` and `s` it multiplies the closure `Q_μ` of
the idempotent of the Young diagram `μ` by `v ^ (-|μ|) s ^ (2 c)`, with `c` the sum of the contents
of the cells of `μ`. -/
theorem tau_eigenvalue {K : Type} [Field K] [CharZero K] (v s : Kˣ) (k : Subfield K)
    (hs : Transcendental ℤ (s : K)) (hsk : (s : K) ∈ k) (hv : Transcendental k (v : K))
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : Annulus.IsTorusKnotTube 1 1 E)
    (hE : IsEmbeddingFamily (fun _ => Annulus.region) Annulus.region fun _ : Fin 1 => E)
    (Q : YoungDiagram → ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)))
    (hQ : ∀ μ, Annulus.IsIdempotentClosure 1 v s μ (Q μ)) (μ : YoungDiagram) :
    ClosedSkein.pushMap hE 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) (fun _ => Q μ) =
      ((v ^ (-(μ.cells.card : ℤ)) * s ^ (2 * μ.contentSum) : Kˣ) : K) • Q μ := by
  have hz : IsUnit ((s : K) - ((s⁻¹ : Kˣ) : K)) := by
    refine isUnit_iff_ne_zero.2 fun e => hs ⟨Polynomial.X ^ 2 - 1,
      (Polynomial.monic_X_pow_sub_C (1 : ℤ) two_ne_zero).ne_zero, ?_⟩
    rw [sub_eq_zero] at e
    have : (s : K) * s = 1 := by
      nth_rw 2 [e]
      exact s.mul_inv
    simp [sq, this]
  have hp : ParamMap (RingHom.id K) 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)) 1 v
    ((s : K) - ((s⁻¹ : Kˣ) : K)) := ⟨rfl, rfl, rfl⟩
  refine TorusPlethysm.apply_idempotentClosure_twist hp (Φ :=
    (MultilinearMap.ofSubsingleton K _ _ (0 : Fin 1)).symm (ClosedSkein.pushMap hE 1 v _)) rfl hs
    (TorusPlethysm.injOn_map_iSup_closureSpan hp Function.injective_id fun f hmul hf1 hX =>
      Annulus.polynomialMap_closure_injective hmul hf1 hX hz (φ := RingHom.id K)
        Function.injective_id (x' := 1) (v' := v) (s' := s) rfl rfl
        (by rw [RingHom.id_apply, Units.val_inv_eq_inv_val]) hv hs k.one_mem hsk) hQ
    (fun l β hl => ?_) μ
  show ClosedSkein.pushMap hE 1 v _ (fun _ => _) = _
  rw [h.pushMap_braidClosure Nat.one_pos isCoprime_one_right hE, one_mul, inv_zpow']

end

end Homfly.SkeinPushMapSanity
