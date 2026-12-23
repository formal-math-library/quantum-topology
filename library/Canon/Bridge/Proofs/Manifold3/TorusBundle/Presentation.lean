import Canon.Bridge.Proofs.Manifold3.TorusBundle.EndFilling
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Ends
import Canon.Bridge.Proofs.Manifold3.TorusBundle.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Surgery on a necklace round an unknot is a torus bundle

Surgery on the standard tubes of `2 * m` lifted ellipses and of the first coordinate circle, the
longitude of the ring of number `k` turning `- e k` or `e k` times round it by the parity and that
of the circle not turning, is the mapping torus of the product of the shears to the powers `e`.

## Main definitions

* `Canon.TorusNecklace.IsNecklaceTubes`: the standard tubes.

## Main results

* `Canon.TorusNecklace.exists_forall_isPresentedBy`.
-/

noncomputable section

open Set Metric Topology Complex Filter
open scoped ComplexConjugate Manifold ContDiff

namespace Canon.TorusNecklace

open Link.IsOpenTubeFamily (sphereTube closedTube)
open SeifertHandle (liftTube liftCurves endCoord ringIndex)

/-- The tubes of `L` are the standard tubes of the necklace of `2 * m` rings round the first
coordinate circle: on the closed unit tubes that of the circle is `axisSource c`, and that of the
ring of number `k` is the lifted tube with discs scaled by `r` and turned `n k` times. -/
structure IsNecklaceTubes (m : ℕ) (r c : ℝ) (n : ℤ → ℤ) (L : SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (π : Option (Fin (2 * m)) ≃ Fin L.numComponents) : Prop where
  hasTubeFramings : L.toLink.HasTubeFramings τ L.framingNumber
  axis : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 → sphereTube τ (π none) p = axisSource c p
  ring : ∀ (k : Fin (2 * m)) (p : Circle × ℂ), ‖p.2‖ ≤ 1 → sphereTube τ (π (some k)) p =
    spherePoint (liftTube m (k : ℕ)
      (p.1, (r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * p.2))

theorem axisSource_zero (c : ℝ) (z : Circle) : axisSource c (z, 0) = exteriorPoint 1 z := by
  simp [axisSource]

theorem range_axisSource_zero (c : ℝ) :
    (range fun z : Circle => axisSource c (z, 0)) = offCircleᶜ := by
  ext q
  simp only [axisSource_zero]
  constructor
  · rintro ⟨z, rfl⟩
    show ¬ SphereThree.secondCoord _ ≠ 0
    rw [secondCoord_exteriorPoint (Circle.norm_coe z).le]
    simp [fibreHeight, Circle.norm_coe]
  · intro hq
    have h2 : SphereThree.secondCoord q = 0 := not_not.1 hq
    have h := SphereThree.normSq_firstCoord_add q
    rw [h2, map_zero, add_zero] at h
    have hn : ‖SphereThree.firstCoord q‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, Complex.sq_norm, one_pow]
      exact h
    refine ⟨⟨SphereThree.firstCoord q, mem_sphere_zero_iff_norm.2 hn⟩, SphereThree.ext_coord ?_ ?_⟩
    · exact firstCoord_exteriorPoint hn.le
    · rw [secondCoord_exteriorPoint hn.le, h2]
      simp [fibreHeight, hn]

variable {m : ℕ} [NeZero m]

/-- The representative in a period of the number of a ring. -/
theorem exists_fin_intCast_eq (k : ℤ) :
    ∃ l : Fin (2 * m), (k : ZMod (2 * m)) = (((l : ℕ) : ℤ) : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  exact ⟨⟨(k : ZMod (2 * m)).val, ZMod.val_lt _⟩, by simp⟩

theorem liftTube_zero_of_eq {k l : ℤ} (h : (k : ZMod (2 * m)) = l) (z : Circle) :
    liftTube m k (z, 0) = liftTube m l (z, 0) :=
  (SeifertHandle.liftTube_eq_iff m (by norm_num) (by norm_num)).2 ⟨rfl, h⟩

theorem periodic_ringTube {e : ℤ → ℤ} : Function.Periodic (ringTube m e) (2 * m : ℤ) := fun k => by
  funext q
  have hev : Even (k + 2 * (m : ℤ)) ↔ Even k := by simp [Int.even_add]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  refine Eq.trans (congrArg (MappingTorusB.mk _) ?_)
    (MappingTorusB.mk_apply_add_one (monodromyHomeomorph m e) _ _)
  simp only [nearRing, sweep_add_period, torusAutomorphism_mul_apply, point, hev]
  refine Prod.ext rfl ?_
  push_cast
  field_simp
  ring

theorem range_ringTube_zero_of_eq {e : ℤ → ℤ} {k l : ℤ} (h : (k : ZMod (2 * m)) = l) :
    (range fun z : Circle => ringTube m e k (z, 0)) =
      range fun z : Circle => ringTube m e l (z, 0) := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k l (2 * m)).1 h
  have hl : l = k + t * (2 * m) := by push_cast at ht; linarith
  have := periodic_ringTube (m := m) (e := e).int_mul t k
  rw [Int.cast_id] at this
  rw [hl, this]

theorem ringImages_eq_iUnion (e : ℤ → ℤ) :
    ringImages m e = ⋃ l : Fin (2 * m), range fun z : Circle => ringTube m e (l : ℕ) (z, 0) := by
  ext y
  constructor
  · rintro ⟨k, p, hp, rfl⟩
    obtain ⟨l, hl⟩ := exists_fin_intCast_eq (m := m) k
    refine mem_iUnion.2 ⟨l, ?_⟩
    rw [← range_ringTube_zero_of_eq hl, range_ringTube_zero]
    exact ⟨p, hp, rfl⟩
  · intro hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    rw [range_ringTube_zero] at hl
    obtain ⟨p, hp, rfl⟩ := hl
    exact ⟨_, p, hp, rfl⟩

variable {r c : ℝ} {n : ℤ → ℤ} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {π : Option (Fin (2 * m)) ≃ Fin L.numComponents}

/-- The link is the necklace and the circle. -/
theorem IsNecklaceTubes.sphereImage_eq (H : IsNecklaceTubes m r c n L τ π) :
    L.toLink.sphereImage = necklaceSet m := by
  ext q
  rw [H.hasTubeFramings.1.mem_sphereImage_iff, necklaceSet, mem_union, ← range_axisSource_zero c]
  constructor
  · rintro ⟨i, a, rfl⟩
    obtain ⟨o, rfl⟩ := π.surjective i
    cases o with
    | none => exact Or.inl ⟨a, (H.axis _ (by simp)).symm⟩
    | some k =>
      refine Or.inr ⟨_, (SeifertHandle.mem_liftCurves_iff m _).2 ⟨(k : ℕ), a, rfl⟩, ?_⟩
      rw [H.ring k _ (by simp)]
      simp
  · rintro (⟨z, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨π none, z, H.axis _ (by simp)⟩
    · obtain ⟨k, z, rfl⟩ := (SeifertHandle.mem_liftCurves_iff m p).1 hp
      obtain ⟨l, hl⟩ := exists_fin_intCast_eq (m := m) k
      refine ⟨π (some l), z, ?_⟩
      rw [H.ring l _ (by simp), liftTube_zero_of_eq hl]
      simp

/-- Far out the identification is given by the coordinates at the end of a handle. -/
theorem toBundle_endCoord {e : ℤ → ℤ} {p : ℂ} (hp : p ≠ 0) (hs : ‖p‖ < 1 / 100) (t : Circle) :
    toBundle m e (spherePoint (endCoord p, t)) =
      sweepFun m e ((Circle.exp (Real.pi * p.re), Circle.exp (Real.pi * p.im)), t) := by
  obtain ⟨h, h', heq⟩ := SeifertHandle.liftExterior_endCoord m hp hs t
  have hc : planePoint (spherePoint (endCoord p, t)) ∈ (liftCurves m)ᶜ := by
    rwa [planePoint_spherePoint]
  rw [toBundle_eq m hc, show (⟨planePoint (spherePoint (endCoord p, t)), hc⟩ :
    ↥(liftCurves m)ᶜ) = ⟨_, h⟩ from Subtype.ext (planePoint_spherePoint _)]
  exact congrArg (sweepFun m e) (by rw [productEmbedding, heq])

/-- The height at which orientations are compared. -/
def farHeight (m : ℕ) : ℝ := -3 / (16 * m)

/-- Near the point the coordinates of the torus and the height are those of the identification,
and the point is outside thin tubes. -/
theorem eventually_toBundle_endChart {e : ℤ → ℤ} (he : Function.Periodic e (2 * m)) :
    ∀ᶠ v in 𝓝 (endBase (farHeight m)),
      endChart v ∈ chartCoordDomain ∧ ‖shrinkPlane (endCoord ⟨v 0, v 1⟩)‖ ^ 2 < 1 - (1 / 100) ^ 2 ∧
      toSphereThree (exteriorChart (solidTorusCoord (endChart v))) =
        spherePoint (endCoord ⟨v 0, v 1⟩, Circle.exp (2 * Real.pi * v 2)) ∧
      1000 < ‖endCoord ⟨v 0, v 1⟩‖ ∧
      toBundle m e (toSphereThree (exteriorChart (solidTorusCoord (endChart v)))) =
        MappingTorusB.mk _ (torusCoord v) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set v₀ := endBase (farHeight m)
  have hcont : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i => by fun_prop
  have hN : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      √((planeEndCoord (v 0, v 1)).1 ^ 2 + (planeEndCoord (v 0, v 1)).2 ^ 2)) v₀ := by
    have h0 : v₀ 0 ≠ 0 := by simp [v₀, endBase]
    unfold planeEndCoord
    refine Real.continuous_sqrt.continuousAt.comp (ContinuousAt.add ?_ ?_) <;>
      refine ContinuousAt.pow (ContinuousAt.div ?_ ?_ ?_) 2 <;> first
        | exact h0
        | exact pow_ne_zero 2 h0
        | fun_prop
  have hv0 : √((planeEndCoord (v₀ 0, v₀ 1)).1 ^ 2 + (planeEndCoord (v₀ 0, v₀ 1)).2 ^ 2) ∈
      Ioo (1000 : ℝ) 3000 := by
    rw [planeEndCoord_endBase]
    exact norm_endBase_mem
  have hlev : 2 * (m : ℝ) * v₀ 2 ∈ Ioo (-1 / 2 : ℝ) (-1 / 4) := by
    simp only [v₀, endBase, farHeight]
    constructor <;> · simp; field_simp; norm_num
  filter_upwards [hN.preimage_mem_nhds (Ioo_mem_nhds hv0.1 hv0.2),
    (hcont 0).continuousAt.preimage_mem_nhds (Ioo_mem_nhds (a := (1 / 4000 : ℝ))
      (b := 1 / 1000) (by simp [v₀, endBase]; norm_num) (by simp [v₀, endBase]; norm_num)),
    (hcont 1).continuousAt.preimage_mem_nhds (Ioo_mem_nhds (a := (0 : ℝ))
      (b := 1 / 5000) (by simp [v₀, endBase]) (by simp [v₀, endBase]; norm_num)),
    ((hcont 2).const_mul (2 * (m : ℝ))).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hlev.1 hlev.2)] with v hn hx hy hl
  simp only [mem_preimage, mem_Ioo] at hn hx hy hl
  set x := v 0
  set y := v 1
  have hcoord : endCoord ⟨x, y⟩ =
      ⟨(planeEndCoord (x, y)).1, (planeEndCoord (x, y)).2⟩ := by
    have hmax : max |x| |y| = x := by
      rw [abs_of_pos (by linarith), abs_of_pos hy.1, max_eq_left (by linarith)]
    simp only [endCoord, hmax, planeEndCoord]
    rw [abs_of_pos hy.1, abs_of_pos (by linarith : 0 < x)]
    refine Complex.ext ?_ rfl
    field_simp
  set u := endCoord ⟨x, y⟩
  have hun : ‖u‖ = √((planeEndCoord (x, y)).1 ^ 2 + (planeEndCoord (x, y)).2 ^ 2) := by
    rw [hcoord, Complex.norm_eq_sqrt_sq_add_sq]
  rw [← hun] at hn
  have hsh : shrinkPlane u = ((1 + ‖u‖)⁻¹ : ℝ) * u := by
    rw [shrinkPlane, min_eq_right (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith), one_div]
  have hsc : solidTorusCoord (endChart v) =
      (Circle.exp (2 * Real.pi * v 2), conj (shrinkPlane u)) := by
    refine Prod.ext (by simp [endChart, solidTorusCoord]) ?_
    rw [hsh, hun, hcoord]
    refine Complex.ext ?_ ?_ <;> simp [endChart, solidTorusCoord, planeShrink, x, y, -Complex.ofReal_inv, -Complex.ofReal_add]
  have hw : ‖conj (shrinkPlane u)‖ = ‖u‖ / (1 + ‖u‖) := by
    rw [Complex.norm_conj, hsh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_eq_inv_mul]
  have hdom : (Circle.exp (2 * Real.pi * v 2), conj (shrinkPlane u)) ∈ chartDomain := by
    refine ⟨norm_pos_iff.1 (hw ▸ div_pos (by linarith) (by positivity)), ?_⟩
    rw [Complex.norm_conj]
    exact norm_shrinkPlane_lt u
  have hpt : toSphereThree (exteriorChart (solidTorusCoord (endChart v))) =
      spherePoint (u, Circle.exp (2 * Real.pi * v 2)) := by
    rw [hsc, ← exteriorPoint_eq_exteriorChart hdom]
    rfl
  refine ⟨show solidTorusCoord (endChart v) ∈ chartDomain from hsc ▸ hdom, ?_, hpt, hn.1, ?_⟩
  · rw [← Complex.norm_conj, hw]
    have h1 : ‖u‖ / (1 + ‖u‖) ≤ 3000 / 3001 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h0 : (0 : ℝ) ≤ ‖u‖ / (1 + ‖u‖) := by positivity
    nlinarith
  · have hp : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.zero_re] at this
      linarith
    have hps : ‖(⟨x, y⟩ : ℂ)‖ < 1 / 100 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [abs_of_pos (show 0 < x by linarith), abs_of_pos hy.1]
      linarith
    rw [hpt, toBundle_endCoord hp hps,
      show (((Circle.exp (Real.pi * x), Circle.exp (Real.pi * y)) : Pt),
          Circle.exp (2 * Real.pi * v 2)) =
        heightPoint ((Circle.exp (Real.pi * x), Circle.exp (Real.pi * y)), v 2) from rfl,
      sweepFun_heightPoint m he]
    refine congrArg (MappingTorusB.mk _) (Prod.ext ?_ rfl)
    show levelMap m e (((Circle.exp (Real.pi * x), Circle.exp (Real.pi * y)) : Pt),
      2 * (m : ℝ) * v 2) = _
    rw [(levelMap_eq m he (k := 0) ⟨by push_cast; linarith, by push_cast; linarith⟩).1, bandMap,
      sweep_zero, torusAutomorphism_one, bandParam, Int.cast_zero,
      min_eq_right (by linarith), max_eq_left (by linarith), shear_zero_param]
    rfl

omit [NeZero m] in
/-- The exterior coordinates are outside thin tubes. -/
theorem IsNecklaceTubes.notMem_closedTube (H : IsNecklaceTubes m r c n L τ π) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1 / 100) {u : ℂ} {t : Circle} (hu : 1000 < ‖u‖)
    (hw : ‖shrinkPlane u‖ ^ 2 < 1 - (1 / 100) ^ 2) :
    spherePoint (u, t) ∈ tubeExterior (closedTube τ) := by
  intro hm
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
  obtain ⟨o, rfl⟩ := π.surjective i
  have hp1 : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  cases o with
  | none =>
    have e1 : axisSource c (p.1, (p.2 : ℂ)) = spherePoint (u, t) := (H.axis (p.1, (p.2 : ℂ)) hp1).symm.trans e
    have hc2 : c ^ 2 * ‖(p.2 : ℂ)‖ ^ 2 ≤ (1 / 100) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_of_le_one_right hc hp1).trans hc') 2
    have hroot : ‖((√(1 - c ^ 2 * ‖(p.2 : ℂ)‖ ^ 2) : ℝ) : ℂ) * (p.1 : ℂ)‖ =
        √(1 - c ^ 2 * ‖(p.2 : ℂ)‖ ^ 2) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have e2 := congrArg (fun q => ‖SphereThree.firstCoord q‖ ^ 2) e1
    simp only [axisSource, spherePoint] at e2
    rw [firstCoord_exteriorPoint (by
        rw [hroot, Real.sqrt_le_one]; nlinarith [sq_nonneg c, sq_nonneg ‖(p.2 : ℂ)‖]),
      firstCoord_exteriorPoint (by simpa using (norm_shrinkPlane_lt u).le), hroot,
      Complex.norm_conj, Real.sq_sqrt (by linarith [(by norm_num : ((1 : ℝ) / 100) ^ 2 ≤ 1)])] at e2
    linarith
  | some k =>
    have e1 : spherePoint (liftTube m (k : ℕ) (p.1, (r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) *
        (p.2 : ℂ))) = spherePoint (u, t) := (H.ring k (p.1, (p.2 : ℂ)) hp1).symm.trans e
    have e2 := congrArg (fun q => ‖(planePoint q).1‖) e1
    simp only [planePoint_spherePoint, liftTube] at e2
    have := SeifertHandle.norm_tube_fst_le (ringIndex ((k : ℕ) : ℤ))
      (p.1, (r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * (p.2 : ℂ))
    have h3 : ‖(r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * (p.2 : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
      exact (mul_le_of_le_one_right hr hp1).trans hr'
    rw [e2] at this
    simp only at this
    linarith

/-- Surgery on the standard tubes of a necklace round an unknot gives every mapping torus of the
product of the shears, orientations preserved. -/
theorem exists_forall_isPresentedBy (m : ℕ) [NeZero m] {e : ℤ → ℤ}
    (he : Function.Periodic e (2 * m)) {n : ℤ → ℤ}
    (hn : ∀ k, n k = if Even k then -e k else e k) :
    ∃ ε > 0, ∀ r c : ℝ, 0 < r → r < ε → 0 < c → c < ε →
      ∀ (L : SpatialFramedLink) (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (π : Option (Fin (2 * m)) ≃ Fin L.numComponents), IsNecklaceTubes m r c n L τ π →
      ∀ (M : ClosedOrientedManifold 3) (q : (Circle × Circle) × ℝ → M.carrier),
        Manifold3.IsMappingTorusMap Surface.torusOrientation
          (Manifold3.torusAutomorphism (monodromy m e))
          (Manifold.Orientation.ofOther M.orientation) q →
        M.IsPresentedBy L := by
  choose ε₁ hε₁ hε₁' hball using fun k : Fin (2 * m) =>
    exists_forall_ringEnd m he ((k : ℕ) : ℤ) one_pos
  choose ε₂ hε₂ hlong using fun k : Fin (2 * m) =>
    exists_nullhomotopic_ringEnd m he ((k : ℕ) : ℤ) (hn _)
  obtain ⟨η, hη, hη', haxis⟩ := exists_forall_axisEnd m (e := e) one_pos
  obtain ⟨ε, ⟨hεk, hεη, hε100⟩, hε⟩ : ∃ ε, ((∀ k, ε < ε₁ k ∧ ε < ε₂ k) ∧ ε < η ∧
      ε < 1 / 100) ∧ 0 < ε :=
    (((eventually_all.2 fun k => (eventually_lt_nhds (hε₁ k)).and (eventually_lt_nhds (hε₂ k))).and
      ((eventually_lt_nhds hη).and (eventually_lt_nhds (by norm_num)))).filter_mono
        nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  refine ⟨ε, hε, fun r c hr hrε hc hcε L τ π H M q hq => ?_⟩
  obtain ⟨N, ψ, σ, g⟩ := H.hasTubeFramings.1.exists_isSurgeryGluing
  refine ⟨N, ⟨L, SpatialFramedLink.isIsotopicUnoriented_refl L, τ, ψ, σ, H.hasTubeFramings, g⟩, ?_⟩
  obtain ⟨eM, rfl⟩ := hq.1
  have : T2Space (MappingTorusB (monodromyHomeomorph m e)) := eM.symm.t2Space
  let ρ : Fin L.numComponents → Circle × ℂ → MappingTorusB (monodromyHomeomorph m e) := fun i =>
    (π.symm i).elim (axisTube m e) fun k => ringTube m e ((k : ℕ) : ℤ)
  have hρn : ρ (π none) = axisTube m e := by simp [ρ]
  have hρs : ∀ k, ρ (π (some k)) = ringTube m e ((k : ℕ) : ℤ) := fun k => by simp [ρ]
  have hS := H.sphereImage_eq
  have hrnorm : ∀ (k : Fin (2 * m)) (p : Circle × ℂ),
      ‖(r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * p.2‖ = r * ‖p.2‖ := fun k p => by
    simp [Circle.norm_coe, abs_of_pos hr]
  obtain ⟨F, hF⟩ : ∃ F : N.carrier ≃ₜ MappingTorusB (monodromyHomeomorph m e),
      ∀ x ∈ tubeExterior (closedTube τ), F (ψ x) = toBundle m e x := by
    refine g.exists_homeomorph_of_ends (ρ := ρ) (fun i => ?_) (fun i j hij => ?_)
      (Φ := toBundle m e) (hS ▸ isOpenEmbedding_toBundle m he) ?_ (fun i p hp => ?_)
      (fun i δ hδ => ?_) fun i => ?_
    · obtain ⟨o, rfl⟩ := π.surjective i
      cases o
      · rw [hρn]; exact isOpenEmbedding_axisTube m he
      · rw [hρs]; exact isOpenEmbedding_ringTube m _
    · obtain ⟨a, rfl⟩ := π.surjective i
      obtain ⟨b, rfl⟩ := π.surjective j
      have hmem : ∀ (k : Fin (2 * m)) (z : Circle),
          ringTube m e ((k : ℕ) : ℤ) (z, 0) ∈ ringImages m e := fun k z => by
        rw [ringImages_eq_iUnion]
        exact mem_iUnion.2 ⟨k, z, rfl⟩
      have haxisn : ∀ z : Circle, axisTube m e (z, 0) ∉ ringImages m e := fun z =>
        sweepFun_mem m he (smallPoint_notMem_ringCircles m _ _)
      cases a <;> cases b
      · exact absurd rfl hij
      · rw [hρn, hρs]
        exact disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ => haxisn z (by
          simp only at hz hw; rw [hz, ← hw]; exact hmem _ w)
      · rw [hρn, hρs]
        exact disjoint_left.2 fun y ⟨w, hw⟩ ⟨z, hz⟩ => haxisn z (by
          simp only at hz hw; rw [hz, ← hw]; exact hmem _ w)
      · next k l =>
        rw [hρs, hρs]
        refine disjoint_left.2 fun y ⟨z, hz⟩ ⟨w, hw⟩ => hij ?_
        obtain ⟨t, ht⟩ := (MappingTorusB.mk_eq_mk_iff _).1 (hz.trans hw.symm)
        have h2 := congrArg Prod.snd ht
        simp only [nearRing, squeeze, Complex.zero_im, Real.arctan_zero, zero_div, add_zero] at h2
        rw [div_add' _ _ _ (show (2 * m : ℝ) ≠ 0 by simp [NeZero.ne m]),
          div_left_inj' (show (2 * m : ℝ) ≠ 0 by simp [NeZero.ne m])] at h2
        have h3 : ((l : ℕ) : ℤ) = ((k : ℕ) : ℤ) + 2 * m * t := by
          have : (((l : ℕ) : ℤ) : ℝ) = ((((k : ℕ) : ℤ) + 2 * m * t : ℤ) : ℝ) := by
            push_cast at h2 ⊢; linarith
          exact_mod_cast this
        have hk := k.2
        have hl := l.2
        have ht0 : t = 0 := by
          have h1 : (2 * m : ℤ) * t < 2 * m * 1 := by omega
          have h4 : (2 * m : ℤ) * (-1) < 2 * m * t := by omega
          have := lt_of_mul_lt_mul_left h1 (by positivity)
          have := lt_of_mul_lt_mul_left h4 (by positivity)
          omega
        subst ht0
        exact congrArg (fun x => π (some x)) (Fin.ext (by omega))
    · rw [hS, image_toBundle m he, bundleCores, ringImages_eq_iUnion]
      congr 1
      ext y
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨k, hk⟩ | hy)
        exacts [⟨π (some k), by rw [hρs]; exact hk⟩, ⟨π none, by rw [hρn]; exact hy⟩]
      · rintro ⟨i, hi⟩
        obtain ⟨o, rfl⟩ := π.surjective i
        cases o with
        | none => exact Or.inr (by rw [hρn] at hi; exact hi)
        | some k => exact Or.inl ⟨k, by rw [hρs] at hi; exact hi⟩
    · obtain ⟨o, rfl⟩ := π.surjective i
      cases o with
      | none =>
        obtain ⟨-, w, -, hw⟩ := haxis c p hc hp.1
          ((mul_le_of_le_one_right hc.le hp.2).trans_lt (hcε.trans hεη))
        rw [hρn, H.axis p hp.2, hw]
        exact mem_range_self _
      | some k =>
        obtain ⟨_, w, _, _, _, hw⟩ := hball k (p.1, (r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * p.2)
          (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)) hp.1)
          (by rw [hrnorm]; exact (mul_le_of_le_one_right hr.le hp.2).trans_lt (hrε.trans (hεk k).1))
        rw [hρs, H.ring k p hp.2, hw]
        exact mem_range_self _
    · obtain ⟨o, rfl⟩ := π.surjective i
      cases o with
      | none =>
        obtain ⟨η₁, hη₁, -, h⟩ := exists_forall_axisEnd m (e := e) hδ
        refine ⟨min 1 (η₁ / c), lt_min one_pos (div_pos hη₁ hc), fun p hp hlt => ?_⟩
        have hlt' : c * ‖p.2‖ < η₁ := by
          have := (lt_div_iff₀ hc).1 (hlt.trans_le (min_le_right _ _))
          linarith
        obtain ⟨-, w, hw, e'⟩ := h c p hc hp hlt'
        rw [hρn, H.axis p (hlt.le.trans (min_le_left _ _)), e']
        exact ⟨(_, w), ⟨mem_univ _, hw⟩, rfl⟩
      | some k =>
        obtain ⟨ε', hε', -, h⟩ := exists_forall_ringEnd m he ((k : ℕ) : ℤ) hδ
        refine ⟨min 1 (ε' / r), lt_min one_pos (div_pos hε' hr), fun p hp hlt => ?_⟩
        obtain ⟨_, w, hw, _, _, e'⟩ := h (p.1, (r : ℂ) * ((p.1 ^ n (k : ℕ) : Circle) : ℂ) * p.2)
          (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)) hp) (by
            rw [hrnorm]
            have := (lt_div_iff₀ hr).1 (hlt.trans_le (min_le_right _ _))
            linarith)
        rw [hρs, H.ring k p (hlt.le.trans (min_le_left _ _)), e']
        exact ⟨(_, w), ⟨mem_univ _, hw⟩, rfl⟩
    · obtain ⟨o, rfl⟩ := π.surjective i
      cases o with
      | none =>
        refine ⟨ContinuousMap.const _ (Circle.exp ((c : ℂ) * 1 / I).arg), fun z => ?_,
          ⟨_, ContinuousMap.Homotopic.refl _⟩⟩
        obtain ⟨-, w, -, hw⟩ := haxis c (z, 1) hc one_ne_zero
          (by simpa using hcε.trans hεη)
        refine ⟨w, ?_⟩
        rw [hρn, H.axis (z, 1) (by simp), hw]
        rfl
      | some k =>
        obtain ⟨a, ha, hz⟩ := hlong k r hr (hrε.trans (hεk k).2)
        refine ⟨a, fun z => ?_, ha⟩
        obtain ⟨w, hw⟩ := hz z
        refine ⟨w, ?_⟩
        rw [hρs, H.ring k (z, 1) (by simp), hw]
        simp
  -- the orientation
  refine ⟨F.trans eM, isTopologicallyOrientationPreserving_of_endChart g hq (F.trans eM)
    (s := farHeight m) (eventually_toBundle_endChart he).self_of_nhds.1 (fun hmem => ?_) ?_⟩
  · obtain ⟨-, hw, hpt, hu, -⟩ := (eventually_toBundle_endChart (m := m) he).self_of_nhds
    have hm : toSphereThree (exteriorChart (solidTorusCoord (endChart (endBase (farHeight m))))) ∈
        L.toLink.sphereImage := ⟨_, hmem, rfl⟩
    rw [hpt] at hm
    rw [hS] at hm
    rcases hm with hm | ⟨p, hp, e'⟩
    · exact hm (spherePoint_mem _)
    · obtain ⟨k, z, rfl⟩ := (SeifertHandle.mem_liftCurves_iff m p).1 hp
      have e2 := congrArg (fun q => ‖(planePoint q).1‖) e'
      simp only [planePoint_spherePoint, liftTube] at e2
      have := SeifertHandle.norm_tube_fst_le (ringIndex k) (z, 0)
      rw [e2, norm_zero] at this
      linarith
  · filter_upwards [eventually_toBundle_endChart (m := m) he] with v ⟨hdom, hw, hpt, hu, hval⟩
    show eM (F _) = eM (MappingTorusB.mk _ (torusCoord v))
    refine congrArg eM ((hF _ ?_).trans hval)
    rw [hpt]
    exact H.notMem_closedTube hr.le (hrε.trans hε100 |>.le.trans (by norm_num)) hc.le
      (hcε.trans hε100).le hu hw

end Canon.TorusNecklace

end
