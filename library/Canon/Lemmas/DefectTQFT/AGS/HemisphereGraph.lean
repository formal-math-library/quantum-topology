import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.FactorizationHomology.OpensEmbedding

/-!
# The surface of the empty gluing pattern in the sphere

The surface of the gluing pattern of rank `0` is the strip `0 < y < 1`.  With `W = 2 y - 1` and
`s = √(1 - W²)` the map `(x, y) ↦ (x s, W, s) / √(x² s² + 1)` carries it diffeomorphically onto
the upper hemisphere of the unit sphere; the lower closed hemisphere is a disc.

## Main results

* `DefectTQFT.AGS.exists_hemisphereEmbedding`: some orientation of the sphere is reversed by an
  open embedding of the strip with a disc as complement.
-/

open scoped Manifold ContDiff
open Set FactorizationHomology

noncomputable section

namespace DefectTQFT.AGS.Hemisphere

variable (P : Surface.GluingPattern 0)

/-- A point of the surface of the empty pattern lies in the strip. -/
theorem mem_strip (m : GluingPattern.Carrier.{0} P) :
    0 < m.down.1.1 1 ∧ m.down.1.1 1 < 1 ∧ m.down.1.2 = 0 := by
  rcases m.down.2 with h | ⟨i, -⟩
  · exact h
  · exact i.elim0

/-- The map of the plane underneath, into space. -/
def vec (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (q 0 ^ 2 * Real.sqrt (1 - (2 * q 1 - 1) ^ 2) ^ 2 + 1))⁻¹ •
    !₂[q 0 * Real.sqrt (1 - (2 * q 1 - 1) ^ 2), 2 * q 1 - 1, Real.sqrt (1 - (2 * q 1 - 1) ^ 2)]

/-- The inverse, into the plane. -/
def planePoint (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 / p 2, (1 + p 1 / Real.sqrt (p 1 ^ 2 + p 2 ^ 2)) / 2]

theorem pos_of_mem {q : EuclideanSpace ℝ (Fin 2)} (h : 0 < q 1) (h' : q 1 < 1) :
    0 < 1 - (2 * q 1 - 1) ^ 2 := by
  nlinarith

theorem vec_spec {q : EuclideanSpace ℝ (Fin 2)} (h : 0 < q 1) (h' : q 1 < 1) :
    ‖vec q‖ = 1 ∧ 0 < vec q 2 ∧ planePoint (vec q) = q := by
  have hp := pos_of_mem h h'
  set s := Real.sqrt (1 - (2 * q 1 - 1) ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs2 : s ^ 2 = 1 - (2 * q 1 - 1) ^ 2 := Real.sq_sqrt hp.le
  set r := Real.sqrt (q 0 ^ 2 * s ^ 2 + 1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = q 0 ^ 2 * s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have e0 : vec q 0 = r⁻¹ * (q 0 * s) := by simp [vec, ← hs, ← hr]
  have e1 : vec q 1 = r⁻¹ * (2 * q 1 - 1) := by simp [vec, ← hs, ← hr]
  have e2 : vec q 2 = r⁻¹ * s := by simp [vec, ← hs, ← hr]
  refine ⟨?_, by rw [e2]; positivity, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, e0, e1, e2]
    field_simp
    linear_combination hs2 - hr2
  · have hd : Real.sqrt (vec q 1 ^ 2 + vec q 2 ^ 2) = r⁻¹ := by
      rw [show vec q 1 ^ 2 + vec q 2 ^ 2 = r⁻¹ ^ 2 by
        rw [e1, e2]; linear_combination r⁻¹ ^ 2 * hs2]
      exact Real.sqrt_sq (inv_pos.2 hr0).le
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [planePoint, e0, e2]
      field_simp
    · show (1 + vec q 1 / Real.sqrt (vec q 1 ^ 2 + vec q 2 ^ 2)) / 2 = q 1
      rw [hd, e1]
      field_simp
      ring

theorem planePoint_spec {p : EuclideanSpace ℝ (Fin 3)} (hn : ‖p‖ = 1) (h : 0 < p 2) :
    0 < planePoint p 1 ∧ planePoint p 1 < 1 ∧ vec (planePoint p) = p := by
  have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using this
  set d := Real.sqrt (p 1 ^ 2 + p 2 ^ 2) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : |p 1 / d| < 1 := by
    rw [abs_div, abs_of_pos hd0, div_lt_one hd0]
    nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
  rw [abs_lt] at hlt
  have h1 : planePoint p 1 = (1 + p 1 / d) / 2 := by simp [planePoint, ← hd]
  have h0 : planePoint p 0 = p 0 / p 2 := by simp [planePoint]
  refine ⟨by rw [h1]; linarith [hlt.1], by rw [h1]; linarith [hlt.2], ?_⟩
  have hW : 2 * planePoint p 1 - 1 = p 1 / d := by rw [h1]; ring
  have hs : Real.sqrt (1 - (p 1 / d) ^ 2) = p 2 / d := by
    rw [show 1 - (p 1 / d) ^ 2 = (p 2 / d) ^ 2 by field_simp; linear_combination hd2]
    exact Real.sqrt_sq (by positivity)
  have hr : Real.sqrt ((p 0 / p 2) ^ 2 * (p 2 / d) ^ 2 + 1) = d⁻¹ := by
    rw [show (p 0 / p 2) ^ 2 * (p 2 / d) ^ 2 + 1 = d⁻¹ ^ 2 by
      field_simp
      linear_combination hsum + hd2]
    exact Real.sqrt_sq (inv_pos.2 hd0).le
  refine PiLp.ext fun i => ?_
  simp only [vec, h0, hW, hs, hr, inv_inv]
  fin_cases i <;> simp <;> field_simp

/-- The map onto the upper hemisphere. -/
def toSphere (m : GluingPattern.Carrier.{0} P) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec m.down.1.1, mem_sphere_zero_iff_norm.2 (vec_spec (mem_strip P m).1 (mem_strip P m).2.1).1⟩

/-- The inverse of the map onto the upper hemisphere, with a fixed value off it. -/
def ofSphereVal (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < (p : EuclideanSpace ℝ (Fin 3)) 2 then planePoint p else !₂[0, 1 / 2]

theorem ofSphereVal_mem (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 < ofSphereVal p 1 ∧ ofSphereVal p 1 < 1 := by
  unfold ofSphereVal
  split_ifs with h
  · exact ⟨(planePoint_spec (mem_sphere_zero_iff_norm.1 p.2) h).1,
      (planePoint_spec (mem_sphere_zero_iff_norm.1 p.2) h).2.1⟩
  · norm_num

/-- The inverse of the map onto the upper hemisphere. -/
def ofSphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    GluingPattern.Carrier.{0} P :=
  ULift.up ⟨(ofSphereVal p, 0), Or.inl ⟨(ofSphereVal_mem p).1, (ofSphereVal_mem p).2, rfl⟩⟩

theorem ofSphere_toSphere (m : GluingPattern.Carrier.{0} P) : ofSphere P (toSphere P m) = m := by
  obtain ⟨-, h2, h3⟩ := vec_spec (mem_strip P m).1 (mem_strip P m).2.1
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ (mem_strip P m).2.2.symm))
  exact (if_pos (show 0 < (toSphere P m).1 2 from h2)).trans h3

theorem range_toSphere :
    range (toSphere P) = {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      0 < (p : EuclideanSpace ℝ (Fin 3)) 2} := by
  ext p
  constructor
  · rintro ⟨m, rfl⟩
    exact (vec_spec (mem_strip P m).1 (mem_strip P m).2.1).2.1
  · intro h
    refine ⟨ofSphere P p, Subtype.ext ?_⟩
    show vec (ofSphereVal p) = p
    rw [ofSphereVal, if_pos (show 0 < (p : EuclideanSpace ℝ (Fin 3)) 2 from h)]
    exact (planePoint_spec (mem_sphere_zero_iff_norm.1 p.2) h).2.2

theorem isOpen_range_toSphere : IsOpen (range (toSphere P)) := by
  rw [range_toSphere]
  exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)

theorem contDiffAt_vec {q : EuclideanSpace ℝ (Fin 2)} (h : 0 < q 1) (h' : q 1 < 1) :
    ContDiffAt ℝ ∞ vec q := by
  have hc : ∀ i : Fin 2, ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => q i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      Real.sqrt (1 - (2 * q 1 - 1) ^ 2)) q :=
    (contDiffAt_const.sub (((contDiffAt_const.mul (hc 1)).sub contDiffAt_const).pow 2)).sqrt
      (pos_of_mem h h').ne'
  refine ContDiffAt.smul (𝕜' := ℝ) ?_ ?_
  · refine ((((hc 0).pow 2).mul (hs.pow 2)).add contDiffAt_const).sqrt ?_ |>.inv ?_
    · positivity
    · exact (Real.sqrt_pos.2 (by positivity)).ne'
  · rw [contDiffAt_piLp]
    intro i
    fin_cases i
    · simpa using (hc 0).mul hs
    · simpa using (contDiffAt_const.mul (hc 1)).sub contDiffAt_const
    · simpa using hs

theorem contDiffAt_planePoint {p : EuclideanSpace ℝ (Fin 3)} (h : 0 < p 2) :
    ContDiffAt ℝ ∞ planePoint p := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p i) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hpos : 0 < p 1 ^ 2 + p 2 ^ 2 := by positivity
  unfold planePoint
  rw [contDiffAt_piLp]
  intro i
  fin_cases i
  · exact (hc 0).div (hc 2) h.ne'
  · exact ((contDiffAt_const.add ((hc 1).div
      ((((hc 1).pow 2).add ((hc 2).pow 2)).sqrt hpos.ne') (Real.sqrt_pos.2 hpos).ne'))).div_const 2

theorem contMDiff_toSphere :
    ContMDiff (orthantCorners ∅) (𝓡 2) ∞ (toSphere P) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hp : ContMDiff (orthantCorners ∅) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun m : GluingPattern.Carrier.{0} P => m.down.1.1) :=
    (orthantCorners ∅).contMDiff.comp
      (Manifold.contMDiff_of_atlas_eq (GluingPattern.atlas_eq_proj P) _)
  refine ContMDiff.codRestrict_sphere (f := fun m : GluingPattern.Carrier.{0} P => vec m.down.1.1)
    (fun m => ?_) fun m => mem_sphere_zero_iff_norm.2 (vec_spec (mem_strip P m).1
      (mem_strip P m).2.1).1
  exact (contDiffAt_vec (mem_strip P m).1 (mem_strip P m).2.1).contMDiffAt.comp
    (f := fun m : GluingPattern.Carrier.{0} P => m.down.1.1) m (hp m)

theorem contMDiffOn_ofSphere :
    ContMDiffOn (𝓡 2) (orthantCorners ∅) ∞ (ofSphere P) (range (toSphere P)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  intro p hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hnhds := (isOpen_range_toSphere P).mem_nhds hp
  rw [range_toSphere] at hp
  have hval : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => planePoint q) p :=
    (contDiffAt_planePoint hp).contMDiffAt.comp p (contMDiff_coe_sphere p)
  have hev : (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (ofSphere P q).down.1) =ᶠ[nhds p] fun q => (planePoint q, (0 : ℝ)) := by
    filter_upwards [hnhds] with q hq
    rw [range_toSphere] at hq
    exact congrArg (Prod.mk · (0 : ℝ)) (if_pos (show 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 from hq))
  have hcont : ContinuousAt (ofSphere P) p :=
    continuous_uliftUp.continuousAt.comp ((Topology.IsInducing.subtypeVal.continuousAt_iff).2
      ((hval.continuousAt.prodMk continuousAt_const).congr hev.symm))
  rw [Manifold.contMDiffAt_iff_comp_of_atlas_eq (GluingPattern.atlas_eq_proj P) hcont]
  refine ((orthantCorners ∅).contMDiffOn_symm.contMDiffAt ?_).comp p hval
    |>.congr_of_eventuallyEq ?_
  · simp [range_orthantCorners]
  · filter_upwards [hev] with q hq
    exact Subtype.ext (congrArg Prod.fst hq)

/-- The lower closed hemisphere is a closed disc. -/
def lowerHomeomorph :
    ↥(range (toSphere P))ᶜ ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun p := ⟨!₂[(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1], by
    have h := mem_sphere_zero_iff_norm.1 p.1.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at h ⊢
    simp
    nlinarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)]⟩
  invFun x := ⟨⟨!₂[(x.1 : EuclideanSpace ℝ (Fin 2)) 0, x.1 1, -Real.sqrt (1 - ‖x.1‖ ^ 2)], by
      have h : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      have h2 := Real.sq_sqrt (show 0 ≤ 1 - ‖x.1‖ ^ 2 by nlinarith [norm_nonneg x.1])
      simp [Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq] at h2 ⊢
      linarith⟩, by
      rw [range_toSphere]
      simp⟩
  left_inv p := by
    have hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := by
      simpa [range_toSphere] using p.2
    have h := mem_sphere_zero_iff_norm.1 p.1.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp [Fin.sum_univ_three] at h
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i
    · simp
    · simp
    · simp [EuclideanSpace.real_norm_sq_eq]
      rw [show 1 - ((p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2)
        = (-(p.1 : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 by linarith [h],
        Real.sqrt_sq (by linarith), neg_neg]
  right_inv x := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The map onto the upper hemisphere, bundled. -/
def embedding :
    C(GluingPattern.Carrier.{0} P, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨toSphere P, (contMDiff_toSphere P).continuous⟩

theorem isLocalDiffeomorph_toSphere :
    IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ (toSphere P) := by
  have hinv := contMDiffOn_ofSphere P
  refine isLocalDiffeomorph_of_contMDiffOn_inverse (contMDiff_toSphere P) (fun U hU => ?_) hinv
    (ofSphere_toSphere P)
  have h : toSphere P '' U = range (toSphere P) ∩ ofSphere P ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, rfl⟩, show ofSphere P (toSphere P m) ∈ U by rwa [ofSphere_toSphere]⟩
    · rintro ⟨⟨m, rfl⟩, hm⟩
      exact ⟨m, by simpa [ofSphere_toSphere] using hm, rfl⟩
  rw [h]
  exact hinv.continuousOn.isOpen_inter_preimage (isOpen_range_toSphere P) hU

theorem preconnectedSpace_carrier : PreconnectedSpace (GluingPattern.Carrier.{0} P) := by
  have hc : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < p.1 1 ∧ p.1 1 < 1 ∧ p.2 = 0} := by
    have h1 : IsLinearMap ℝ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.1 1 :=
      IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
    have h2 : IsLinearMap ℝ fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 :=
      IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
    exact (convex_halfSpace_gt h1 0).inter ((convex_halfSpace_lt h1 1).inter
      (convex_hyperplane h2 0))
  have he : GluingPattern.points P =
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < p.1 1 ∧ p.1 1 < 1 ∧ p.2 = 0} :=
    Subset.antisymm (fun p hp => hp.resolve_right fun ⟨i, _⟩ => i.elim0) fun p hp => Or.inl hp
  have : PreconnectedSpace ↥(GluingPattern.points P) :=
    Subtype.preconnectedSpace (he ▸ hc.isPreconnected)
  exact (Homeomorph.ulift (X := ↥(GluingPattern.points P))).symm.surjective.denseRange
    |>.preconnectedSpace (Homeomorph.ulift.symm.continuous)

end Hemisphere

/-- Some orientation of the sphere is reversed by an open embedding of the surface of the empty
pattern whose complement is a closed disc. -/
theorem exists_hemisphereEmbedding (P : Surface.GluingPattern 0) :
    ∃ (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : C(GluingPattern.Carrier.{0} P, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      Topology.IsOpenEmbedding e ∧ IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ e ∧
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (GluingPattern.atlas_eq_proj.{0} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses o e ∧
      Nonempty (↥(range e)ᶜ ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hd := Hemisphere.isLocalDiffeomorph_toSphere P
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} P) :=
    IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 2) 1 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsManifold.of_le (n := ∞) (by simp)
  have := Hemisphere.preconnectedSpace_carrier P
  have hbij : ∀ x, Function.Bijective
      (mfderiv (orthantCorners ∅) (𝓡 2) (Hemisphere.toSphere P) x) := fun x =>
    ((hd x).mfderivToContinuousLinearEquiv (by simp)).bijective
  set oP := Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
    (GluingPattern.atlas_eq_proj.{0} P) ((Manifold.Orientation.euclidean 2).toFun 0)
  let pull := fun o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
    Manifold.Orientation.comap o (Hemisphere.toSphere P) (hd.contMDiff.of_le (by simp)) hbij
  have hpres : ∀ o, (pull o).Preserves o (Hemisphere.toSphere P) := fun o =>
    Manifold.Orientation.preserves_comap o _ _ _
  obtain ⟨o, ho⟩ : ∃ o, pull (-o) = oP := by
    have hdich : ∀ o, oP = pull o ∨ oP = -pull o := fun o => by
      have hinj : ∀ a b : Manifold.Orientation (orthantCorners ∅) (GluingPattern.Carrier.{0} P),
          a.toFun = b.toFun → a = b := by
        rintro ⟨f, hf⟩ ⟨g, hg⟩ rfl
        rfl
      rcases Manifold.eq_or_eq_neg_of_eventually_map_tangentCoordChange (orthantCorners ∅) oP.toFun
        (pull o).toFun oP.locally_const (pull o).locally_const with h | h
      · exact Or.inl (hinj _ _ (funext h))
      · exact Or.inr (hinj _ _ (funext h))
    let o₁ := Manifold.sphereOrientation 2
    rcases hdich (-o₁) with h | h
    · exact ⟨o₁, h.symm⟩
    rcases hdich (- -o₁) with h' | h'
    · exact ⟨-o₁, h'.symm⟩
    exfalso
    let x : GluingPattern.Carrier.{0} P :=
      ULift.up ⟨(!₂[0, 1 / 2], 0), Or.inl ⟨by norm_num, by norm_num, rfl⟩⟩
    have e : (pull (-o₁)).toFun x = (pull (- -o₁)).toFun x :=
      neg_injective (congrArg (fun o : Manifold.Orientation _ _ => o.toFun x) (h.symm.trans h'))
    exact (Module.Ray.ne_neg_self _) ((_root_.Orientation.congr _).symm.injective e)
  refine ⟨o, Hemisphere.embedding P, ⟨?_, ?_⟩, hd, ?_, ⟨Hemisphere.lowerHomeomorph P⟩⟩
  · exact (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (Hemisphere.embedding P).continuous
      (Function.LeftInverse.injective (Hemisphere.ofSphere_toSphere P)) hd.isOpenMap).toIsEmbedding
  · exact Hemisphere.isOpen_range_toSphere P
  · rw [← ho]
    exact hpres (-o)

end DefectTQFT.AGS
