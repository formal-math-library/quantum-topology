/-
The cusp of the orbit space of the figure-eight group below a small depth.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspChart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation

/-!
# The cusp of the figure-eight orbit space in depth coordinates

The depth of a point is invariant under the group, so it is a function on the orbit space.  The
points of depth below the slice bound form an open product of a torus and a line, the line being
read from the depth, and a loop of that torus which bounds a disc in the orbit space is
null-homotopic in the torus.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.orbitDepth`
* `Canon.UpperHalfSpace3.FigureEight.isOpenEmbedding_depthChart`
* `Canon.UpperHalfSpace3.FigureEight.nullhomotopic_of_depthChart_disc`
-/

noncomputable section

open Set Topology Real Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt Surgery
open scoped QuadraticAlgebra

/-- The depth of an orbit. -/
def orbitDepth : OrbitSpace → ℝ :=
  Quotient.lift depth fun a b hab => by
    obtain ⟨γ, rfl⟩ := MulAction.orbitRel_apply.1 hab
    exact depth_smul γ b

theorem orbitDepth_orbit (p : UpperHalfSpace3) : orbitDepth (orbit p) = depth p := rfl

theorem continuous_orbitDepth : Continuous orbitDepth := continuous_depth.quotient_lift _

/-- A point of depth below the slice bound has a translate above height two. -/
theorem exists_high_orbit {y : OrbitSpace} (hy : orbitDepth y < sliceBound) :
    ∃ p, 2 < p.height ∧ orbit p = y := by
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective y
  obtain ⟨⟨γ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  change depth (γ • develop i u) < sliceBound at hy
  rw [depth_eq γ i hu, ha, sliceBound] at hy
  refine ⟨cornerWord groupPairing i a • develop i u,
    lt_height_cornerWord_smul two_pos.le i a hu (by norm_num; linarith),
    orbit_eq_orbit.2 ⟨cornerWord groupPairing i a * γ⁻¹, ?_⟩⟩
  rw [mul_smul, inv_smul_smul]

/-- The depth at a place on the line, one half of the bound at zero. -/
def depthLevel (t : ℝ) : ℝ := sliceBound / (1 + exp t)

theorem depthLevel_mem (t : ℝ) : depthLevel t ∈ Ioo 0 sliceBound := by
  have hb : (0 : ℝ) < sliceBound := by norm_num [sliceBound]
  exact ⟨by unfold depthLevel; positivity, div_lt_self hb (by linarith [exp_pos t])⟩

theorem depthLevel_zero : depthLevel 0 = 1 / 100 := by norm_num [depthLevel, sliceBound]

theorem depthLevel_injective : Function.Injective depthLevel := fun s t h => by
  have hb : sliceBound ≠ 0 := by norm_num [sliceBound]
  rw [depthLevel, depthLevel, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hb, _root_.inv_inj,
    add_right_inj] at h
  exact exp_injective h

theorem depthLevel_le_iff {t : ℝ} : depthLevel t ≤ 1 / 100 ↔ 0 ≤ t := by
  rw [← depthLevel_zero, depthLevel, depthLevel,
    div_le_div_iff_of_pos_left (by norm_num [sliceBound]) (by positivity) (by positivity),
    add_le_add_iff_left, exp_le_exp]

theorem depthLevel_lt_iff {t : ℝ} : depthLevel t < 1 / 100 ↔ 0 < t := by
  rw [lt_iff_le_and_ne, depthLevel_le_iff, ← depthLevel_zero, depthLevel_injective.ne_iff,
    lt_iff_le_and_ne, ne_comm]

theorem exists_depthLevel_eq {e : ℝ} (he : e ∈ Ioo 0 sliceBound) : ∃ t, depthLevel t = e := by
  refine ⟨log (sliceBound / e - 1), ?_⟩
  rw [depthLevel, exp_log (sub_pos.2 ((one_lt_div he.1).2 he.2)), add_sub_cancel,
    div_div_cancel₀ (show sliceBound ≠ 0 by norm_num [sliceBound])]

/-- The point of the plane with given coordinates in the longitude and the meridian. -/
def planePoint (v : ℝ × ℝ) : ℂ := v.1 * toComplex longitude + v.2 * 1

/-- The coordinates of a point of the plane. -/
def planeCoords (z : ℂ) : ℝ × ℝ := (z.im / (2 * √3), z.re)

theorem planePoint_planeCoords (z : ℂ) : planePoint (planeCoords z) = z := by
  refine Complex.ext ?_ ?_ <;>
    simp [planePoint, planeCoords, toComplex_longitude, -Complex.ofReal_div]

/-- The point of the cusp over a point of the torus at a place on the line. -/
def depthChart (x : Torus × ℝ) : OrbitSpace :=
  orbit (slicePoint (depthLevel x.2)
    (planePoint (Complex.arg x.1.1 / (2 * π), Complex.arg x.1.2 / (2 * π))))

/-- The chart, lifted to the coordinate plane. -/
theorem depthChart_torusExp (v : ℝ × ℝ) (t : ℝ) :
    depthChart (Gaussian.torusExp v, t) = orbit (slicePoint (depthLevel t) (planePoint v)) := by
  have hv : Gaussian.torusExp (Complex.arg (Gaussian.torusExp v).1 / (2 * π),
      Complex.arg (Gaussian.torusExp v).2 / (2 * π)) = Gaussian.torusExp v := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Gaussian.torusExp, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), Circle.exp_arg]
  obtain ⟨m, n, hmn⟩ := Gaussian.exists_eq_add_of_torusExp_eq hv
  refine orbit_eq_orbit.2 ⟨toGroup (cuspShift n m), ?_⟩
  rw [toGroup_cuspShift_smul, ← slicePoint_add (depthLevel_mem t)]
  refine congrArg (slicePoint _) ?_
  rw [hmn]
  simp only [planePoint, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem orbitDepth_depthChart (x : Torus × ℝ) : orbitDepth (depthChart x) = depthLevel x.2 :=
  (slicePoint_spec (depthLevel_mem _) _).2.2

/-- A high point of small depth is the chart's value at its coordinates. -/
theorem depthChart_of_high {p : UpperHalfSpace3} (hp : 2 < p.height) {t : ℝ}
    (ht : depthLevel t = depth p) :
    depthChart (Gaussian.torusExp (planeCoords p.base), t) = orbit p := by
  rw [depthChart_torusExp, planePoint_planeCoords, ht,
    slicePoint_eq hp (ht ▸ (depthLevel_mem t).2)]

theorem injective_depthChart : Function.Injective depthChart := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
  obtain ⟨u, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective w
  obtain rfl : s = t := depthLevel_injective (by
    simpa [orbitDepth_depthChart] using congrArg orbitDepth h)
  rw [depthChart_torusExp, depthChart_torusExp] at h
  obtain ⟨γ, hγ⟩ := orbit_eq_orbit.1 h
  obtain ⟨hu3, hub, -⟩ := slicePoint_spec (depthLevel_mem s) (planePoint u)
  obtain ⟨hv3, hvb, -⟩ := slicePoint_spec (depthLevel_mem s) (planePoint v)
  obtain ⟨n, j, rfl⟩ := eq_cuspShift_of_height (γ := γ)
    (p := slicePoint (depthLevel s) (planePoint u)) (by linarith) (by rw [hγ]; linarith)
  have hb := congrArg UpperHalfSpace3.base hγ
  rw [toGroup_cuspShift_smul, translationMatrix_smul_base, hub, hvb] at hb
  have hi := congrArg Complex.im hb
  have hr := congrArg Complex.re hb
  simp [planePoint, toComplex_longitude] at hi hr
  refine Prod.ext (Prod.ext (Circle.exp_eq_exp.2 ⟨j, ?_⟩) (Circle.exp_eq_exp.2 ⟨n, ?_⟩)) rfl
  · have : v.1 = u.1 + j := by
      refine mul_right_cancel₀ (show 2 * √3 ≠ 0 by positivity) ?_
      linarith
    rw [this]; ring
  · rw [← hr]; ring

theorem continuous_depthChart : Continuous depthChart := by
  refine (Gaussian.isOpenQuotientMap_torusExp.prodMap IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
  rw [show depthChart ∘ Prod.map Gaussian.torusExp id = fun x : (ℝ × ℝ) × ℝ =>
      orbit (slicePoint (depthLevel x.2) (planePoint x.1)) from
    funext fun x => depthChart_torusExp x.1 x.2]
  refine continuous_orbit.comp (continuousOn_slicePoint.comp_continuous
    (Continuous.prodMk ?_ ?_) fun x => ⟨depthLevel_mem _, trivial⟩)
  · exact continuous_const.div (by fun_prop) fun x => by positivity
  · exact (by fun_prop :
      Continuous fun x : (ℝ × ℝ) × ℝ => (x.1.1 : ℂ) * toComplex longitude + x.1.2 * 1)

/-- The points of depth below the bound are those of the chart. -/
theorem range_depthChart : range depthChart = {y | orbitDepth y < sliceBound} := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact (orbitDepth_depthChart x).trans_lt (depthLevel_mem _).2
  · obtain ⟨p, hp, rfl⟩ := exists_high_orbit hy
    obtain ⟨t, ht⟩ := exists_depthLevel_eq ⟨depth_pos p, hy⟩
    exact ⟨_, depthChart_of_high hp ht⟩

theorem isOpenEmbedding_depthChart : IsOpenEmbedding depthChart := by
  refine .of_continuous_injective_isOpenMap continuous_depthChart injective_depthChart
    fun W hW => ?_
  set S : Set UpperHalfSpace3 := {p | 2 < p.height ∧ depth p < sliceBound}
  let F : UpperHalfSpace3 → Torus × ℝ := fun p =>
    (Gaussian.torusExp (planeCoords p.base), log (sliceBound / depth p - 1))
  have hS : IsOpen S :=
    (isOpen_lt continuous_const continuous_height).inter
      (isOpen_lt continuous_depth continuous_const)
  have hF : ContinuousOn F S := by
    refine ContinuousOn.prodMk (Continuous.continuousOn ?_) ?_
    · exact Gaussian.isOpenQuotientMap_torusExp.continuous.comp
        ((by unfold planeCoords; fun_prop : Continuous planeCoords).comp continuous_base)
    · refine ((continuousOn_const.div continuous_depth.continuousOn
        fun p _ => (depth_pos p).ne').sub continuousOn_const).log fun p hp => ?_
      exact (sub_pos.2 ((one_lt_div (depth_pos p)).2 hp.2)).ne'
  have hlevel : ∀ p ∈ S, depthLevel (F p).2 = depth p := fun p hp => by
    show depthLevel (log _) = _
    rw [depthLevel, exp_log (sub_pos.2 ((one_lt_div (depth_pos p)).2 hp.2)), add_sub_cancel,
      div_div_cancel₀ (show sliceBound ≠ 0 by norm_num [sliceBound])]
  have himage : depthChart '' W = orbit '' (S ∩ F ⁻¹' W) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h3, -, hd⟩ := slicePoint_spec (depthLevel_mem x.2)
        (planePoint (Complex.arg x.1.1 / (2 * π), Complex.arg x.1.2 / (2 * π)))
      set p := slicePoint (depthLevel x.2)
        (planePoint (Complex.arg x.1.1 / (2 * π), Complex.arg x.1.2 / (2 * π)))
      have hpS : p ∈ S := ⟨by linarith, hd.trans_lt (depthLevel_mem _).2⟩
      have hFp : F p = x := injective_depthChart (depthChart_of_high hpS.1 (hlevel p hpS))
      exact ⟨p, ⟨hpS, show F p ∈ W from hFp.symm ▸ hx⟩, rfl⟩
    · rintro _ ⟨p, ⟨hp, hFp⟩, rfl⟩
      exact ⟨F p, hFp, depthChart_of_high hp.1 (hlevel p hp)⟩
  rw [himage]
  exact isOpenMap_quotient_mk'_mul _ (hF.isOpen_inter_preimage hS hW)

/-- A loop of the torus of depth `1/100` that bounds a disc in the orbit space is null-homotopic
in the torus. -/
theorem nullhomotopic_of_depthChart_disc (μ : C(Circle, Torus)) (D : C(ℂ, OrbitSpace))
    (hD : ∀ z : Circle, D z = depthChart (μ z, 0)) : μ.Nullhomotopic := by
  have := isUniformizingGroup_figureEightGroup.properlyDiscontinuous
  have : IsCancelSMul figureEightGroup UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2
      isUniformizingGroup_figureEightGroup.eq_one_of_smul_eq
  have hcov : IsCoveringMap orbit :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := figureEightGroup) (E := UpperHalfSpace3)).isCoveringMap
  obtain ⟨v, hv⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective (μ 1)
  set p₀ := slicePoint (depthLevel 0) (planePoint v)
  obtain ⟨L, ⟨hL₀, hL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts D ((1 : Circle) : ℂ) p₀
    (by rw [hD, ← hv, depthChart_torusExp])
  let w : C(Circle, UpperHalfSpace3) := L.comp ⟨(↑), by fun_prop⟩
  have hw : ∀ z, orbit (w z) = depthChart (μ z, 0) := fun z => (congrFun hL _).trans (hD z)
  have hdepth : ∀ z, depth (w z) = depthLevel 0 := fun z => by
    rw [← orbitDepth_orbit, hw, orbitDepth_depthChart]
  have hA : {z | 2 < (w z).height} = univ := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine IsClopen.eq_univ ⟨?_, isOpen_lt continuous_const
      (continuous_height.comp w.continuous)⟩ ⟨1, ?_⟩
    · rw [show {z | 2 < (w z).height} = {z | 3 ≤ (w z).height} from Set.ext fun z =>
        ⟨fun h => (three_lt_height h ((hdepth z).trans_lt (depthLevel_mem 0).2)).le,
          fun h => lt_of_lt_of_le (show (2 : ℝ) < 3 by norm_num) h⟩]
      exact isClosed_le continuous_const (continuous_height.comp w.continuous)
    · show 2 < (L ((1 : Circle) : ℂ)).height
      rw [hL₀]
      linarith [(slicePoint_spec (depthLevel_mem 0) (planePoint v)).1]
  let P : C(ℝ × ℝ, Torus) := ⟨Gaussian.torusExp, Gaussian.isOpenQuotientMap_torusExp.continuous⟩
  let c : C(Circle, ℝ × ℝ) := ⟨fun z => planeCoords (w z).base,
    (by unfold planeCoords; fun_prop : Continuous planeCoords).comp
      (continuous_base.comp w.continuous)⟩
  obtain rfl : μ = P.comp c := ContinuousMap.ext fun z => (congrArg Prod.fst
    (injective_depthChart ((depthChart_of_high (hA.ge (mem_univ z)) (hdepth z).symm).trans
      (hw z)))).symm
  exact ((id_nullhomotopic (ℝ × ℝ)).comp_left c).comp_right P

end Canon.UpperHalfSpace3.FigureEight

end
