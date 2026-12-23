/-
The order of a section of the contact planes at a transverse zero.
-/
import Canon.Lemmas.EmbeddedContact.Index.FrameCoord

/-!
# Orders at transverse zeros

A section of the contact planes along a map of a surface is, in a frame along the map, a complex
function.  At a transverse zero its order is the sign of the zero.

## Main results

* `EmbeddedContact.hasOrder_sign_det`: the order at a zero with invertible derivative.
* `EmbeddedContact.hasOrder_zeroSign`: the order of a section at a transverse zero.
-/

open Complex Filter Manifold3 Set Topology Asymptotics
open scoped ContDiff Manifold ComplexConjugate
open BorderedFloer.Strips.Adjunction

noncomputable section

namespace EmbeddedContact

section Plane

variable {G : ℂ → ℂ} {a : ℂ}

/-- The conjugate function has the opposite order. -/
theorem hasOrder_conj {m : ℤ} (h : HasOrder G a m) : HasOrder (fun z => conj (G z)) a (-m) := by
  obtain ⟨R, L, hL, he⟩ := h
  refine ⟨R, fun w => conj (L w), continuous_conj.comp_continuousOn hL, fun w hw => ⟨?_, ?_⟩⟩
  · exact (congrArg conj (he w hw).1).trans (exp_conj _).symm
  · exact (congrArg conj (he w hw).2).trans (by simp [map_ofNat])

/-- The order at a zero with invertible derivative is the sign of the determinant. -/
theorem hasOrder_sign_det {L : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt G L a) (h0 : G a = 0)
    (hL : L.det ≠ 0) (hc : ∀ᶠ z in 𝓝[≠] a, ContinuousAt G z) :
    HasOrder G a (SignType.sign L.det : ℤ) := by
  rcases lt_or_gt_of_ne hL with h | h
  · have h1 : HasOrder (fun z => conj (G z)) a 1 := by
      refine hasOrder_of_hasFDerivAt (conjCLE.toContinuousLinearMap.hasFDerivAt.comp a hd)
        (by rw [h0, map_zero]) ?_ (hc.mono fun z hz => continuous_conj.continuousAt.comp hz)
      have h2 : (conjCLE.toContinuousLinearMap.comp L).det = -L.det :=
        (LinearMap.det_comp _ _).trans (by
          rw [show LinearMap.det ((conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
            det_conjAe, neg_one_mul])
      rw [h2]
      exact neg_pos.2 h
    simpa [sign_neg h] using hasOrder_conj h1
  · simpa [sign_pos h] using hasOrder_of_hasFDerivAt hd h0 h hc

/-- The derivative, at a zero of `S`, of `S` under continuously changing linear maps. -/
theorem hasFDerivAt_clm_apply_of_eq_zero {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → E →L[ℝ] F} {S : H → E} {S' : H →L[ℝ] E} {x : H} (hA : ContinuousAt A x)
    (hS : HasFDerivAt S S' x) (h0 : S x = 0) :
    HasFDerivAt (fun y => A y (S y)) ((A x).comp S') x := by
  have h1 : (fun y => A y - A x) =o[𝓝 x] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 hA)
  have h2 : (fun y => (A y - A x) (S y)) =o[𝓝 x] fun y => y - x := by
    have h3 := h1.norm_left.mul_isBigO hS.isBigO_sub.norm_norm
    simp only [h0, sub_zero, one_mul] at h3
    exact ((IsBigO.of_bound' (.of_forall fun y => ((A y - A x).le_opNorm (S y)).trans
      (le_abs_self _))).trans_isLittleO h3).of_norm_right
  refine .of_isLittleO ((h2.add ((A x).isBigO_comp _ _ |>.trans_isLittleO hS.isLittleO)).congr_left
    fun y => ?_)
  simp [h0]

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

variable (α J) in
/-- The quotient of two sections of the contact planes along the map `f`. -/
def sectionRatio {X : Type*} (f : X → M) (w v : X → EuclideanSpace ℝ (Fin 3)) (x : X) : ℂ :=
  planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α (f x)) (J (f x)) (w x) (v x)

section Algebra

variable {X : Type*} {f : X → M} {w v s : X → EuclideanSpace ℝ (Fin 3)} {x : X}

/-- Quotients of sections multiply. -/
theorem sectionRatio_mul (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : α (f x) (fun _ => w x) = 0) (hw0 : w x ≠ 0) (hv : α (f x) (fun _ => v x) = 0)
    (hv0 : v x ≠ 0) (hs : α (f x) (fun _ => s x) = 0) :
    sectionRatio α J f w s x = sectionRatio α J f w v x * sectionRatio α J f v s x := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (f x)
  exact h.planeCoord_mul ((hA _).symm.trans hw) hw0 ((hA _).symm.trans hv) hv0
    ((hA _).symm.trans hs)

/-- The quotient of a vector by itself is one. -/
theorem sectionRatio_self (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : α (f x) (fun _ => w x) = 0) (hw0 : w x ≠ 0) : sectionRatio α J f w w x = 1 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (f x)
  exact h.planeCoord_self ((hA _).symm.trans hw) hw0

/-- The quotient of two vectors that are not zero is not zero. -/
theorem sectionRatio_ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : α (f x) (fun _ => w x) = 0) (hw0 : w x ≠ 0) (hv : α (f x) (fun _ => v x) = 0)
    (hv0 : v x ≠ 0) : sectionRatio α J f w v x ≠ 0 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ (f x)
  exact h.planeCoord_ne_zero ((hA _).symm.trans hw) hw0 ((hA _).symm.trans hv) hv0

end Algebra

/-- The chart at a point takes punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_chartAt {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (z : D) :
    Tendsto (chartAt ℂ z) (𝓝[≠] z) (𝓝[≠] (chartAt ℂ z z)) := by
  have h := mem_chart_source ℂ z
  refine tendsto_nhdsWithin_iff.2
    ⟨((chartAt ℂ z).continuousAt h).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ z).open_source.mem_nhds h), self_mem_nhdsWithin]
    with w hw hne h' using hne ((chartAt ℂ z).injOn hw h h')

variable {D : Type*} [TopologicalSpace D] {f : D → M} {w s : D → EuclideanSpace ℝ (Fin 3)} {z : D}

/-- The quotient of continuous sections is continuous. -/
theorem continuousAt_sectionRatio (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z)
    (hs : ContinuousAt (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z)
    (hwk : α (f z) (fun _ => w z) = 0) (hw0 : w z ≠ 0) :
    ContinuousAt (sectionRatio α J f w s) z :=
  (continuousWithinAt_univ _ _).1 (continuousWithinAt_planeCoord hα hJ hw.continuousWithinAt
    hs.continuousWithinAt hwk hw0)

/-- A continuous section without a zero at a point has none near it. -/
theorem eventually_ne_zero
    (hw : ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z) (h0 : w z ≠ 0) :
    ∀ᶠ z' in 𝓝 z, w z' ≠ 0 := by
  obtain ⟨-, h1⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hw
  have h2 : tangentCoordChange (𝓡 3) (f z) (f z) (f z) (w z) ≠ 0 := by
    rwa [tangentCoordChange_self (mem_extChartAt_source _)]
  filter_upwards [h1.eventually_ne h2] with z' hz' h3
  exact hz' ((congrArg (tangentCoordChange (𝓡 3) (f z') (f z) (f z')) h3).trans (map_zero _))

/-- In the chart at a point quotients of continuous sections are continuous near it. -/
theorem eventually_continuousAt_sectionRatio [ChartedSpace ℂ D] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hw : ∀ᶠ z' in 𝓝 z, ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => w z') = 0) (hw0 : w z ≠ 0)
    (hs : ∀ᶠ z' in 𝓝 z, ContinuousAt (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z') :
    ∀ᶠ ζ in 𝓝 (chartAt ℂ z z),
      ContinuousAt (fun ζ => sectionRatio α J f w s ((chartAt ℂ z).symm ζ)) ζ := by
  have h1 := (chartAt ℂ z).map_source (mem_chart_source ℂ z)
  have h2 := ((chartAt ℂ z).continuousAt_symm h1).tendsto
  rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h2
  filter_upwards [(chartAt ℂ z).open_target.mem_nhds h1, h2.eventually
    (hw.and (hs.and (eventually_ne_zero hw.self_of_nhds.1 hw0)))] with ζ hζ h
  exact ContinuousAt.comp (g := sectionRatio α J f w s) (continuousAt_sectionRatio hα hJ h.1.1
    h.2.1 h.1.2 h.2.2) ((chartAt ℂ z).continuousAt_symm hζ)

/-- The derivative, in the chart at a zero, of the quotient by a section without a zero there; its
determinant has the sign of the zero. -/
theorem exists_hasFDerivAt_sectionRatio [ChartedSpace ℂ D] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hw : ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z)
    (hwk : α (f z) (fun _ => w z) = 0) (hw0 : w z ≠ 0)
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z) (h0 : s z = 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun ζ => sectionRatio α J f w s ((chartAt ℂ z).symm ζ)) L
      (chartAt ℂ z z) ∧ (SignType.sign L.det : ℤ) = zeroSign α f s z := by
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_planeCoord_eq hα hJ (f z)
  set e := chartAt ℂ z
  have ha : e.symm (e z) = z := e.left_inv (mem_chart_source ℂ z)
  have hec : ContinuousAt e.symm (e z) := e.continuousAt_symm (e.map_source (mem_chart_source ℂ z))
  obtain ⟨hf, hw'⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hw
  obtain ⟨-, hs'⟩ := Bundle.contMDiffAt_totalSpace.1 hs
  let S (ζ : ℂ) : EuclideanSpace ℝ (Fin 3) :=
    tangentCoordChange (𝓡 3) (f (e.symm ζ)) (f z) (f (e.symm ζ)) (s (e.symm ζ))
  have hS : HasFDerivAt S (sectionDeriv f s z) (e z) := by
    have h1 := (hs'.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h1
    exact hasFDerivWithinAt_univ.1
      (show HasFDerivWithinAt S (sectionDeriv f s z) univ (e z) from h1)
  let A (ζ : ℂ) := Φ (extChartAt (𝓡 3) (f z) (f (e.symm ζ)),
    tangentCoordChange (𝓡 3) (f (e.symm ζ)) (f z) (f (e.symm ζ)) (w (e.symm ζ)))
  have hA : ContinuousAt A (e z) :=
    ((hΦc (w z) hwk hw0).continuousAt.comp (f := fun z' => (extChartAt (𝓡 3) (f z) (f z'),
      tangentCoordChange (𝓡 3) (f z') (f z) (f z') (w z')))
        (((continuousAt_extChartAt (I := 𝓡 3) (f z)).comp hf).prodMk hw')).comp_of_eq hec ha
  refine ⟨(planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α (f z)) (J (f z))
    (w z)).comp (sectionDeriv f s z), ?_, ?_⟩
  · have h1 := hasFDerivAt_clm_apply_of_eq_zero hA hS (by
      simp only [S, ha, h0]
      exact map_zero _)
    refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hec.eventually (by
        rw [ha]; exact hf (extChartAt_source_mem_nhds (I := 𝓡 3) (f z)))] with ζ hζ
      exact (hΦ _ hζ _ _).symm
    · refine ContinuousLinearMap.ext fun h => ?_
      refine Eq.trans ?_ (hΦ (f z) (mem_extChartAt_source _) (w z) (sectionDeriv f s z h))
      simp only [A, ha]
      exact congrArg (Φ _) (tangentCoordChange_self (mem_extChartAt_source _)).symm
  · obtain ⟨B, R, hB, hc⟩ := exists_isComplexPlane hα hJ (f z)
    rw [hc.det_planeCoord_comp ((hB _).symm.trans hwk) hw0 (sectionDeriv f s z), div_eq_mul_inv,
      sign_mul, sign_pos (inv_pos.2 (hc.form_pos _ ((hB _).symm.trans hwk) hw0)), mul_one]
    rfl

/-- **The order at a transverse zero** of a section is its sign. -/
theorem hasOrder_zeroSign [ChartedSpace ℂ D] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hw : ∀ᶠ z' in 𝓝 z, ContinuousAt (fun z => (⟨f z, w z⟩ : TangentBundle (𝓡 3) M)) z' ∧
      α (f z') (fun _ => w z') = 0) (hw0 : w z ≠ 0)
    (hs : ∀ᶠ z' in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) z')
    (h0 : s z = 0) (hz : zeroSign α f s z ≠ 0) :
    HasOrder (fun ζ => sectionRatio α J f w s ((chartAt ℂ z).symm ζ)) (chartAt ℂ z z)
      (zeroSign α f s z) := by
  obtain ⟨L, hL, hsign⟩ := exists_hasFDerivAt_sectionRatio hα hJ hw.self_of_nhds.1
    hw.self_of_nhds.2 hw0 hs.self_of_nhds h0
  rw [← hsign] at hz ⊢
  refine hasOrder_sign_det hL ?_ (fun h => hz (by rw [h]; simp)) (nhdsWithin_le_nhds
    (eventually_continuousAt_sectionRatio hα hJ hw hw0 (hs.mono fun _ h => h.continuousAt)))
  simp [sectionRatio, (chartAt ℂ z).left_inv (mem_chart_source ℂ z), h0]

end EmbeddedContact
