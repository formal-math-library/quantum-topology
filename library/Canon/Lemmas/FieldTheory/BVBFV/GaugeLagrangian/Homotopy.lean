/-
The homotopy whose kernel is a propagator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.DerivativeTerm
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.DiagonalFace
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.DualBases
import Canon.Lemmas.FieldTheory.BVBFV.GluingExact
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# The homotopy of a propagator

A propagator is the kernel of a homotopy between the identity and the projection on the residual
fields.  This is shown in its weak form: paired with a form `b` that vanishes on `∂₂M` and a form
`a` that vanishes on `∂₁M`, of complementary degrees.

## Main results

* `BVBFV.sum_stratumFace_kernelFactors`: the faces of the two-point space give `∫ b ∧ a`.
* `BVBFV.kernelPairing_homotopy`: **the homotopy.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open QuantisationTheory.BVBFV.TwoVertexThree
open FieldTheoryResults.BVBFV.BulkFaceExample (IsNormalisedAt)

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q : ℕ}
  {b : P.PointForm q} {a : P.PointForm p}
  {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}

/-- The stratum of both points. -/
def bothPoints : InteriorStratum 2 :=
  ⟨Finset.univ, le_refl 2⟩

/-- There is no other stratum in the interior. -/
theorem eq_bothPoints (T : InteriorStratum 2) : T = bothPoints :=
  Subtype.ext (Finset.eq_univ_of_card T.1 (le_antisymm (by simpa using T.1.card_le_univ) T.2))

/-- Its points in their order. -/
theorem points_bothPoints (i : Fin (0 + 2)) :
    (show Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2 from bothPoints.points) (Sum.inl i) = i :=
  (finSumEquivOfFinset_inl _ _ _).trans (congrFun (Finset.orderEmbOfFin_unique
    (s := (Finset.univ : Finset (Fin 2))) (k := 2) rfl (f := id) (fun _ => Finset.mem_univ _)
      strictMono_id) i).symm

private theorem continuous_basisDet {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] (d : Basis ι ℝ V) :
    Continuous fun v : ι → V => d.det v := by
  have h : ∀ i j, Continuous fun v : ι → V => d.toMatrix v i j := fun i j => by
    have h' : Continuous fun v : ι → V => d.coord i (v j) :=
      (d.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    exact h'
  simp only [Module.Basis.det_apply, Matrix.det_apply']
  exact continuous_finset_sum _ fun σ _ =>
    continuous_const.mul (continuous_finset_prod _ fun i _ => h (σ i) i)

private theorem frameSign_eq_of_iff
    {o o' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))))}
    {v v' : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1))}
    (h : (∃ d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))), ⇑d = v ∧ d.orientation = o) ↔
      ∃ d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))), ⇑d = v' ∧ d.orientation = o') :
    Manifold.frameSign o v = Manifold.frameSign o' v' := by
  unfold Manifold.frameSign
  by_cases h₁ : ∃ d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), ⇑d = v ∧ d.orientation = o
  · exact Eq.trans (if_pos h₁) (Eq.symm (if_pos (h.1 h₁)))
  · exact Eq.trans (if_neg h₁) (Eq.symm (if_neg fun h₂ => h₁ (h.2 h₂)))

private theorem frameSign_map
    (o o₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))))
    (A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (h : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) A o = o₀)
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1))) :
    Manifold.frameSign o v = Manifold.frameSign o₀ (fun i => A (v i)) := by
  refine frameSign_eq_of_iff ⟨?_, ?_⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.map A, funext fun i => by simp, (d.orientation_map A).trans h⟩
  · rintro ⟨d, hd, hd'⟩
    have hm : ∀ i, d.map A.symm i = A.symm (d i) := fun i => by simp
    have hdd : (d.map A.symm).map A = d := Module.Basis.eq_of_apply_eq fun i => by simp
    refine ⟨d.map A.symm, funext fun i => (hm i).trans
      ((congrArg A.symm (congrFun hd i)).trans (A.symm_apply_apply _)), ?_⟩
    refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) A).injective
      (((d.map A.symm).orientation_map A).symm.trans ?_)
    rw [hdd]
    exact hd'.trans h.symm

private theorem frameSign_of_det_pos
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))))
    (d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))))
    (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1)))
    (h : 0 < d.det v) : Manifold.frameSign o v = Manifold.frameSign o d := by
  have hv : LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = ⊤ := by
    have hu : IsUnit (d.det v) := isUnit_iff_ne_zero.2 h.ne'
    first
    | exact (Module.Basis.is_basis_iff_det d).2 hu
    | exact (is_basis_iff_det d).2 hu
    | (have li : LinearIndependent ℝ v :=
        by_contra fun hn => h.ne' (d.det.map_linearDependent v hn)
       exact ⟨li, li.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)⟩)
  obtain ⟨d', rfl⟩ : ∃ d' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), ⇑d' = v :=
    ⟨Module.Basis.mk hv.1 hv.2.ge, Module.Basis.coe_mk _ _⟩
  have ho : d.orientation = d'.orientation := (d.orientation_eq_iff_det_pos d').2 h
  refine frameSign_eq_of_iff ⟨?_, ?_⟩
  · rintro ⟨d₁, h₁, h₂⟩
    have h₃ : d₁ = d' := DFunLike.coe_injective h₁
    rw [h₃] at h₂
    exact ⟨d, rfl, ho.trans h₂⟩
  · rintro ⟨d₁, h₁, h₂⟩
    have h₃ : d₁ = d := DFunLike.coe_injective h₁
    rw [h₃] at h₂
    exact ⟨d', rfl, ho.symm.trans h₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- The sign of the frame of a chart is locally constant. -/
private theorem continuousOn_frameSign (c : P.M) :
    ContinuousOn (fun x : P.M => Manifold.frameSign (P.orientation.toFun x) fun i =>
      tangentCoordChange (𝓡∂ (n + 1)) c x x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ)))
      (extChartAt (𝓡∂ (n + 1)) c).source := by
  intro x₀ hx₀
  obtain ⟨e, he⟩ : ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), ∀ i, e i =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :=
    ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm), fun i => by simp⟩
  have hm₀ : x₀ ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source := mem_extChartAt_source x₀
  have hsrc : ∀ y : P.M, x₀ ∈ (extChartAt (𝓡∂ (n + 1)) y).source →
      (extChartAt (𝓡∂ (n + 1)) y).source ∈ 𝓝 x₀ := fun y hy =>
    (isOpen_extChartAt_source y).mem_nhds hy
  have hT : ∀ (w y z x : P.M) (v : EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ (extChartAt (𝓡∂ (n + 1)) w).source → x ∈ (extChartAt (𝓡∂ (n + 1)) y).source →
      x ∈ (extChartAt (𝓡∂ (n + 1)) z).source →
      tangentCoordChange (𝓡∂ (n + 1)) y z x (tangentCoordChange (𝓡∂ (n + 1)) w y x v) =
        tangentCoordChange (𝓡∂ (n + 1)) w z x v := fun w y z x v h₁ h₂ h₃ =>
    tangentCoordChange_comp ⟨⟨h₁, h₂⟩, h₃⟩
  have hI : ∀ (w x : P.M) (v : EuclideanSpace ℝ (Fin (n + 1))),
      x ∈ (extChartAt (𝓡∂ (n + 1)) w).source →
      tangentCoordChange (𝓡∂ (n + 1)) w w x v = v := fun w x v h => tangentCoordChange_self h
  have hmap : ∀ (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) i,
      e.map L i = L (e i) := fun L i => by simp
  obtain ⟨d, hd⟩ : ∃ d : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), ∀ i, d i =
        tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (e i) :=
    ⟨e.map (LinearEquiv.ofLinear (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀).toLinearMap
      (tangentCoordChange (𝓡∂ (n + 1)) x₀ c x₀).toLinearMap
      (LinearMap.ext fun v => (hT x₀ c x₀ x₀ v hm₀ hx₀ hm₀).trans (hI x₀ x₀ v hm₀))
      (LinearMap.ext fun v => (hT c x₀ c x₀ v hx₀ hm₀ hx₀).trans (hI c x₀ v hx₀))),
      fun i => hmap _ i⟩
  have hTc : ContinuousAt (tangentCoordChange (𝓡∂ (n + 1)) c x₀) x₀ :=
    (continuousOn_tangentCoordChange (I := 𝓡∂ (n + 1)) c x₀).continuousAt
      (inter_mem (hsrc c hx₀) (hsrc x₀ hm₀))
  have hpi : ContinuousAt (fun x => fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (e i)) x₀ :=
    continuousAt_pi.2 fun i => by
      first
      | exact hTc.clm_apply continuousAt_const
      | exact ((ContinuousLinearMap.apply ℝ _ (e i)).continuous.tendsto _).comp hTc
  have hlim : Tendsto (fun x => d.det fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (e i))
      (𝓝 x₀) (𝓝 (d.det fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (e i))) :=
    ((continuous_basisDet d).tendsto _).comp hpi
  have hd₁ : (fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (e i)) = ⇑d :=
    funext fun i => (hd i).symm
  have hlt : 0 < d.det fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (e i) := by
    rw [hd₁, d.det_self]
    exact one_pos
  have hpos : ∀ᶠ x in 𝓝 x₀,
      0 < d.det fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (e i) :=
    hlim.eventually (lt_mem_nhds hlt)
  let o₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) := P.orientation.toFun x₀
  have hf : ∀ᶠ x in 𝓝 x₀, Manifold.frameSign o₀ d =
      Manifold.frameSign (P.orientation.toFun x) (fun i =>
        tangentCoordChange (𝓡∂ (n + 1)) c x x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ))) := by
    filter_upwards [P.orientation.locally_const x₀, hsrc c hx₀, hsrc x₀ hm₀, hpos]
      with x hA hxc hx hx'
    obtain ⟨A, hA, hA'⟩ := hA
    refine Eq.symm ((frameSign_map (P.orientation.toFun x) o₀ A hA' _).trans ?_)
    refine Eq.trans (congrArg (Manifold.frameSign o₀) (funext fun i => ?_))
      (frameSign_of_det_pos o₀ d
        (fun i => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (e i)) hx')
    exact (hA _).trans ((hT c x x₀ x _ hxc (mem_extChartAt_source x) hx).trans
      (congrArg (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x) (he i).symm))
  have hc : ContinuousAt (fun _ : P.M => Manifold.frameSign o₀ d) x₀ := continuousAt_const
  exact (hc.congr hf).continuousWithinAt

open QuantisationTheory.BVBFV Manifold Manifold.LocalCohomology in
/-- The product of two smooth forms is integrable. -/
private theorem isConfigurationIntegrable_pair (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a) (hpq : p + q = n + 1) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation
      (oneListIntegrand [⟨q, b⟩, ⟨p, a⟩]) := by
  refine ⟨fun x y _ _ _ => ?_, fun c e => ?_⟩
  · refine ⟨(Complex.ofRealCLM.compContinuousAlternatingMap
      ((wedgeForm (1 * (n + 1) + 0 * n) (formsAt [⟨q, b⟩, ⟨p, a⟩] (x 0)) :
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (1 * (n + 1) + 0 * n)]→L[ℝ] ℝ
          ).compContinuousLinearMap (bulkProjection n 0))).toAlternatingMap, fun w => ?_⟩
    exact congrArg (fun r : ℝ => (r : ℂ))
      (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1)))
        (formsAt [⟨q, b⟩, ⟨p, a⟩] (x 0)) (fun i => (w i).1 0)).symm
  · let U := (Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n))
    let X : U → Fin 1 → P.M := fun u v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v)
    let Y : U → Fin 0 → P.N := fun u v => (extChartAt (𝓡 n) (e v)).symm (u.2 v)
    have hX : ∀ v, ContinuousOn (fun u : U => X u v) (configurationTarget c e) := fun v =>
      (continuousOn_extChartAt_symm (c v)).comp
        ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => hu.1 v
    have h1 : ContinuousOn (fun u : U => ∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)
        (X u v)) (configurationTarget c e) :=
      continuousOn_finset_prod _ fun v _ =>
        ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)).contMDiff.continuous.comp_continuousOn
          (hX v)
    have h2 : ContinuousOn (fun u : U => ∏ v, (Manifold.chartPartition (𝓡 n) P.N).1 (e v)
        (Y u v)) (configurationTarget c e) :=
      continuousOn_finset_prod _ fun v _ => v.elim0
    have h3 : ContinuousOn (fun u : U => configurationSign P.orientation
        P.boundaryOrientation c (X u) e (Y u)) (configurationTarget c e) := by
      unfold configurationSign
      refine (continuousOn_finset_prod _ fun v _ => ?_).mul
        (continuousOn_finset_prod _ fun v _ => v.elim0)
      exact (continuousOn_frameSign (c v)).comp (hX v) fun u hu =>
        (extChartAt (𝓡∂ (n + 1)) (c v)).map_target (hu.1 v)
    have h4 : ContinuousOn (fun u : U => oneListIntegrand [⟨q, b⟩, ⟨p, a⟩] (X u) (Y u)
        (configurationFrame c (X u) e (Y u))) (configurationTarget c e) := by
      have hd : q + p = 1 * (n + 1) + 0 * n := by omega
      have hsm : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (Manifold.wedgeForms b a) := by
        first
        | exact Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hb ha
        | exact WedgeAlgebra.isSmoothForm_wedgeForms hb ha
        | exact Manifold.DeRham.isSmoothForm_wedgeForms hb ha
        | exact Manifold.Wedge.isSmoothForm_wedgeForms hb ha
        | exact Manifold.Leibniz.isSmoothForm_wedgeForms hb ha
        | exact hb.wedgeForms ha
      obtain ⟨W, hW⟩ : ∃ W : Fin (1 * (n + 1) + 0 * n) → EuclideanSpace ℝ (Fin (n + 1)),
          ∀ (x : Fin 1 → P.M) (y : Fin 0 → P.N) i, (configurationFrame c x e y i).1 0 =
            tangentCoordChange (𝓡∂ (n + 1)) (c 0) (x 0) (x 0) (W i) := by
        refine ⟨fun i => Sum.elim (fun s => EuclideanSpace.single s.2 (1 : ℝ)) (fun _ => 0)
          (coordinateIndex n 1 0 i), fun x y i => ?_⟩
        rcases h : coordinateIndex n 1 0 i with ⟨v, j⟩ | ⟨v, j⟩
        · obtain rfl : v = 0 := Subsingleton.elim _ _
          simp [configurationFrame, h]
        · exact v.elim0
      have hev : Continuous fun φ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (q + p)]→L[ℝ] ℝ =>
          φ (fun i => W (Fin.cast hd i)) := continuous_eval_const _
      have hu₀ : Continuous fun u : U => u.1 0 := (continuous_apply 0).comp continuous_fst
      refine (Complex.continuous_ofReal.comp_continuousOn (hev.comp_continuousOn
        ((hsm (c 0)).continuousOn.comp hu₀.continuousOn fun u hu => hu.1 0))).congr
          fun u hu => ?_
      have hp := wedgeValue_pair (V := EuclideanSpace ℝ (Fin (n + 1))) (b (X u 0)) (a (X u 0)) hd
        (fun i => (configurationFrame c (X u) e (Y u) i).1 0)
      have hfr : (fun i : Fin (q + p) =>
          (configurationFrame c (X u) e (Y u) (Fin.cast hd i)).1 0) = fun i =>
            tangentCoordChange (𝓡∂ (n + 1)) (c 0) (X u 0) (X u 0) (W (Fin.cast hd i)) :=
        funext fun i => hW _ _ _
      refine congrArg (fun r : ℝ => (r : ℂ)) (hp.trans
        ((congrArg (fun v => Manifold.wedgeForms b a (X u 0) v) hfr).trans ?_))
      first
      | rfl
      | (simp [Manifold.formInChartB, X]; done)
      | (unfold Manifold.formInChartB; rfl)
    have hρ : tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0)) ⊆
        (extChartAt (𝓡∂ (n + 1)) (c 0)).source := by
      rw [extChartAt_source]
      exact (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).2 (c 0)
    let j : EuclideanSpace ℝ (Fin (n + 1)) → U := fun z => (fun _ => z, fun v => v.elim0)
    have hj : Continuous j := (continuous_pi fun _ => continuous_id).prodMk continuous_const
    have hK : IsCompact ((fun m => j (extChartAt (𝓡∂ (n + 1)) (c 0) m)) ''
        tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0))) :=
      (isClosed_tsupport _).isCompact.image_of_continuousOn
        (hj.comp_continuousOn ((continuousOn_extChartAt (c 0)).mono hρ))
    have hS₀ : ∀ u : U, u.1 0 ∈ (extChartAt (𝓡∂ (n + 1)) (c 0)).target →
        u ∈ configurationTarget c e := fun u hu => by
      refine ⟨fun v => ?_, fun v => v.elim0, fun v w _ => Subsingleton.elim v w,
        fun v => v.elim0⟩
      obtain rfl : v = 0 := Subsingleton.elim _ _
      exact hu
    have hKS : (fun m => j (extChartAt (𝓡∂ (n + 1)) (c 0) m)) ''
        tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0)) ⊆
          configurationTarget c e := by
      rintro _ ⟨m, hm, rfl⟩
      exact hS₀ _ ((extChartAt (𝓡∂ (n + 1)) (c 0)).map_source (hρ hm))
    have hS : MeasurableSet (configurationTarget c e : Set U) := by
      have h₀ : (configurationTarget c e : Set U) =
          (fun u : U => u.1 0) ⁻¹' (extChartAt (𝓡∂ (n + 1)) (c 0)).target :=
        Set.ext fun u => ⟨fun hu => hu.1 0, hS₀ u⟩
      have ht : MeasurableSet (extChartAt (𝓡∂ (n + 1)) (c 0)).target := by
        rw [extChartAt_target]
        exact ((chartAt (EuclideanHalfSpace (n + 1)) (c 0)).open_target.preimage
          (𝓡∂ (n + 1)).continuous_symm).measurableSet.inter
            (𝓡∂ (n + 1)).isClosed_range.measurableSet
      have hm : Measurable fun u : U => u.1 0 :=
        (measurable_pi_apply (0 : Fin 1)).comp measurable_fst
      rw [h₀]
      exact ht.preimage hm
    haveI i₁ : MeasureTheory.IsFiniteMeasureOnCompacts (MeasureTheory.volume :
        MeasureTheory.Measure (Fin 1 → EuclideanSpace ℝ (Fin (n + 1)))) := by
      first
      | infer_instance
      | (change MeasureTheory.IsFiniteMeasureOnCompacts (MeasureTheory.Measure.pi fun _ : Fin 1 =>
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))))
         infer_instance)
    haveI i₂ : MeasureTheory.IsFiniteMeasureOnCompacts (MeasureTheory.volume :
        MeasureTheory.Measure (Fin 0 → EuclideanSpace ℝ (Fin n))) := by
      first
      | infer_instance
      | (change MeasureTheory.IsFiniteMeasureOnCompacts (MeasureTheory.Measure.pi fun _ : Fin 0 =>
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
         infer_instance)
    haveI i₃ : MeasureTheory.IsFiniteMeasureOnCompacts (MeasureTheory.volume :
        MeasureTheory.Measure ((Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) ×
          (Fin 0 → EuclideanSpace ℝ (Fin n)))) := by
      refine ⟨fun K hK => (MeasureTheory.measure_mono (t := (Prod.fst '' K) ×ˢ (Prod.snd '' K))
        fun u hu => ⟨⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩⟩).trans_lt ?_⟩
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
        (hK.image continuous_snd).measure_lt_top
    have hcont := ((Complex.continuous_ofReal.comp_continuousOn ((h1.mul h2).mul h3)).mul h4).mono
      hKS
    refine MeasureTheory.IntegrableOn.of_forall_diff_eq_zero
      (s := (fun m => j (extChartAt (𝓡∂ (n + 1)) (c 0) m)) ''
        tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0))) ?_ hS fun u hu => ?_
    · exact hcont.integrableOn_compact hK
    have h0 : (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0) (X u 0) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm => hu.2 ⟨_, hm, ?_⟩
      refine Prod.ext (funext fun v => ?_) (funext fun v => v.elim0)
      obtain rfl : v = 0 := Subsingleton.elim _ _
      exact (extChartAt (𝓡∂ (n + 1)) (c 0)).right_inv (hu.1.1 0)
    have hprod : ∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v) (X u v) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) h0
    first
    | exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.2
        (mul_eq_zero_of_left (mul_eq_zero_of_left hprod _) _)) _
    | (unfold configurationIntegrand
       exact mul_eq_zero_of_left (Complex.ofReal_eq_zero.2
        (mul_eq_zero_of_left (mul_eq_zero_of_left hprod _) _)) _)

/-- **The face where the two points meet** is the integral of the product of the two forms. -/
theorem stratumFace_kernelFactors_interior (hη : IsSmoothOnTwoPoints P η)
    (hlim : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → IsNormalisedAt η y)
    (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b) (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a)
    (hpq : p + q = n + 1) :
    stratumFace (kernelData P η) (kernelFactors P b a) (Sum.inr bothPoints) (fun _ => 1) =
      -(-1) ^ (n * p) * P.wedgeIntegral b a := by
  refine (configurationIntegral_congr (F' := fun x y w => (-(-1) ^ (n * p) : ℂ) *
    oneListIntegrand [⟨q, b⟩, ⟨p, a⟩] x y w) fun x' y _ _ hx w => ?_).2.trans ?_
  · refine (congrArg (fun r : ℝ => ((1 : ℝ) : ℂ) * (r : ℂ)) (interiorClusterFace_kernelFactors
      points_bothPoints (hx 0) hη (hlim _ (hx 0)) hb ha hpq y w)).trans ?_
    rw [oneListIntegrand, show (fun i => (w i).1 0) = bulkProjection n 0 ∘ w from rfl,
      ← wedgeValue_map_comp]
    push_cast
    rw [one_mul]
    rfl
  · rw [configurationIntegral_mul_left, configurationIntegral_oneListIntegrand,
      productIntegral_pair]
    · omega
    · exact isConfigurationIntegrable_pair hb ha hpq

/-- The integral over all faces. -/
theorem sum_stratumFace_kernelFactors (hη : IsSmoothOnTwoPoints P η)
    (hηA : ∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hηB : ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
      η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
    (hlim : ∀ y : P.M, (𝓡∂ (n + 1)).IsInteriorPoint y → IsNormalisedAt η y)
    (hb : b ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (hpq : p + q = n + 1) :
    ∑ T : Stratum 2 0, stratumFace (kernelData P η) (kernelFactors P b a) T (fun _ => 1) =
      -(-1) ^ (n * p) * P.wedgeIntegral b a := by
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero fun T _ =>
    stratumFace_kernelFactors_boundary hη hηA hηB hb ha T, zero_add,
    Fintype.sum_eq_single bothPoints fun T hT => absurd (eq_bothPoints T) hT,
    stratumFace_kernelFactors_interior hη hlim hb.1 ha.1 hpq]

/-- The part of the pairing of two forms that goes through the residual fields does not depend on
the dual bases. -/
theorem sum_wedgeIntegral_eq_of_dual (hA : ∀ x, P.classA p (repA p x) = x)
    (hB : ∀ y, P.classB q (repB q y) = y) (hb : Manifold.IsSmoothForm (𝓡∂ (n + 1)) b)
    (ha : Manifold.IsSmoothForm (𝓡∂ (n + 1)) a) {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {e : Basis ι ℝ (P.cohomologyA p)} {f : Basis ι ℝ (P.cohomologyB q)}
    {e' : Basis κ ℝ (P.cohomologyA p)} {f' : Basis κ ℝ (P.cohomologyB q)}
    (h : ∀ i j, P.wedgeIntegral (repB q (f i)).1.1 (repA p (e j)).1.1 = if i = j then 1 else 0)
    (h' : ∀ i j, P.wedgeIntegral (repB q (f' i)).1.1 (repA p (e' j)).1.1 =
      if i = j then 1 else 0) :
    ∑ i, P.wedgeIntegral b (repA p (e i)).1.1 * P.wedgeIntegral (repB q (f i)).1.1 a =
      ∑ i, P.wedgeIntegral b (repA p (e' i)).1.1 * P.wedgeIntegral (repB q (f' i)).1.1 a := by
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p q
  let L : P.cohomologyA p →ₗ[ℝ] ℝ :=
    { toFun := fun x => P.wedgeIntegral b (repA p x).1.1
      map_add' := fun x x' => (congrArg (fun α : P.closedA p => P.wedgeIntegral b α.1.1)
        (map_add (repA p) x x')).trans
          (P.wedgeIntegral_add_right hb (repA p x).1.2.1 (repA p x').1.2.1)
      map_smul' := fun c x => (congrArg (fun α : P.closedA p => P.wedgeIntegral b α.1.1)
        (map_smul (repA p) c x)).trans (integral_wedgeForms_smul_right P.orientation c b _) }
  let L' : P.cohomologyB q →ₗ[ℝ] ℝ :=
    { toFun := fun y => P.wedgeIntegral (repB q y).1.1 a
      map_add' := fun y y' => (congrArg (fun β : P.closedB q => P.wedgeIntegral β.1.1 a)
        (map_add (repB q) y y')).trans
          (P.wedgeIntegral_add_left (repB q y).1.2.1 (repB q y').1.2.1 ha)
      map_smul' := fun c y => (congrArg (fun β : P.closedB q => P.wedgeIntegral β.1.1 a)
        (map_smul (repB q) c y)).trans (integral_wedgeForms_smul_left P.orientation c _ a) }
  exact Basis.sum_apply_eq_of_dual Φ ((LinearMap.mul ℝ ℝ).compl₁₂ L L')
    (fun i j => by rw [← h i j, ← hΦ, hA, hB]) fun i j => by rw [← h' i j, ← hΦ, hA, hB]

/-- **The homotopy of a propagator**, between the identity and the projection on the residual
fields, paired with forms that vanish on the two parts of the boundary. -/
theorem kernelPairing_homotopy (hη : IsPropagator P repA repB η)
    (hA : ∀ x, P.classA p (repA p x) = x) (hB : ∀ y, P.classB q (repB q y) = y)
    (hb : b ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (hpq : p + q = n + 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : Basis ι ℝ (P.cohomologyA p)} {f : Basis ι ℝ (P.cohomologyB q)}
    (h : ∀ i j, P.wedgeIntegral (repB q (f i)).1.1 (repA p (e j)).1.1 = if i = j then 1 else 0) :
    kernelPairing P η (Manifold.extDeriv (𝓡∂ (n + 1)) b) a +
        (-1) ^ (q + n) * kernelPairing P η b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
      -(-1) ^ (n * p) * ((P.wedgeIntegral b a - ∑ i, P.wedgeIntegral b (repA p (e i)).1.1 *
        P.wedgeIntegral (repB q (f i)).1.1 a : ℝ) : ℂ) := by
  obtain rfl : q = n + 1 - p := by omega
  obtain ⟨k, e', f', h', hd⟩ := hη.2.2.2.1
  let r : Fin (n + 2) := ⟨p, by omega⟩
  have hmid := differentialPairing_eq (b := b) (a := a) hη.1 hb.1 ha.1
    (α := fun s i => (repA s (e' s i)).1.1) (β := fun s i => (repB _ (f' s i)).1.1)
    (fun s i => (repA s (e' s i)).1.2.1) (fun s i => (repB _ (f' s i)).1.2.1) hd r
    (by simp only [r]; omega) rfl
  have hsum := congrArg (fun x : ℝ => (x : ℂ))
    (sum_wedgeIntegral_eq_of_dual hA hB hb.1 ha.1 h (h' r))
  have hstokes := (kernelPairing_stokes hη.1 hb.1 ha.1 hpq).trans
    (sum_stratumFace_kernelFactors hη.1 hη.2.1 hη.2.2.1 hη.2.2.2.2 hb ha hpq)
  have hsign : (-1 : ℂ) ^ (n + 1 - p) * (-1) ^ (n + (n + 1) * p) = -(-1) ^ (n * p) := by
    rw [← pow_add, show n + 1 - p + (n + (n + 1) * p) = n * p + (2 * n + 1) by
      rw [Nat.succ_mul]; omega, pow_add, Odd.neg_one_pow ⟨n, rfl⟩, mul_neg_one]
  have key : ∀ {K D K' B S s t u v : ℂ}, K + s * D + v * K' = -u * B → D = t * S → s * t = -u →
      K + v * K' = -u * (B - S) := fun {_ _ _ _ S _ _ _ _} h₁ h₂ h₃ => by
    subst h₂
    linear_combination h₁ - S * h₃
  push_cast at hsum ⊢
  rw [hsum]
  exact key hstokes hmid hsign

end BVBFV
