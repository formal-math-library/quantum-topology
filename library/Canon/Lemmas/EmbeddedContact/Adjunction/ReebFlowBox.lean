/-
Flow boxes of the Reeb field.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.FlowCoordinates
import Canon.Lemmas.EmbeddedContact.Ends.ChartDeriv
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.EmbeddedContact.Local.Coordinates
import Canon.Lemmas.EmbeddedContact.ReebFlow

/-!
# Flow boxes of the Reeb field

The Reeb flow moves a disc across it to coordinates near the centre of the disc.  In them the Reeb
field is the direction of the time, and as the flow keeps the contact form, its other part does not
depend on the time.

## Main results

* `EmbeddedContact.exists_isFlowBox`: flow boxes exist.
-/

open Complex Filter Manifold3 Set Topology
open EmbeddedContact.Ends (modelDeriv)
open FarFloer.Taubes (structureInChart reebVector)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The partial differentials of a map of two variables. -/
theorem modelDeriv_prod {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V × W → M} {p : V × W}
    (hF : MDifferentiableAt 𝓘(ℝ, V × W) (𝓡 3) F p) :
    (∀ v, modelDeriv F p (v, 0) = modelDeriv (fun x => F (x, p.2)) p.1 v) ∧
      ∀ w, modelDeriv F p (0, w) = modelDeriv (fun y => F (p.1, y)) p.2 w :=
  ⟨fun v => (DFunLike.congr_fun (HasMFDerivAt.comp p.1 hF.hasMFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2).hasMFDerivAt).mfderiv v).symm,
    fun w => (DFunLike.congr_fun (HasMFDerivAt.comp p.2 hF.hasMFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasMFDerivAt).mfderiv w).symm⟩

/-- The structure of the symplectisation in a chart. -/
theorem structureInChart_mk {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (s : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) :
    structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x) (s, tangentCoordChange (𝓡 3) x x₀ x w) =
      (-α x (fun _ => w), s • tangentCoordChange (𝓡 3) x x₀ x (reebVector α x) +
        tangentCoordChange (𝓡 3) x x₀ x (J x w)) :=
  (structureInChart_extChartAt hx (s, w)).trans
    (Prod.ext (congrArg Neg.neg (Ends.contactCovector_apply ..))
      ((map_add (tangentCoordChange (𝓡 3) x x₀ x) _ _).trans (congrArg (· + _) (map_smul _ s _))))

/-- In a chart the structure of the symplectisation turns the line to the Reeb direction. -/
theorem structureInChart_one {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x) (1, 0) =
      (0, tangentCoordChange (𝓡 3) x x₀ x (reebVector α x)) := by
  have h := structureInChart_mk (α := α) (J := J) hx 1 0
  have h1 : J x (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero (J x)
  have h2 : α x (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) = 0 :=
    (α x).map_coord_zero (0 : Fin 1) rfl
  rw [map_zero, h2, neg_zero, one_smul] at h
  exact h.trans (congrArg (Prod.mk 0) ((congrArg _ (congrArg _ h1)).trans
    ((congrArg _ (map_zero _)).trans (add_zero _))))

/-- **Flow boxes exist** near every point, if there is a Reeb flow. -/
theorem exists_isFlowBox (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) (x₀ : M) :
    ∃ Ψ l, IsFlowBox (structureInChart α J x₀) Ψ l ∧
      ∀ t, Ψ (t, 0) = extChartAt (𝓡 3) x₀ (φ t x₀) := by
  obtain ⟨B, R, hB, hP⟩ := exists_isComplexPlane hα hJ x₀
  obtain ⟨v, hv, hv0⟩ := Submodule.ne_bot_iff _ |>.1
    (B.toLinearMap.ker_ne_bot_of_finrank_lt (by rw [hP.finrank_eq]; simp))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J x₀
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := reCLM.smulRight v + imCLM.smulRight (L v)
  let K := structureInChart α J x₀
  -- a disc across the Reeb field, and its flow
  let c (q : ℂ) : EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡 3) x₀ x₀ + A q
  let S (q : ℂ) : M := (extChartAt (𝓡 3) x₀).symm (c q)
  let Φ (p : ℝ × ℂ) : M := φ p.1 (S p.2)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  have hc0 : c 0 = extChartAt (𝓡 3) x₀ x₀ := by simp [c]
  have h0 : c (0 : ℝ × ℂ).2 ∈ (extChartAt (𝓡 3) x₀).target := by simp [c]
  have hcs {q : ℂ} (hq : c q ∈ (extChartAt (𝓡 3) x₀).target) :
      ∀ᶠ q' in 𝓝 q, c q' ∈ (extChartAt (𝓡 3) x₀).target :=
    hc.continuous.continuousAt.eventually ((isOpen_extChartAt_target x₀).mem_nhds hq)
  have hS {q : ℂ} (hq : c q ∈ (extChartAt (𝓡 3) x₀).target) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ S q :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq)).comp q hc.contDiffAt.contMDiffAt
  have hS0 : S 0 = x₀ :=
    (congrArg (extChartAt (𝓡 3) x₀).symm hc0).trans (extChartAt_to_inv x₀)
  have hΦ {p : ℝ × ℂ} (hp : c p.2 ∈ (extChartAt (𝓡 3) x₀).target) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ p :=
    (hφ.1 (p.1, S p.2)).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hS hp).comp p contDiff_snd.contMDiff.contMDiffAt))
  have hΦ0 : Φ 0 = x₀ := (hφ.2.1 _).trans hS0
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), c p.2 ∈ (extChartAt (𝓡 3) x₀).target ∧
      Φ p ∈ (extChartAt (𝓡 3) x₀).source :=
    (continuousAt_snd.eventually (hcs h0)).and ((hΦ h0).continuousAt.eventually
      (by rw [hΦ0]; exact extChartAt_source_mem_nhds x₀))
  have hline {p : ℝ × ℂ} (hp : c p.2 ∈ (extChartAt (𝓡 3) x₀).target) :
      modelDeriv Φ p (1, 0) = reebVector α (Φ p) := by
    rw [(modelDeriv_prod ((hΦ hp).mdifferentiableAt (by simp))).1]
    exact (Reeb.existsUnique_isReebVector hα _).unique ((hφ.2.2 (S p.2)).2 p.1)
      (isReebVector_reebVector hα _)
  have hplane {p : ℝ × ℂ} (hp : c p.2 ∈ (extChartAt (𝓡 3) x₀).target) (a : ℂ) :
      α (Φ p) (fun _ => modelDeriv Φ p (0, a)) = α (S p.2) (fun _ => modelDeriv S p.2 a) := by
    rw [(modelDeriv_prod ((hΦ hp).mdifferentiableAt (by simp))).2]
    refine Eq.trans ?_ (apply_flowDifferential hα hφ p.1 (S p.2) (modelDeriv S p.2 a))
    have h1 := mfderiv_comp p.2 (mdifferentiableAt_flow hφ p.1 (S p.2))
      ((hS hp).mdifferentiableAt (by simp))
    exact congrArg (fun x => α (Φ p) fun _ => x) (DFunLike.congr_fun h1 a)
  -- both in the chart
  let T (x : M) := tangentCoordChange (𝓡 3) x x₀ x
  have hT (w : EuclideanSpace ℝ (Fin 3)) : T x₀ w = w :=
    tangentCoordChange_self (mem_extChartAt_source x₀)
  have hA {q : ℂ} (hq : c q ∈ (extChartAt (𝓡 3) x₀).target) (a : ℂ) :
      T (S q) (modelDeriv S q a) = A a :=
    DFunLike.congr_fun (((hasFDerivAt_extChartAt_comp ((hS hq).mdifferentiableAt (by simp))
      ((extChartAt (𝓡 3) x₀).map_target hq)).congr_of_eventuallyEq ((hcs hq).mono fun _ hq' =>
        ((extChartAt (𝓡 3) x₀).right_inv hq').symm)).unique (A.hasFDerivAt.const_add _)) a
  let Ψ (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡 3) x₀ (Φ p)
  let l (q : ℂ) : ℂ →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp
    ((K (c q)).comp ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))).comp A))
  have hΨ0 : Ψ 0 = extChartAt (𝓡 3) x₀ x₀ := congrArg (extChartAt (𝓡 3) x₀) hΦ0
  have hΨ {p : ℝ × ℂ} (hp : c p.2 ∈ (extChartAt (𝓡 3) x₀).target)
      (hp' : Φ p ∈ (extChartAt (𝓡 3) x₀).source) (w : ℝ × ℂ) :
      fderiv ℝ Ψ p w = T (Φ p) (modelDeriv Φ p w) :=
    DFunLike.congr_fun
      (hasFDerivAt_extChartAt_comp ((hΦ hp).mdifferentiableAt (by simp)) hp').fderiv w
  -- the differential at the centre
  have hd (t : ℝ) (a : ℂ) : fderiv ℝ Ψ 0 (t, a) = t • reebVector α x₀ + A a := by
    have h1 : modelDeriv Φ 0 (0, a) = modelDeriv S 0 a := by
      rw [(modelDeriv_prod ((hΦ h0).mdifferentiableAt (by simp))).2]
      exact congrArg (fun F : ℂ → M => modelDeriv F 0 a) (funext fun q => hφ.2.1 (S q))
    have h2 : ((t, a) : ℝ × ℂ) = t • (1, 0) + (0, a) := by simp
    have h3 : T (S 0) (modelDeriv S 0 a) = A a := hA h0 a
    rw [hS0, hT] at h3
    rw [h2, map_add, map_smul, hΨ h0 hev.self_of_nhds.2, hΨ h0 hev.self_of_nhds.2, hline h0, h1,
      hΦ0, hT, hT, h3]
  have hJA (a : ℂ) : L (A a) = A (I * a) := by
    have h1 : L (L v) = -v := hP.structure_structure v hv
    simp [A, h1]
    abel
  have hBA (a : ℂ) : B (A a) = 0 := by
    have h1 : B (L v) = 0 := hP.apply_structure v
    have h2 : B v = 0 := hv
    simp [A, h1, h2]
  have hinj : Function.Injective (fderiv ℝ Ψ 0) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨t, a⟩ h => ?_
    rw [hd] at h
    have h1 : t = 0 := by
      have h2 : B (reebVector α x₀) = 1 := (hB _).symm.trans (isReebVector_reebVector hα x₀).1
      simpa [h2, hBA] using congrArg B h
    rw [h1, zero_smul, zero_add] at h
    have h2 : planeCoord _ L v (a.re • v + a.im • L v + (0 : ℝ) • R) = _ :=
      hP.planeCoord_add hv hv0 a.re a.im 0
    rw [zero_smul, add_zero, show a.re • v + a.im • L v = 0 from h, map_zero] at h2
    exact Prod.ext h1 h2.symm
  refine ⟨Ψ, l, ?_, fun t => congrArg (fun x => extChartAt (𝓡 3) x₀ (φ t x)) hS0⟩
  have hK : ContDiffAt ℝ ∞ K (extChartAt (𝓡 3) x₀ x₀) :=
    (contDiffOn_structureInChart hα hJ x₀).contDiffAt (extChartAt_target_mem_nhds x₀)
  exact {
    contDiffAt_structure := hΨ0 ▸ hK
    apply_apply := hΨ0 ▸ eventually_of_mem (extChartAt_target_mem_nhds x₀) fun y hy =>
      structureInChart_structureInChart hα hJ hy
    contDiffAt := ((contMDiffAt_extChartAt' (by rw [hΦ0]; exact mem_chart_source _ x₀)).comp 0
      (hΦ h0)).contDiffAt
    isInvertible := ⟨((fderiv ℝ Ψ 0).toLinearMap.linearEquivOfInjective hinj
      (by simp)).toContinuousLinearEquiv, rfl⟩
    contDiffAt_form := (contDiffAt_const.clm_comp ((ContDiffAt.comp (g := K) (0 : ℂ) (hc0 ▸ hK)
      hc.contDiffAt).clm_comp contDiffAt_const)).neg
    apply_line := by
      filter_upwards [hev] with p hp
      rw [hΨ hp.1 hp.2, hline hp.1]
      exact structureInChart_one hp.2
    apply_plane := by
      filter_upwards [hev] with p hp a
      have h1 := structureInChart_mk (α := α) (J := J) hp.2 0 (modelDeriv Φ p (0, a))
      have h2 := structureInChart_mk (α := α) (J := J) ((extChartAt (𝓡 3) x₀).map_target hp.1) 0
        (modelDeriv S p.2 a)
      rw [hA hp.1, (extChartAt (𝓡 3) x₀).right_inv hp.1] at h2
      rw [hΨ hp.1 hp.2]
      exact (congrArg Prod.fst h1).trans ((congrArg Neg.neg (hplane hp.1 a)).trans
        ((congrArg Prod.fst h2).symm.trans (neg_neg _).symm))
    apply_zero := fun a => by
      have h1 := structureInChart_mk (α := α) (J := J) (mem_extChartAt_source x₀) 0 (A a)
      have h2 : T x₀ (J x₀ (A a)) = A (I * a) := (hT _).trans (hJA a)
      rw [hT, zero_smul, zero_add] at h1
      rw [hΨ0, hd, hd, zero_smul, zero_add, zero_add]
      exact h1.trans (Prod.ext (neg_eq_zero.2 ((hB _).trans (hBA a))) h2) }

end EmbeddedContact
