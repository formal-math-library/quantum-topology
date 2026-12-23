/-
Integrals of smooth kernels against boundary fields over the powers of the boundary.
-/
import Canon.FieldTheory.BVBFV.RegularFunctional
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.Manifold.Integral.Basic

/-!
# Kernels on powers of the boundary

For a real form `γ` on `N ^ m` and boundary fields `β` the value `∫ γ ∧ π₁*β 1 ∧ ⋯ ∧ πₘ*β m` is
a finite sum of integrals over products of charts, and it is linear in a smooth kernel.

## Main results

* `BVBFV.fieldAt_eq`: the field at an entry as the pull-back of its form.
* `BVBFV.integrableOn_weightedKernelCoeff`: the chart integrands of a smooth kernel are integrable.
* `BVBFV.powerKernelValue_add`, `BVBFV.boundaryPowerIntegral_eq_kernelValue`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The degree as a form of a kind of boundary field. -/
def boundaryDegree : (boundaryFields P).Index → ℕ
  | Sum.inl q => q
  | Sum.inr q => q

/-- A boundary field as a form on the boundary. -/
def stateFieldForm : ∀ j : (boundaryFields P).Index, (boundaryFields P).space j →
    (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (boundaryDegree j)]→L[ℝ] ℝ
  | Sum.inl _, a => a.1
  | Sum.inr _, a => a.1

/-- A boundary field is a smooth form. -/
theorem isSmoothForm_boundaryForm (j : (boundaryFields P).Index) (a : (boundaryFields P).space j) :
    Manifold.IsSmoothForm (𝓡 n) (stateFieldForm j a) := by
  rcases j with q | q <;> exact a.2.1

/-- The value of a field at a point as a form on the vectors of the model space. -/
def fieldValue (j : (boundaryFields P).Index) (a : (boundaryFields P).space j) (x : P.N) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree j)]→L[ℝ] ℝ :=
  stateFieldForm j a x

/-- **The field at an entry** is the pull-back of its form by the projection. -/
theorem fieldAt_eq {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (y : Fin m → P.N) (k : Fin m) :
    fieldAt i β y k =
      ⟨boundaryDegree (i k), (fieldValue (i k) (β k) (y k)).compContinuousLinearMap
        (ContinuousLinearMap.proj k)⟩ := by
  unfold fieldAt
  generalize β k = b
  generalize hj : i k = j at b
  rcases j with q | q <;> rfl

/-- The sum of the degrees of the fields. -/
theorem degreeSum_fieldAt {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (y : Fin m → P.N) :
    degreeSum (List.ofFn (fieldAt i β y)) = ∑ k, boundaryDegree (i k) := by
  rw [show fieldAt i β y = fun k => _ from funext (fieldAt_eq i β y), List.ofFn_eq_map,
    degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]

/-! ### The terms of the integral -/

/-- The entry and the coordinate of a coordinate of `N ^ m`. -/
def powerIndex (n m : ℕ) : Fin (0 * (n + 1) + m * n) ≃ Fin m × Fin n :=
  (coordinateIndex n 0 m).trans (Equiv.emptySum _ _)

/-- The points with coordinates `u` in the charts at `e`. -/
def powerPoint {m : ℕ} (e : Fin m → P.N) (u : PowerVector n m) : Fin m → P.N :=
  fun v => (extChartAt (𝓡 n) (e v)).symm (u v)

/-- The coordinate frame of `N ^ m` at `y` in the charts at `e`. -/
def powerFrame {m : ℕ} (e y : Fin m → P.N) (a : Fin (0 * (n + 1) + m * n)) : PowerVector n m :=
  Pi.single (powerIndex n m a).1 (tangentCoordChange (𝓡 n) (e (powerIndex n m a).1)
    (y (powerIndex n m a).1) (y (powerIndex n m a).1)
    (EuclideanSpace.single (powerIndex n m a).2 (1 : ℝ)))

/-- The frame of a configuration without bulk points. -/
theorem snd_configurationFrame {m : ℕ} (c x : Fin 0 → P.M) (e y : Fin m → P.N)
    (a : Fin (0 * (n + 1) + m * n)) :
    (configurationFrame c x e y a).2 = powerFrame e y a := by
  unfold configurationFrame powerFrame powerIndex
  rcases h : coordinateIndex n 0 m a with ⟨v, _⟩ | w
  · exact v.elim0
  · simp [h]

/-- The sign at `z` of the coordinate frame of the chart at `c`. -/
def powerChartSign (c z : P.N) : ℝ :=
  Manifold.frameSign (P.boundaryOrientation.toFun z) fun a =>
    tangentCoordChange (𝓡 n) c z z
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ))

/-- The weight of a point of the product of the charts at `e`. -/
def powerWeight {m : ℕ} (e : Fin m → P.N) (u : PowerVector n m) : ℝ :=
  (∏ v, (Manifold.chartPartition (𝓡 n) P.N).1 (e v) (powerPoint e u v)) *
    ∏ v, powerChartSign (e v) (powerPoint e u v)

/-- The coefficient of `γ ∧ π₁*β 1 ∧ ⋯` on the coordinate frame. -/
def kernelCoeff {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) (u : PowerVector n m) : ℝ :=
  wedgeValue (⟨q, γ (powerPoint e u)⟩ :: List.ofFn (fieldAt i β (powerPoint e u)))
    (powerFrame e (powerPoint e u))

/-- The products of the coordinate domains at `e`. -/
def powerTarget {m : ℕ} (e : Fin m → P.N) : Set (PowerVector n m) :=
  {u | ∀ v, u v ∈ (extChartAt (𝓡 n) (e v)).target}

/-- The integral over one product of charts. -/
def kernelTerm {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) : ℝ :=
  ∫ u in powerTarget e, powerWeight e u * kernelCoeff i γ β e u

/-- The points whose functions in the partition of unity are not zero. -/
def chartCentres (P : PolarisedManifold n) : Finset P.N :=
  (Manifold.chartPartition (𝓡 n)
    P.N).1.toPartitionOfUnity.locallyFinite.finite_nonempty_of_compact.toFinset

/-- The integral of a real kernel against the fields. -/
def powerKernelValue {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) : ℝ :=
  ∑ e ∈ Fintype.piFinset (fun _ : Fin m => chartCentres P), kernelTerm i γ β e

/-- The weight vanishes off the chosen centres. -/
theorem powerWeight_eq_zero {m : ℕ} {e : Fin m → P.N}
    (he : e ∉ Fintype.piFinset fun _ : Fin m => chartCentres P) (u : PowerVector n m) :
    powerWeight e u = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, e v ∉ chartCentres P := by
    simpa [Fintype.mem_piFinset] using he
  rw [chartCentres, Set.Finite.mem_toFinset] at hv
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _
  by_contra h0
  exact hv ⟨_, h0⟩

/-! ### Integrability -/

/-- A form on `N ^ m` read in the product of the charts at `c`. -/
def kernelInChart {m q : ℕ} (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (c : Fin m → P.N) (u : PowerVector n m) : PowerVector n m [⋀^Fin q]→L[ℝ] ℝ :=
  (γ (powerPoint c u)).compContinuousLinearMap
    (ContinuousLinearMap.pi fun v =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) (c v) (powerPoint c u v) (powerPoint c u v)).comp
          (ContinuousLinearMap.proj v))

/-- The field at an entry read in the chart at `c`. -/
def fieldInChart {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) (c : Fin m → P.N) (u : PowerVector n m) (k : Fin m) :
    HomForm (PowerVector n m) :=
  ⟨boundaryDegree (i k), (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i k))]→L[ℝ] ℝ from
      Manifold.formInChartB (𝓡 n) (c k) (stateFieldForm (i k) (β k)) (u k)).compContinuousLinearMap
    (ContinuousLinearMap.proj k)⟩

/-- The coefficient through the forms read in the charts. -/
theorem kernelCoeff_eq {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) (u : PowerVector n m) :
    kernelCoeff i γ β e u =
      wedgeValue (⟨q, kernelInChart γ e u⟩ :: List.ofFn (fieldInChart i β e u))
        fun a => Pi.single (powerIndex n m a).1 (EuclideanSpace.single (powerIndex n m a).2 1) := by
  set L : PowerVector n m →L[ℝ] PowerVector n m := ContinuousLinearMap.pi fun v =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (e v) (powerPoint e u v) (powerPoint e u v)).comp
        (ContinuousLinearMap.proj v) with hL
  have hlist : ((⟨q, γ (powerPoint e u)⟩ : HomForm (PowerVector n m)) ::
      List.ofFn (fieldAt i β (powerPoint e u))).map (fun a : HomForm (PowerVector n m) =>
        (⟨a.1, a.2.compContinuousLinearMap L⟩ : HomForm (PowerVector n m))) =
      ⟨q, kernelInChart γ e u⟩ :: List.ofFn (fieldInChart i β e u) := by
    rw [List.map_cons, List.map_ofFn]
    refine congrArg₂ _ rfl (congrArg List.ofFn (funext fun k => ?_))
    rw [Function.comp_apply, fieldAt_eq]
    refine congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun v => ?_)
    rfl
  rw [← hlist]
  refine Eq.trans ?_ (wedgeValue_map_comp _ L _).symm
  refine congrArg (fun w : Fin (0 * (n + 1) + m * n) → PowerVector n m =>
    wedgeValue (⟨q, γ (powerPoint e u)⟩ :: List.ofFn (fieldAt i β (powerPoint e u))) w)
    (funext fun a => ?_)
  funext v
  by_cases hv : v = (powerIndex n m a).1
  · subst hv
    simp [powerFrame, hL]
  · simp [powerFrame, hL, hv]

/-- A product of continuous forms is continuous. -/
theorem continuousOn_wedgeValue_apply {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {s : Set X} {ι : Type*} (l : List ι) (d : ι → ℕ)
    {F : ∀ j, X → V [⋀^Fin (d j)]→L[ℝ] ℝ}
    (hF : ∀ j ∈ l, ∀ w, ContinuousOn (fun x => F j x w) s) {N : ℕ} (w : Fin N → V) :
    ContinuousOn (fun x => wedgeValue (l.map fun j => (⟨d j, F j x⟩ : HomForm V)) w) s := by
  induction l generalizing N with
  | nil =>
    simp only [List.map_nil]
    exact continuousOn_const
  | cons j l ih =>
    by_cases hN : d j + (l.map d).sum = N
    · have ih' := fun M (v : Fin M → V) =>
        ih (fun j hj => hF j (List.mem_cons_of_mem _ hj)) v
      refine ContinuousOn.congr (f := fun x => ((Nat.factorial (d j) : ℝ) *
        Nat.factorial (l.map d).sum)⁻¹ • Manifold.WedgeAlgebra.altSum (fun v =>
          F j x (v ∘ Fin.castAdd (l.map d).sum) *
            wedgeValue (l.map fun j => (⟨d j, F j x⟩ : HomForm V)) (v ∘ Fin.natAdd (d j)))
          (w ∘ Fin.cast hN)) ?_ fun x _ => ?_
      · unfold Manifold.WedgeAlgebra.altSum
        refine ContinuousOn.fun_const_smul (continuousOn_finsetSum _ fun σ _ => ?_) _
        exact ContinuousOn.mul (continuousOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ)))
          ((hF j (List.mem_cons_self ..) _).mul (ih' _ _))
      · have hd : degreeSum (l.map fun j => (⟨d j, F j x⟩ : HomForm V)) = (l.map d).sum :=
          degreeSum_map_mk l d _
        rw [List.map_cons, wedgeValue_cons_wedgeForm _ _ hd hN]
        refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
        simp only [wedgeForm_apply]
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ => wedgeValue_of_degreeSum_ne ?_ w
      rw [List.map_cons]
      show d j + degreeSum _ ≠ N
      rwa [degreeSum_map_mk]

/-- The coefficient of a smooth kernel is continuous on the product of the charts. -/
theorem continuousOn_kernelCoeff {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) :
    ContinuousOn (kernelCoeff i γ β e) (powerTarget e) := by
  let d : Option (Fin m) → ℕ := fun j => j.elim q fun k => boundaryDegree (i k)
  let F : ∀ j, PowerVector n m → PowerVector n m [⋀^Fin (d j)]→L[ℝ] ℝ
    | none => fun u => kernelInChart γ e u
    | some k => fun u => (fieldInChart i β e u k).2
  refine (continuousOn_wedgeValue_apply (none :: (List.finRange m).map some) d (F := F) (fun j _ => ?_)
    fun a => Pi.single (powerIndex n m a).1
      (EuclideanSpace.single (powerIndex n m a).2 1)).congr fun u _ => ?_
  · intro w
    have hc : ∀ (k : ℕ) (v : Fin k → PowerVector n m),
        Continuous fun T : PowerVector n m [⋀^Fin k]→L[ℝ] ℝ => T v :=
      fun k v => continuous_eval_const v
    rcases j with _ | k
    · exact (hc q w).comp_continuousOn (hγ e).continuousOn
    · have h : ContinuousOn (fun u : PowerVector n m =>
          Manifold.formInChartB (𝓡 n) (e k) (stateFieldForm (i k) (β k)) (u k)) (powerTarget e) :=
        ((isSmoothForm_boundaryForm (i k) (β k)) (e k)).continuousOn.comp
          (continuous_apply k).continuousOn fun u hu => hu k
      have he : Continuous fun T : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryDegree (i k))]→L[ℝ] ℝ =>
          T fun l => w l k := continuous_eval_const _
      exact he.comp_continuousOn h
  · rw [kernelCoeff_eq, List.ofFn_eq_map]
    simp only [List.map_cons, List.map_map]
    rfl

/-- The sign of a coordinate frame is locally constant on the domain of the chart. -/
theorem powerChartSign_eq (c : P.N) : ∃ κ : ℝ, ∀ z ∈ (extChartAt (𝓡 n) c).source,
    powerChartSign c z =
      κ * Manifold.frameSign (P.boundaryOrientation.toFun z) (Manifold.chartFrame (𝓡 n) c z) := by
  set b := finBasis ℝ (EuclideanSpace ℝ (Fin n))
  let s : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  let T := (b.equiv s (Equiv.refl _) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hT : LinearMap.det T ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
  refine ⟨(SignType.sign (LinearMap.det T) : ℝ), fun z hz => ?_⟩
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    tangentCoordChange (𝓡 n) c z z
  have hA : LinearMap.det A ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' (𝓡 n) hz (mem_extChartAt_source z)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) z) := b
  have hdet : LinearMap.det (A.comp T) = LinearMap.det A * LinearMap.det T := LinearMap.det_comp A T
  have h1 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) z)
    (P.boundaryOrientation.toFun z) b' (A.comp T)
    (hdet.trans_ne (mul_ne_zero hA hT))
  have h2 := Manifold.frameSign_comp_basis (V := TangentSpace (𝓡 n) z)
    (P.boundaryOrientation.toFun z) b' A hA
  have e1 : (fun a => tangentCoordChange (𝓡 n) c z z
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) (1 : ℝ))) =
      ⇑(A.comp T) ∘ ⇑b' := by
    funext a
    show A _ = A (T (b a))
    simp [T, s]
  rw [powerChartSign, e1]
  refine h1.trans (Eq.trans ?_ (congrArg (_ * ·) h2.symm))
  refine (congrArg (fun d : ℝ => (SignType.sign d : ℝ) *
    Manifold.frameSign (P.boundaryOrientation.toFun z) ⇑b') hdet).trans ?_
  rw [sign_mul, SignType.coe_mul]
  exact (mul_comm ((SignType.sign (LinearMap.det A) : ℝ)) _ ▸ mul_assoc _ _ _)

/-- The weight is continuous on the product of the charts. -/
theorem continuousOn_powerWeight {m : ℕ} (e : Fin m → P.N) :
    ContinuousOn (powerWeight e) (powerTarget e) := by
  have hpt : ∀ v, ContinuousOn (fun u : PowerVector n m => powerPoint e u v) (powerTarget e) :=
    fun v => (continuousOn_extChartAt_symm (e v)).comp (continuous_apply v).continuousOn
      fun u hu => hu v
  refine (continuousOn_finsetProd _ fun v _ =>
    ((Manifold.chartPartition (𝓡 n) P.N).1 (e v)).contMDiff.continuous.comp_continuousOn (hpt v)).mul
    (continuousOn_finsetProd _ fun v _ => ?_)
  obtain ⟨κ, hκ⟩ := powerChartSign_eq (e v)
  have h : ContinuousOn (powerChartSign (e v)) (extChartAt (𝓡 n) (e v)).source :=
    (continuousOn_const.mul fun z hz => (continuousAt_const.congr (Filter.EventuallyEq.symm
      (Manifold.frameSign_chartFrame_eventuallyEq (𝓡 n) P.boundaryOrientation hz)))
      |>.continuousWithinAt).congr hκ
  exact h.comp (hpt v) fun u hu => (extChartAt (𝓡 n) (e v)).map_target (hu v)

/-- **The chart integrands of a smooth kernel are integrable.** -/
theorem integrableOn_weightedKernelCoeff {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (β : ∀ k, (boundaryFields P).space (i k)) (e : Fin m → P.N) :
    IntegrableOn (fun u => powerWeight e u * kernelCoeff i γ β e u) (powerTarget e) := by
  set K : Set (PowerVector n m) := Set.univ.pi fun v =>
    extChartAt (𝓡 n) (e v) '' tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e v)) with hK
  have hsub : ∀ v, tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e v)) ⊆
      (extChartAt (𝓡 n) (e v)).source := fun v =>
    Manifold.chartPartition_isSubordinate (𝓡 n) (e v)
  have hcpt : IsCompact K := isCompact_univ_pi fun v =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e v)).mono (hsub v))
  have hKU : K ⊆ powerTarget e := fun u hu v => by
    obtain ⟨z, hz, hzu⟩ := hu v (Set.mem_univ v)
    rw [← hzu]
    exact (extChartAt (𝓡 n) (e v)).map_source (hsub v hz)
  have hU : MeasurableSet (powerTarget (P := P) e) := by
    have : powerTarget e = Set.univ.pi fun v => (extChartAt (𝓡 n) (e v)).target := by
      ext u; simp [powerTarget]
    rw [this]
    exact (isOpen_set_pi Set.finite_univ fun v _ => isOpen_extChartAt_target (e v)).measurableSet
  refine IntegrableOn.of_forall_sdiff_eq_zero
    ((((continuousOn_powerWeight e).mul (continuousOn_kernelCoeff i hγ β e)).mono
      hKU).integrableOn_compact hcpt) hU fun u hu => ?_
  obtain ⟨v, hv⟩ : ∃ v, u v ∉
      extChartAt (𝓡 n) (e v) '' tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e v)) := by
    simpa [hK] using hu.2
  refine mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ v) ?_) _) _
  by_contra h0
  exact hv ⟨_, subset_tsupport _ h0, (extChartAt (𝓡 n) (e v)).right_inv (hu.1 v)⟩

/-! ### Linearity -/

/-- Zero is a smooth kernel. -/
theorem isSmoothKernel_zero {m q : ℕ} :
    IsSmoothKernel (0 : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) :=
  fun c => (contDiffOn_const (c := 0)).congr fun u _ => by ext; rfl

/-- Sums of smooth kernels are smooth. -/
theorem IsSmoothKernel.add {m q : ℕ} {γ γ' : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ}
    (h : IsSmoothKernel γ) (h' : IsSmoothKernel γ') : IsSmoothKernel (γ + γ') :=
  fun c => ((h c).add (h' c)).congr fun u _ => by ext; rfl

/-- Multiples of smooth kernels are smooth. -/
theorem IsSmoothKernel.const_smul {m q : ℕ}
    {γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (h : IsSmoothKernel γ) (r : ℝ) :
    IsSmoothKernel (r • γ) :=
  fun c => ((h c).const_smul r).congr fun u _ => by ext; rfl

/-- The integral is additive in a smooth kernel. -/
theorem powerKernelValue_add {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ γ' : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (hγ' : IsSmoothKernel γ') (β : ∀ k, (boundaryFields P).space (i k)) :
    powerKernelValue i (γ + γ') β = powerKernelValue i γ β + powerKernelValue i γ' β := by
  simp only [powerKernelValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold kernelTerm
  rw [← integral_add (integrableOn_weightedKernelCoeff i hγ β e)
    (integrableOn_weightedKernelCoeff i hγ' β e)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [kernelCoeff, Pi.add_apply]
  rw [← mul_add]
  exact congrArg _ (wedgeValue_add [] _ _ _ _)

/-- The integral is homogeneous in a kernel. -/
theorem kernelValue_smul {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ) (r : ℝ)
    (β : ∀ k, (boundaryFields P).space (i k)) :
    powerKernelValue i (r • γ) β = r * powerKernelValue i γ β := by
  simp only [powerKernelValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold kernelTerm
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [kernelCoeff, Pi.smul_apply]
  rw [← mul_assoc, mul_comm r, mul_assoc]
  exact congrArg _ (wedgeValue_smul [] _ _ _ _)

/-- The integral vanishes when the degrees do not fill `N ^ m`. -/
theorem kernelValue_eq_zero {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    (γ : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ)
    (h : q + ∑ k, boundaryDegree (i k) ≠ 0 * (n + 1) + m * n)
    (β : ∀ k, (boundaryFields P).space (i k)) : powerKernelValue i γ β = 0 := by
  refine Finset.sum_eq_zero fun e _ => setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
  refine mul_eq_zero_of_right _ (wedgeValue_of_degreeSum_ne ?_ _)
  show q + degreeSum _ ≠ _
  rwa [degreeSum_fieldAt]

/-- An integral over configurations without bulk points is an integral over the entries. -/
theorem setIntegral_snd {m : ℕ} (U : Set (PowerVector n m)) (g : PowerVector n m → ℂ) :
    ∫ u in {u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × PowerVector n m | u.2 ∈ U}, g u.2 =
      ∫ u in U, g u := by
  rw [show {u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × PowerVector n m | u.2 ∈ U} =
    Set.univ ×ˢ U from by ext u; simp, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ, integral_fun_snd]
  simp [volume_pi, Measure.real]

/-- **The integral of a complex kernel** over `N ^ m` through the integrals of its real and
imaginary part. -/
theorem boundaryPowerIntegral_eq_kernelValue {m q : ℕ} (i : Fin m → (boundaryFields P).Index)
    {γ γ' : (Fin m → P.N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothKernel γ)
    (hγ' : IsSmoothKernel γ') (β : ∀ k, (boundaryFields P).space (i k)) :
    (boundaryPowerIntegral P fun _ y w =>
      (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ) +
        Complex.I * (wedgeValue (⟨q, γ' y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ)) =
      (powerKernelValue i γ β : ℂ) + Complex.I * (powerKernelValue i γ' β : ℂ) := by
  let c₀ : Fin 0 → P.M := fun v => v.elim0
  have hpoint : ∀ (c : Fin 0 → P.M) (e : Fin m → P.N)
      (u : (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) × PowerVector n m),
      configurationIntegrand P.orientation P.boundaryOrientation (fun _ y w =>
        (wedgeValue (⟨q, γ y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ) +
          Complex.I * (wedgeValue (⟨q, γ' y⟩ :: List.ofFn (fieldAt i β y)) fun a => (w a).2 : ℂ))
        c e u =
      ((powerWeight e u.2 * kernelCoeff i γ β e u.2 : ℝ) : ℂ) +
        Complex.I * ((powerWeight e u.2 * kernelCoeff i γ' β e u.2 : ℝ) : ℂ) := by
    intro c e u
    simp only [configurationIntegrand, configurationSign, snd_configurationFrame,
      Finset.univ_eq_empty, Finset.prod_empty, one_mul, Complex.ofReal_mul]
    show _ = ((powerWeight e u.2 : ℝ) : ℂ) * _ + Complex.I * (((powerWeight e u.2 : ℝ) : ℂ) * _)
    simp only [powerWeight, powerChartSign, kernelCoeff, Complex.ofReal_mul]
    unfold powerPoint
    ring
  unfold boundaryPowerIntegral
  rw [finsum_eq_sum_of_support_subset _
    (s := ({c₀} : Finset (Fin 0 → P.M)) ×ˢ Fintype.piFinset fun _ : Fin m => chartCentres P) ?_,
    Finset.sum_product, Finset.sum_singleton]
  · simp only [powerKernelValue, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hpoint]
    refine Eq.trans (setIntegral_snd (powerTarget e) fun u =>
      ((powerWeight e u * kernelCoeff i γ β e u : ℝ) : ℂ) +
        Complex.I * ((powerWeight e u * kernelCoeff i γ' β e u : ℝ) : ℂ)) ?_
    rw [integral_add (integrableOn_weightedKernelCoeff i hγ β e).ofReal
      ((integrableOn_weightedKernelCoeff i hγ' β e).ofReal.const_mul _), integral_const_mul]
    exact congrArg₂ (fun a b : ℂ => a + Complex.I * b) integral_ofReal integral_ofReal
  · rintro ⟨c, e⟩ hce
    simp only [Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Set.mem_singleton_iff,
      Finset.mem_coe]
    refine ⟨Subsingleton.elim _ _, by_contra fun he => hce ?_⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ => ?_
    simp [hpoint, powerWeight_eq_zero he]

end BVBFV
