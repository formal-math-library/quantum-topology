/-
The `Spin^c` structure of a pair of an orthogonal almost complex structure and a finite set.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Family
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.LocalSpinor
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.PuncturedBall
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.SpinCMap

/-!
# The `Spin^c` structure of a pair

Near every point an orthogonal almost complex structure off finitely many interior points has a
spinor of length one in a frame.  The changes of frames have lifts that carry these spinors to each
other, and so there is a `Spin^c` structure with a spinor field that gives the pair.

## Main results

* `FloerAnalysis.AlmostComplexPair.exists_spinCLift`: the `Spin^c` structure of a pair.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  {g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x)}
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **Near every point** a pair with an orthogonal almost complex structure has a frame and a spinor
of length one that gives the structure. -/
private theorem AlmostComplexPair.exists_spinor (S : AlmostComplexPair oX)
    (hS : IsOrthogonalOn g (S.punctures : Set X)ᶜ S.J) (x₀ : X) :
    ∃ (U : Set X) (A : ∀ x : X, ℍ[ℝ] →L[ℝ] TangentSpace (𝓡∂ 4) x) (ψ : X → ℍ[ℝ]),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ x ∈ U, x ∈ S.punctures → x = x₀) ∧ IsQuaternionFrame g oX U A ∧
        ContinuousOn ψ (U ∩ (S.punctures : Set X)ᶜ) ∧ ∀ x ∈ U, x ∉ S.punctures →
          ‖ψ x‖ = 1 ∧ ∀ v w, S.J x (A x v) = A x w → ψ x * w = (Complex.I : ℍ[ℝ]) * (ψ x * v) := by
  obtain ⟨V, A, hV, hxV, hA⟩ := exists_isQuaternionFrame g oX x₀
  have hfin : IsClosed ((S.punctures : Set X) \ {x₀}) :=
    (S.punctures.finite_toSet.subset sdiff_subset).isClosed
  have hP : IsOpen (S.punctures : Set X)ᶜ := S.punctures.finite_toSet.isClosed.isOpen_compl
  set U₀ : Set X := V ∩ ((S.punctures : Set X) \ {x₀})ᶜ with hU₀
  have hU₀' : IsOpen U₀ := hV.inter hfin.isOpen_compl
  have hx₀ : x₀ ∈ U₀ := ⟨hxV, fun h => h.2 rfl⟩
  obtain ⟨u, hu, hu2⟩ := hA.exists_reading (U := U₀ ∩ (S.punctures : Set X)ᶜ)
    (fun x hx => hx.1.1) (S.isAlmostComplex.mono inter_subset_right)
    fun _ _ x hx => hS x hx.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hu' : ContinuousOn (fun x => u (0, x)) (U₀ ∩ (S.punctures : Set X)ᶜ) :=
    hu.comp (by fun_prop) fun x hx => ⟨h0, hx⟩
  -- a spinor without zeros
  obtain ⟨W, hW, hWo, hxW, ψ, hψ, hψ'⟩ : ∃ W ⊆ U₀, IsOpen W ∧ x₀ ∈ W ∧ ∃ ψ : X → ℍ[ℝ],
      ContinuousOn ψ (W ∩ (S.punctures : Set X)ᶜ) ∧ ∀ x ∈ W ∩ (S.punctures : Set X)ᶜ,
        ψ x ≠ 0 ∧ ψ x * u (0, x) = (Complex.I : ℍ[ℝ]) * ψ x := by
    by_cases h : x₀ ∈ S.punctures
    · obtain ⟨W, hW, hWo, hxW, key⟩ := exists_spinor_punctured (S.isInterior x₀ h)
        (hU₀'.mem_nhds hx₀)
      have he : W ∩ (S.punctures : Set X)ᶜ = W \ {x₀} := by
        ext x
        refine ⟨fun hx => ⟨hx.1, fun h' => hx.2 (by rwa [h'])⟩, fun hx => ⟨hx.1, fun h' => ?_⟩⟩
        exact (hW hx.1).2 ⟨h', hx.2⟩
      refine ⟨W, hW, hWo, hxW, ?_⟩
      rw [he]
      refine key _ (hu'.mono ?_) fun x hx => (hu2 0 h0 x ?_).1
      · rw [← he]
        exact inter_subset_inter_left _ hW
      · rw [← he] at hx
        exact ⟨hW hx.1, hx.2⟩
    · obtain ⟨W, hW, hWo, hxW, ψ, hψ, key⟩ := exists_spinor_nhds (hU₀'.inter hP) ⟨hx₀, h⟩ hu'
        fun x hx => (hu2 0 h0 x hx).1
      exact ⟨W, hW.trans inter_subset_left, hWo, hxW, ψ, hψ.mono inter_subset_left,
        fun x hx => key x hx.1⟩
  refine ⟨W, A, fun x => ‖ψ x‖⁻¹ • ψ x, hWo, hxW, fun x hx h => ?_, hA.mono fun x hx => (hW hx).1,
    (hψ.norm.inv₀ fun x hx => norm_ne_zero_iff.2 (hψ' x hx).1).smul hψ, fun x hx h => ⟨?_, ?_⟩⟩
  · by_contra hne
    exact (hW hx).2 ⟨h, hne⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hψ' x ⟨hx, h⟩).1)]
  · intro v w hvw
    have h1 : w = u (0, x) * v := (hA.bijective (hW hx).1).1
      (hvw.symm.trans ((hu2 0 h0 x ⟨hW hx, h⟩).2 v))
    rw [h1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, (hψ' x ⟨hx, h⟩).2,
      mul_assoc]

/-- **The `Spin^c` structure of a pair** with an orthogonal almost complex structure. -/
theorem AlmostComplexPair.exists_spinCLift (S : AlmostComplexPair oX)
    (hS : IsOrthogonalOn g (S.punctures : Set X)ᶜ S.J) : ∃ T : SpinCLift g oX, T.HasPair S := by
  classical
  choose U A ψ hU hxU hP hA hψ hψ' using S.exists_spinor hS
  have hne {i x} (hx : x ∈ U i) (h : x ∉ S.punctures) : ψ i x ≠ 0 :=
    norm_ne_zero_iff.1 ((hψ' i x hx h).1 ▸ one_ne_zero)
  have hid {i x} (hx : x ∈ U i) : IsSpinCMap (A i x) (A i x) (.id ℝ ℍ[ℝ]) :=
    ⟨fun _ _ => rfl, fun _ => rfl, .id ℝ _, fun _ _ => rfl, fun v w h q =>
      congrArg (q * ·) (((hA i).bijective hx).1 h).symm⟩
  -- the lifts that carry the spinors to each other
  have hex : ∀ i j x, ∃ P : ℍ[ℝ] →L[ℝ] ℍ[ℝ], x ∈ U i ∩ U j →
      IsSpinCMap (A i x) (A j x) P ∧ (x ∉ S.punctures → P (ψ j x) = ψ i x) ∧
        (i = j → P = .id ℝ _) := by
    intro i j x
    by_cases hx : x ∈ U i ∩ U j
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨.id ℝ _, fun _ => ⟨hid hx.1, fun _ => rfl, fun _ => rfl⟩⟩
    have h : x ∉ S.punctures := fun h => hij ((hP i x hx.1 h).symm.trans (hP j x hx.2 h))
    obtain ⟨P, h1, h2⟩ := (hA i).exists_isSpinCMap (hA j) hx (hne hx.2 h)
      ((hψ' i x hx.1 h).1.trans (hψ' j x hx.2 h).1.symm) (hψ' i x hx.1 h).2 (hψ' j x hx.2 h).2
    exact ⟨P, fun _ => ⟨h1, fun _ => h2, fun h => absurd h hij⟩⟩
  choose P hPl using hex
  have hoff {i j x} (hij : i ≠ j) (hx : x ∈ U i ∩ U j) : x ∉ S.punctures :=
    fun h => hij ((hP i x hx.1 h).symm.trans (hP j x hx.2 h))
  refine ⟨⟨X, U, hU, fun x => ⟨x, hxU x⟩, A, hA, P, fun i j => ?_, fun i j x hx => (hPl i j x hx).1,
    fun i j k x hx q => ?_⟩, ψ, ⟨⟨hψ, fun i j x hx => (hPl i j x hx.1).2.1 hx.2,
      fun i x hx => hne hx.1 hx.2⟩, fun i x hx => (hψ' i x hx.1 hx.2).2⟩⟩
  · rcases eq_or_ne i j with rfl | hij
    · exact (continuousOn_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])).congr
        fun x hx => (hPl i i x hx).2.2 rfl
    · exact (hA i).continuousOn_isSpinCMap (hA j) Subset.rfl
        ((hψ i).mono fun x hx => ⟨hx.1, hoff hij hx⟩) ((hψ j).mono fun x hx => ⟨hx.2, hoff hij hx⟩)
        (fun x hx => hne hx.2 (hoff hij hx))
        fun x hx => ⟨(hPl i j x hx).1, (hPl i j x hx).2.1 (hoff hij hx)⟩
  · obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    rcases eq_or_ne i j with rfl | hij
    · rw [(hPl i i x ⟨hi, hi⟩).2.2 rfl]
      rfl
    have h := hoff hij ⟨hi, hj⟩
    obtain ⟨a1, a2, -⟩ := hPl i j x ⟨hi, hj⟩
    obtain ⟨b1, b2, -⟩ := hPl j k x ⟨hj, hk⟩
    obtain ⟨c1, c2, -⟩ := hPl i k x ⟨hi, hk⟩
    have key := (a1.comp b1 ((hA j).bijective hj).2).eq_of_apply_eq c1 ((hA i).bijective hi).2
      ((hA k).bijective hk).2 (hne hk h)
      (by rw [c2 h, ContinuousLinearMap.comp_apply, b2 h, a2 h])
    exact congrArg (· q) key

end FloerAnalysis
