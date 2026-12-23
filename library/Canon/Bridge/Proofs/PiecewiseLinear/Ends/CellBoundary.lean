/-
The boundary of a piecewise-linear cell, and its triangulation.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Cell
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel

/-!
# Cells as polyhedra with boundary

At a point of the sphere the cube has a chart: with `a i` the distances to the facets through the
point, the least of them and their differences from one of them.  So the boundary of a cell lies in
the piecewise-linear boundary of the cell, and a cell is the space of a finite complex.

## Main results

* `Canon.Ends.exists_chart_plSphere`: the chart of the cube.
* `Canon.Ends.IsPLCell.subset_plBoundary`: the boundary of a cell.
* `Canon.Ends.IsPLCell.exists_complex`: a cell as a finite complex.
-/

noncomputable section

open Set Topology Geometry

namespace Canon.Ends

variable {n : ℕ}

/-- At a point of the sphere the cube has a chart which sends the point to the hyperplane. -/
theorem exists_chart_plSphere {x : Fin (n + 1) → ℝ} (hx : x ∈ plSphere n) :
    ∃ U T, IsPLChartOn (n + 1) (plBall (n + 1)) U T ∧ x ∈ U ∧ T x 0 = 0 := by
  classical
  obtain ⟨hxb, i₀, hi₀⟩ := hx
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ |x i| = 1
  have hI : I.Nonempty := ⟨i₀, by simp [I, hi₀]⟩
  let s : Fin (n + 1) → ℝ := fun i ↦ if x i < 0 then -1 else 1
  have hs : ∀ i, s i * s i = 1 := fun i ↦ by simp only [s]; split_ifs <;> norm_num
  -- the coordinates: the distances to the facets through the point, the others kept
  let a : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun u i ↦ if i ∈ I then 1 - s i * u i else u i
  let b : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y i ↦
    if i ∈ I then s i * (1 - y i) else y i
  have hba : ∀ u, b (a u) = u := fun u ↦ funext fun i ↦ by
    simp only [a, b]
    split_ifs with h
    · rw [sub_sub_cancel, ← mul_assoc, hs, one_mul]
    · rfl
  have hab : ∀ y, a (b y) = y := fun y ↦ funext fun i ↦ by
    simp only [a, b]
    split_ifs with h
    · rw [← mul_assoc, hs, one_mul, sub_sub_cancel]
    · rfl
  -- the fold of the orthant onto the half-space
  let σ := Equiv.swap (0 : Fin (n + 1)) i₀
  let m : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ I.inf' hI y
  let T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun u j ↦
    if j = 0 then m (a u) else if σ j ∈ I then a u (σ j) - a u i₀ else a u (σ j)
  let d : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v i ↦ if i = i₀ then 0 else v (σ i)
  let A : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v i ↦
    if i ∈ I then v 0 - m (d v) + d v i else v (σ i)
  let S : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun v ↦ b (A v)
  have hi₀I : i₀ ∈ I := by simp [I, hi₀]
  have hσ : ∀ i, σ (σ i) = i := fun i ↦ Equiv.swap_apply_self _ _ _
  have hσ0 : ∀ i, σ i = 0 ↔ i = i₀ := fun i ↦ by
    rw [← σ.apply_eq_iff_eq (y := i₀)]
    simp [σ]
  have hm_add : ∀ (y : Fin (n + 1) → ℝ) c, m (fun i ↦ c + y i) = c + m y := fun y c ↦ by
    refine le_antisymm ?_ (Finset.le_inf' hI _ fun i hi ↦
      add_le_add_right (Finset.inf'_le y hi) c)
    obtain ⟨i, hi, he⟩ := I.exists_mem_eq_inf' hI y
    exact (Finset.inf'_le _ hi).trans_eq (congrArg (c + ·) he.symm)
  have hm_congr : ∀ y y', (∀ i ∈ I, y i = y' i) → m y = m y' := fun y y' h ↦
    Finset.inf'_congr hI rfl h
  have hTS : ∀ v, T (S v) = v := fun v ↦ by
    have hmA : m (A v) = v 0 := by
      rw [hm_congr (A v) (fun i ↦ v 0 - m (d v) + d v i) fun i hi ↦ if_pos hi, hm_add]
      ring
    funext j
    simp only [T, S, hab]
    split_ifs with h0 hI'
    · rw [hmA, h0]
    · have hne : σ j ≠ i₀ := fun h ↦ h0 (by rw [← hσ j, (hσ0 (σ j)).2 h])
      simp only [A, if_pos hI', if_pos hi₀I, d, if_neg hne, hσ, if_true]
      ring
    · simp only [A, if_neg hI', hσ]
  have hST : ∀ u, S (T u) = u := fun u ↦ by
    have hdT : ∀ i ∈ I, d (T u) i = a u i - a u i₀ := fun i hi ↦ by
      rcases eq_or_ne i i₀ with rfl | hne
      · simp [d]
      · simp [d, T, hne, hσ, hi, show σ i ≠ 0 from fun h ↦ hne ((hσ0 i).1 h)]
    have hmd : m (d (T u)) = m (a u) - a u i₀ := by
      rw [hm_congr (d (T u)) (fun i ↦ -a u i₀ + a u i) fun i hi ↦ by rw [hdT i hi]; ring, hm_add]
      ring
    refine (congrArg b (funext fun i ↦ ?_)).trans (hba u)
    simp only [A]
    split_ifs with hi
    · rw [hdT i hi, hmd, show T u 0 = m (a u) from if_pos rfl]
      ring
    · have hne : σ i ≠ 0 := fun h ↦ hi ((hσ0 i).1 h ▸ hi₀I)
      simp [T, hne, hσ, hi]
  let V : Set (Fin (n + 1) → ℝ) :=
    {u | ∀ i, if i ∈ I then 1 - s i * u i < 2 else |u i| < 1}
  have hV : IsOpen V := by
    simp only [V, ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    split_ifs
    · exact isOpen_lt (continuous_const.sub (continuous_const.mul (continuous_apply i)))
        continuous_const
    · exact isOpen_lt (continuous_apply i).abs continuous_const
  have hxI : ∀ i ∈ I, s i * x i = 1 := fun i hi ↦ by
    have h := (Finset.mem_filter.1 hi).2
    simp only [s]
    split_ifs with hneg
    · rw [abs_of_neg hneg] at h; linarith
    · rw [abs_of_nonneg (not_lt.1 hneg)] at h; linarith
  have hxV : x ∈ V := fun i ↦ by
    split_ifs with hi
    · rw [hxI i hi]; norm_num
    · exact (hxb i).lt_of_ne fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  -- on that open set the cube is the orthant
  have hball : ∀ u ∈ V, (u ∈ plBall (n + 1) ↔ ∀ i ∈ I, 0 ≤ 1 - s i * u i) := fun u hu ↦ by
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have := abs_le.1 (h i)
      simp only [s]
      split_ifs <;> linarith
    · have h' := hu i
      by_cases hi : i ∈ I
      · have h0 := h i hi
        rw [if_pos hi] at h'
        simp only [s] at h' h0
        rw [abs_le]
        split_ifs at h' h0 <;> constructor <;> linarith
      · rw [if_neg hi] at h'
        exact h'.le
  have hScont : Continuous S := by
    have hd : Continuous d := continuous_pi fun i ↦ by
      simp only [d]; split_ifs <;> fun_prop
    have hm : Continuous m := Continuous.finset_inf'_apply (f := fun i (y : Fin (n + 1) → ℝ) ↦ y i) hI
      fun i _ ↦ continuous_apply i
    have hA : Continuous A := continuous_pi fun i ↦ by
      simp only [A]; split_ifs <;> fun_prop
    refine (show Continuous b from continuous_pi fun i ↦ ?_).comp hA
    simp only [b]; split_ifs <;> fun_prop
  refine ⟨V, T, isPLChartOn_of_leftInvOn (S := S) hV (hV.preimage hScont) ?_ hScont.continuousOn
    ?_ ?_ (fun u _ ↦ hST u) fun v _ ↦ hTS v, hxV, ?_⟩
  · have hproj : ∀ i, IsPiecewiseAffineOn (fun u ↦ a u i) (plBall (n + 1) ∩ V) := fun i ↦ by
      let p : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).toContinuousAffineMap
      by_cases hi : i ∈ I
      · exact (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousAffineMap.const ℝ _ (1 : ℝ) - s i • p) _).congr fun u _ ↦ by simp [a, hi, p]
      · exact (isPiecewiseAffineOn_continuousAffineMap p _).congr fun u _ ↦ by simp [a, hi, p]
    refine isPiecewiseAffineOn_pi fun j ↦ ?_
    by_cases h0 : j = 0
    · refine IsPiecewiseAffineOn.congr ?_ fun u _ ↦ if_pos h0
      have hsucc : ∀ (J : Finset (Fin (n + 1))) (hJ : J.Nonempty),
          IsPiecewiseAffineOn (fun u ↦ J.inf' hJ (a u)) (plBall (n + 1) ∩ V) := fun J hJ ↦ by
        induction hJ using Finset.Nonempty.cons_induction with
        | singleton i => simpa using hproj i
        | cons i J hi hJ ih => exact ((hproj i).min ih).congr fun u _ ↦ Finset.inf'_cons hJ _
      exact hsucc I hI
    · by_cases hj : σ j ∈ I
      · exact ((isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
            univ).comp ((hproj (σ j)).prodMk (hproj i₀)) (mapsTo_univ _ _)).congr
          fun u _ ↦ by simp [T, h0, hj]
      · exact (hproj (σ j)).congr fun u _ ↦ by simp [T, h0, hj]
  · rintro u ⟨hu, huV⟩
    refine ⟨show S (T u) ∈ V from (hST u).symm ▸ huV, ?_⟩
    show 0 ≤ T u 0
    rw [show T u 0 = I.inf' hI (a u) from if_pos rfl]
    refine Finset.le_inf' hI _ fun i hi ↦ ?_
    simpa [a, hi] using (hball u huV).1 hu i hi
  · rintro v ⟨hv, hv0⟩
    refine ⟨(hball _ hv).2 fun i hi ↦ ?_, hv⟩
    have h1 : 1 - s i * S v i = A v i := by
      rw [← congrFun (hab (A v)) i]
      simp [a, S, hi]
    rw [h1]
    simp only [A, if_pos hi]
    linarith [show (0 : ℝ) ≤ v 0 from hv0, Finset.inf'_le (d v) hi (s := I)]
  · show (if (0 : Fin (n + 1)) = 0 then m (a x) else _) = 0
    rw [if_pos rfl]
    refine le_antisymm ((Finset.inf'_le _ hi₀I).trans_eq ?_) (Finset.le_inf' hI _ fun i hi ↦ ?_)
    · simp [a, hi₀I, hxI i₀ hi₀I]
    · simp [a, hi, hxI i hi]

/-- The cube is the space of a finite complex. -/
theorem exists_complex_plBall (n : ℕ) :
    ∃ Q : SimplicialComplex ℝ (Fin n → ℝ), Q.faces.Finite ∧ Q.space = plBall n := by
  classical
  let L : Finset ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := (Finset.univ ×ˢ ({1, -1} : Finset ℝ)).image fun p ↦
    ContinuousAffineMap.const ℝ _ 1 -
      (p.2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.1).toContinuousAffineMap
  have hball : plBall n = halfSpaceInter L := by
    ext y
    simp only [plBall, halfSpaceInter, L, mem_ofPred_eq, Finset.forall_mem_image, Prod.forall,
      Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp only [ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_const, Pi.sub_apply,
      Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      abs_le]
    exact ⟨fun h i b hb ↦ by rcases hb with rfl | rfl <;> linarith [(h i).1, (h i).2],
      fun h i ↦ ⟨by linarith [h i (-1) (.inr rfl)], by linarith [h i 1 (.inl rfl)]⟩⟩
  exact ⟨_, finite_faces_signComplex L (plBall n),
    (hball ▸ isSignClosed_halfSpaceInter subset_rfl :
      IsSignClosed L (plBall n)).space_signComplex (isCompact_plBall n).isBounded⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B R : Set E}

namespace IsPLCell

/-- The boundary of a cell lies in its piecewise-linear boundary. -/
theorem subset_plBoundary (h : IsPLCell n B R) : R ⊆ plBoundary (n + 1) B := by
  obtain ⟨j, p, hj, hp, hpj, -, hps⟩ := h.exists_chart
  intro r hr
  have hrB := h.subset hr
  obtain ⟨U, T, hT, hxU, h0⟩ := exists_chart_plSphere (hps.bijOn.mapsTo hr)
  obtain ⟨U', hU', hU'eq⟩ := hT.transfer (X := B) (W := univ) (W' := univ) isOpen_univ isOpen_univ
    (by rw [inter_univ]; exact hp.isPiecewiseAffineOn)
    (by rw [inter_univ]; exact hj.isPiecewiseAffineOn.1)
    (by rw [inter_univ, inter_univ]; exact hp.bijOn.mapsTo)
    (by rw [inter_univ, inter_univ]; exact hj.bijOn.mapsTo)
    (by rw [inter_univ]; exact hpj.2) (by rw [inter_univ]; exact hpj.1)
  exact ⟨hrB, U', _, hU', (hU'eq.symm.subset ⟨⟨hrB, trivial⟩, hxU⟩).2, h0⟩

/-- A cell is the space of a finite complex. -/
theorem exists_complex (h : IsPLCell n B R) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = B := by
  obtain ⟨j, hj, -⟩ := h
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_plBall (n + 1)
  obtain ⟨K, -, hK, hKs, -, -⟩ := exists_inverse_of_injOn hQ
    (hQs.symm ▸ hj.isPiecewiseAffineOn) (hQs.symm ▸ hj.bijOn.injOn)
  exact ⟨K, hK, hKs.trans (hQs.symm ▸ hj.bijOn.image_eq)⟩

end IsPLCell

end Canon.Ends
