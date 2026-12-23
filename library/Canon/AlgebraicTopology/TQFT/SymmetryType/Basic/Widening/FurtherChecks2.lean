import Canon.AlgebraicTopology.TQFT.SymmetryType.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional


namespace PinTwistedAdjoint

open CliffordAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

noncomputable def ιInvCl : CliffordAlgebra Q →ₗ[ℝ] V :=
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  ExteriorAlgebra.ιInv ∘ₗ (equivExterior Q).toLinearMap

theorem ιInvCl_ι (v : V) : ιInvCl Q (ι Q v) = v := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι Q v)) = v
  rw [changeForm_ι]
  exact ExteriorAlgebra.ι_leftInverse v

theorem ι_cancel {v w : V} (h : ι Q v = ι Q w) : v = w := by
  simpa only [ιInvCl_ι] using congrArg (ιInvCl Q) h

theorem involute_mul_ι_mul_inv_mem {x : (CliffordAlgebra Q)ˣ}
    (hx : x ∈ pinGroupOfUnitVectors Q) (v : V) :
    ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w := by
  have hinv (x : (CliffordAlgebra Q)ˣ) (v₀ : V) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) :
      ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (Q v₀ • v₀) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hx, map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num)
  have hgen (x : (CliffordAlgebra Q)ˣ) (v₀ : V) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) (v : V) :
      ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w :=
    ⟨Q v₀ • -(QuadraticMap.polar Q v₀ v • v₀ - Q v₀ • v), by
      rw [hinv x v₀ hx h₀, hx, involute_ι, map_smul, map_smul, map_neg, ← ι_mul_ι_mul_ι,
        mul_smul_comm, neg_mul, neg_mul]⟩
  have hneg (v : V) : involute ((-1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
      ↑(-1 : (CliffordAlgebra Q)ˣ)⁻¹ = ι Q v := by
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul, inv_neg,
      inv_one, mul_neg, mul_one, neg_neg]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra Q)ˣ) _ => ∀ v, ∃ w,
    involute (x : CliffordAlgebra Q) * ι Q v *
        ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q w) ?_ ?_ ?_ ?_ hx v
  · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
    · exact ⟨v, hneg v⟩
    · exact hgen x v₀ hv h₀ v
  · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
    · exact ⟨v, by rw [inv_neg, inv_one]; exact hneg v⟩
    · refine hgen x⁻¹ (Q v₀ • v₀) (hinv x v₀ hv h₀) ?_ v
      rw [QuadraticMap.map_smul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num
  · exact fun v => ⟨v, by simp only [Units.val_one, map_one, one_mul, inv_one, mul_one]⟩
  · intro x y _ _ hx hy v
    obtain ⟨w₁, h₁⟩ := hy v
    obtain ⟨w₂, h₂⟩ := hx w₁
    exact ⟨w₂, by
      rw [← h₂, ← h₁, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, map_mul]
      simp only [mul_assoc]⟩

noncomputable def twistLin (u : (CliffordAlgebra Q)ˣ) : V →ₗ[ℝ] V :=
  ιInvCl Q ∘ₗ LinearMap.mulRight ℝ ((u⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∘ₗ
    LinearMap.mulLeft ℝ (involute (u : CliffordAlgebra Q)) ∘ₗ ι Q

theorem ι_twistLin {u : (CliffordAlgebra Q)ˣ} (hu : u ∈ pinGroupOfUnitVectors Q) (v : V) :
    ι Q (twistLin Q u v) = involute (u : CliffordAlgebra Q) * ι Q v * ↑u⁻¹ := by
  obtain ⟨w, hw⟩ := involute_mul_ι_mul_inv_mem Q hu v
  simp only [twistLin, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [hw, ιInvCl_ι]

noncomputable def twistEnd : pinGroupOfUnitVectors Q →* Module.End ℝ V where
  toFun u := twistLin Q u
  map_one' := by
    ext v
    refine ι_cancel Q ?_
    rw [ι_twistLin Q (1 : pinGroupOfUnitVectors Q).2]
    simp only [OneMemClass.coe_one, Units.val_one, map_one, one_mul, inv_one, mul_one,
      Module.End.one_apply]
  map_mul' a b := by
    ext v
    refine ι_cancel Q ?_
    rw [Module.End.mul_apply, ι_twistLin Q (a * b).2, ι_twistLin Q a.2,
      ι_twistLin Q b.2]
    simp only [Subgroup.coe_mul, Units.val_mul, map_mul, _root_.mul_inv_rev, mul_assoc]

noncomputable def twistedAdjoint : pinGroupOfUnitVectors Q →* (V ≃ₗ[ℝ] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V).toMonoidHom.comp
    (twistEnd Q).toHomUnits

theorem twistedAdjoint_apply (u : pinGroupOfUnitVectors Q) (v : V) :
    twistedAdjoint Q u v = twistLin Q u v :=
  rfl

theorem algebraMap_cancel {r s : ℝ}
    (h : algebraMap ℝ (CliffordAlgebra Q) r = algebraMap ℝ (CliffordAlgebra Q) s) : r = s := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have key (t : ℝ) : ExteriorAlgebra.algebraMapInv
      (equivExterior Q (algebraMap ℝ (CliffordAlgebra Q) t)) = t := by
    show ExteriorAlgebra.algebraMapInv
      (changeForm changeForm.associated_neg_proof (algebraMap ℝ (CliffordAlgebra Q) t)) = t
    rw [changeForm_algebraMap]
    exact ExteriorAlgebra.algebraMap_leftInverse (M := V) t
  rw [← key r, h, key s]

theorem involute_eq_or_neg {u : (CliffordAlgebra Q)ˣ} (hu : u ∈ pinGroupOfUnitVectors Q) :
    involute (u : CliffordAlgebra Q) = u ∨ involute (u : CliffordAlgebra Q) = -u :=
  (Subgroup.closure_le (K := signedUnits Q)).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by simp only [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, involute_ι])) hu

theorem Q_twistLin {u : (CliffordAlgebra Q)ˣ} (hu : u ∈ pinGroupOfUnitVectors Q) (v : V) :
    Q (twistLin Q u v) = Q v := by
  apply algebraMap_cancel Q
  rw [← ι_sq_scalar, ← ι_sq_scalar, ι_twistLin Q hu]
  have hc : (u : CliffordAlgebra Q) * ι Q v * ↑u⁻¹ * (↑u * ι Q v * ↑u⁻¹) =
      ι Q v * ι Q v := by
    rw [show (u : CliffordAlgebra Q) * ι Q v * ↑u⁻¹ * (↑u * ι Q v * ↑u⁻¹) =
        ↑u * (ι Q v * ι Q v) * ↑u⁻¹ by simp only [mul_assoc, Units.inv_mul_cancel_left],
      ι_sq_scalar, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
  rcases involute_eq_or_neg Q hu with h | h <;> rw [h]
  · exact hc
  · simpa only [neg_mul, mul_neg, neg_neg] using hc

theorem reverse_mul_self_of_mem {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ pinGroupOfUnitVectors Q) :
    reverse (x : CliffordAlgebra Q) * x = 1 ∨ reverse (x : CliffordAlgebra Q) * x = -1 := by
  have hgen (v : V) (h₀ : Q v = 1 ∨ Q v = -1) :
      reverse (ι Q v) * ι Q v = 1 ∨ reverse (ι Q v) * ι Q v = -1 := by
    rw [reverse_ι, ι_sq_scalar]
    rcases h₀ with h | h <;> rw [h]
    · exact Or.inl (map_one _)
    · exact Or.inr (by rw [map_neg, map_one])
  have hinv (x : (CliffordAlgebra Q)ˣ) (v₀ : V) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) :
      ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (Q v₀ • v₀) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hx, map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num)
  have hm1 : reverse ((-1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) *
      ((-1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 1 := by
    rw [Units.val_neg, Units.val_one, map_neg, reverse.map_one, neg_mul_neg, one_mul]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra Q)ˣ) _ =>
    reverse (x : CliffordAlgebra Q) * x = 1 ∨ reverse (x : CliffordAlgebra Q) * x = -1)
    ?_ ?_ ?_ ?_ hx
  · rintro x (rfl | ⟨v₀, hv, h₀⟩)
    · exact Or.inl hm1
    · rw [hv]; exact hgen v₀ h₀
  · rintro x (rfl | ⟨v₀, hv, h₀⟩)
    · rw [inv_neg, inv_one]; exact Or.inl hm1
    · rw [hinv x v₀ hv h₀]
      refine hgen _ ?_
      rw [QuadraticMap.map_smul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num
  · exact Or.inl (by rw [Units.val_one, reverse.map_one, one_mul])
  · intro x y _ _ hx hy
    rw [Units.val_mul, reverse.map_mul,
      show reverse (y : CliffordAlgebra Q) * reverse (x : CliffordAlgebra Q) * (↑x * ↑y) =
        reverse (y : CliffordAlgebra Q) * (reverse (x : CliffordAlgebra Q) * ↑x) * ↑y by
          simp only [mul_assoc]]
    rcases hx with h | h <;> rw [h]
    · rw [mul_one]; exact hy
    · rw [mul_neg_one, neg_mul]
      rcases hy with h' | h' <;> rw [h']
      · exact Or.inr rfl
      · exact Or.inl (neg_neg 1)

section Diagonal

open Submodule

variable (m : ℕ) (ε : ℝ)

abbrev Qd : QuadraticForm ℝ (Fin m → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin m => ε

theorem Qd_apply (v : Fin m → ℝ) : Qd m ε v = ε * ∑ i, v i * v i := by
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Finset.mul_sum]

theorem polar_Qd (a x : Fin m → ℝ) :
    QuadraticMap.polar (Qd m ε) a x = 2 * ε * ∑ i, a i * x i := by
  simp only [QuadraticMap.polar, Qd_apply, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable abbrev eIso : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin m → ℝ)

theorem Qd_eIso (x : EuclideanSpace ℝ (Fin m)) : Qd m ε (eIso m x) = ε * ‖x‖ ^ 2 := by
  rw [Qd_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]
  rfl

noncomputable def conjIso :
    (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) →*
      ((Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)) where
  toFun φ := (eIso m).symm.trans (φ.toLinearEquiv.trans (eIso m))
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem conjIso_reflection_mem (hε : ε = 1 ∨ ε = -1) (w : EuclideanSpace ℝ (Fin m)) :
    conjIso m (reflection (ℝ ∙ w)ᗮ) ∈ (twistedAdjoint (Qd m ε)).range := by
  have hform (y : EuclideanSpace ℝ (Fin m)) : reflection (ℝ ∙ w)ᗮ y =
      -(2 • (inner ℝ w y / ‖w‖ ^ 2) • w - y) := by
    rw [reflection_orthogonal_apply, reflection_singleton_apply]
    rfl
  by_cases hw : w = 0
  · have h1 : conjIso m (reflection (ℝ ∙ w)ᗮ) = 1 := LinearEquiv.ext fun v => by
      change eIso m (reflection (ℝ ∙ w)ᗮ ((eIso m).symm v)) = v
      rw [hform, hw]
      simp only [inner_zero_left, zero_div, smul_zero, zero_sub, neg_neg,
        LinearEquiv.apply_symm_apply]
    rw [h1]
    exact one_mem _
  have hc0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  set a : Fin m → ℝ := eIso m (‖w‖⁻¹ • w) with ha
  have hQa : Qd m ε a = ε := by
    rw [ha, Qd_eIso, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0, one_pow, mul_one]
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let U : (CliffordAlgebra (Qd m ε))ˣ :=
    { val := ι (Qd m ε) a
      inv := ε • ι (Qd m ε) a
      val_inv := by
        rw [mul_smul_comm, ι_sq_scalar, hQa, Algebra.smul_def, ← map_mul, hεε, map_one]
      inv_val := by
        rw [smul_mul_assoc, ι_sq_scalar, hQa, Algebra.smul_def, ← map_mul, hεε, map_one] }
  have hU : U ∈ pinGroupOfUnitVectors (Qd m ε) :=
    Subgroup.subset_closure (Or.inr ⟨a, rfl, by rw [hQa]; exact hε⟩)
  refine ⟨⟨U, hU⟩, LinearEquiv.ext fun v => ι_cancel (Qd m ε) ?_⟩
  rw [twistedAdjoint_apply, ι_twistLin (Qd m ε) hU]
  change involute (ι (Qd m ε) a) * ι (Qd m ε) v * (ε • ι (Qd m ε) a) =
    ι (Qd m ε) (eIso m (reflection (ℝ ∙ w)ᗮ ((eIso m).symm v)))
  simp only [involute_ι, neg_mul, mul_smul_comm]
  rw [ι_mul_ι_mul_ι, ← LinearMap.map_neg (ι (Qd m ε)), ← LinearMap.map_smul (ι (Qd m ε)) ε]
  congr 1
  rw [hform, polar_Qd, hQa]
  funext i
  simp [a, PiLp.inner_apply]
  ring_nf
  have hε2 : ε ^ 2 = 1 := by rw [sq]; exact hεε
  have hsum : ∑ x, ‖w‖⁻¹ * w.ofLp x * v x = ‖w‖⁻¹ * ∑ x, v x * w.ofLp x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hε2, hsum]
  ring

theorem mem_range_twistedAdjoint (hε : ε = 1 ∨ ε = -1) (f : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hf : ∀ v, Qd m ε (f v) = Qd m ε v) : f ∈ (twistedAdjoint (Qd m ε)).range := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let g : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearEquiv := (eIso m).trans (f.trans (eIso m).symm)
      norm_map' := fun x => by
        have h := hf (eIso m x)
        rw [← LinearEquiv.apply_symm_apply (eIso m) (f (eIso m x)), Qd_eIso, Qd_eIso] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (mul_left_cancel₀ hε0 h) }
  have hg : conjIso m g = f := LinearEquiv.ext fun v => by
    change eIso m ((eIso m).symm (f (eIso m ((eIso m).symm v)))) = f v
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hle : Subgroup.closure (Set.range fun w : EuclideanSpace ℝ (Fin m) =>
      reflection (ℝ ∙ w)ᗮ) ≤ (twistedAdjoint (Qd m ε)).range.comap (conjIso m) :=
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨w, rfl⟩
      exact conjIso_reflection_mem m ε hε w)
  rw [LinearIsometryEquiv.reflections_generate] at hle
  rw [← hg]
  exact hle (Subgroup.mem_top g)

noncomputable abbrev E (i : Fin m) : CliffordAlgebra (Qd m ε) := ι (Qd m ε) (Pi.single i 1)

theorem Qd_single (i : Fin m) : Qd m ε (Pi.single i 1) = ε := by
  rw [Qd_apply, Finset.sum_eq_single i
    (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (by simp),
    Pi.single_eq_same, mul_one, mul_one]

theorem E_sq (i : Fin m) : E m ε i * E m ε i = algebraMap ℝ _ ε := by
  rw [ι_sq_scalar, Qd_single]

theorem E_anticomm {i j : Fin m} (h : i ≠ j) : E m ε i * E m ε j = -(E m ε j * E m ε i) := by
  have hp := ι_mul_ι_add_swap (Q := Qd m ε) (Pi.single i 1) (Pi.single j 1)
  rw [polar_Qd, Finset.sum_eq_zero (fun k _ => ?_), mul_zero, map_zero] at hp
  · exact eq_neg_of_add_eq_zero_left hp
  · rcases eq_or_ne k i with rfl | hk
    · rw [Pi.single_eq_of_ne h, mul_zero]
    · rw [Pi.single_eq_of_ne hk, zero_mul]

noncomputable def word (l : List (Fin m)) : CliffordAlgebra (Qd m ε) := (l.map (E m ε)).prod

theorem word_cons (i : Fin m) (l : List (Fin m)) :
    word m ε (i :: l) = E m ε i * word m ε l := by
  simp only [word, List.map_cons, List.prod_cons]

theorem word_append (l l' : List (Fin m)) : word m ε (l ++ l') = word m ε l * word m ε l' := by
  simp only [word, List.map_append, List.prod_append]

theorem twist_word (hεε : ε * ε = 1) (i : Fin m) (l : List (Fin m)) :
    ε • (E m ε i * involute (word m ε l) * E m ε i) = (-1 : ℝ) ^ l.count i • word m ε l := by
  induction l with
  | nil =>
    simp only [word, List.map_nil, List.prod_nil, map_one, mul_one, E_sq, List.count_nil,
      pow_zero, Algebra.smul_def, ← map_mul, hεε, map_one]
  | cons j l ih =>
    rw [word_cons, map_mul, involute_ι]
    rcases eq_or_ne j i with rfl | hj
    · have h1 : E m ε j * (-ι (Qd m ε) (Pi.single j 1) * involute (word m ε l)) * E m ε j =
          -(E m ε j * (E m ε j * involute (word m ε l) * E m ε j)) := by
        simp only [neg_mul, mul_neg, mul_assoc]
      rw [h1, smul_neg, ← mul_smul_comm, ih, mul_smul_comm, List.count_cons_self, pow_succ,
        mul_neg_one, neg_smul]
    · have h1 : E m ε i * (-ι (Qd m ε) (Pi.single j 1) * involute (word m ε l)) * E m ε i =
          E m ε j * (E m ε i * involute (word m ε l) * E m ε i) := by
        have ha := E_anticomm m ε hj.symm
        simp only [E] at ha
        rw [neg_mul, mul_neg, ← mul_assoc, ha]
        simp only [neg_mul, neg_neg, mul_assoc]
      rw [h1, ← mul_smul_comm, ih, mul_smul_comm, List.count_cons_of_ne hj]

theorem E_mul_word (i : Fin m) (l : List (Fin m)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ E m ε i * word m ε l = s • (word m ε l * E m ε i) := by
  induction l with
  | nil => exact ⟨1, Or.inl rfl, by simp only [word, List.map_nil, List.prod_nil, mul_one,
      one_mul, one_smul]⟩
  | cons j l ih =>
    obtain ⟨s, hs, h⟩ := ih
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨s, hs, ?_⟩
      rw [word_cons]
      conv_lhs => rw [h]
      rw [mul_smul_comm, ← mul_assoc]
    · refine ⟨-s, by rcases hs with rfl | rfl <;> norm_num, ?_⟩
      rw [word_cons, ← mul_assoc, E_anticomm m ε hij, neg_mul, mul_assoc, h, mul_smul_comm,
        neg_smul, mul_assoc]

theorem word_mem_bot_of_even :
    ∀ (n : ℕ) (l : List (Fin m)), l.length = n → (∀ i, Even (l.count i)) →
      word m ε l ∈ (⊥ : Subalgebra ℝ (CliffordAlgebra (Qd m ε))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl he
  match l with
  | [] => exact one_mem _
  | j :: t =>
    have hjt : j ∈ t := by
      have h := he j
      rw [List.count_cons_self] at h
      exact List.count_pos_iff.mp (by
        rcases Nat.even_or_odd (t.count j) with h' | h'
        · exact absurd h (Nat.not_even_iff_odd.mpr h'.add_one)
        · exact h'.pos)
    obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hjt
    obtain ⟨s, -, hs⟩ := E_mul_word m ε j t₁
    have hEE : word m ε t₁ * E m ε j * (E m ε j * word m ε t₂) =
        ε • (word m ε t₁ * word m ε t₂) := by
      rw [mul_assoc, ← mul_assoc (E m ε j) (E m ε j), E_sq, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm]
    have hw : word m ε (j :: (t₁ ++ j :: t₂)) = (s * ε) • word m ε (t₁ ++ t₂) := by
      rw [word_cons, word_append, word_cons, word_append, ← mul_assoc, hs, smul_mul_assoc,
        hEE, smul_smul]
    rw [hw]
    refine Subalgebra.smul_mem _ (ih (t₁ ++ t₂).length ?_ _ rfl fun i => ?_) _
    · simp only [← hl, List.length_cons, List.length_append]
      omega
    · have h := he i
      simp only [List.count_cons, List.count_append] at h ⊢
      rw [Nat.even_iff] at h ⊢
      split_ifs at h <;> omega

theorem mem_span_word (y : CliffordAlgebra (Qd m ε)) :
    y ∈ Submodule.span ℝ (Set.range (word m ε)) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], rfl⟩)
  | ι v =>
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin m → ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[i], by simp [word]⟩)
  | mul a b ha hb =>
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
    exact ⟨l ++ l', word_append m ε l l'⟩
  | add a b ha hb => exact add_mem ha hb

noncomputable def avg (i : Fin m) : CliffordAlgebra (Qd m ε) →ₗ[ℝ] CliffordAlgebra (Qd m ε) :=
  (2 : ℝ)⁻¹ • (LinearMap.id + ε • (LinearMap.mulRight ℝ (E m ε i) ∘ₗ
    LinearMap.mulLeft ℝ (E m ε i) ∘ₗ
      (involute : CliffordAlgebra (Qd m ε) →ₐ[ℝ] CliffordAlgebra (Qd m ε)).toLinearMap))

theorem avg_apply (i : Fin m) (y : CliffordAlgebra (Qd m ε)) :
    avg m ε i y = (2 : ℝ)⁻¹ • (y + ε • (E m ε i * involute y * E m ε i)) :=
  rfl

noncomputable def avgList :
    List (Fin m) → CliffordAlgebra (Qd m ε) →ₗ[ℝ] CliffordAlgebra (Qd m ε)
  | [] => LinearMap.id
  | i :: L => avg m ε i ∘ₗ avgList L

theorem avgList_word (hεε : ε * ε = 1) (l : List (Fin m)) : ∀ L : List (Fin m),
    avgList m ε L (word m ε l) = if ∀ i ∈ L, Even (l.count i) then word m ε l else 0
  | [] => by simp [avgList]
  | i :: L => by
    rw [avgList, LinearMap.comp_apply, avgList_word hεε l L]
    by_cases hL : ∀ j ∈ L, Even (l.count j)
    · rw [if_pos hL]
      by_cases hi : Even (l.count i)
      · rw [if_pos (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          exacts [hi, hL j hj])]
        rw [avg_apply, twist_word m ε hεε, hi.neg_one_pow, one_smul, ← two_smul ℝ (word m ε l),
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      · rw [if_neg (fun h => hi (h i (List.mem_cons.mpr (Or.inl rfl))))]
        rw [avg_apply, twist_word m ε hεε, (Nat.not_even_iff_odd.mp hi).neg_one_pow,
          neg_one_smul, add_neg_cancel, smul_zero]
    · rw [if_neg hL, if_neg (fun h => hL fun j hj => h j (List.mem_cons_of_mem _ hj)),
        map_zero]

theorem avgList_fix (hεε : ε * ε = 1) {x : CliffordAlgebra (Qd m ε)}
    (hx : ∀ i, involute x * E m ε i = E m ε i * x) : ∀ L : List (Fin m), avgList m ε L x = x
  | [] => rfl
  | i :: L => by
    rw [avgList, LinearMap.comp_apply, avgList_fix hεε hx L, avg_apply, mul_assoc, hx i,
      ← mul_assoc, E_sq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      hεε, one_smul, ← two_smul ℝ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem mem_bot_of_twisted (hεε : ε * ε = 1) {x : CliffordAlgebra (Qd m ε)}
    (hx : ∀ i, involute x * E m ε i = E m ε i * x) :
    x ∈ (⊥ : Subalgebra ℝ (CliffordAlgebra (Qd m ε))) := by
  have hA : Submodule.span ℝ (Set.range (word m ε)) ≤
      (Subalgebra.toSubmodule (⊥ : Subalgebra ℝ (CliffordAlgebra (Qd m ε)))).comap
        (avgList m ε (List.finRange m)) := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    show avgList m ε (List.finRange m) (word m ε l) ∈ (⊥ : Subalgebra ℝ _)
    rw [avgList_word m ε hεε]
    split_ifs with h
    · exact word_mem_bot_of_even m ε _ l rfl fun i => h i (List.mem_finRange i)
    · exact zero_mem _
  have h := hA (mem_span_word m ε x)
  rwa [Submodule.mem_comap, avgList_fix m ε hεε hx] at h

end Diagonal

theorem eq_one_or_neg_of_mem_ker (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : pinGroupOfUnitVectors (Qd m ε)) (hu : u ∈ (twistedAdjoint (Qd m ε)).ker) :
    u.1 = 1 ∨ u.1 = -1 := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have htw : ∀ i, involute ((u.1 : CliffordAlgebra (Qd m ε))) * E m ε i =
      E m ε i * u.1 := by
    intro i
    have h1 : twistLin (Qd m ε) u (Pi.single i 1) = Pi.single i 1 :=
      LinearEquiv.congr_fun (MonoidHom.mem_ker.mp hu) _
    have h2 := ι_twistLin (Qd m ε) u.2 (Pi.single i 1)
    rw [h1] at h2
    calc involute (u.1 : CliffordAlgebra (Qd m ε)) * E m ε i =
        involute (u.1 : CliffordAlgebra (Qd m ε)) * E m ε i * ↑(u.1)⁻¹ * u.1 := by
          rw [mul_assoc _ (↑(u.1)⁻¹ : CliffordAlgebra (Qd m ε)), Units.inv_mul, mul_one]
      _ = E m ε i * u.1 := by rw [← h2]
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (mem_bot_of_twisted m ε hεε htw)
  have hn := reverse_mul_self_of_mem (Qd m ε) u.2
  rw [← hr, reverse.commutes, ← map_mul] at hn
  have hr2 : r * r = 1 := by
    rcases hn with h | h
    · exact algebraMap_cancel _ (h.trans (map_one _).symm)
    · exfalso
      have h3 : r * r = -1 := algebraMap_cancel _ (h.trans (by rw [map_neg, map_one]))
      nlinarith [mul_self_nonneg r]
  rcases mul_self_eq_one_iff.mp hr2 with rfl | rfl
  · exact Or.inl (Units.ext (by rw [← hr, map_one, Units.val_one]))
  · exact Or.inr (Units.ext (by rw [← hr, map_neg, map_one, Units.val_neg, Units.val_one]))

theorem exists_twistedAdjoint (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (Q : QuadraticForm ℝ (Fin m → ℝ)) (hQ : Q = QuadraticMap.weightedSumSquares ℝ fun _ => ε) :
    ∃ π : pinGroupOfUnitVectors Q →* ((Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)),
      (∀ u v, involute (u.1 : CliffordAlgebra Q) * ι Q v = ι Q (π u v) * u.1) ∧
      (∀ f, f ∈ π.range ↔ ∀ v, Q (f v) = Q v) ∧
      ∀ u, u ∈ π.ker ↔ u.1 = 1 ∨ u.1 = -1 := by
  subst hQ
  refine ⟨twistedAdjoint _, fun u v => ?_,
    fun f => ⟨?_, mem_range_twistedAdjoint m ε hε f⟩,
    fun u => ⟨eq_one_or_neg_of_mem_ker m hε u, fun hu => ?_⟩⟩
  · rw [twistedAdjoint_apply, ι_twistLin _ u.2, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨u, rfl⟩ v
    exact Q_twistLin _ u.2 v
  · rw [MonoidHom.mem_ker]
    refine LinearEquiv.ext fun v => ?_
    rw [twistedAdjoint_apply]
    change twistLin (Qd m ε) u v = v
    refine ι_cancel (Qd m ε) ?_
    rw [ι_twistLin (Qd m ε) u.2]
    rcases hu with h | h <;> rw [h] <;>
      simp only [Units.val_one, map_one, one_mul, inv_one, mul_one, Units.val_neg, map_neg,
        neg_mul, inv_neg, mul_neg, neg_neg]

end PinTwistedAdjoint
