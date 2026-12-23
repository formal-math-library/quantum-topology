/-
Maps from low-dimensional balls to vectors without zeros.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Null-homotopies of fields on edges and discs

A map of a ball to `E ∖ 0` is homotopic to a constant, relative to the points with this value,
when the dimension of the ball is at most `dim E - 2`.  Two paths in `E ∖ 0` with common ends are
homotopic.  With spinor lifts, a map of the disc to `ℝ × ℂ` without zeros, of degree `0` and equal
to the positive pole on the boundary, is homotopic to this pole relative to the boundary.

## Main results

* `EulerVect.exists_nullHomotopy`: the general null-homotopy.
* `EulerVect.exists_pathHomotopy`: paths with common ends.
* `EulerVect.exists_discNullHomotopy`: discs of degree `0`.
-/

open Set Metric Function PoleDegree
open scoped unitInterval

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point of the unit sphere in the direction of a vector which is not zero. -/
theorem inv_norm_smul_mem_sphere {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

variable [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **Null-homotopies.**  A map of a ball of dimension at most `dim E - 2` to `E ∖ 0` is
homotopic to any constant relative to the points at which it takes this value. -/
theorem exists_nullHomotopy (hVE : Module.finrank ℝ V + 1 < Module.finrank ℝ E) {f : V → E}
    (hf : ContinuousOn f (closedBall 0 1)) (h0 : ∀ x ∈ closedBall (0 : V) 1, f x ≠ 0) {c : E}
    (hc : c ≠ 0) :
    ∃ F : ℝ → V → E, Continuous (fun q : ℝ × V => F q.1 q.2) ∧
      (∀ t x, F t x ≠ 0) ∧ (∀ x ∈ closedBall (0 : V) 1, F 0 x = f x ∧ F 1 x = c) ∧
      ∀ t, ∀ x ∈ closedBall (0 : V) 1, f x = c → F t x = c := by
  set j : V → closedBall (0 : V) 1 := fun x => ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (max 1 ‖x‖)⁻¹),
      inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_one]
    exact le_max_right _ _⟩
  have hj : Continuous j :=
    (((continuous_const.max continuous_norm).inv₀ fun x =>
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id).subtype_mk _
  have hjr : ∀ x : closedBall (0 : V) 1, j x = x := fun x => Subtype.ext <| by
    simp [j, max_eq_left (mem_closedBall_zero_iff.1 x.2)]
  set f' : C(closedBall (0 : V) 1, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖f x‖⁻¹ • f x, inv_norm_smul_mem_sphere (h0 x x.2)⟩,
      ((hf.domRestrict.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 x x.2)).smul
        hf.domRestrict).subtype_mk _⟩
  obtain ⟨H⟩ := Canon.homotopicRel_const_of_finrank_lt hVE
    ⟨Subtype.val, continuous_subtype_val⟩ ⟨j, hj⟩ hjr f' ⟨_, inv_norm_smul_mem_sphere hc⟩
    (A := {x | f x = c}) fun x (hx : f x = c) => Subtype.ext (show ‖f x‖⁻¹ • f x = ‖c‖⁻¹ • c by rw [hx])
  set T : ℝ → I := projIcc 0 1 zero_le_one
  set l : ℝ → V → ℝ := fun t x => (1 - T t) * ‖f (j x)‖ + T t * ‖c‖
  have hl : ∀ t x, 0 < l t x := fun t x => by
    have ha := norm_pos_iff.2 (h0 (j x) (j x).2)
    have hb := norm_pos_iff.2 hc
    rcases (T t).2.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (T t).2.2) ha.le) (mul_pos h hb)
    · simp [l, ← h, ha]
  refine ⟨fun t x => l t x • (H (T t, j x) : E), ?_, fun t x => ?_, fun x hx => ?_,
    fun t x hx hfx => ?_⟩
  · have hT : Continuous fun q : ℝ × V => T q.1 := continuous_projIcc.comp continuous_fst
    refine Continuous.smul ?_
      (continuous_subtype_val.comp (H.continuous.comp (hT.prodMk (hj.comp continuous_snd))))
    exact ((continuous_const.sub (continuous_subtype_val.comp hT)).mul
      (hf.domRestrict.norm.comp (hj.comp continuous_snd))).add
      ((continuous_subtype_val.comp hT).mul continuous_const)
  · exact smul_ne_zero (hl t x).ne' (ne_zero_of_mem_unit_sphere _)
  · have hjx : j x = ⟨x, hx⟩ := hjr ⟨x, hx⟩
    have e0 : T 0 = 0 := projIcc_left _
    have e1 : T 1 = 1 := projIcc_right _
    simp only [l, e0, e1, hjx, H.apply_zero, H.apply_one]
    change ((1 - (0 : ℝ)) * ‖f x‖ + 0 * ‖c‖) • ‖f x‖⁻¹ • f x = f x ∧
      ((1 - (1 : ℝ)) * ‖f x‖ + 1 * ‖c‖) • ‖c‖⁻¹ • c = c
    simp [h0 x hx, hc, smul_smul]
  · have hjx : j x = ⟨x, hx⟩ := hjr ⟨x, hx⟩
    have e : (H (T t, ⟨x, hx⟩) : E) = ‖c‖⁻¹ • c := by
      refine (congrArg Subtype.val (H.eq_fst (T t) (x := ⟨x, hx⟩) hfx)).trans ?_
      show ‖f x‖⁻¹ • f x = ‖c‖⁻¹ • c
      rw [hfx]
    simp only [l, hjx, e, hfx]
    simp [hc, smul_smul, ← add_mul]

/-- **Paths.**  Two paths in `E ∖ 0` with common ends are homotopic relative to the ends, for
`dim E ≥ 3`. -/
theorem exists_pathHomotopy (hE : 2 < Module.finrank ℝ E) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hf0 : ∀ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) (hg0 : ∀ x ∈ Icc (0 : ℝ) 1, g x ≠ 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∃ F : ℝ → ℝ → E, Continuous (fun q : ℝ × ℝ => F q.1 q.2) ∧ (∀ t x, F t x ≠ 0) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, F 0 x = f x ∧ F 1 x = g x) ∧
      ∀ t, F t 0 = f 0 ∧ F t 1 = f 1 := by
  have := Canon.simplyConnectedSpace_sphere hE
  have hm : ∀ s : I, (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s => s.2
  set P : Path (⟨_, inv_norm_smul_mem_sphere (hf0 0 (hm 0))⟩ : sphere (0 : E) 1)
      ⟨_, inv_norm_smul_mem_sphere (hf0 1 (hm 1))⟩ :=
    { toFun := fun s => ⟨_, inv_norm_smul_mem_sphere (hf0 s (hm s))⟩
      continuous_toFun := ((hf.domRestrict.norm.inv₀ fun s => norm_ne_zero_iff.2 (hf0 s s.2)).smul
        hf.domRestrict).subtype_mk _
      source' := rfl
      target' := rfl }
  set Q : Path (⟨_, inv_norm_smul_mem_sphere (hf0 0 (hm 0))⟩ : sphere (0 : E) 1)
      ⟨_, inv_norm_smul_mem_sphere (hf0 1 (hm 1))⟩ :=
    { toFun := fun s => ⟨_, inv_norm_smul_mem_sphere (hg0 s (hm s))⟩
      continuous_toFun := ((hg.domRestrict.norm.inv₀ fun s => norm_ne_zero_iff.2 (hg0 s s.2)).smul
        hg.domRestrict).subtype_mk _
      source' := Subtype.ext (by simp [h0])
      target' := Subtype.ext (by simp [h1]) }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic P Q
  set T : ℝ → I := projIcc 0 1 zero_le_one
  set l : ℝ → ℝ → ℝ := fun t x => (1 - T t) * ‖f (T x)‖ + T t * ‖g (T x)‖
  have hl : ∀ t x, 0 < l t x := fun t x => by
    have ha := norm_pos_iff.2 (hf0 _ (T x).2)
    have hb := norm_pos_iff.2 (hg0 _ (T x).2)
    rcases (T t).2.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (T t).2.2) ha.le) (mul_pos h hb)
    · simp [l, ← h, hf0 _ (T x).2]
  have e0 : T 0 = 0 := projIcc_left _
  have e1 : T 1 = 1 := projIcc_right _
  refine ⟨fun t x => l t x • (H (T t, T x) : E), ?_, fun t x => ?_, fun x hx => ?_, fun t => ?_⟩
  · have hT : Continuous fun q : ℝ × ℝ => T q.1 := continuous_projIcc.comp continuous_fst
    have hS : Continuous fun q : ℝ × ℝ => T q.2 := continuous_projIcc.comp continuous_snd
    refine Continuous.smul ?_ (continuous_subtype_val.comp (H.continuous.comp (hT.prodMk hS)))
    exact ((continuous_const.sub (continuous_subtype_val.comp hT)).mul
      (hf.domRestrict.norm.comp hS)).add
      ((continuous_subtype_val.comp hT).mul (hg.domRestrict.norm.comp hS))
  · exact smul_ne_zero (hl t x).ne' (ne_zero_of_mem_unit_sphere _)
  · have hTx : T x = ⟨x, hx⟩ := projIcc_of_mem _ hx
    simp only [l, e0, e1, hTx, H.apply_zero, H.apply_one]
    change ((1 - (0 : ℝ)) * ‖f x‖ + 0 * ‖g x‖) • ‖f x‖⁻¹ • f x = f x ∧
      ((1 - (1 : ℝ)) * ‖f x‖ + 1 * ‖g x‖) • ‖g x‖⁻¹ • g x = g x
    simp [hf0 x hx, hg0 x hx, smul_smul]
  · simp only [l, e0, e1, H.source, H.target]
    simp [← h0, ← h1, hf0 0 (hm 0), hf0 1 (hm 1), smul_smul, ← add_mul]

/-- The continuity of the rotations as a map of the pair. -/
theorem continuous_spinorRotation_apply (p : ℝ × ℂ) :
    Continuous fun s : ℂ × ℂ => spinorRotation s p :=
  continuousOn_univ.1 (continuousOn_clm_apply.1 (continuousOn_spinorRotation continuousOn_id) p)

/-- **Discs of degree `0`.**  A map of the disc to `ℝ × ℂ` without zeros, of degree `0` and equal
to the positive pole on the boundary, is homotopic to the pole relative to the boundary. -/
theorem exists_discNullHomotopy {f : ℂ → ℝ × ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, f ζ ≠ 0) (hn : HasPoleDegree f 0)
    (hb : ∀ ζ, ‖ζ‖ = 1 → f ζ = (1, 0)) :
    ∃ F : ℝ → ℂ → ℝ × ℂ,
      ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc 0 1 ×ˢ closedBall 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) 1, F t ζ ≠ 0) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, F 0 ζ = f ζ ∧ F 1 ζ = (1, 0)) ∧
      ∀ t, ∀ ζ, ‖ζ‖ = 1 → F t ζ = (1, 0) := by
  obtain ⟨s, hs, hsx, hr⟩ := exists_spinor_rim_eq hn rfl fun θ => by
    simp [hb (rim θ) (norm_rim θ)]
  have hsb : ∀ ζ : ℂ, ‖ζ‖ = 1 → s ζ = (1, 0) := fun ζ hζ => by
    have := hr ζ.arg
    rwa [show rim ζ.arg = ζ by simpa [rim, hζ] using Complex.norm_mul_exp_arg_mul_I ζ] at this
  let e : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, Complex.finrank_real_complex])
  obtain ⟨H, hH, hH0, hH1, hHc⟩ := exists_nullHomotopy
    (f := fun ζ => e (s ζ)) (c := e (1, 0)) (by simp [Complex.finrank_real_complex])
    (e.continuous.comp_continuousOn hs) (fun ζ hζ => e.map_ne_zero_iff.2 (hsx ζ hζ).2)
    (e.map_ne_zero_iff.2 (by simp))
  set N : ℂ → ℝ := fun ζ => Complex.normSq (s ζ).1 + Complex.normSq (s ζ).2
  set c : ℝ → ℂ → ℝ := fun t ζ => (1 - t) * (len (f ζ) / N ζ) + t
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) 1, 0 < c t ζ := fun t ht ζ hζ => by
    have := div_pos (len_pos (h0 ζ hζ)) (normSq_add_pos (hsx ζ hζ).2)
    rcases ht.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) this.le) h
    · simpa [c, ← h] using this
  refine ⟨fun t ζ => c t ζ • spinorRotation (e.symm (H t ζ)) (1, 0), ?_, fun t ht ζ hζ => ?_,
    fun ζ hζ => ?_, fun t ζ hζ => ?_⟩
  · refine ContinuousOn.smul (f := fun q : ℝ × ℂ => c q.1 q.2)
      (g := fun q : ℝ × ℂ => spinorRotation (e.symm (H q.1 q.2)) (1, 0)) ?_
      ((continuous_spinorRotation_apply _).comp (e.symm.continuous.comp hH)).continuousOn
    have hN : ContinuousOn (fun ζ => len (f ζ) / N ζ) (closedBall (0 : ℂ) 1) :=
      (continuous_len.comp_continuousOn hf).div
        ((Complex.continuous_normSq.comp_continuousOn hs.fst).add
          (Complex.continuous_normSq.comp_continuousOn hs.snd))
        fun ζ hζ => (normSq_add_pos (hsx ζ hζ).2).ne'
    exact ((continuous_const.sub continuous_fst).continuousOn.mul
      (hN.comp continuous_snd.continuousOn fun q hq => hq.2)).add continuous_fst.continuousOn
  · refine smul_ne_zero (hc t ht ζ hζ).ne' fun h => ?_
    have := injective_spinorRotation (e.symm.map_ne_zero_iff.2 (hH0 t ζ)) (h.trans (map_zero _).symm)
    simp at this
  · obtain ⟨e0, e1⟩ := hH1 ζ hζ
    refine ⟨?_, ?_⟩
    · beta_reduce
      rw [e0, e.symm_apply_apply, show c 0 ζ = (N ζ)⁻¹ * len (f ζ) by simp [c, div_eq_inv_mul],
        mul_smul, spinorRotation_north (hsx ζ hζ).1, smul_smul,
        inv_mul_cancel₀ (normSq_add_pos (hsx ζ hζ).2).ne', one_smul]
    · simp [e1, c, spinorRotation_apply]
  · have hm : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    simp [hHc t ζ hm (by rw [hsb ζ hζ]), c, N, hsb ζ hζ, hb ζ hζ, spinorRotation_apply, len]

end EulerVect
