/-
A change of time in a column of space moves a cobordism by an isotopy.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Lasagna.Pole.Image
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Shifts of the time in a column

An increasing change of the time that rests near both ends, weighted by a function of the point of
space with values in the unit interval, moves a link cobordism by an isotopy rel boundary.  Where
the weight is one it is the change of time, where it is zero it is the identity.  So a saddle in a
column over which nothing else happens may be moved to an earlier time.

## Main results

* `FarFloer.HaydenSundberg.columnShift`: the map.
* `FarFloer.HaydenSundberg.exists_columnShift`: the isotopic cobordism.
* `FarFloer.HaydenSundberg.mk_mem_image_columnShift_iff`: its points.
-/

open scoped Manifold ContDiff
open Set Function Knot

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The time changed by `θ`, with the weight `χ` of the point of space. -/
def columnShift (χ : E3 → ℝ) (θ : ℝ → ℝ) (p : E3 × ℝ) : E3 × ℝ :=
  (p.1, p.2 + χ p.1 * (θ p.2 - p.2))

variable {χ : E3 → ℝ} {θ : ℝ → ℝ}

/-- A weighted mean of the identity and an increasing change of time is increasing. -/
theorem strictMono_weightedTime (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t) {b : ℝ}
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : StrictMono fun t => t + b * (θ t - t) := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h : HasDerivAt (fun t => t + b * (θ t - t)) (1 + b * (deriv θ t - 1)) t :=
    (hasDerivAt_id t).add (((hθ.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul b)
  rw [h.deriv]
  rcases hb₁.lt_or_eq with h' | rfl
  · nlinarith [mul_nonneg hb₀ (hθ' t).le]
  · linarith [hθ' t]

/-- The shift is a diffeomorphism. -/
theorem exists_diffeomorph_columnShift (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ x, 0 ≤ χ x)
    (hχ₁ : ∀ x, χ x ≤ 1) (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    (hθend : ∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) :
    ∃ Φ : (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ), ⇑Φ = columnShift χ θ := by
  have hs : ContDiff ℝ ∞ (columnShift χ θ) :=
    contDiff_fst.prodMk (contDiff_snd.add
      ((hχ.comp contDiff_fst).mul ((hθ.comp contDiff_snd).sub contDiff_snd)))
  refine Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    (contMDiff_iff_contDiff.2 hs) ⟨?_, ?_⟩ fun p => ?_
  · rintro ⟨x, t⟩ ⟨y, s⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    exact Prod.ext rfl
      ((strictMono_weightedTime hθ hθ' (hχ₀ x) (hχ₁ x)).injective (congrArg Prod.snd h :))
  · rintro ⟨x, s⟩
    have hsur : Surjective fun t => t + χ x * (θ t - t) :=
      surjective_of_eq_id_outside
        (continuous_id.add (continuous_const.mul (hθ.continuous.sub continuous_id)))
        (fun t ht => by simp [hθend t (Or.inl ht)]) (fun t ht => by simp [hθend t (Or.inr ht)])
    obtain ⟨t, rfl⟩ := hsur s
    exact ⟨(x, t), rfl⟩
  · rw [mfderiv_eq_fderiv]
    have hd := (hs.differentiable (by simp) p).hasFDerivAt
    have hinj : Injective (fderiv ℝ (columnShift χ θ) p) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : HasFDerivAt (fun q : E3 × ℝ => q.1)
          ((ContinuousLinearMap.fst ℝ E3 ℝ).comp (fderiv ℝ (columnShift χ θ) p)) p :=
        ((ContinuousLinearMap.fst ℝ E3 ℝ).hasFDerivAt (x := columnShift χ θ p)).comp p hd
      have h1 := hasFDerivAt_fst.unique h0
      have hv1 : v.1 = 0 := by
        have := DFunLike.congr_fun h1 v
        simpa [hv] using this
      have hline : HasDerivAt (fun s : ℝ => ((p.1, p.2 + s) : E3 × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
      have hd' : HasFDerivAt (columnShift χ θ) (fderiv ℝ (columnShift χ θ) p) (p.1, p.2 + 0) := by
        rwa [add_zero]
      have h2 : HasDerivAt (fun s : ℝ => (columnShift χ θ (p.1, p.2 + s)).2)
          (fderiv ℝ (columnShift χ θ) p (0, 1)).2 0 :=
        (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((p.1, p.2 + s) : E3 × ℝ)) (0 : ℝ) hd'
            hline)
      have h3 : HasDerivAt (fun s : ℝ => (columnShift χ θ (p.1, p.2 + s)).2)
          (1 + χ p.1 * (deriv θ p.2 - 1)) 0 := by
        have hθp : HasDerivAt (fun s => θ (p.2 + s)) (deriv θ p.2) 0 :=
          (show HasDerivAt θ (deriv θ p.2) (p.2 + 0) by
            rw [add_zero]; exact (hθ.differentiable (by simp) _).hasDerivAt).comp_const_add p.2 0
        exact ((hasDerivAt_id (0 : ℝ)).const_add p.2).add
          ((hθp.sub ((hasDerivAt_id (0 : ℝ)).const_add p.2)).const_mul (χ p.1))
      have hpos : 0 < 1 + χ p.1 * (deriv θ p.2 - 1) := by
        rcases (hχ₁ p.1).lt_or_eq with h | h
        · nlinarith [mul_nonneg (hχ₀ p.1) (hθ' p.2).le]
        · rw [h]
          linarith [hθ' p.2]
      have hv' : v = v.2 • ((0 : E3), (1 : ℝ)) := Prod.ext (by simp [hv1]) (by simp)
      rw [hv', map_smul] at hv
      have hv2 : v.2 * (1 + χ p.1 * (deriv θ p.2 - 1)) = 0 := by
        rw [← h2.unique h3]
        exact congrArg Prod.snd hv
      exact Prod.ext hv1 ((mul_eq_zero.1 hv2).resolve_right hpos.ne')
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (columnShift χ θ) p).toLinearMap)).1 hinj⟩

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}

/-- **A change of time in a column moves a cobordism by an isotopy rel boundary.** -/
theorem exists_columnShift (S : LinkCobordism L₀ L₁) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ x, 0 ≤ χ x)
    (hχ₁ : ∀ x, χ x ≤ 1) (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t) {δ : ℝ} (hδ : 0 < δ)
    (hθend : ∀ t, t < δ ∨ 1 - δ < t → θ t = t) :
    ∃ S' : LinkCobordism L₀ L₁, S'.carrier = columnShift χ θ '' S.carrier ∧ S.IsotopicB S' := by
  have hend : ∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t := fun t ht =>
    hθend t (ht.imp (fun h => h.trans_lt hδ) fun h => by linarith)
  have hex : ∀ u : ℝ, ∃ Φ : (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ),
      ⇑Φ = columnShift (fun x => smoothStep 0 1 u * χ x) θ := fun u =>
    exists_diffeomorph_columnShift (contDiff_const.mul hχ)
      (fun x => mul_nonneg (smoothStep_nonneg _ _ _) (hχ₀ x))
      (fun x => mul_le_one₀ (smoothStep_le_one _ _ _) (hχ₀ x) (hχ₁ x)) hθ hθ' hend
  choose Φ hΦ using hex
  have hΦs : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => Φ p.1 p.2 := by
    have e : (fun p : ℝ × (E3 × ℝ) => Φ p.1 p.2) = fun p =>
        (p.2.1, p.2.2 + smoothStep 0 1 p.1 * χ p.2.1 * (θ p.2.2 - p.2.2)) :=
      funext fun p => by rw [hΦ]; rfl
    rw [e]
    exact (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      ((((contDiff_smoothStep 0 1).comp contDiff_fst).mul
        (hχ.comp (contDiff_fst.comp contDiff_snd))).mul
        ((hθ.comp (contDiff_snd.comp contDiff_snd)).sub (contDiff_snd.comp contDiff_snd))))
  obtain ⟨S', hcar, -, hiso⟩ := S.exists_isotopic_image Φ hΦs
    (fun p => by rw [hΦ, smoothStep_of_le zero_lt_one le_rfl]; simp [columnShift]) hδ
    fun u p hp => by rw [hΦ]; simp [columnShift, hθend _ hp]
  refine ⟨S', ?_, hiso⟩
  rw [hcar, hΦ]
  exact congrArg (fun f => columnShift f θ '' S.carrier)
    (funext fun x => by rw [smoothStep_of_ge zero_lt_one le_rfl, one_mul])

/-- A shifted point is a point of the shifted set exactly when it was one. -/
theorem mk_mem_image_columnShift_iff (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, 0 < deriv θ t)
    {A : Set (E3 × ℝ)} {x : E3} (hx₀ : 0 ≤ χ x) (hx₁ : χ x ≤ 1) (t : ℝ) :
    (x, t + χ x * (θ t - t)) ∈ columnShift χ θ '' A ↔ (x, t) ∈ A := by
  refine ⟨?_, fun h => ⟨(x, t), h, rfl⟩⟩
  rintro ⟨⟨y, s⟩, hy, h⟩
  obtain rfl : y = x := congrArg Prod.fst h
  obtain rfl : s = t :=
    (strictMono_weightedTime hθ hθ' hx₀ hx₁).injective (congrArg Prod.snd h :)
  exact hy

end FarFloer.HaydenSundberg

end
