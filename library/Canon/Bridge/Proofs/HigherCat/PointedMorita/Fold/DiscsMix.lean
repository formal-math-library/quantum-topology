import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRule

/-!
# Configurations of discs separated by coordinates

When every pair of discs in one target is separated along one coordinate in one order, two such
configurations mix linearly; and prescribed centres and radius with such separations make a
configuration.

## Main results

* `Canon.RectilinearFamily.exists_mix`
* `Canon.RectilinearFamily.exists_ofValues`
* `Canon.RectilinearFamily.comp_apply`
-/

open CategoryTheory
open scoped unitInterval

namespace Canon.RectilinearFamily

variable {n : ℕ} {X Y Z : SegalGamma}

/-- The centre and radius of a composite at a point with a target and a further target. -/
theorem comp_apply {l : ℕ} (φ : RectilinearFamily n X Y l) (ψ : RectilinearFamily n Y Z l)
    {i : Fin X.card} {j : Fin Y.card} {k : Fin Z.card} (hi : φ.map.toFun i = some j)
    (hj : ψ.map.toFun j = some k) (s : TopologicalSimplex l) :
    (φ.comp ψ).centre i s = ψ.centre j s + ψ.radius j s • φ.centre i s ∧
      (φ.comp ψ).radius i s = ψ.radius j s * φ.radius i s := by
  constructor
  · show φ.compCentre ψ i s = _
    simp [compCentre, hi, hj]
  · show φ.compRadius ψ i s = _
    simp [compRadius, hi, hj]

/-- A coordinate of a disc inside the unit disc is bounded by the room its radius leaves. -/
theorem abs_centre_le {l : ℕ} (φ : RectilinearFamily n X Y l) (i : Fin X.card)
    (hi : φ.map.toFun i ≠ none) (s : TopologicalSimplex l) (k : Fin n) :
    |φ.centre i s k| + φ.radius i s ≤ 1 :=
  (add_le_add_left ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (φ.centre i s) k)) _
    ).trans (φ.inside i s hi)

/-- The second disc lies further along a coordinate by at least the two radii. -/
def Before {l : ℕ} (φ : RectilinearFamily n X Y l) (i j : Fin X.card) (s : TopologicalSimplex l)
    (k : Fin n) : Prop :=
  φ.centre i s k + (φ.radius i s + φ.radius j s) ≤ φ.centre j s k

/-- Two configurations separated alike along coordinates mix linearly. -/
theorem exists_mix (φ φ' : RectilinearFamily n X Y 0) (hm : φ'.map = φ.map)
    (hsep : ∀ i j, i ≠ j → φ.map.toFun i ≠ none → φ.map.toFun i = φ.map.toFun j →
      ∀ s, ∃ k, φ.Before i j s k ∧ φ'.Before i j s k ∨ φ.Before j i s k ∧ φ'.Before j i s k)
    (t : I) :
    ∃ χ : RectilinearFamily n X Y 0, χ.map = φ.map ∧ ∀ i s,
      χ.centre i s = (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s ∧
        χ.radius i s = (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s := by
  have h₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have h₂ : 0 ≤ (t : ℝ) := t.2.1
  refine ⟨{ map := φ.map
            centre := fun i ↦
              ⟨fun s ↦ (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s, by fun_prop⟩
            radius := fun i ↦
              ⟨fun s ↦ (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s, by fun_prop⟩
            radius_pos := fun i s ↦ ?_
            inside := fun i s h ↦ ?_
            separated := fun i j s hne h e ↦ ?_
            centre_of_none := fun i h ↦ ContinuousMap.ext fun s ↦ by
              simp [φ.centre_of_none i h, φ'.centre_of_none i (by rw [hm]; exact h)]
            radius_of_none := fun i h ↦ ContinuousMap.ext fun s ↦ by
              simp [φ.radius_of_none i h, φ'.radius_of_none i (by rw [hm]; exact h)]
            radius_of_dim_zero := fun h i ↦ ContinuousMap.ext fun s ↦ by
              simp [φ.radius_of_dim_zero h i, φ'.radius_of_dim_zero h i] },
    rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  · show 0 < (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s
    rcases h₂.eq_or_lt with h | h
    · simp [← h, φ.radius_pos i s]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ (φ.radius_pos i s).le)
        (mul_pos h (φ'.radius_pos i s))
  · show ‖(1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s‖ +
      ((1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s) ≤ 1
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
    nlinarith [φ.inside i s h, φ'.inside i s (by rw [hm]; exact h)]
  · obtain ⟨k, hk⟩ := hsep i j hne h e s
    show (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s +
      ((1 - (t : ℝ)) * φ.radius j s + (t : ℝ) * φ'.radius j s) ≤ _
    refine le_trans ?_ (abs_coord_le_dist _ _ k)
    simp only [ContinuousMap.coe_mk, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    unfold Before at hk
    rcases hk with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · refine le_trans ?_ (neg_le_abs _)
      nlinarith
    · refine le_trans ?_ (le_abs_self _)
      nlinarith

/-- Centres separated along coordinates make a configuration of one radius. -/
theorem exists_ofValues [NeZero n] (θ : X ⟶ Y) (c : Fin X.card → EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (hin : ∀ i, θ.toFun i ≠ none → ‖c i‖ + r ≤ 1)
    (hsep : ∀ i j, i ≠ j → θ.toFun i ≠ none → θ.toFun i = θ.toFun j →
      ∃ k, c i k + 2 * r ≤ c j k ∨ c j k + 2 * r ≤ c i k) :
    ∃ φ : RectilinearFamily n X Y 0, φ.map = θ ∧
      ∀ i s, θ.toFun i ≠ none → φ.centre i s = c i ∧ φ.radius i s = r := by
  refine ⟨{ map := θ
            centre := fun i ↦ ContinuousMap.const _ ((θ.toFun i).elim 0 fun _ ↦ c i)
            radius := fun i ↦ ContinuousMap.const _ ((θ.toFun i).elim 1 fun _ ↦ r)
            radius_pos := fun i s ↦ by cases θ.toFun i <;> simp [hr]
            inside := fun i s h ↦ by
              obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
              simpa [ha] using hin i h
            separated := fun i j s hne h e ↦ by
              obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
              have ha' := e.symm.trans ha
              obtain ⟨k, hk⟩ := hsep i j hne h e
              simp only [ContinuousMap.const_apply, ha, ha', Option.elim_some]
              refine le_trans ?_ (abs_coord_le_dist _ _ k)
              rw [PiLp.sub_apply]
              rcases hk with hk | hk
              · exact le_trans (by linarith) (neg_le_abs _)
              · exact le_trans (by linarith) (le_abs_self _)
            centre_of_none := fun i h ↦ by simp [h]
            radius_of_none := fun i h ↦ by simp [h]
            radius_of_dim_zero := fun h _ ↦ absurd h (NeZero.ne n) },
    rfl, fun i s h ↦ ?_⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 h
  simp [ha]

end Canon.RectilinearFamily
