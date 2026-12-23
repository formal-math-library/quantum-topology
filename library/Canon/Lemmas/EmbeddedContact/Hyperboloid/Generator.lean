/-
The orbit sets of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Classification
import Canon.Lemmas.Manifold3.ReebReturn
import Canon.Lemmas.SingularHomology.ContractibleSheets

/-!
# The admissible orbit sets of the hyperboloid form

The only closed orbit is the circle, which is positive hyperbolic, so the admissible orbit sets
are the empty one and the circle once.  Both have class zero, as space is contractible.  The
currents of index one from the circle to the empty orbit set form one orbit of translations.

## Main results

* `EmbeddedContact.Hyperboloid.isAdmissibleOrbitSet_iff`.
* `EmbeddedContact.Hyperboloid.image_range_translate_indexOne`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- **The circle is hyperbolic**: its linearised return stretches a vector by `exp (2 π)`. -/
theorem isHyperbolicOrbit_circle : IsHyperbolicOrbit form (range circle) := by
  refine ⟨circle, 2 * Real.pi, flow, isReebOrbit_circle, rfl, ?_,
    frameVector 0 1 (-1), Real.exp (2 * Real.pi), ?_, ?_, ?_, ?_, ?_⟩
  · exact Reeb.isReebFlowAlong isContactForm_form isReebFlow_flow isReebOrbit_circle.2.1 _
  · intro h
    simpa [frameVector] using congrArg (fun v : Space3 => v 2) h
  · exact ne_of_gt (Real.one_lt_exp_iff.2 Real.two_pi_pos)
  · exact ne_of_gt (lt_trans (by norm_num) (Real.exp_pos _))
  · show form (circle 0) (fun _ => frameVector 0 1 (-1)) = 0
    rw [form_eq]
    simp [coeff, frameVector, circle, radiusSq]
  · rw [flowDifferential_circle, ← Real.cosh_add_sinh]
    ext i
    fin_cases i <;> simp [frameVector, -Real.cosh_add_sinh]
    ring

/-- The admissible orbit sets are the empty one and the circle once. -/
theorem isAdmissibleOrbitSet_iff {m : Set Space3 →₀ ℕ} :
    IsAdmissibleOrbitSet form m ↔ ∃ k ≤ 1, m = Finsupp.single (range circle) k := by
  classical
  constructor
  · rintro ⟨horb, hadm⟩
    refine ⟨m (range circle), hadm _ isHyperbolicOrbit_circle, ?_⟩
    ext C
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · by_contra hC
      obtain ⟨γ, T, hγ, rfl⟩ := horb C (Finsupp.mem_support_iff.2 hC)
      exact h (range_eq_circle_of_isReebOrbit hγ).symm
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun C hC => ?_, fun C _ => ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
      exact ⟨circle, 2 * Real.pi, isReebOrbit_circle, rfl⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> omega

/-- The circle, with any multiplicity, has class zero. -/
theorem hasOrbitSetClass_circle (k : ℕ) :
    HasOrbitSetClass form (Finsupp.single (range circle) k) 0 := by
  have := AlgebraicTopology.subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℤ (ULift.{0} ℤ)) one_ne_zero Space3
  have hc : Continuous fun x : stdSimplex ℝ (Fin 2) =>
      circle (2 * Real.pi * (x : Fin 2 → ℝ) 1) :=
    isReebOrbit_circle.2.1.1.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
  refine ⟨fun _ => 0, fun C hC => ?_, Subsingleton.elim _ _⟩
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hC)]
  exact ⟨circle, 2 * Real.pi, ⟨_, hc⟩, isReebOrbit_circle, rfl, fun _ => rfl,
    @Subsingleton.elim _ this _ _⟩

/-- The currents with the single index one from the circle to the empty orbit set are the
translates of the plane. -/
theorem setOf_indexOne_eq :
    {𝒞 | IsCurrent form adaptedStructure (Finsupp.single (range circle) 1) 0 𝒞 ∧
      ∀ I, HasECHIndex form adaptedStructure (Finsupp.single (range circle) 1) 0 𝒞 I ↔ I = 1} =
      range fun c => translate c planeCurrent := by
  ext 𝒞
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨c, rfl⟩ := eq_translate_planeCurrent h
    exact mem_range_self c
  · rintro ⟨c, rfl⟩
    exact ⟨isCurrent_translate_planeCurrent c, hasECHIndex_translate_planeCurrent_iff c⟩

/-- **Up to translation there is one such current.** -/
theorem image_range_translate_indexOne :
    ((fun 𝒞 => range fun c : ℝ => translate c 𝒞) ''
      {𝒞 | IsCurrent form adaptedStructure (Finsupp.single (range circle) 1) 0 𝒞 ∧
        ∀ I, HasECHIndex form adaptedStructure (Finsupp.single (range circle) 1) 0 𝒞 I ↔
          I = 1}) = {range fun c : ℝ => translate c planeCurrent} := by
  have hadd : ∀ c d : ℝ, translate c (translate d planeCurrent) =
      translate (d + c) planeCurrent := fun c d => by
    rw [translate, translate, translate, ← Finsupp.mapDomain_comp]
    congr 1
    funext S
    simp [Function.comp_apply, image_image, add_assoc]
  rw [setOf_indexOne_eq, ← range_comp]
  refine eq_singleton_iff_unique_mem.2 ⟨⟨0, ?_⟩, ?_⟩
  · show range (fun c : ℝ => translate c (translate 0 planeCurrent)) = _
    simp [hadd]
  · rintro _ ⟨d, rfl⟩
    show range (fun c : ℝ => translate c (translate d planeCurrent)) = _
    simp only [hadd]
    exact (Equiv.addLeft d).surjective.range_comp fun c => translate c planeCurrent

/-- Different translates of the plane are different currents. -/
theorem injective_translate_planeCurrent :
    Function.Injective fun c : ℝ => translate c planeCurrent := fun c d h => by
  simp only [translate, planeCurrent, Finsupp.mapDomain_single] at h
  have hS := Finsupp.single_left_injective one_ne_zero h
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (Set.ext_iff.1 hS ((planeFun 0).1 + c, (planeFun 0).2)).1
    ⟨_, mem_range_self 0, rfl⟩
  have h0 := congrArg Complex.re ((planeFun_eq_iff 0 _).1 rfl).1
  have hw0 := congrArg Complex.re ((planeFun_eq_iff w _).1 rfl).1
  obtain ⟨ha, hp⟩ := Prod.mk.injEq .. ▸ hw
  simp only [equation, Complex.zero_re, hp] at h0 hw0
  have he : Real.exp (-(planeFun w).1) = Real.exp (-(planeFun 0).1) := by linarith
  have := neg_inj.1 (Real.exp_injective he)
  linarith

end EmbeddedContact.Hyperboloid

end
