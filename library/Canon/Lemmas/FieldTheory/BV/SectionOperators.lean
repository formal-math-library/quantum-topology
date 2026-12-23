/-
Operators on the fields as operators on the sections of their bundle.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.DegreePart

/-!
# Differential operators on the sections of a bundle of fields

A bundle of fields lies in a trivial bundle, and the operators on the fields are operators on the
maps to its fibre that are extended by zero.  So they are the differential operators on the sections
of the bundle.

## Main results

* `BVTheory.isFieldOperator_iff_sections`
-/

open scoped Manifold ContDiff Matrix

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A : FieldOp E} {d : ℤ}

/-- **The operators of degree `d` on the fields are the differential operators of degree `d` on the
smooth sections of the bundle**, which form the set `Γ`, extended by zero to the maps `M → ℝ^N`:
they take sections to sections, they are linear, their commutators with `r + 1` functions vanish,
and they take sections of degree `p` to sections of degree `p + d`. -/
theorem isFieldOperator_iff_sections {Γ : Set (M → Fin E.size → ℝ)}
    (hΓ : ∀ u, u ∈ Γ ↔
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u ∧ ∀ x, E.proj x *ᵥ u x = u x) :
    IsFieldOperator d A ↔
      (∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A u = A fun x => E.proj x *ᵥ u x) ∧
      (∀ u ∈ Γ, A u ∈ Γ) ∧ (∀ u ∈ Γ, ∀ v ∈ Γ, A (u + v) = A u + A v) ∧
      (∀ c : ℝ, ∀ u ∈ Γ, A (c • u) = c • A u) ∧
      (∃ r, ∀ fs : List (M → ℝ), fs.length = r + 1 →
        (∀ f ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) → ∀ u ∈ Γ, iteratedCommutator fs A u = 0) ∧
      ∀ p, ∀ u ∈ Γ, (∀ x a, E.degree a ≠ p → u x a = 0) →
        ∀ x a, E.degree a ≠ p + d → A u x a = 0 := by
  constructor
  · rintro ⟨⟨r, hr⟩, h₁, h₂, h₃⟩
    refine ⟨fun u hu => (h₁ u hu).symm, fun u hu => ?_, fun u hu v hv => ?_, fun c u hu => ?_,
      ⟨r, fun fs hfs hf u hu => ?_⟩, fun p u hu h x a ha => ?_⟩ <;> rw [hΓ] at hu
    · exact (hΓ _).2 ⟨hr.contMDiff_apply u hu.1, congrFun (h₂ u hu.1)⟩
    · exact hr.map_add u v hu.1 ((hΓ v).1 hv).1
    · exact hr.map_smul c u hu.1
    · exact hr.iteratedCommutator_eq_zero fs hfs hf u hu.1
    · exact h₃ u hu.1 a x fun y c hc => h y c (by omega)
  · rintro ⟨h₁, h₂, h₃, h₄, ⟨r, hr⟩, h₅⟩
    have hP {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
        E.projectField u ∈ Γ :=
      (hΓ _).2 ⟨contMDiff_projectField hu, congrFun (projectField_idem u)⟩
    have hA {u : M → Fin E.size → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) : A u ∈ Γ :=
      h₁ u hu ▸ h₂ _ (hP hu)
    have hc (fs : List (M → ℝ)) (hfs : ∀ f ∈ fs, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
        ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
          iteratedCommutator fs A u = iteratedCommutator fs A (E.projectField u) := by
      induction fs with
      | nil => exact h₁
      | cons f fs ih =>
        intro u hu
        have hf := hfs f (by simp)
        have ih' := ih fun g hg => hfs g (by simp [hg])
        have e : E.projectField (f • u) = f • E.projectField u :=
          funext fun x => Matrix.mulVec_smul (E.proj x) (f x) (u x)
        show iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u =
          iteratedCommutator fs A (f • E.projectField u) -
            f • iteratedCommutator fs A (E.projectField u)
        rw [ih' _ (hf.smul hu), ih' u hu, e]
    refine ⟨⟨r, fun u hu => ((hΓ _).1 (hA hu)).1, fun u v hu hv => ?_, fun c u hu => ?_,
      fun fs hfs hf u hu => ?_⟩, fun u hu => (h₁ u hu).symm,
        fun u hu => funext ((hΓ _).1 (hA hu)).2, fun u hu a x h => ?_⟩
    · rw [h₁ _ (hu.add hv), h₁ u hu, h₁ v hv]
      exact (congrArg A (funext fun x => Matrix.mulVec_add _ _ _)).trans (h₃ _ (hP hu) _ (hP hv))
    · have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun _ : M => c := contMDiff_const
      have e : E.projectField (c • u) = c • E.projectField u :=
        funext fun x => Matrix.mulVec_smul (E.proj x) c (u x)
      rw [h₁ (c • u) (hc.smul hu), h₁ u hu]
      exact (congrArg A e).trans (h₄ c _ (hP hu))
    · rw [hc fs hf u hu, hr fs hfs hf _ (hP hu)]
    · have hp (p : ℤ) : E.projectField (componentsOfDegree E p u) ∈ Γ :=
        hP (contMDiff_componentsOfDegree p hu)
      have h₀ : (0 : M → Fin E.size → ℝ) ∈ Γ := (hΓ 0).2 ⟨contMDiff_const, fun x => by simp⟩
      have h₀' : A 0 = 0 := by simpa using h₄ 0 0 h₀
      have key (S : Finset ℤ) : ∑ p ∈ S, E.projectField (componentsOfDegree E p u) ∈ Γ ∧
          A (∑ p ∈ S, E.projectField (componentsOfDegree E p u)) x a = 0 := by
        induction S using Finset.induction_on with
        | empty => exact ⟨h₀, by simp [h₀']⟩
        | insert p S hpS ih =>
          rw [Finset.sum_insert hpS]
          refine ⟨(hΓ _).2 ⟨((hΓ _).1 (hp p)).1.add ((hΓ _).1 ih.1).1, fun y => ?_⟩, ?_⟩
          · rw [Pi.add_apply, Matrix.mulVec_add, ((hΓ _).1 (hp p)).2, ((hΓ _).1 ih.1).2]
          · rw [h₃ _ (hp p) _ ih.1, Pi.add_apply, Pi.add_apply, ih.2, add_zero]
            by_cases hpa : E.degree a = p + d
            · have e : componentsOfDegree E p u = 0 := funext fun y => funext fun b => by
                simp only [componentsOfDegree]
                split_ifs with hb
                exacts [h y b (by omega), rfl]
              rw [e, show E.projectField 0 = 0 from funext fun y => Matrix.mulVec_zero _, h₀']
              rfl
            · refine h₅ p _ (hp p) (fun y b hb => ?_) x a hpa
              rw [← componentsOfDegree_projectField, componentsOfDegree, if_neg hb]
      have e : ∑ p ∈ Finset.univ.image E.degree, E.projectField (componentsOfDegree E p u) =
          E.projectField u := by
        funext y b
        simp only [← componentsOfDegree_projectField, Finset.sum_apply, componentsOfDegree]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ b))]
      rw [h₁ u hu]
      exact (congrArg (A · x a) e.symm).trans (key _).2

end BVTheory
