/-
Two families of curves to which one pair of curves that meet once is added.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledFrames
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CircleDirection
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber

/-!
# Families of curves with one pair appended

Let a part of a surface be carried biholomorphically to another surface, with two families of
curves, and let the families of the second surface be the carried ones and two more curves that
meet once.  Then the tori of the second pair of families are glued from those of the first and the
two curves, which cross at some angle.

## Main definitions

* `Supplements.ContactIndependence.IsAppendedPair`: families with a pair of curves appended.

## Main results

* `Supplements.ContactIndependence.IsAppendedPair.exists_isGluedCrossing`: the glued tori.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs

noncomputable section

namespace Supplements.ContactIndependence

/-- Two numbered families of sets with the same members, the first without repetition, differ by a
permutation of the numbers. -/
theorem exists_perm_of_range_eq {n : ℕ} {α : Type*} {f g : Fin n → α} (hf : Injective f)
    (h : range g = range f) : ∃ τ : Equiv.Perm (Fin n), g = f ∘ τ := by
  choose τ hτ using fun i => (h ▸ mem_range_self i : g i ∈ range f)
  have hs : Surjective τ := fun j => by
    obtain ⟨i, hi⟩ := (h.symm ▸ mem_range_self j : f j ∈ range g)
    exact ⟨i, hf ((hτ i).trans hi)⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.2 hs, hs⟩,
    funext fun i => (hτ i).symm⟩

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] {d n : ℕ}

/-- The families `a'` and `b'` of curves of a surface consist of the families `a` and `b`, carried
by the partial biholomorphism `e`, and of one more curve each, `A` and `B`.  These meet once, in
`c`, and lie in an open set `W` off the image of `e`. -/
structure IsAppendedPair (e : OpenPartialHomeomorph S S') (W A B : Set S') (c : S')
    (a b : Fin d → Circle → S) (a' b' : Fin n → Circle → S') : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  isOpen : IsOpen W
  disjoint : Disjoint e.target W
  lower_new : A ⊆ W
  upper_new : B ⊆ W
  inter_eq : A ∩ B = {c}
  lower_source : ∀ i, range (a i) ⊆ e.source
  upper_source : ∀ i, range (b i) ⊆ e.source
  lower_eq : range (range ∘ a') = insert A (range fun i => e '' range (a i))
  upper_eq : range (range ∘ b') = insert B (range fun i => e '' range (b i))

/-- The torus of the appended family is glued. -/
theorem torus_eq_cons {a : Fin d → Set S'} {A : Set S'} {a' : Fin (d + 1) → Circle → S'}
    (ha' : IsCurveFamily a') (h : range (range ∘ a') = insert A (range a)) :
    torus (range ∘ a') = torus (Fin.cons A a) := by
  have hi : Injective (range ∘ a') := fun i j hij => by
    by_contra hne
    have h1 := ha'.disjoint hne
    rw [Function.onFun, hij, disjoint_self] at h1
    exact (range_nonempty (a' j)).ne_empty h1
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (g := Fin.cons A a) hi (by
    rw [h, Fin.range_cons])
  rw [hτ, torus_comp_perm]

variable [RiemannSurface S']
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'}

/-- The directions of a curve of a family, scaled. -/
theorem exists_direction {a' : Fin n → Circle → S'} (ha' : IsCurveFamily a')
    (hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a' k (Circle.exp t)) {i : Fin n} {r : ℝ}
    (hr : r ≠ 0) : ∃ ξ : S' → ℂ, (∀ s, ξ (a' i s) = (r : ℂ) * velocity (a' i) s) ∧
      ∀ p ∈ range (a' i), ∃ ψ : OpenPartialHomeomorph S' ℂ, p ∈ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
        (∀ q ∈ ψ.source ∩ range (a' i), ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (ξ q * v : ℂ) = v) ∧
        ∀ q ∈ ψ.source, q ∈ range (a' i) ↔ (ψ q).im = 0 := by
  have hξ : ∀ s, (r : ℂ) * velocity (a' i) (invFun (a' i) (a' i s)) =
      (r : ℂ) * velocity (a' i) s := fun s => by rw [leftInverse_invFun (ha'.injective i) s]
  exact ⟨fun q => (r : ℂ) * velocity (a' i) (invFun (a' i) q), hξ, fun p hp =>
    exists_directionStraightening (hs i) (ha'.continuous i) (ha'.injective i)
      (ha'.velocity_ne_zero i) hr hξ hp⟩

/-- **The tori of the appended families are glued** from the carried ones and the two curves. -/
theorem IsAppendedPair.exists_isGluedCrossing {a b : Fin d → Circle → S}
    {a' b' : Fin (d + 1) → Circle → S'} (h : IsAppendedPair e W A B c a b a' b')
    (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') (hab' : Crosses a' b')
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a' k (Circle.exp t))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b' k (Circle.exp t)) :
    ∃ (θ : ℝ) (ξ η : S' → ℂ), IsGluedCrossing θ e W A B c (range ∘ a) (range ∘ b)
      (torus (range ∘ a')) (torus (range ∘ b')) ξ η := by
  obtain ⟨i, hi⟩ : A ∈ range (range ∘ a') := h.lower_eq ▸ mem_insert _ _
  obtain ⟨j, hj⟩ : B ∈ range (range ∘ b') := h.upper_eq ▸ mem_insert _ _
  obtain ⟨⟨s, hs⟩, t, ht⟩ : c ∈ range (a' i) ∩ range (b' j) := by
    rw [show range (a' i) = A from hi, show range (b' j) = B from hj, h.inter_eq]
    exact mem_singleton c
  have hu := ha'.velocity_ne_zero i s
  have hv := hb'.velocity_ne_zero j t
  set r : ℝ := ‖velocity (a' i) s‖ / ‖velocity (b' j) t‖ with hr
  have hr0 : 0 < r := div_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv)
  obtain ⟨ξ, hξ, hξf⟩ := exists_direction ha' has (i := i) one_ne_zero
  obtain ⟨η, hη, hηf⟩ := exists_direction hb' hbs (i := j) hr0.ne'
  have hξc : ξ c = velocity (a' i) s := by rw [← hs, hξ, Complex.ofReal_one, one_mul]
  have hηc : η c = (r : ℂ) * velocity (b' j) t := by rw [← ht, hη]
  have hη0 : η c ≠ 0 := by
    rw [hηc]
    exact mul_ne_zero (by exact_mod_cast hr0.ne') hv
  have hnorm : ‖ξ c / η c‖ = 1 := by
    rw [norm_div, hξc, hηc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv), div_self (norm_ne_zero_iff.2 hu)]
  set θ : ℝ := (ξ c / η c).arg with hθ
  have hcross : ξ c = Complex.exp (θ * Complex.I) * η c := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (ξ c / η c)
    rw [hnorm, Complex.ofReal_one, one_mul] at h1
    rw [hθ, h1, div_mul_cancel₀ _ hη0]
  refine ⟨θ, ξ, η,
    { contMDiffOn := h.contMDiffOn
      contMDiffOn_symm := h.contMDiffOn_symm
      isOpen := h.isOpen
      disjoint := h.disjoint
      lower_new := h.lower_new
      upper_new := h.upper_new
      inter_eq := h.inter_eq
      lower_source := h.lower_source
      upper_source := h.upper_source
      torus_lower := torus_eq_cons ha' h.lower_eq
      torus_upper := torus_eq_cons hb' h.upper_eq
      cross := hcross
      isGeneric := fun _ k hk => ?_
      flat_lower := by rw [← show range (a' i) = A from hi]; exact hξf
      flat_upper := by rw [← show range (b' j) = B from hj]; exact hηf }⟩
  -- the velocities are independent
  refine hab' i j s t (hs.trans ht.symm) ?_
  have h1 : Complex.exp (θ * Complex.I) = ((Real.cos (k * Real.pi) : ℝ) : ℂ) := by
    rw [show θ = k * Real.pi from hk, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.sin_int_mul_pi]
    simp
  have h2 : velocity (a' i) s = ((Real.cos (k * Real.pi) * r : ℝ) : ℂ) * velocity (b' j) t := by
    rw [← hξc, hcross, h1, hηc]
    push_cast
    ring
  rw [h2, map_mul, Complex.conj_ofReal, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.ofReal_mul, Complex.ofReal_im]

end Supplements.ContactIndependence

end
