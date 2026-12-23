import Canon.Analysis.VonNeumannAlgebra.Subfactor.CentralVector


noncomputable section

namespace CondExpUniqueness

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem eq_of_apply_eq_starProjection (A : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (hΩ : ∀ a ∈ A, a Ω = 0 → a = 0) (x : H →L[ℂ] H) (y₁ y₂ : A)
    (h₁ : (y₁ : H →L[ℂ] H) Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) ''
      (A : Set (H →L[ℂ] H)))).topologicalClosure.starProjection (x Ω))
    (h₂ : (y₂ : H →L[ℂ] H) Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) ''
      (A : Set (H →L[ℂ] H)))).topologicalClosure.starProjection (x Ω)) :
    y₁ = y₂ :=
  Subtype.ext (sub_eq_zero.1 (hΩ _ (sub_mem y₁.2 y₂.2) (by
    rw [sub_apply, h₁, h₂, sub_self])))

theorem condExp_eq_of_apply (A : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H)
    (hΩ : ∀ a ∈ A, a Ω = 0 → a = 0) (x : H →L[ℂ] H) (y : A)
    (hy : (y : H →L[ℂ] H) Ω = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z Ω) ''
      (A : Set (H →L[ℂ] H)))).topologicalClosure.starProjection (x Ω)) :
    condExp A Ω x = y := by
  unfold condExp
  split_ifs with hc
  · exact eq_of_apply_eq_starProjection A Ω hΩ x _ y hc.choose_spec hy
  · exact absurd ⟨y, hy⟩ hc

theorem condExp_traceVec_eq_of_apply {N M : VonNeumannAlgebra H} (T : JonesTower N M) (j : ℕ)
    (A : StarSubalgebra ℂ (H →L[ℂ] H)) (hA : A ≤ (T.alg j).toStarSubalgebra)
    (x : H →L[ℂ] H) (y : A)
    (hy : (y : H →L[ℂ] H) T.traceVec = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z T.traceVec) ''
      (A : Set (H →L[ℂ] H)))).topologicalClosure.starProjection (x T.traceVec)) :
    condExp A T.traceVec x = y :=
  condExp_eq_of_apply A T.traceVec
    (fun a ha => (T.isTraceVector j).eq_zero_of_apply_eq_zero a (hA ha)) x y hy

end CondExpUniqueness

end
