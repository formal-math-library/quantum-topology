import Canon.AlgebraicTopology.Spectrum.Global.ModelStructure


open CategoryTheory OnePoint

namespace FOmegaSpectrumAll

def pointSpectrum : OrthogonalSpectrum.{0} where
  X _ := Unit
  top _ := inferInstance
  base _ := ()
  act _ _ x := x
  σ _ _ _ _ _ _ := ()
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ _ _ _ := continuous_const
  σ_base _ _ _ _ _ := rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ _ _ _ _ _ _ _ _ _ := rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl

theorem not_isGlobalFamily_all : ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) := by
  intro h
  obtain ⟨hc, -⟩ := h.isCompactLieGroup (Multiplicative ℤ) trivial
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact (Infinite.not_finite (α := ℤ)) this

theorem isFOmegaSpectrum_all_point :
    OrthogonalSpectrum.IsFOmegaSpectrum (fun _ _ _ => True) pointSpectrum := by
  have inv : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
      (g : C(B, A)), (∀ x, g (f x) = x) → (∀ y, f (g y) = y) → f.IsWeakHomotopyEquiv := by
    intro A B _ _ f g hgf hfg
    refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨γ⟩ := Quotient.exact h
      exact Quotient.sound ⟨(γ.map g.continuous).cast (hgf x).symm (hgf y).symm⟩
    · rintro ⟨y⟩
      exact ⟨ZerothHomotopy.mk (g y), congrArg ZerothHomotopy.mk (hfg y)⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      obtain ⟨H⟩ := Quotient.exact h
      refine Quotient.sound ⟨(H.compContinuousMap g).cast ?_ ?_⟩ <;>
        exact ContinuousMap.ext fun t => hgf _
    · rintro ⟨p⟩
      exact ⟨Quot.mk _ ⟨g.comp p.1, fun t ht => (congrArg g (p.2 t ht)).trans (hgf a)⟩,
        congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩
  intro G _ _ _ m n ρW ρV _ _ _ H _
  exact inv _ (ContinuousMap.const _ ⟨(), fun _ => rfl⟩)
    (fun _ => Subtype.ext (Subsingleton.elim (α := Unit) _ _))
    (fun _ => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim (α := Unit) _ _))

theorem widening_isFOmegaSpectrum :
    ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) ∧
      OrthogonalSpectrum.IsFOmegaSpectrum (fun _ _ _ => True) pointSpectrum :=
  ⟨not_isGlobalFamily_all, isFOmegaSpectrum_all_point⟩

theorem isFOmegaSpectrum_of_all (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (X : OrthogonalSpectrum.{0})
    (h : OrthogonalSpectrum.IsFOmegaSpectrum (fun _ _ _ => True) X) :
    OrthogonalSpectrum.IsFOmegaSpectrum F X :=
  fun G _ _ _ => h G trivial

end FOmegaSpectrumAll
