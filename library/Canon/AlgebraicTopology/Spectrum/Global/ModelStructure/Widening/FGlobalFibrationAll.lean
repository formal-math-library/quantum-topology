import Canon.AlgebraicTopology.Spectrum.Global.ModelStructure


open CategoryTheory

namespace FGlobalFibrationAll

theorem not_isGlobalFamily_all : ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) := by
  intro h
  obtain ⟨hc, -⟩ := h.isCompactLieGroup (Multiplicative ℤ) trivial
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  exact (Infinite.not_finite (α := ℤ)) this

theorem fGlobalFibrations_all_id (X : OrthogonalSpectrum.{0}) :
    OrthogonalSpectrum.fGlobalFibrations (fun _ _ _ => True) (𝟙 X) := by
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
  refine ⟨fun m H _ _ _ K hK => ⟨K, fun c => (hK c).trans rfl, ContinuousMap.ext fun _ => rfl⟩,
    fun G _ _ _ m n ρW ρV _ _ _ => ?_⟩
  refine inv _ ⟨fun p => p.1.1, continuous_subtype_val.fst⟩ (fun x => rfl) (fun p => ?_)
  obtain ⟨⟨y, φ⟩, hp⟩ := p
  exact Subtype.ext (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun v => hp v)))

theorem widening_fGlobalFibrations :
    ¬ IsGlobalFamily (fun (_ : Type) _ _ => True) ∧
      ∀ X : OrthogonalSpectrum.{0},
        OrthogonalSpectrum.fGlobalFibrations (fun _ _ _ => True) (𝟙 X) :=
  ⟨not_isGlobalFamily_all, fGlobalFibrations_all_id⟩

theorem globalFibrations_of_fGlobalFibrations_all {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y)
    (h : OrthogonalSpectrum.fGlobalFibrations (fun _ _ _ => True) f) :
    OrthogonalSpectrum.globalFibrations f :=
  ⟨fun m H hH => h.1 m H ((GlobalFamily.mem_restrict _ _ H).2 ⟨hH, trivial⟩),
    fun G _ _ _ => h.2 G trivial⟩

theorem fGlobalFibrations_of_globalFibrations
    {F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop} (hF : IsGlobalFamily F)
    {X Y : OrthogonalSpectrum.{0}} (f : X ⟶ Y) (hf : OrthogonalSpectrum.globalFibrations f) :
    OrthogonalSpectrum.fGlobalFibrations F f :=
  ⟨fun m H hH => hf.1 m H ((GlobalFamily.mem_restrict F _ H).1 hH).1,
    fun G _ _ hG => hf.2 G (hF.isCompactLieGroup G hG)⟩

end FGlobalFibrationAll
