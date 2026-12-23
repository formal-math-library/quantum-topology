import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The first derived functor and resolutions

Let `0 ⟶ M ⟶ X 0 ⟶ X 1 ⟶ ⋯` be a resolution, and `F` a left exact functor whose first derived
functor vanishes at `X 0`. Then the first derived functor of `F` at `M` is a quotient of the kernel
of `F (X 1) ⟶ F (X 2)`.
-/

open CategoryTheory Limits DerivedCategory ComplementaryLemmas.CohomologicalFunctor

namespace StatementNotions.EtaleCohomology.RightResolution

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] [EnoughInjectives D] {F : D ⥤ C} [F.Additive] [PreservesFiniteLimits F]
  {M : D}

/-- The first derived functor of a left exact functor is a quotient of the cocycles of degree one of
an acyclic resolution, by a subobject that contains the coboundaries. -/
theorem exists_epi_derivedFunctor_one (K : RightResolution M)
    (h : IsZero ((derivedFunctor F 1).obj (K.X 0))) :
    ∃ c : F.obj (kernel (K.d 1)) ⟶ (derivedFunctor F 1).obj M,
      Epi c ∧ F.map (kernel.lift (K.d 1) (K.d 0) (K.d_d 0)) ≫ c = 0 := by
  have hT := derivedTriangle_distinguished F K.shortExact_head
  let δ : (derivedFunctor F 0).obj (kernel (K.d 1)) ⟶ (derivedFunctor F 1).obj M :=
    HomologySequence.δ (derivedTriangle F K.shortExact_head) 0 1 rfl
  have h₁ : Epi δ := (HomologySequence.exact₁ _ hT 0 1 rfl).epi_f (h.eq_of_tgt _ _)
  have h₂ : (derivedFunctor F 0).map K.head.g ≫ δ = 0 := HomologySequence.comp_δ _ hT 0 1 rfl
  refine ⟨(derivedFunctorZeroIso F).inv.app _ ≫ δ, inferInstance, ?_⟩
  have h₃ := (derivedFunctorZeroIso F).inv.naturality K.head.g
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ δ) h₃).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans comp_zero)))

/-- A set of cocycles that represent all classes maps onto the sections of the first derived
functor. -/
theorem exists_surjective_derivedFunctor_one {κ : Type*} [Ring κ] (K : RightResolution M)
    (h : IsZero ((derivedFunctor F 1).obj (K.X 0))) (G : C ⥤ ModuleCat κ) [G.Additive]
    [PreservesFiniteLimits G] [G.PreservesEpimorphisms] {S : Type*}
    (τ : S → G.obj (F.obj (K.X 1))) (hτ : ∀ s, G.map (F.map (K.d 1)) (τ s) = 0)
    (hτ' : ∀ z, G.map (F.map (K.d 1)) z = 0 → ∃ s y, τ s + G.map (F.map (K.d 0)) y = z) :
    ∃ σ : S → G.obj ((derivedFunctor F 1).obj M), Function.Surjective σ := by
  obtain ⟨c, _, hc⟩ := K.exists_epi_derivedFunctor_one h
  let i := G.map (F.map (kernel.ι (K.d 1)))
  have hi : Function.Injective i := (ModuleCat.mono_iff_injective i).1 inferInstance
  have hi' (x) (hx : G.map (F.map (K.d 1)) x = 0) : ∃ z, i z = x :=
    (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.exact_kernel
      (K.d 1)).map_of_mono_of_preservesKernel (F ⋙ G) inferInstance inferInstance) x hx
  choose z hz using fun s ↦ hi' _ (hτ s)
  refine ⟨fun s ↦ G.map c (z s), fun w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (G.map c)).1 inferInstance w
  have h₁ : F.map (kernel.ι (K.d 1)) ≫ F.map (K.d 1) = 0 := by
    rw [← F.map_comp, kernel.condition, F.map_zero]
  obtain ⟨s, y, hs⟩ := hτ' (i x) (by
    rw [← ModuleCat.comp_apply, ← G.map_comp, h₁, G.map_zero]
    rfl)
  let p := F.map (kernel.lift (K.d 1) (K.d 0) (K.d_d 0))
  have h₂ : p ≫ F.map (kernel.ι (K.d 1)) = F.map (K.d 0) := by
    rw [← F.map_comp, kernel.lift_ι]
  have h₃ : z s + G.map p y = x := hi (by
    rw [map_add, hz, ← hs, ← ModuleCat.comp_apply, ← G.map_comp, h₂])
  refine ⟨s, ?_⟩
  rw [← h₃, map_add, ← ModuleCat.comp_apply (G.map p), ← G.map_comp, hc, G.map_zero]
  exact (add_zero _).symm

end StatementNotions.EtaleCohomology.RightResolution
