import Canon.Bridge.Proofs.InfinityCat.NerveCone.FibreColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation

/-!
# Colimit cones from one transported diagram

Let `p` be a coCartesian fibration over the nerve of a category and `γ` a cone in that category.
A diagram over the base of `γ` has a colimit cone over `γ` as soon as its transport to the fibre
over the apex has a colimit there that all associated functors preserve (Lurie, *Higher topos
theory*, Propositions 4.3.1.10 and 4.3.1.11).  Only this one diagram enters, so the criterion
applies to diagrams whose shape has colimits preserved only for special diagrams.

## Main results

* `InfinityCat.NerveCone.exists_isColimitOver_of_preservesColimitOf`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.NerveCone

variable {K D : Type u} [Category.{0} K] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- **A colimit cone over `γ`** on a diagram whose transport to the apex has a colimit preserved
by all associated functors. -/
theorem exists_isColimitOver_of_preservesColimitOf (hp : IsCoCartesianFibration p)
    {γ : Join K (Fin 1) ⥤ D} {s : D} (hs : γ.obj (.right 0) = s)
    {α : Join.inclLeft K (Fin 1) ⋙ γ ⟶ (Functor.const K).obj s}
    (hα : ∀ a, α.app a = γ.map (Join.edge a 0) ≫ eqToHom hs) {d : nerve K ⟶ X}
    {h : nerve K ⊗ Δ[1] ⟶ X} (hh : h ≫ p = nerveHomotopy α) (h₀ : ι₀ ≫ h = d)
    (hc : ∀ a : (nerve K) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ h)))
    {d₁ : nerve K ⟶ (fibre p (nerveEquiv.symm s) : SSet.{u})}
    (h₁ : ι₁ ≫ h = d₁ ≫ (fibre p _).ι)
    (hcol : ∃ k z, ι₀ ≫ k = d₁ ∧ IsColimitCylinder k z)
    (hpres : ∀ {t : D} (φ : s ⟶ t)
      {G : (fibre p (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm t)},
      IsAssociatedFunctor p (nerve.edgeMk φ) G → PreservesColimitOf G d₁) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = d ∧
      F ≫ p = nerveMap γ ∧ IsColimitOver p F := by
  subst hs
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm (γ.obj (.right 0))) : SSet.{u}) :=
    quasicategory_fibre p _
  obtain ⟨k, z, hk₀, hk⟩ := hcol
  obtain ⟨H₀, eH₀, -⟩ := id hk.exists_homotopy
  obtain ⟨F, hFd, hFz, hFc⟩ := exists_cone k z (eH₀ ▸ H₀.h₁)
  have hFcol : IsColimitOver p (F ≫ (fibre p _).ι) :=
    isColimitOver_of_isColimitCocone_comp hp fun {t} φ G hG ↦ by
      have : Quasicategory (fibre p (nerveEquiv.symm t) : SSet.{u}) := quasicategory_fibre p _
      rw [hFz, Category.assoc]
      exact hFc G (isColimitCocone_iff_isColimitCylinder.2 (hpres φ hG k z hk₀ hk))
  let l : Δ[1] ⊗ nerve K ⟶ X := lift (snd _ _) (fst _ _) ≫ h
  have hlp : l ≫ p = Δ[1] ◁ nerveMap (Join.inclLeft K (Fin 1)) ≫ toApex γ := by
    rw [Category.assoc, hh, whiskerLeft_comp_leftHomotopy]
    refine leftHomotopy_congr rfl ?_ fun a ↦ heq_of_eq ((hα a).trans (Category.comp_id _))
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (γ.map_id _).symm
  obtain ⟨H, hHp, hH₁, hHL, hH⟩ := exists_homotopy_toApex γ hlp
    (fun a ↦ by
      refine Eq.mpr (congrArg (IsCoCartesianEdge p) (congrArg SSet.yonedaEquiv ?_)) (hc a)
      rw [← Category.assoc, comp_lift, lift_snd, lift_fst])
    (F₁ := F ≫ (fibre p _).ι)
    ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (fibre_ι_comp p _)).trans (comp_const _ _)))
    (by
      rw [← Category.assoc, hFd, hk₀]
      exact h₁.symm)
  refine ⟨atEnd 0 H, ?_, ?_, isColimitOver_of_toApex hp γ hH hHp
    (Eq.mpr (congrArg (IsColimitOver p) hH₁) hFcol)⟩
  · rw [← atEnd_whiskerLeft, hHL]
    exact h₀
  · exact (Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_zero_leftHomotopy _))

end InfinityCat.NerveCone
