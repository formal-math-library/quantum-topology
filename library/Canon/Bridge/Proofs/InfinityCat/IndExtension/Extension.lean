import Canon.Bridge.Proofs.InfinityCat.IndExtension.Segal
import Canon.InfinityCat.IndSymmetricMonoidal
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The extended tensor product on a fibrewise Ind-completion

The tensor product of a fibrewise Ind-completion is the functor associated to the map of
`{*, 1, 2}` that folds both points, read through the Segal equivalence.  The former preserves
filtered colimits by hypothesis and the latter as an equivalence, and so do the two slots of a
product, filtered shapes being weakly contractible.  So a fibrewise Ind-completion exhibits
`Ind(C₀)` with the extended tensor product.

See more: Lurie, *Higher algebra*, Corollary 4.8.1.14; Gaitsgory–Rozenblyum, *A study in derived
algebraic geometry*, Chapter 1, Lemma 9.1.5.

## Main results

* `InfinityCat.IsFibrewiseIndCompletion.preservesFilteredColimits_tensor`
* `InfinityCat.IsFibrewiseIndCompletion.isIndExtension`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy

namespace InfinityCat

/-- A composite of functors preserving small filtered colimits preserves them. -/
theorem PreservesFilteredColimits.comp_preserves {X Y W : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory W] {F : X ⟶ Y} {G : Y ⟶ W}
    (hF : PreservesFilteredColimits.{w} F) (hG : PreservesFilteredColimits.{w} G) :
    PreservesFilteredColimits.{w} (F ≫ G) :=
  preservesFilteredColimits_of_isColimitCocone_comp fun _ hK hfil h x hh => by
    rw [← Category.assoc]
    exact hG.isColimitCocone_comp hK hfil (hF.isColimitCocone_comp hK hfil hh)

/-- Preservation of small filtered colimits is invariant under natural equivalence. -/
theorem PreservesFilteredColimits.of_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F G : X ⟶ Y} (hF : PreservesFilteredColimits.{w} F)
    (h : AreNaturallyEquivalent F G) : PreservesFilteredColimits.{w} G :=
  preservesFilteredColimits_of_isColimitCocone_comp fun _ hK hfil _ _ hh =>
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h hh.choose).1
      (hF.isColimitCocone_comp hK hfil hh)

/-- An equivalence preserves small filtered colimits. -/
theorem IsEquivalence.preservesFilteredColimits {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : IsEquivalence F) : PreservesFilteredColimits.{w} F :=
  fun _ _ _ c _ hc => (hF.mapsToColimit_iff c).2 hc

/-- A constant functor preserves small filtered colimits. -/
theorem preservesFilteredColimits_const {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (y : Y _⦋0⦌) : PreservesFilteredColimits.{w} (SSet.const y : X ⟶ Y) :=
  preservesFilteredColimits_of_isColimitCocone_comp fun _ _ hfil _ _ _ => by
    rw [comp_const, const_app_vertex]
    exact isColimitCocone_const_of_isCardinalFiltered hfil y

variable {X Z : SSet.{u}} {p : X ⟶ NFin.{u}} {q : Z ⟶ NFin.{u}} {i : X ⟶ Z}

/-- The tensor product of a fibrewise Ind-completion preserves small filtered colimits in each
variable. -/
theorem IsFibrewiseIndCompletion.preservesFilteredColimits_tensor
    (hi : IsFibrewiseIndCompletion.{w} p q i) (hq : IsSymmetricMonoidal q)
    {T : (underlying q : SSet.{u}) ⊗ (underlying q : SSet.{u}) ⟶ (underlying q : SSet.{u})}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨Z, q, hq⟩ T)
    (a : (underlying q : SSet.{u}) _⦋0⦌) :
    PreservesFilteredColimits.{w} (lift (𝟙 _) (SSet.const a) ≫ T) ∧
      PreservesFilteredColimits.{w} (lift (SSet.const a) (𝟙 _) ≫ T) := by
  obtain ⟨F, G, hF, hG, hFT⟩ := hT
  obtain ⟨-, hqc, -, ⟨h, hind⟩, hpres⟩ := hi
  let U : SSet.{u} := underlying q
  have : Quasicategory U := (hind (NFin.pt 1)).choose_spec.choose
  have : Quasicategory (fibre q (NFin.pt 2) : SSet.{u}) :=
    (hind (NFin.pt 2)).choose_spec.choose
  let P : SSet.{u} := ∏ᶜ fun _ : Fin 2 => U
  have : Quasicategory P := inferInstanceAs (Quasicategory (∏ᶜ fun _ : Fin 2 => U))
  obtain ⟨G', hG', hGe'⟩ := hq.segal 2
  have hGe : IsEquivalence (Pi.lift G) := hGe'.of_areNaturallyEquivalent
    (AreNaturallyEquivalent.pi_lift fun j =>
      IsAssociatedFunctor.areNaturallyEquivalent hqc rfl (hG' j) (hG j))
  let pair : P ⟶ U ⊗ U :=
    lift (Pi.π (fun _ : Fin 2 => U) 0) (Pi.π (fun _ : Fin 2 => U) 1)
  have hpair : Pi.lift G ≫ pair = lift (G 0) (G 1) := by
    rw [comp_lift, Pi.lift_π, Pi.lift_π]
  rw [← hpair, Category.assoc] at hFT
  obtain ⟨_, _, E, h₁, h₂⟩ := id hGe
  have hE : IsEquivalence E := ⟨inferInstance, inferInstance, Pi.lift G, h₂.symm, h₁.symm⟩
  have hU : PreservesFilteredColimits.{w} (pair ≫ T) := by
    refine ((hE.preservesFilteredColimits.comp_preserves (hpres _ _ _ _ hF))
      ).of_areNaturallyEquivalent ((hFT.comp_left E).trans ?_)
    have h₃ := h₂.comp_right (pair ≫ T)
    rwa [Category.id_comp, Category.assoc] at h₃
  have slot : ∀ g : ∀ _ : Fin 2, U ⟶ U, (∀ j, PreservesFilteredColimits.{w} (g j)) →
      PreservesFilteredColimits.{w} (lift (g 0) (g 1) ≫ T) := fun g hg => by
    have e : lift (g 0) (g 1) ≫ T = Pi.lift g ≫ pair ≫ T := by
      rw [← Category.assoc, comp_lift, Pi.lift_π, Pi.lift_π]
    rw [e]
    refine PreservesFilteredColimits.comp_preserves
      (preservesFilteredColimits_fan_lift (productIsProduct fun _ : Fin 2 => U) fun j => ?_) hU
    rw [show Pi.lift g ≫ (Fan.mk _ (Pi.π fun _ : Fin 2 => U)).proj j = g j from Pi.lift_π _ j]
    exact hg j
  have hid : PreservesFilteredColimits.{w} (𝟙 U) := fun _ _ _ c _ hc =>
    (mapsToColimit_iff_isColimitCocone _ c).2 (by
      rw [Category.comp_id]
      exact isColimitCocone_of_sset hc)
  exact ⟨slot ![𝟙 U, SSet.const a] (Fin.forall_fin_two.2 ⟨hid, preservesFilteredColimits_const a⟩),
    slot ![SSet.const a, 𝟙 U] (Fin.forall_fin_two.2 ⟨preservesFilteredColimits_const a, hid⟩)⟩

/-- A fibrewise Ind-completion of a symmetric monoidal infinity-category `C₀` exhibits its total
space as `Ind(C₀)` with the extended tensor product. -/
theorem IsFibrewiseIndCompletion.isIndExtension {C₀ : SymmetricMonoidalInfinityCategory.{u}}
    {q : Z ⟶ NFin.{u}} {i : C₀.total ⟶ Z} (hi : IsFibrewiseIndCompletion.{w} C₀.proj q i) :
    C₀.IsIndExtension.{w} ⟨Z, q, hi.isSymmetricMonoidal C₀.isSymmetricMonoidal⟩ i :=
  ⟨hi.isSymMonFunctor, hi.2.2.2.1.choose_spec _,
    fun _ hT a => hi.preservesFilteredColimits_tensor _ hT a⟩

end InfinityCat
