import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.Checks.InfinityCat.RelativeProductStars
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Symmetric monoidal ∞-categories are the coCartesian ∞-operads

A symmetric monoidal ∞-category is a coCartesian fibration over pointed finite sets whose fibre over
`{*, 1, …, n}` is the `n`-fold product of the fibre over `{*, 1}`.  These are exactly the ∞-operads
whose map to pointed finite sets is a coCartesian fibration (Lurie, *Higher algebra*, Definition
2.0.0.7 and Example 2.1.2.18).  So the two notions of the library, over the two nerves of the
category of pointed finite sets, are one.

## Main results

* `Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff_isInfinityOperad`
* `Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff`: the link with
  `SSet.IsSymmetricMonoidalInfinityCategory`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SegalFiller

namespace Checks.SymmetricMonoidalOperad

variable {C : SSet.{u}} {p : C ⟶ NFin.{u}}

/-- The projections `ρ^i` are inert, and every point survives exactly one of them. -/
theorem isInert_and_existsUnique_rho (n : ℕ) :
    (∀ i : ULift.{u} (Fin n), FinPtd.IsInert (FinPtd.rho.{u} n i.down)) ∧
      ∀ j : Fin n, ∃! i : ULift.{u} (Fin n), FinPtd.rho.{u} n i.down j ≠ none := by
  refine ⟨fun i j => ⟨i.down, by simp [FinPtd.rho, Subsingleton.elim j 0], fun k hk => ?_⟩,
    fun j => ⟨⟨j⟩, by simp [FinPtd.rho], fun i hi => ?_⟩⟩
  · by_contra h
    simp [FinPtd.rho, h] at hk
  · by_contra h
    exact hi (if_neg fun e => h (ULift.ext _ _ e.symm))

/-- In a symmetric monoidal ∞-category the coCartesian edges over the projections `ρ^i` exhibit
their source as a relative product. -/
theorem isRelativeProduct [hp : IsSymmetricMonoidal p] (n : ℕ) (x : C _⦋0⦌) (e : Fin n → C _⦋1⦌)
    (hx : p.app _ x = NFin.pt n)
    (he : ∀ i, C.δ 1 (e i) = x ∧ p.app _ (e i) = (NFin.rho n i).edge ∧
      IsCoCartesianEdge p (e i)) :
    IsRelativeProduct p x e := by
  intro k ω₀ σ τ₀ τ hlast hedge hσ h₀ h hτ
  have hc := hp.isCoCartesianFibration
  choose G hG using fun i : ULift.{u} (Fin n) => hc.exists_isAssociatedFunctor (NFin.rho n i.down)
  have hE := isEquivalence_pi_lift_of_partition (p := p) (K := ULift.{u} (Fin n)) (m := n)
    (k := fun _ => 1) (α := fun i => FinPtd.rho n i.down) (isInert_and_existsUnique_rho n).1
    (isInert_and_existsUnique_rho n).2 (G := G)
  have h1 : ∀ i : ULift.{u} (Fin n), faceToHorn k ≫ σ i.down = ω₀ := fun i => by
    ext d s
    exact hσ i.down d s _ rfl
  have h2 : ∀ i : ULift.{u} (Fin n), (σ i.down).app _ (lastEdge k) = e i.down := fun i =>
    hedge i.down
  have h3 : ∀ i : ULift.{u} (Fin n), (τ i.down).app _ (lastEdge k).1 =
      (NFin.rho n i.down).edge := fun i => by
    rw [← (he i.down).2.1, ← h2 i]
    exact congrArg (fun φ => φ.app (op ⦋1⦌) (lastEdge k)) (h i.down)
  have h4 : τ₀.app _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (k + 1))) = NFin.pt n := by
    rw [← hx, ← hlast (boundaryVertex k (Fin.last (k + 1))) rfl]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex k (Fin.last (k + 1)))) h₀
  obtain ⟨ω, Θ, h₁, h₂, h₃⟩ := exists_filler_of_isEquivalence_pi_lift hc _ G hG (hE hG) ω₀ τ₀
    (fun i => σ i.down) (fun i => τ i.down) h₀.symm (fun i => (h i.down).symm)
    (fun i => hτ i.down) h1 (fun i => (h2 i).symm ▸ (he i.down).2.2) h3 h4
  exact ⟨ω, h₁, h₂, fun i => ⟨Θ ⟨i⟩, (h₃ ⟨i⟩).1, (h₃ ⟨i⟩).2.2, (h₃ ⟨i⟩).2.1⟩⟩

/-- A symmetric monoidal ∞-category is an ∞-operad. -/
theorem isInfinityOperad [hp : IsSymmetricMonoidal p] : IsInfinityOperad p := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  refine ⟨quasicategory_of_innerFibration p, fun x g _ hg => hc.2 x g hg, isRelativeProduct,
    fun n c hc' => ?_⟩
  have h := exists_coCartesian_edges_of_partition (p := p) (K := ULift.{u} (Fin n)) (m := n)
    (k := fun _ => 1) (α := fun i => FinPtd.rho n i.down) (isInert_and_existsUnique_rho n).1
    (isInert_and_existsUnique_rho n).2 (fun i => c i.down) (fun i => hc' i.down)
  obtain ⟨x, hx, he⟩ := h
  choose e he using he
  exact ⟨x, fun i => (e ⟨i⟩).edge, hx, fun i => ⟨(e ⟨i⟩).src_eq, (e ⟨i⟩).tgt_eq, (he ⟨i⟩).2,
    (he ⟨i⟩).1⟩⟩

/-- **Symmetric monoidal ∞-categories are the coCartesian ∞-operads.** -/
theorem isSymmetricMonoidal_iff_isInfinityOperad :
    IsSymmetricMonoidal p ↔ IsCoCartesianFibration p ∧ IsInfinityOperad p := by
  refine ⟨fun h => ⟨h.isCoCartesianFibration, isInfinityOperad⟩, fun ⟨hp, hO⟩ => ⟨hp, fun n => ?_⟩⟩
  have hl := RelativeProductStars.trivialFibrations_evalLeaves (w := Star.rhoMap.{u} n) hp.1
    (fun c hc => by
      obtain ⟨x, e, hx, he⟩ := hO.2.2.2 n c fun i => (hc i).trans (Star.rhoMap_leaf i)
      exact ⟨x, e, hx.trans (Star.rhoMap_centre n).symm, fun i => ⟨(he i).1, (he i).2.1,
        (he i).2.2.1.trans (Star.rhoMap_rayEdge i).symm, (he i).2.2.2⟩⟩)
    fun x e hx he => hO.2.2.1 n x e (hx.trans (Star.rhoMap_centre n)) fun i =>
      ⟨(he i).1, (he i).2.1.trans (Star.rhoMap_rayEdge i), (he i).2.2⟩
  exact RelativeProductStars.exists_isEquivalence_pi_lift hp hl (NFin.rho n)
    (Star.rhoMap_centre n) Star.rhoMap_leaf Star.rhoMap_rayEdge

/-- A map to one nerve of the category of pointed finite sets is a coCartesian fibration exactly
when the corresponding map to the other is one. -/
theorem isCoCartesianFibration_iff :
    IsCoCartesianFibration p ↔ SSet.IsCocartesianFibration (p ≫ nfinIso.hom) := by
  have w : (Iso.refl C).hom ≫ p ≫ nfinIso.hom = p ≫ nfinIso.hom := Category.id_comp _
  refine and_congr ?_ ⟨fun h x g hg => ?_, fun h x f hf => ?_⟩
  · rw [innerFibration_iff, innerFibrations.cancel_right_of_respectsIso]
  · obtain ⟨e, he₁, he₂, he₃⟩ := h x (nfinIso.inv.app _ g) (by
      rw [← δ_naturality_apply, hg, NatTrans.comp_app_apply, inv_hom_app])
    exact ⟨e, he₁, by rw [NatTrans.comp_app_apply, he₂, hom_inv_app],
      isCocartesianEdge_of_iso (Iso.refl C) nfinIso w he₃⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := h x (nfinIso.hom.app _ f) (by
      rw [← δ_naturality_apply, hf, NatTrans.comp_app_apply])
    refine ⟨e, he₁, ?_, isCoCartesianEdge_of_iso (Iso.refl C) nfinIso w he₃⟩
    rw [← inv_hom_app nfinIso f, ← he₂, NatTrans.comp_app_apply, inv_hom_app]

/-- **The two notions of a symmetric monoidal ∞-category agree.** -/
theorem isSymmetricMonoidal_iff :
    IsSymmetricMonoidal p ↔ SSet.IsSymmetricMonoidalInfinityCategory (p ≫ nfinIso.hom) := by
  have w : (Iso.refl C).hom ≫ p ≫ nfinIso.hom = p ≫ nfinIso.hom := Category.id_comp _
  exact isSymmetricMonoidal_iff_isInfinityOperad.trans (and_congr isCoCartesianFibration_iff
    (and_congr (quasicategory_iff_innerFibrations (Iso.refl C) w)
      (and_congr (inert_lift_iff (Iso.refl C) w) (and_congr (relative_product_iff (Iso.refl C) w)
        (segal_exists_iff (Iso.refl C) w)))))

end Checks.SymmetricMonoidalOperad
