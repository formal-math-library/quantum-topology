/-
Colimit cylinders along cofinal maps.
-/
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedContractible
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Colimit cylinders along cofinal maps

Restriction along a cofinal map keeps colimit cylinders.  Finite products of cofinal maps are
cofinal.  A weakly contractible simplicial set is cofinal over the point, so the projection from
a product with the nerve of an ordered set with a least element is cofinal.

See more: Lurie, *Higher topos theory*, Propositions 4.1.1.3 and 4.1.1.8.

## Main results

* `SSet.IsCofinal.isColimitCylinder_precomp_iff`
* `SSet.IsCofinal.piMap`
* `SSet.isCofinal_toPt_of_isWeakEquivalence`
* `SSet.isCofinal_fst_nerve_of_orderBot`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace SSet

variable {A B X : SSet.{u}}

/-- Restriction along a cofinal map keeps colimit cylinders. -/
theorem IsCofinal.isColimitCylinder_precomp_iff [Quasicategory X] {p : A ⟶ B} (hp : IsCofinal p)
    {k : B ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder (p ▷ Δ[1] ≫ k) z ↔ IsColimitCylinder k z := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hp.exists_factorisation
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono t := rightAnodyne_le_monomorphisms _ ht
  have hk' : ι₁ ≫ q ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  have h₁ := IsColimitCylinder.precomp_iff_rightAnodyne hk' i hi
  have h₂ := IsColimitCylinder.precomp_iff_rightAnodyne hk' t ht
  rw [← comp_whiskerRight_assoc, hiq] at h₁
  rw [← comp_whiskerRight_assoc, htq, id_whiskerRight, Category.id_comp] at h₂
  exact h₁.trans h₂.symm

/-- A finite product of cofinal maps is cofinal. -/
theorem IsCofinal.piMap {n : ℕ} {L L' : Fin n → SSet.{u}} (g : ∀ i, L i ⟶ L' i)
    (h : ∀ i, IsCofinal (g i)) : IsCofinal (Limits.Pi.map g) := by
  choose Z i q t hi ht hiq htq using fun j ↦ (h j).exists_factorisation
  refine isCofinal_of_factorisation (rightAnodyne_piMap i hi) (q := Limits.Pi.map q)
    (t := Limits.Pi.map t) (rightAnodyne_piMap t ht) ?_ ?_
  · exact Pi.hom_ext _ _ fun j ↦ by simp [htq]
  · exact Pi.hom_ext _ _ fun j ↦ by simp [hiq]

/-- A weakly contractible simplicial set is cofinal over the point. -/
theorem isCofinal_toPt_of_isWeakEquivalence (h : Canon.IsWeakEquivalence (toPt_o A)) :
    IsCofinal (toPt_o A) := by
  obtain ⟨Z, i, p, -, hi, hp, hip⟩ := exists_rightAnodyne_comp_isRightFibration (toPt_o A)
  have hpw : Canon.IsWeakEquivalence p := (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne hi))).1 (hip ▸ h)
  obtain ⟨s, -, hs, hsp⟩ := exists_rightAnodyne_section
    (hp.rlp_of_isWeakEquivalence_vertexFibre fun σ => by
      have : IsIso (vertexFibre p σ).ι := by
        have : ∀ m, IsIso ((vertexFibre p σ).ι.app m) := fun m => (isIso_iff_bijective _).2
          ⟨fun a b h => Subtype.ext h, fun z =>
            ⟨⟨z, ⟨stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
              eq_of_stdSimplex_zero _ _⟩⟩, rfl⟩⟩
        exact NatIso.isIso_of_isIso_app _
      have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
        isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
      rw [← terminal.comp_from ((vertexFibre p σ).ι ≫ p)]
      exact ((Canon.IsWeakEquivalence.of_isIso _).comp hpw).comp
        (Canon.IsWeakEquivalence.of_isIso _))
  exact isCofinal_of_factorisation hi hs hsp hip

variable {R : Type u} [Preorder R] [OrderBot R]

/-- The nerve of an ordered set with a least element is weakly contractible. -/
theorem isWeakEquivalence_toPt_nerve_of_orderBot :
    Canon.IsWeakEquivalence (toPt_o (nerve R)) := by
  let K : nerve R ⊗ Δ[1] ⟶ nerve R :=
    { app := fun m => ↾fun z => Monotone.functor
        (f := fun i => if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then ⊥ else z.1.obj i)
        fun i j hij => by
          by_cases hi : (stdSimplex.objEquiv z.2).toOrderHom i = 0
          · simp [hi]
          · have hj : (stdSimplex.objEquiv z.2).toOrderHom j ≠ 0 := fun hj =>
              hi (le_antisymm (hj ▸ (stdSimplex.objEquiv z.2).toOrderHom.monotone hij)
                (Fin.zero_le _))
            simp only [if_neg hi, if_neg hj]
            exact leOfHom (z.1.map (homOfLE hij))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _ }
  let b : (Δ[0] : SSet.{u}) ⟶ nerve R := const (ComposableArrows.mk₀ ⊥)
  refine Canon.IsWeakEquivalence.of_homotopy_inverse (toPt_o _) b
    (Homotopy.ofCylinder K ?_ ?_) ?_
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    show (if (0 : Fin 2) = 0 then (⊥ : R) else x.obj i) = ⊥
    exact if_pos rfl
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    show (if (1 : Fin 2) = 0 then (⊥ : R) else x.obj i) = x.obj i
    exact if_neg (by decide : (1 : Fin 2) ≠ 0)
  · rw [stdSimplex.isTerminalObj₀.hom_ext (b ≫ toPt_o _) (𝟙 _)]
    exact Homotopy.constant _

/-- The projection from a product with the nerve of an ordered set with a least element is
cofinal. -/
theorem isCofinal_fst_nerve_of_orderBot (S : SSet.{u}) : IsCofinal (fst S (nerve R)) := by
  have h := (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso (𝟙 S))).tensorHom
    (isCofinal_toPt_of_isWeakEquivalence (isWeakEquivalence_toPt_nerve_of_orderBot (R := R)))
  have : IsIso (fst S (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S), CartesianMonoidalCategory.hom_ext _ _
      (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _), by simp⟩
  have e : (𝟙 S ⊗ₘ toPt_o (nerve R)) ≫ fst S Δ[0] = fst S (nerve R) := by simp
  exact e ▸ h.comp (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))

end SSet
