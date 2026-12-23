import Canon.CobordismProgram.Descent.Proofs.Anodyne

/-!
# Trivialising a Kan fibration over a simplex

The projection from the product of a fibre with the simplex lifts to a map into the total space of
a Kan fibration over a simplex, by covering the two homotopies that move the vertex through the
initial one to the identity; the lift is homotopic to the inclusion of the fibre, so it is a
universal equivalence over the simplex.

## Main results

* `CobordismProgram.Descent.exists_trivialisation`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X B K : SSet.{u}}

/-- A homotopy in the base of a Kan fibration lifts with either end prescribed. -/
theorem exists_lift_homotopy {p : X ⟶ B} [Fibration p] (H : K ⊗ Δ[1] ⟶ B) (i : Fin 2) (l : K ⟶ X)
    (hl : l ≫ p = lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H) :
    ∃ G : K ⊗ Δ[1] ⟶ X, G ≫ p = H ∧
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = l := by
  let top : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun l ↦ ↾fun z ↦ absurd z.1.2 id
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ absurd z.1.2 id }
  obtain ⟨G, hG, -, hG'⟩ := exists_lift_cylinder_of_mono (⊥ : K.Subcomplex).ι H top i l
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ absurd z.1.2 id) hl
    (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ absurd z.2 id)
  exact ⟨G, hG, hG'⟩

/-- A Kan fibration over a simplex receives a universal equivalence over the simplex from the
product of its fibre at a vertex with the simplex. -/
theorem exists_trivialisation {n : ℕ} (p : X ⟶ Δ[n]) [Fibration p] (v : Δ[0] ⟶ Δ[n]) :
    ∃ l : (baseChange.complex v p : SSet.{u}) ⊗ Δ[n] ⟶ X,
      l ≫ p = snd _ _ ∧ IsUniversal l p := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective v
  obtain ⟨w, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  let v : Δ[0] ⟶ (Δ[n] : SSet.{u}) := SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm w)
  let F : SSet.{u} := baseChange.complex v p
  let c := fun j : Fin (n + 1) ↦ OrderHom.const (Fin (n + 1)) j
  let h₁ := simplexHomotopy.{u} (c 0) (c w) fun _ ↦ Fin.zero_le w
  let h₂ := simplexHomotopy.{u} (c 0) OrderHom.id fun _ ↦ Fin.zero_le _
  let l₁ : F ⊗ Δ[n] ⟶ X := fst _ _ ≫ toSource v p
  obtain ⟨G₁, hG₁, hG₁'⟩ := exists_lift_homotopy (p := p) (snd F Δ[n] ▷ Δ[1] ≫ h₁) 1 l₁ (by
    ext l z
    refine ((congrArg (fun g ↦ g) z.1.2).trans ?_)
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
    refine OrderHom.ext _ _ (funext fun i ↦ ?_)
    exact (if_neg (t := (0 : Fin (n + 1))) (e := w)
      (show ¬ (1 : Fin 2) = 0 by decide)).symm)
  let l₀ : F ⊗ Δ[n] ⟶ X := SSet.ι₀ ≫ G₁
  obtain ⟨G₂, hG₂, hG₂'⟩ := exists_lift_homotopy (p := p) (snd F Δ[n] ▷ Δ[1] ≫ h₂) 0 l₀ (by
    rw [Category.assoc, hG₁]
    ext l z
    rfl)
  let l₂ : F ⊗ Δ[n] ⟶ X := SSet.ι₁ ≫ G₂
  have hl₂ : l₂ ≫ p = snd _ _ := by
    rw [Category.assoc, hG₂]
    ext l z
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ ?_)
    refine OrderHom.ext _ _ (funext fun i ↦ ?_)
    exact if_neg (t := (0 : Fin (n + 1))) (e := SSet.stdSimplex.asOrderHom z.2 i)
      (show ¬ (1 : Fin 2) = 0 by decide)
  have e₁ : HomotopyClass.mk l₀ = HomotopyClass.mk l₁ := HomotopyClass.mk_eq_of_homotopy
    { h := G₁, h₀ := rfl, h₁ := hG₁'
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact absurd hx id }
  have e₂ : HomotopyClass.mk l₀ = HomotopyClass.mk l₂ := HomotopyClass.mk_eq_of_homotopy
    { h := G₂, h₀ := hG₂', h₁ := rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        exact absurd hx id }
  have hid : IsWeakEquivalence (toSource (𝟙 (Δ[n] : SSet.{u})) p) :=
    have := (isPullback (𝟙 (Δ[n] : SSet.{u})) p).isIso_fst_of_isIso
    isWeakEquivalence_of_isIso _
  have hp : IsSharp p := isSharp_of_fibration p
  have hv : IsWeakEquivalence (toSource v p) :=
    show IsWeakEquivalence (reindex v (Category.comp_id v) p ≫ toSource (𝟙 _) p) from
      (hp (𝟙 _) v).comp hid
  have hfst : IsWeakEquivalence (fst F (Δ[n] : SSet.{u})) := by
    rw [show fst F (Δ[n] : SSet.{u}) =
        F ◁ SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ fst F Δ[0] from rfl]
    refine (isWeakEquivalence_stdSimplex_from.tensor_left F).comp
      (isWeakEquivalence_of_bijective _ fun l ↦ ⟨fun a b h ↦ ?_, fun y ↦
        ⟨(y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)), rfl⟩⟩)
    exact Prod.ext h (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hw : IsWeakEquivalence l₂ :=
    (hfst.comp hv).of_homotopyClass_eq (e₁.symm.trans e₂)
  refine ⟨l₂, hl₂, isUniversal_of_fibrewise (hl₂ ▸ isSharp_snd F _) hp fun t ↦ ?_⟩
  have hs : IsSharp (l₂ ≫ p) := hl₂ ▸ isSharp_snd F _
  have key : ∀ {W : SSet.{u}} (q : W ⟶ Δ[n]), IsSharp q → IsWeakEquivalence (toSource t q) :=
    fun q hq ↦
      have := (isPullback (𝟙 (Δ[n] : SSet.{u})) q).isIso_fst_of_isIso
      show IsWeakEquivalence (reindex t (Category.comp_id t) q ≫ toSource (𝟙 _) q) from
        (hq (𝟙 _) t).comp (isWeakEquivalence_of_isIso _)
  exact (key p hp).of_comp_right
    (show IsWeakEquivalence (toSource t (l₂ ≫ p) ≫ l₂) from (key _ hs).comp hw)

end CobordismProgram.Descent
