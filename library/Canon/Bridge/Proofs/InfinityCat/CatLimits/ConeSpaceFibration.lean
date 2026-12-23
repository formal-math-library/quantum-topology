import Canon.Lemmas.InfinityCat.CatLimits.ConeSpaceCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Bridge.Proofs.InfinityCat.CatLimits.TerminalCriterion

/-!
# The space of cones is a right fibration over the apex

For a diagram `p : K ⟶ X` in a quasicategory, the apex projection `coneSpace p ⟶ X` is a right
fibration, and so is restriction of cones along a subcomplex of the shape. A cone that represents
the space of cones over the apex is a limit.

## Main results

* `SSet.isRightFibration_coneSpaceMap`, `SSet.isRightFibration_coneSpace_snd`
* `SSet.isLimitOfDiagram_app_idVertex`

See more: Lurie, *Higher topos theory*, Proposition 4.2.1.6.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet

variable {K X : SSet.{u}} [Quasicategory X] (p : K ⟶ X)

/-- Families of cones extend along a horn of positive index, relative to the apex and to the legs
on a subcomplex of the shape. -/
theorem exists_coneSpace_hornFill (W' : K.Subcomplex) {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i)
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ coneSpace p) (x : Δ[n + 1] ⟶ X)
    (hx : f ≫ pullback.snd _ _ = Λ[n + 1, i].ι ≫ x)
    (c : ((Δ[n + 1] : SSet.{u}) ⊗ (W' : SSet.{u})) ⊗ Δ[1] ⟶ X)
    (hc₀ : ι₀ ≫ c = fst _ _ ≫ x) (hc₁ : ι₁ ≫ c = snd _ _ ≫ W'.ι ≫ p)
    (hc : (Λ[n + 1, i].ι ▷ (W' : SSet.{u})) ▷ Δ[1] ≫ c =
      ((Λ[n + 1, i] : SSet.{u}) ◁ W'.ι) ▷ Δ[1] ≫ coneSpaceCylinder f) :
    ∃ l : Δ[n + 1] ⟶ coneSpace p, Λ[n + 1, i].ι ≫ l = f ∧ l ≫ pullback.snd _ _ = x ∧
      (Δ[n + 1] ◁ W'.ι) ▷ Δ[1] ≫ coneSpaceCylinder l = c := by
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, i]
  obtain ⟨k, hk₁, hk₂⟩ := exists_desc_unionProd_cylinder Λ W' c (coneSpaceCylinder f) hc
  have k₀ : ι₀ ≫ k = (Λ.unionProd W').ι ≫ fst _ _ ≫ x := by
    refine (Subcomplex.unionProd.isPushout Λ W').hom_ext ?_ ?_
    · rw [← ι₀_comp_assoc, hk₁, hc₀, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc]
    · rw [← ι₀_comp_assoc, hk₂, ι₀_coneSpaceCylinder, hx, Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_fst_assoc]
  have k₁ : ι₁ ≫ k = (Λ.unionProd W').ι ≫ snd _ _ ≫ p := by
    refine (Subcomplex.unionProd.isPushout Λ W').hom_ext ?_ ?_
    · rw [← ι₁_comp_assoc, hk₁, hc₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_snd_assoc]
    · rw [← ι₁_comp_assoc, hk₂, ι₁_coneSpaceCylinder, Subcomplex.unionProd.ι₂_ι_assoc,
        whiskerRight_snd_assoc]
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_coconeExtension_of_deformation (hornPush i) Λ W'
    (ι₀_hornPush i) (horn_unionProd_le_preimage_hornPush hi) x p k k₀ k₁
  obtain ⟨l, hl, hlx⟩ := exists_coneSpaceCylinder_eq G x hG₀ hG₁
  refine ⟨l, coneSpace_hom_ext_cylinder ?_ ?_, hlx, ?_⟩
  · rw [coneSpaceCylinder_comp, hl, ← hk₂, ← hG, ← comp_whiskerRight_assoc,
      Subcomplex.unionProd.ι₂_ι]
  · rw [Category.assoc, hlx, hx]
  · rw [hl, ← hk₁, ← hG, ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι]

/-- Restriction of cones along a subcomplex of the shape is a right fibration. -/
theorem isRightFibration_coneSpaceMap (W' : K.Subcomplex) :
    IsRightFibration_o (ShapeIso.coneSpaceMap W'.ι p) := by
  intro n i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hx : f ≫ pullback.snd _ _ = Λ[n + 1, i].ι ≫ g ≫ pullback.snd _ _ := by
    rw [← coneSpaceMap_comp_snd W'.ι p, reassoc_of% sq.w]
  obtain ⟨l, hl, hlx, hlc⟩ := exists_coneSpace_hornFill p W' hi f (g ≫ pullback.snd _ _) hx
    (coneSpaceCylinder g) (ι₀_coneSpaceCylinder g) (ι₁_coneSpaceCylinder g) (by
      rw [← coneSpaceCylinder_comp, ← coneSpaceCylinder_comp_coneSpaceMap, sq.w])
  refine ⟨⟨⟨l, hl, coneSpace_hom_ext_cylinder ?_ ?_⟩⟩⟩
  · rw [coneSpaceCylinder_comp_coneSpaceMap, hlc]
  · rw [Category.assoc, coneSpaceMap_comp_snd, hlx]

/-- The apex projection of the space of cones is a right fibration. -/
theorem isRightFibration_coneSpace_snd :
    IsRightFibration_o (pullback.snd _ _ : coneSpace p ⟶ X) := by
  intro n i hi
  refine ⟨fun {f x} sq ↦ ?_⟩
  have hbot : ∀ {Z : SSet.{u}} {m} (_ : (Z ⊗ ((⊥ : K.Subcomplex) : SSet.{u})).obj m), False :=
    fun z ↦ z.2.2
  obtain ⟨l, hl, hlx, -⟩ := exists_coneSpace_hornFill p ⊥ hi f x sq.w (fst _ _ ≫ fst _ _ ≫ x)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (hbot z).elim)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (hbot z).elim)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (hbot z.1).elim)
  exact ⟨⟨⟨l, hl, hlx⟩⟩⟩

/-- A cone that represents the space of cones over the apex is a limit. -/
theorem isLimitOfDiagram_app_idVertex {a : X _⦋0⦌} (θ : overVertex a ⟶ coneSpace p)
    (hθ : θ ≫ pullback.snd _ _ = overVertex.forget a)
    (h : ∀ x : (Δ[0] : SSet.{u}) ⟶ X,
      Canon.IsWeakEquivalence ((vertexFibre (pullback.snd _ _) x).fromPreimage θ)) :
    IsLimitOfDiagram p (θ.app _ (overVertex.idVertex a)) :=
  overVertex.isHomTerminal_app_idVertex (isRightFibration_coneSpace_snd p) θ hθ h

end SSet
