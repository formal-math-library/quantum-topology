import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Cocones on two points as arrows under one of them

A cocone on the pair `(s, a)` is an arrow out of `a` into the end of an arrow out of `s`, so a
strongly initial cocone on the pair, a coproduct, is a strongly initial object of `a / (s / S)`.

## Main results

* `InfinityCat.LeftLocalization.exists_isStronglyInitial_underObjects_sliceEnd`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open MonoidalClosed SSet

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} [SSet.Quasicategory S]

/-- **A coproduct is initial under `a` among arrows out of `s`.** -/
theorem exists_isStronglyInitial_underObjects_sliceEnd (s a : S _⦋0⦌)
    (p : (∐ fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) ⟶ S)
    (hs : Sigma.ι (fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) ⟨true⟩ ≫ p = SSet.const s)
    (ha : Sigma.ι (fun _ : ULift.{u} Bool => (Δ[0] : SSet.{u})) ⟨false⟩ ≫ p = SSet.const a)
    (hp : ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c) :
    ∃ v : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial v := by
  let E : ULift.{u} Bool → SSet.{u} := fun _ => Δ[0]
  have hJ := coproductIsCoproduct E
  let toPt (Z : SSet.{u}) : Z ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Z
  let sw (Z : SSet.{u}) : Δ[1] ⊗ Z ⟶ Z ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw : ∀ Z : SSet.{u}, lift (snd Z Δ[1]) (fst Z Δ[1]) ≫ sw Z = 𝟙 _ := fun Z => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  have hsw' : ∀ Z : SSet.{u}, sw Z ≫ lift (snd Z Δ[1]) (fst Z Δ[1]) = 𝟙 _ := fun Z => by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  have hsel : ∀ Z : SSet.{u}, snd (Δ[0] : SSet.{u}) Z ≫ lift (toPt Z) (𝟙 Z) = 𝟙 _ := fun Z => by
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  -- the two legs of the universal cocone
  obtain ⟨G, v, hG₀, hG₁, hG⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  let leg (j : ULift.{u} Bool) : altSlice p ⊗ Δ[1] ⟶ S :=
    ((lift (toPt _) (𝟙 _) ≫ Sigma.ι E j ▷ _) ▷ Δ[1]) ≫ G
  have hleg₀ : ∀ j c, Sigma.ι E j ≫ p = SSet.const c → ι₀ ≫ leg j = SSet.const c := fun j c h => by
    rw [ι₀_comp_assoc, hG₀, Category.assoc, whiskerRight_fst_assoc, h, SSet.comp_const,
      SSet.comp_const]
  have hleg₁ : ∀ j, ι₁ ≫ leg j = v := fun j => by
    rw [ι₁_comp_assoc, hG₁, Category.assoc, whiskerRight_snd_assoc, lift_snd_assoc,
      Category.id_comp]
  have hevalEnd : ∀ {Z : SSet.{u}} (H : Z ⊗ Δ[1] ⟶ S) (i : Fin 2),
      curry (sw Z ≫ H) ≫ arrowEnd S i =
        lift (𝟙 Z) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H :=
    fun H i => arrowsFrom.comp_arrowEnd H i
  let w : altSlice p ⟶ slice s := pullback.lift (toPt _) (curry (sw _ ≫ leg ⟨true⟩))
    ((SSet.comp_const _ _).trans ((hevalEnd (leg ⟨true⟩) 0).trans (hleg₀ _ _ hs)).symm)
  have hw : w ≫ sliceEnd s = v := by
    rw [← Category.assoc, pullback.lift_snd]
    exact (hevalEnd (leg ⟨true⟩) 1).trans (hleg₁ _)
  let φ : altSlice p ⟶ underObjects (sliceEnd s) a :=
    underObjects.mk w (leg ⟨false⟩) (hleg₀ _ _ ha) (by rw [hw, hleg₁])
  -- the two families of an object under `a`
  let W := underObjects (sliceEnd s) a
  let H (j : ULift.{u} Bool) : W ⊗ Δ[1] ⟶ S := if j.down then
      lift (snd W Δ[1]) (fst W Δ[1]) ≫
        uncurry (underObjects.base (sliceEnd s) a ≫ pullback.snd _ _)
    else underObjects.homotopy (𝟙 W)
  let pt : W ⟶ S := underObjects.base (sliceEnd s) a ≫ sliceEnd s
  have hcur : curry (sw W ≫ H ⟨true⟩) = underObjects.base (sliceEnd s) a ≫ pullback.snd _ _ := by
    simp only [H, if_true]
    rw [← Category.assoc, hsw', Category.id_comp, curry_uncurry]
  have hH₀ : ∀ j, ι₀ ≫ H j = toPt W ≫ Sigma.ι E j ≫ p := by
    rintro ⟨_ | _⟩
    · rw [ha, SSet.comp_const]
      exact (underObjects.homotopy_ends (𝟙 W)).1
    · refine ((hevalEnd (H ⟨true⟩) 0).symm).trans ?_
      rw [hcur, hs, Category.assoc]
      exact ((congrArg (underObjects.base (sliceEnd s) a ≫ ·) pullback.condition.symm).trans
        (by rw [SSet.comp_const, SSet.comp_const])).trans (SSet.comp_const _ _).symm
  have hH₁ : ∀ j, ι₁ ≫ H j = pt := by
    rintro ⟨_ | _⟩
    · exact (underObjects.homotopy_ends (𝟙 W)).2.trans (by rw [Category.id_comp])
    · refine ((hevalEnd (H ⟨true⟩) 1).symm).trans ?_
      rw [hcur, Category.assoc]
      rfl
  obtain ⟨ψ, hψv, hψ⟩ := altSlice.exists_glue hJ p pt
    (fun j => altSlice.lift ((snd Δ[0] W ▷ Δ[1]) ≫ H j.as) pt
      (by
        rw [ι₀_comp_assoc, hH₀, ← Category.assoc]
        exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      (by rw [ι₁_comp_assoc, hH₁]; rfl))
    (fun j => altSlice.lift_forget' _ _ _ _) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨(rfl : i = j)⟩⟩
    exact (congrArg _ (altSlice.restrictTo_eq_id ((Discrete.functor E).map_id _) _)).trans
      (Category.comp_id _))
  -- the maps are inverse to each other
  have hψleg : ∀ j, (ψ ▷ Δ[1]) ≫ leg j = H j := fun j => by
    have e : ψ ≫ altSlice.restrictTo (Sigma.ι E j) rfl =
        altSlice.lift ((snd Δ[0] W ▷ Δ[1]) ≫ H j) pt _ _ := hψ ⟨j⟩
    rw [← Category.comp_id ψ, ← hG, altSlice.comp_lift, altSlice.lift_restrictTo] at e
    obtain ⟨e₁, -⟩ := altSlice.eq_of_lift_eq e
    have e₂ := congrArg ((lift (toPt W) (𝟙 W) ▷ Δ[1]) ≫ ·) e₁
    simp only [← comp_whiskerRight_assoc, lift_snd] at e₂
    rw [id_whiskerRight, Category.id_comp] at e₂
    rw [← e₂, ← comp_whiskerRight_assoc]
    congr 2
  have hψv' : ψ ≫ v = pt := by
    rw [← hψv]
    exact congrArg (ψ ≫ ·) ((altSlice.lift_forget' _ _ hG₀ hG₁).symm.trans
      ((congrArg (· ≫ altSlice.forget p) hG).trans (Category.id_comp _)))
  have hψw : ψ ≫ w = underObjects.base (sliceEnd s) a := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, pullback.lift_snd, ← curry_natural_left, ← hcur, ← hψleg]
    congr 1
  have hψφ : ψ ≫ φ = 𝟙 W := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, hψw, Category.id_comp]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, hψleg]
      rfl
  have hφH : ∀ j, (φ ▷ Δ[1]) ≫ H j = leg j := by
    rintro ⟨_ | _⟩
    · refine (underObjects.homotopy_comp φ (𝟙 W)).symm.trans ?_
      rw [Category.comp_id, underObjects.homotopy_mk]
    · have e : curry (sw _ ≫ (φ ▷ Δ[1]) ≫ H ⟨true⟩) = curry (sw _ ≫ leg ⟨true⟩) := by
        rw [show curry (sw _ ≫ (φ ▷ Δ[1]) ≫ H ⟨true⟩) = φ ≫ curry (sw W ≫ H ⟨true⟩) by
          rw [← curry_natural_left]; rfl, hcur, ← Category.assoc, underObjects.mk_base,
          pullback.lift_snd]
      have e' := congrArg (lift (snd _ _) (fst _ _) ≫ ·) (curry_injective e)
      simp only [← Category.assoc, hsw, Category.id_comp] at e'
      exact e'
  have hφpt : φ ≫ pt = v := by
    rw [← Category.assoc, underObjects.mk_base, hw]
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    refine altSlice.glue_ext hJ p _ _ ?_ fun ⟨j⟩ => ?_
    · rw [Category.assoc, hψv, hφpt, Category.id_comp]
      exact (altSlice.lift_forget' _ _ hG₀ hG₁).symm.trans
        ((congrArg (· ≫ altSlice.forget p) hG).trans (Category.id_comp _))
    · rw [Category.assoc, hψ, altSlice.comp_lift, ← hG, altSlice.lift_restrictTo]
      congr 1
      have e₁ : ((Δ[0] : SSet.{u}) ◁ φ ≫ snd Δ[0] W) ▷ Δ[1] ≫ H j =
          (Sigma.ι E j ▷ altSlice p) ▷ Δ[1] ≫ G := by
        rw [whiskerLeft_snd, comp_whiskerRight_assoc, hφH, ← comp_whiskerRight_assoc,
          ← Category.assoc, hsel, Category.id_comp]
      exact e₁
  have : IsIso φ := ⟨ψ, hφψ, hψφ⟩
  exact (exists_isStronglyInitial_iff_of_trivialFibration (φ := φ)
    fun _ _ _ _ => inferInstance).1 hp

end InfinityCat.LeftLocalization
