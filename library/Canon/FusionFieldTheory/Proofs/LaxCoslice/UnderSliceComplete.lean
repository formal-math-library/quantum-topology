import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.UnderSlice
import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.SegalLevels
import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.HigherCat.HomotopyPullback

/-!
# The arrows out of a point of a complete Segal space

The simplicial space of arrows out of a point of a complete Segal space is complete: it lies over
the Segal space by the targets, and over the identities it is homotopically constant.

## Main results

* `FusionFieldTheory.isHomotopyPullback_underSlice`: an arrow of the space of arrows out of a
  point is its source followed by an arrow.
* `FusionFieldTheory.isCompleteSegalSpace_underSlice`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

/-- The projection of a homotopy fibre product to `U₀`, along a section of the base of a
homotopy pullback square over `U₀`, is a weak equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_comp {U U₀ X₀ X₁ : SSet.{u}} [SSet.KanComplex U]
    [SSet.KanComplex U₀] [SSet.KanComplex X₀] [SSet.KanComplex X₁] {q : U ⟶ U₀} {F : U ⟶ X₁}
    {f₀ : U₀ ⟶ X₀} {v : X₁ ⟶ X₀} (h : IsHomotopyPullback q F f₀ v) {σ : X₀ ⟶ X₁}
    (hσ : σ ≫ v = 𝟙 X₀) : IsWeakEquivalence (hoPullback.fst F σ ≫ q) := by
  have := kanComplex_hoPullback f₀ v
  have := kanComplex_hoPullback (𝟙 X₁) σ
  have hN : IsWeakEquivalence (hoPullback.map (f := F) (g := σ)
      (f' := hoPullback.snd f₀ v ≫ 𝟙 X₁) (g' := σ) (hoPullback.lift h.w) (𝟙 X₀) (𝟙 X₁)
      (by simp) (by simp)) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence h.isWeakEquivalence_lift
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  have hv : IsWeakEquivalence (hoPullback.fst (𝟙 X₁) σ ≫ v) := by
    refine (isWeakEquivalence_hoPullback_lift_id_left σ).of_comp_left ?_
    rw [hoPullback.lift_fst_assoc, hσ]
    exact isWeakEquivalence_id X₀
  have hA : IsWeakEquivalence
      (hoPullback.fst (hoPullback.snd f₀ v ≫ 𝟙 X₁) σ ≫ hoPullback.fst f₀ v) := by
    refine (isWeakEquivalence_hoPullback_assocHom f₀ v (𝟙 X₁) σ).of_comp_left ?_
    rw [hoPullback.assocHom, hoPullback.mk_fst_assoc, hoPullback.mk_fst]
    exact isWeakEquivalence_hoPullback_fst_of_right f₀ hv
  have e := hN.comp hA
  rwa [hoPullback.map_fst_assoc, hoPullback.lift_fst] at e

variable {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X) (x : (X _⦋0⦌) _⦋0⦌)

include hX in
/-- An arrow of the space of arrows out of a point is its source followed by an arrow. -/
theorem isHomotopyPullback_underSlice :
    IsHomotopyPullback ((underSlice X x).δ 1) ((underSlice.forget X x).app (op ⦋1⦌))
      ((underSlice.forget X x).app (op ⦋0⦌)) (X.δ 1) := by
  have := hX.1 0; have := hX.1 1; have := hX.1 2
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  let v₀ : X _⦋1⦌ ⟶ X _⦋0⦌ := (decalage.vertex X).app (op ⦋0⦌)
  let g : (Δ[0] : SSet.{u}) ⟶ X _⦋0⦌ := SSet.const x
  have := kanComplex_hoPullback v₀ g
  have : Fibration (hoPullback.fst v₀ g) := fibration_hoPullback_fst v₀ g
  have key : ∀ (f' : X _⦋2⦌ ⟶ X _⦋0⦌) (h : f' = X.δ 2 ≫ v₀),
      IsHomotopyPullback (hoPullback.map (f := f') (g := g) (f' := v₀) (g' := g) (X.δ 2)
        (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact h) (by simp)) (hoPullback.fst f' g)
        (hoPullback.fst v₀ g) (X.δ 2) := by
    rintro _ rfl
    exact isHomotopyPullback_of_isPullback_of_fibration_left
      (isPullback_hoPullback_map_fst (X.δ 2) v₀ g)
  have hs : IsHomotopyPullback (X.δ (n := 1) 2) (X.δ (n := 1) 0) (X.δ (n := 0) 0)
      (X.δ (n := 0) 1) := by
    have h := hX.isHomotopyPullback_segal (m := 1) (n := 1) (N := 2) rfl
    convert h using 1 <;> refine congrArg (fun φ ↦ X.map (Quiver.Hom.op φ)) ?_ <;> ext i : 3 <;>
      fin_cases i <;> rfl
  have hvert : (decalage.vertex X).app (op ⦋1⦌) = X.δ 2 ≫ v₀ := by
    refine Eq.trans ?_ (X.map_comp _ _)
    refine congrArg (fun φ ↦ X.map (Quiver.Hom.op φ)) ?_
    ext i : 3; fin_cases i; rfl
  have hd : X.map (shiftUp.map (SimplexCategory.δ (n := 0) 1)).op = X.δ (n := 1) 2 := by
    refine congrArg (fun φ ↦ X.map (Quiver.Hom.op φ)) ?_
    ext i : 3; fin_cases i <;> rfl
  have e : (underSlice X x).δ (n := 0) 1 =
      hoPullback.map (f := (decalage.vertex X).app (op ⦋1⦌)) (g := g) (f' := v₀) (g' := g)
        (X.δ (n := 1) 2) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hvert) (by simp) :=
    hoPullback.map_congr ((decalage.vertex X).naturality _).symm
      ((constSpaceMap _).naturality _).symm hd rfl rfl
  rw [e]
  exact (isHomotopyPullback_flip_iff _ _ _ _).1
    (((isHomotopyPullback_flip_iff _ _ _ _).1 (key _ hvert)).paste
      ((isHomotopyPullback_flip_iff _ _ _ _).1 hs))

/-- The arrows out of a point of a complete Segal space form a complete Segal space. -/
theorem isCompleteSegalSpace_underSlice (hX : IsCompleteSegalSpace X) (x : (X _⦋0⦌) _⦋0⦌) :
    IsCompleteSegalSpace (underSlice X x) := by
  have hU := isSegalSpace_underSlice hX.1 x
  refine isCompleteSegalSpace_of_overIdentities (underSlice.forget X x) hU hX ?_
  have := hX.1.1 0; have := hX.1.1 1; have := hU.1 0; have := hU.1 1
  let W : SimplicialObject SSet.{u} := hoPullbackFunctor (underSlice.forget X x) (identityCells X)
  have hW : IsSegalSpace W :=
    isSegalSpace_hoPullbackFunctor _ _ hU hX.1 (isSegalSpace_const _)
  have := hW.1 0
  have hσ : IsWeakEquivalence (W.σ (n := 0) 0) := by
    have hc : (identityCells X).app (op ⦋1⦌) ≫ X.δ 1 = 𝟙 (X _⦋0⦌) := by
      rw [identityCells_app_one]
      exact X.δ_comp_σ_succ (i := 0)
    have hr : IsWeakEquivalence (hoPullback.fst ((underSlice.forget X x).app (op ⦋1⦌))
        ((identityCells X).app (op ⦋1⦌)) ≫ (underSlice X x).δ 1) :=
      isWeakEquivalence_hoPullback_fst_comp (isHomotopyPullback_underSlice hX.1 x) hc
    refine hr.of_comp_right ?_
    have e : W.σ (n := 0) 0 ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (underSlice X x).σ (n := 0) 0 :=
      ((hoPullbackFunctor.fst (underSlice.forget X x) (identityCells X)).naturality
        (SimplexCategory.σ (n := 0) 0).op)
    refine (congrArg IsWeakEquivalence ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t ≫ (underSlice X x).δ (n := 0) 1) e).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun t ↦ hoPullback.fst _ _ ≫ t)
          ((underSlice X x).δ_comp_σ_succ (n := 0) (i := 0))).trans
          (Category.comp_id _)))))).mpr ?_
    have : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj (X _⦋0⦌)).obj (op ⦋0⦌)) :=
      hX.1.1 0
    refine isWeakEquivalence_hoPullback_fst_of_right _ ?_
    rw [identityCells_app_zero]
    exact isWeakEquivalence_id _
  have hφ := isWeakEquivalence_app_of_isSegalSpace (identityCells W) (isSegalSpace_const _) hW
    (by rw [identityCells_app_zero]; exact isWeakEquivalence_id _)
    (by rw [identityCells_app_one]; exact hσ)
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence (identityCells W)
    hφ (fun _ ↦ hW.1 0) hW.1).1
      ((isCompleteSegalSpace_const_iff _).2 (hW.1 0))

end FusionFieldTheory
