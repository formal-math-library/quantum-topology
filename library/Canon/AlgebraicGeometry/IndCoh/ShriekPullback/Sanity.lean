import Canon.AlgebraicGeometry.IndCoh.ShriekPullback
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

universe v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits

namespace AlgebraicGeometry.ShriekPullbackSanity

section Gluing

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃} [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Category.{v₃} 𝒞] (D : OpenStratumData 𝒜 ℬ 𝒞)

/-- For `F = ᵖj_! A`, the map `m : F_λ(ᵖj_! F|_U) → F_λ(F)` of `E(F)` is an isomorphism.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
theorem comparison_m_isIso (A : ℬ) : IsIso (D.comparison.obj (D.extShriek.obj A)).m := by
  change IsIso (D.stalk.map (D.adjShriek.counit.app (D.extShriek.obj A)))
  have h : IsIso (D.extShriek.map (D.adjShriek.unit.app A) ≫
      D.adjShriek.counit.app (D.extShriek.obj A)) := by
    rw [D.adjShriek.left_triangle_components A]; exact IsIso.id _
  have := IsIso.of_isIso_comp_left (D.extShriek.map (D.adjShriek.unit.app A))
    (D.adjShriek.counit.app (D.extShriek.obj A))
  infer_instance

/-- For `F = ᵖj_* A`, the map `n : F_λ(F) → F_λ(ᵖj_* F|_U)` of `E(F)` is an isomorphism.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
theorem comparison_n_isIso (A : ℬ) : IsIso (D.comparison.obj (D.extStar.obj A)).n := by
  change IsIso (D.stalk.map (D.adjStar.unit.app (D.extStar.obj A)))
  have h : IsIso (D.adjStar.unit.app (D.extStar.obj A) ≫
      D.extStar.map (D.adjStar.counit.app A)) := by
    rw [D.adjStar.right_triangle_components A]; exact IsIso.id _
  have := IsIso.of_isIso_comp_right (D.adjStar.unit.app (D.extStar.obj A))
    (D.extStar.map (D.adjStar.counit.app A))
  infer_instance

/-- `j^*(ᵖj_! A → ᵖj_* A)` is the identity of `A` after `A ≅ j^* ᵖj_! A` and `j^* ᵖj_* A ≅ A`.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
theorem canonicalMap_restrict (A : ℬ) :
    D.adjShriek.unit.app A ≫ D.restrict.map (D.canonicalMap.app A) ≫
      D.adjStar.counit.app A = 𝟙 A := by
  have key : inv (D.restrict.map (D.extStar.map (D.adjShriek.unit.app A))) ≫
      D.adjStar.counit.app A = D.adjStar.counit.app _ ≫ inv (D.adjShriek.unit.app A) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simp only [Functor.comp_obj, Functor.id_obj, Adjunction.counit_naturality]
  simp only [OpenStratumData.canonicalMap, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  simp only [Functor.id_obj, Functor.comp_obj, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatIso.isIso_inv_app, Functor.map_inv, key, Adjunction.left_triangle_components_assoc,
    IsIso.hom_inv_id]

/-- The identity stratum `U = Z`, with `j^* = ᵖj_! = ᵖj_* = F_λ = 𝟭` and both
adjunctions the identity adjunction. -/
def idStratum (𝒜 : Type u₁) [Category.{v₁} 𝒜] : OpenStratumData 𝒜 𝒜 𝒜 where
  restrict := 𝟭 𝒜
  extShriek := 𝟭 𝒜
  extStar := 𝟭 𝒜
  adjShriek := Adjunction.id
  adjStar := Adjunction.id
  isIso_unit := inferInstanceAs (IsIso (𝟙 _))
  isIso_counit := inferInstanceAs (IsIso (𝟙 _))
  stalk := 𝟭 𝒜

/-- Degenerate case `U = Z`: for the identity stratum the canonical map `ᵖj_! → ᵖj_*` is the
identity.
Catalogue: rt-con-comparison-functor-e-embedding-p-s-gluing-category-via-open-. -/
theorem canonicalMap_idStratum (𝒜 : Type u₁) [Category.{v₁} 𝒜] :
    (idStratum 𝒜).canonicalMap = 𝟙 _ := by
  ext A
  simpa only [idStratum, Adjunction.id, Functor.id_obj, NatTrans.id_app, Functor.comp_obj,
    Functor.id_map, Category.comp_id, Category.id_comp] using canonicalMap_restrict (idStratum 𝒜) A

end Gluing

section Cech

variable {𝒜 : Type u₁} {ℬ : Type u₂} {𝒞 : Type u₃} [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Category.{v₃} 𝒞]

/-- Descent: when `Φ^L ⊣ Φ` has invertible unit, `Av_⋆^{U/Y} → f^⋆ ∘ f_*` is invertible.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem avToPullbackPush_isIso (A : CechAveraging 𝒜 ℬ 𝒞) [IsIso A.adjPullback.unit] (X : 𝒜) :
    IsIso (A.avToPullbackPush.app X) := by
  change IsIso (A.ev₀.map (A.adjPullback.unit.app (A.ev₀L.obj X)))
  infer_instance

/-- `const 0 : Bool → Fin 1` is left adjoint to `const true : Fin 1 → Bool` (the Galois
connection giving `Φ^L ⊣ Φ` in `toyCech`). -/
theorem gcPt : GaloisConnection (fun _ : Bool => (0 : Fin 1)) (fun _ => true) := by
  unfold GaloisConnection; decide

/-- `U = Tot = Bool`, `ev₀ = id`, `QCoh(Y) = Fin 1`, `Φ = const true`. -/
def toyCech : CechAveraging Bool (Fin 1) Bool where
  ev₀ := 𝟭 _
  ev₀L := 𝟭 _
  adjEv := Adjunction.id
  pullback := gcPt.monotone_u.functor
  pullbackL := gcPt.monotone_l.functor
  adjPullback := gcPt.adjunction

/-- Without descent the map is not invertible: at `false` it is `false → true`.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem avToPullbackPush_toy_not_isIso : ¬ IsIso (toyCech.avToPullbackPush.app false) := by
  intro h
  have : true ≤ false := leOfHom (@inv _ _ _ _ (toyCech.avToPullbackPush.app false) h)
  exact absurd this (by decide)

/-- The two points of `U = Spec ℤ ⊔ Spec ℤ` inside the Čech groupoid of `U → Spec ℤ`
(`U ×_Y U = ⊔_{Bool × Bool} Spec ℤ`, so descent data are functors out of `Codiscrete Bool`). -/
def splitPoints : Discrete Bool ⥤ Codiscrete Bool := Discrete.functor Codiscrete.mk

/-- The Čech data of the split fppf cover `f : U = Spec ℤ ⊔ Spec ℤ → Y = Spec ℤ`:
`QCoh(U) = (Discrete Bool ⥤ ℤ-Mod)`, `Tot(QCoh(U•/Y)^⋆) = (Codiscrete Bool ⥤ ℤ-Mod)` (pairs
`(M₁, M₂)` with a cocycle of isomorphisms), `ev₀` forgets the descent datum with left adjoint the
left Kan extension, `Φ = ` constant descent datum with left adjoint `colim`. Then
`f^⋆ = ev₀ ∘ Φ : N ↦ (N, N)` and `f_* = Φ^L ∘ ev₀^L : (M₁, M₂) ↦ M₁ ⊕ M₂`. -/
noncomputable def cechSplitCover :
    CechAveraging (Discrete Bool ⥤ ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
      (Codiscrete Bool ⥤ ModuleCat.{0} ℤ) where
  ev₀ := (Functor.whiskeringLeft _ _ _).obj splitPoints
  ev₀L := splitPoints.lan
  adjEv := splitPoints.lanAdjunction _
  pullback := Functor.const _
  pullbackL := colim
  adjPullback := colimConstAdj

/-- `f^⋆ N = ev₀ (Φ N) = (N, N)` on the split cover.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem cechSplitCover_pullback_obj (N : ModuleCat.{0} ℤ) (b : Bool) :
    (cechSplitCover.ev₀.obj (cechSplitCover.pullback.obj N)).obj ⟨b⟩ = N := rfl

/-- `(ℤ, 0)` on `Spec ℤ ⊔ Spec ℤ`. -/
def zZero : Discrete Bool ⥤ ModuleCat.{0} ℤ :=
  Discrete.functor fun b => bif b then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

/-- `ev₀ ≠ 𝟭`: `(ℤ, 0)` on `Spec ℤ ⊔ Spec ℤ` carries no descent datum, so `ev₀` is not
essentially surjective.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem cechSplitCover_ev₀_not_essSurj : ¬ cechSplitCover.ev₀.EssSurj := by
  intro h
  let F := cechSplitCover.ev₀.objPreimage zZero
  let e := cechSplitCover.ev₀.objObjPreimageIso zZero
  let i : ModuleCat.of ℤ ℤ ≅ ModuleCat.of ℤ PUnit :=
    (e.app ⟨true⟩).symm ≪≫ F.mapIso (Codiscrete.iso ⟨true⟩ ⟨false⟩) ≪≫ e.app ⟨false⟩
  have h1 : (1 : ℤ) = 0 := (i.toLinearEquiv).injective (Subsingleton.elim _ _)
  exact one_ne_zero h1

/-- Some Čech datum has `Av_⋆^{U/Y} = ev₀ ∘ ev₀^L ≇ 𝟭`: on the split cover
`Av(M₁, M₂) = (M₁ ⊕ M₂, M₁ ⊕ M₂)`; an isomorphism `ev₀ ∘ ev₀^L ≅ 𝟭` would make `ev₀` essentially
surjective. The Čech datum is built inline.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem exists_av_not_iso_id :
    ∃ A : CechAveraging (Discrete Bool ⥤ ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
      (Codiscrete Bool ⥤ ModuleCat.{0} ℤ), IsEmpty (A.ev₀L ⋙ A.ev₀ ≅ 𝟭 _) := by
  refine ⟨{ ev₀ := (Functor.whiskeringLeft _ _ _).obj splitPoints
            ev₀L := splitPoints.lan
            adjEv := splitPoints.lanAdjunction _
            pullback := Functor.const _
            pullbackL := colim
            adjPullback := colimConstAdj }, ⟨fun e => ?_⟩⟩
  apply cechSplitCover_ev₀_not_essSurj
  exact ⟨fun M => ⟨_, ⟨e.app M⟩⟩⟩

/-- Every point of the Čech groupoid is terminal. -/
def codiscreteIsTerminal (b : Codiscrete Bool) : IsTerminal b :=
  IsTerminal.ofUniqueHom (fun _ => ⟨⟩) (fun _ _ => rfl)

instance : IsIso cechSplitCover.adjPullback.unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun F => ?_
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun b => ?_
  exact isIso_ι_of_isTerminal (codiscreteIsTerminal b) F

/-- Descent for the split cover: `Φ` is fully faithful, so `Av_⋆^{U/Y} → f^⋆ ∘ f_*` is invertible.
Catalogue: rt-con-monad-homomorphism-av-u-y-f-f. -/
theorem cechSplitCover_avToPullbackPush_isIso (M : Discrete Bool ⥤ ModuleCat.{0} ℤ) :
    IsIso (cechSplitCover.avToPullbackPush.app M) := by
  change IsIso (cechSplitCover.ev₀.map (cechSplitCover.adjPullback.unit.app _))
  infer_instance

end Cech

end AlgebraicGeometry.ShriekPullbackSanity

