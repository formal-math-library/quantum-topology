import Canon.Lemmas.FusionFieldTheory.RotationSphere.FibreFamily
import Canon.FusionFieldTheory.Proofs.RotationSphere.StrictValue
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Lemmas.HigherCat.CoherentPairing

/-!
# Strict values along a pairing

A coherent transformation restricted along a pairing with parameters, read as a family of natural
maps into the cobar construction, is the pairing followed by the strict values.

## Main results

* `FusionFieldTheory.pairing_strictValue`: the statement at a simplex of parameters.
* `FusionFieldTheory.boundaryFamily_strictValue`: at a vertex of a corepresented restriction.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {S : SSet.{u}}
  (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
  (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)

set_option backward.isDefEq.respectTransparency false in
/-- **The strict values of a transformation along a pairing.** -/
theorem pairing_strictValue (φ : coherentNat F' G _⦋0⦌) (l : SimplexCategoryᵒᵖ) (σ : S.obj l)
    (d : D) :
    ((Bridge.coherentNatIso F G).hom.app l
        ((RotationSphere.boundaryFamily φ (coherentNat.pair ι hι G)).app l σ)).app d =
      F.obj d ◁ SSet.yonedaEquiv.symm σ ≫ ι d ≫ strictValue φ d := by
  refine Canon.InjectiveReplacement.hom_ext fun m τ a => ?_
  refine (Canon.InjectiveReplacement.prism_homEquiv _ τ a).trans ?_
  simp only [strictValue, ← Category.assoc]
  refine Eq.trans ?_ (Canon.InjectiveReplacement.prism_comp _ _ τ a).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Canon.InjectiveReplacement.prism_homEquiv
    (Bridge.prismFamily φ.2 d) τ a).symm)
  have he : (Bridge.exchange (F.obj d) Δ[m] (SSet.stdSimplex.obj l.unop)).hom ≫
      F.map a ▷ _ ≫ pairTwist S Δ[m] (ι τ.left) (SSet.yonedaEquiv.symm σ) ≫
        F'.obj τ.left ◁ (Δ[m] ◁ SSet.stdSimplex.map (SimplexCategory.const l.unop ⦋0⦌ 0)) =
      ((F.obj d ◁ SSet.yonedaEquiv.symm σ ≫ ι d) ≫
        lift (𝟙 (F'.obj d)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))) ▷ Δ[m] ≫
        (Bridge.exchange (F'.obj d) Δ[m] Δ[0]).hom ≫ F'.map a ▷ _ := by
    refine NatTrans.ext (funext fun c => ?_)
    ext x
    refine Prod.ext ?_ (Prod.ext rfl (Subsingleton.elim (h :=
      SSet.stdSimplex.objEquiv.subsingleton) _ _))
    exact congrArg (fun ψ => ψ.app c (x.1.1, (SSet.yonedaEquiv.symm σ).app c x.1.2)) (hι d τ.left a)
  have h := congrArg (fun t => t ≫ φ.1 m τ) he
  simp only [Category.assoc] at h ⊢
  exact h

section Vertex

variable {J : Type} [SmallCategory J] {X X' Y : J ⥤ SSet.{0}} {P : SSet.{0}}
  (κ : ∀ j, X.obj j ⊗ P ⟶ X'.obj j)
  (hκ : ∀ (j j' : J) (f : j ⟶ j'), X.map f ▷ P ≫ κ j' = κ j ≫ X'.map f)

/-- **The values at a vertex** of the restriction of a transformation along a pairing are its
strict values at the pairing with that vertex. -/
theorem boundaryFamily_strictValue (φ : coherentNat X' Y _⦋0⦌) {j : J}
    (k : mapSpace.corep j ⟶ X) (x : (X.obj j) _⦋0⦌)
    (hx : (k.app j).app (op ⦋0⦌) (𝟙 j) = x) :
    RotationSphere.boundaryFamily φ (coherentNat.pair κ hκ Y) ≫ (Bridge.coherentNatIso X Y).hom ≫
        mapSpace.precomp k _ ≫ (mapSpace.evalCorep j _).hom =
      lift (SSet.const x) (𝟙 P) ≫ κ j ≫ strictValue φ j := by
  refine NatTrans.ext (funext fun l => ?_)
  ext σ
  refine (congrArg (fun t => t.app l ((k.app j).app l (𝟙 j), mapSpace.idSimplex l))
    (pairing_strictValue κ hκ φ l σ j)).trans ?_
  refine congrArg (fun q => (κ j ≫ strictValue φ j).app l q) (Prod.ext ?_ ?_)
  · subst hx
    exact (NatTrans.naturality_apply (k.app j) (SimplexCategory.const l.unop ⦋0⦌ 0).op (𝟙 j))
  · exact SSet.yonedaEquiv.apply_symm_apply σ

end Vertex

end FusionFieldTheory
