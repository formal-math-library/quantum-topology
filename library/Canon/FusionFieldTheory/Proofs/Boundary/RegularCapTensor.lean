/-
Good caps at the regular boundary in the homotopy bicategory of a target.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularCapUnique
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTensor

/-!
# Good caps at the regular boundary of a target

In the homotopy bicategory of a symmetric monoidal target pairs of boundaries are tensor products
of 1-morphisms, and the two orders of a pair differ by a natural isomorphism `κ`. Squares `β` and
`ε` with trivial zigzag single out good caps: when the composite of a unit of the duality, of `β`
followed by `κ` beside the evaluation, and of `ε` is not zero, it is the identity.

* `FusionFieldTheory.Boundary.unit_comp_eq_id_of_snakeFrame`: non-zero composites are identities.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)
open MonoidalCategoryStruct (tensorUnit)

universe u₁

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u₁} 2} {hC : IsSymmetricMonoidalComplete C}
  {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hC oneLabel))
  {x y t : LabelBicat hC oneLabel} {E : FinTensorCat.{0, 0, 1} k}
  {ue : TensorObj hC (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {uz : TensorObj hC (R.pt (vect k)) x x} {ux : TensorObj hC x (R.pt (vect k)) x}
  {wq : TensorObj hC y x (R.pt E)} {wm : TensorObj hC x y (R.pt E)}
  {wt : TensorObj hC (R.pt E) x t} {wt' : TensorObj hC x (R.pt E) t}
  {zu : TripleObj hC (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {zt : TripleObj hC x y x} {c : FinBimodCat k (vect k) E}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz ((Functor.const (R.pt (vect k) ⟶ x)).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (R.pt (vect k) ⟶ x)) ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
  (κ : TensorObj.tensor ue wq ≅ (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
    TensorObj.tensor ue wm)
  {u : R.pt (vect k) ⟶ x} {v : R.pt (vect k) ⟶ y} {G : Type} [Group G] [Finite G]

/-- The exchange of the two orders beside the evaluation, natural in the boundaries. -/
theorem whiskerRight_exchange_naturality (ev : R.pt E ⟶ R.pt (vect k)) (φ : u ⟶ u) (ψ : v ⟶ v) :
    (TensorObj.tensor ue wq).map (Prod.mkHom ψ φ) ▷ ev ≫ κ.hom.app (v, u) ▷ ev =
      κ.hom.app (v, u) ▷ ev ≫
        (closingTensor ue wm ev).map (Prod.mkHom φ ψ) := by
  have h : (TensorObj.tensor ue wq).map (Prod.mkHom ψ φ) ≫ κ.hom.app (v, u) =
      κ.hom.app (v, u) ≫ (TensorObj.tensor ue wm).map (Prod.mkHom φ ψ) :=
    κ.hom.naturality (Prod.mkHom ψ φ : (v, u) ⟶ (v, u))
  have h' : (closingTensor ue wm ev).map (Prod.mkHom φ ψ : (u, v) ⟶ (u, v)) =
      (TensorObj.tensor ue wm).map (Prod.mkHom φ ψ) ▷ ev := by
    change _ ▷ _ ≫ _ ◁ 𝟙 _ = _
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
    rfl
  rw [← Bicategory.comp_whiskerRight, h, Bicategory.comp_whiskerRight]
  exact congrArg (κ.hom.app (v, u) ▷ ev ≫ ·) h'.symm

section Twisted

variable {ω : groupCohomology.mulCocycles₃ G kˣ}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

/-- **Non-zero composites in a target are identities.** Every adjunction of the duality with
non-zero composite with squares of the regular boundary with trivial zigzag has composite the
identity. -/
theorem unit_comp_eq_id_of_snakeFrame (adj : R.one c ⊣ R.one P.evaluation)
    (θ : 𝟙 x ≅ snakeArrow ux wt wt' uz (R.one c) (R.one P.evaluation))
    (i : (TensorObj.tensor ue wq).obj (v, u) ≅ R.one (vectRegular E))
    (Φu : VecG k ω → (u ⟶ u)) (Φv : VecG k ω → (v ⟶ v))
    (hiff : ∀ A A', Φu A = Φu A' ↔ Nonempty (A ≅ A')) (hsurj : Function.Surjective Φu)
    (hu₁ : Φu (tensorUnit (VecG k ω)) = 𝟙 u) (hv₁ : Φv (tensorUnit (VecG k ω)) = 𝟙 v)
    (hmul : ∀ A A', Φu A ≫ Φu A' = Φu (MonoidalCategoryStruct.tensorObj A' A))
    (hpair : ∀ a b : VecG k ω, ∃ h : vectRegular E ⟶ vectRegular E,
      (TensorObj.tensor ue wq).map (Prod.mkHom (Φv b) (Φu a)) ≫ i.hom = i.hom ≫ R.two h ∧
        Nonempty (h.toFunctor.obj (tensorUnit E.carrier) ≅
          P.functor.obj (a, MonoidalOpposite.mop b)))
    (β : R.one c ⟶ (TensorObj.tensor ue wq).obj (v, u))
    (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k)))
    (hsnake : (snakeFrame hu ht (R.one c) (R.one P.evaluation) θ hl hr).snake β ε = 𝟙 u) :
    ∀ adj' : R.one c ⊣ R.one P.evaluation,
      (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
        adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          Module.finrank k ((show FGModuleCat.{0} k from
            f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
        adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε = 𝟙 _ := by
  intro adj' hne
  let F := snakeFrame hu ht (R.one c) (R.one P.evaluation) θ hl hr
  let κ' : F.pairing.obj (v, u) ≫ R.one P.evaluation ≅ F.closing.obj (u, v) :=
    Bicategory.whiskerRightIso (κ.app (v, u)) _
  have hcomp : adj'.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
      adj'.unit ≫ β ▷ R.one P.evaluation ≫ κ'.hom ≫ ε := by
    rw [Bicategory.comp_whiskerRight, Category.assoc]
    rfl
  exact hcomp.trans (unit_comp_eq_id_of_regular_snake R P adj F i κ'
    (fun φ ψ => whiskerRight_exchange_naturality R κ _ φ ψ) Φu Φv hiff hsurj hu₁ hv₁ hmul hpair
    β ε hsnake adj' fun f hf => hne f (hcomp.trans hf))

end Twisted

end FusionFieldTheory.Boundary
