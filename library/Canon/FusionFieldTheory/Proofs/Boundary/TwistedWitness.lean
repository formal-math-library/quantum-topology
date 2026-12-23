/-
The halves of the circle of a zigzag at the regular boundary of twisted graded vector spaces.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.RegularSelection
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedWitness
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularHalves

/-!
# The halves of the circle of a zigzag

A zigzag of squares at the regular boundary of `Vec_G^ω` which is the identity cuts the circle in
two halves between a left adjoint `c` of the evaluation and the regular boundary of the product: a
label out of `c` with simple class along the unit and one into `c` whose functional along a counit
is one-dimensional at one line and zero at the others. These are the hypotheses of the selection by
loops, whose selected endomorphism closes the circle for any `ω`.

## Main results

* `FusionFieldTheory.Boundary.exists_circle_labels`: **the halves as labels.**
-/

noncomputable section

open CategoryTheory Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe u₂

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {t : LabelBicat hT oneLabel}
  {ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {uz : TensorObj hT (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω))}
  {ux : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (vect k)) (R.pt (VecG.finTensorCat k ω))}
  {wq : TensorObj hT (R.pt (VecG.finTensorCat k ω).mop) (R.pt (VecG.finTensorCat k ω)) (R.pt E)}
  {wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E)}
  {wt : TensorObj hT (R.pt E) (R.pt (VecG.finTensorCat k ω)) t}
  {wt' : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt E) t}
  {zu : TripleObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k))}
  {zt : TripleObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop)
    (R.pt (VecG.finTensorCat k ω))}
  {c : FinBimodCat k (vect k) E}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz
    ((Functor.const (R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω))).obj (𝟙 _)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)))
    ((Functor.const _).obj (𝟙 _)) ≅ 𝟭 _)
  (κ : TensorObj.tensor ue wq ≅
    (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙ TensorObj.tensor ue wm)
  (adj : R.one c ⊣ R.one P.evaluation)
  {u : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω)}
  {v : R.pt (vect k) ⟶ R.pt (VecG.finTensorCat k ω).mop}
  (iu : u ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
  (iv : v ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop))
  (ju : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
  (hju : ∀ (f : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
    (a : (VecG.finTensorCat k ω).carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).carrier) ≅ a) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (iu.hom ≫ R.two f ≫ iu.inv) (𝟙 v)) ≫ ju.hom =
            ju.hom ≫ R.two h ∧
          Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
  (jv : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
  (hjv : ∀ (f : vectRegular (VecG.finTensorCat k ω).mop ⟶
      vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
    Nonempty (f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
      ∃ h : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 u) (iv.hom ≫ R.two f ≫ iv.inv)) ≫ jv.hom =
            jv.hom ≫ R.two h ∧
          Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
  (β : R.one c ⟶ (TensorObj.tensor ue wq).obj (v, u))
  (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k)))
  (h : BicatCoslice.homMk (X := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 (R.pt (VecG.finTensorCat k ω)), R.one c))
        (bracketedCell hu ht hr β u) ≫
      BicatCoslice.homMk (Y := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (evBesideSelf wt uz (R.one P.evaluation)) (closedCell wt hl ε u) =
    𝟙 (⟨R.pt (VecG.finTensorCat k ω), u⟩ : BicatCoslice (R.pt (vect k))))

include adj iu iv hju hjv h

/-- **The halves as labels.** A zigzag of squares at the regular boundary which is the identity
gives labels `u₁` out of `c`, of simple class along the unit, and `u₂` into `c`, whose class along
a counit is one-dimensional at one line and zero at the others, which compose to its circle. -/
theorem exists_circle_labels (adj' : R.one P.evaluation ⊣ R.one c)
    {Q : FinBimodCat k (vect k) (vect k)} (cQ : Composite (vectRegular E) P.evaluation Q) :
    ∃ (i : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
      (u₁ : c ⟶ vectRegular E) (u₂ : vectRegular E ⟶ c)
      (τ : FinBimodCat.regular (vect k) ⟶ Q) (L : Q ⟶ FinBimodCat.regular (vect k)) (z : G),
      R.two u₁ = (β ≫ κ.hom.app (v, u)) ≫ i.hom ∧
      R.two u₂ ▷ R.one P.evaluation ≫ adj'.counit = i.inv ▷ R.one P.evaluation ≫ ε ∧
      adj.unit ≫ R.two u₁ ▷ R.one P.evaluation =
        (R.unit _).inv ≫ R.two τ ≫ (R.comp cQ).inv ∧
      Simple (τ.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (vect k).carrier)) ∧
      R.two u₂ ▷ R.one P.evaluation ≫ adj'.counit =
        (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom ∧
      finrank k ((show FGModuleCat.{0} k from
        L.toFunctor.obj ((unitTensor cQ).obj (single k ω z)))) = 1 ∧
      ∀ g : G, g ≠ z → finrank k ((show FGModuleCat.{0} k from
        L.toFunctor.obj ((unitTensor cQ).obj (single k ω g)))) = 0 := by
  obtain ⟨θ, i, Φu, Φv, hiff, hsurj, hu₁, hv₁, hmul, hpair, hθ⟩ :=
    exists_snake_translations R P hu ht hl hr κ iu iv ju hju jv hjv β ε h
  obtain ⟨a, z, -, τ, L, hτ, hL, ⟨eτ⟩, hone, hzero⟩ := exists_halves_of_regular_snake_eq_id R P cQ
    adj (snakeFrame hu ht (R.one c) (R.one P.evaluation) θ hl hr) i
    (Bicategory.whiskerRightIso (κ.app (v, u)) _)
    (fun φ ψ => whiskerRight_exchange_naturality R κ _ φ ψ) Φu Φv hiff hsurj hu₁ hv₁ hmul hpair
    β ε hθ
  let i' : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E) := (κ.app (v, u)).symm ≪≫ i
  obtain ⟨u₁, u₂, h₁, h₂⟩ :=
    exists_transposed_halves R P adj' (β ≫ κ.hom.app (v, u)) ε i'
  refine ⟨i', u₁, u₂, τ, L, a * z, h₁, h₂, ?_, ?_, h₂.trans ?_, (hone _).2 rfl, hzero⟩
  · rw [h₁]
    exact (congrArg (fun t => adj.unit ≫ t ▷ R.one P.evaluation) (by simp [i']; rfl)).trans hτ
  · have : (unitTensor cQ).IsEquivalence := isEquivalence_unitTensor cQ
    let line : P.evaluation.carrier := single k ω a
    have : Simple line := single_simple a
    have : Simple ((unitTensor cQ).obj line) := simple_obj (unitTensor cQ) line
    exact Simple.of_iso eτ
  · rw [hL]
    change i'.inv ▷ R.one P.evaluation ≫ ((κ.app (v, u)).inv ▷ R.one P.evaluation ≫
      i.hom ▷ R.one P.evaluation) ≫ (R.comp cQ).hom ≫ R.two L ≫ (R.unit _).hom = _
    rw [← Bicategory.comp_whiskerRight, ← Category.assoc, ← Bicategory.comp_whiskerRight]
    simp [i']

end FusionFieldTheory.Boundary
