/-
The circle of the squares at the regular boundary with its selection by loops.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedCircle
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedWitness
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne

/-!
# The selected circle at the regular boundary

In characteristic zero let squares at the regular boundaries of `Vec_G^ω` have zigzag the identity
and close every cap of non-zero value to the identity. Their circle is cut in two halves which are
labels, along a counit of the evaluation. Loops in the middle that compose as `G`, with different
classes for different elements, and are absorbed in images of the halves select an invertible
endomorphism `j` of the coevaluation and a cap which closes the circle and has non-zero value at
`j`.

## Main results

* `FusionFieldTheory.Boundary.exists_regularSelectedCircle`: **the selected circle.**
-/

open CategoryTheory MonoidalOpposite Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open CobordismLow.DimensionTwo.DualPart HigherCat
open FusionFieldTheory.Dualizable (HomTransfer TCReading)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe u₂

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2} {hT : IsSymmetricMonoidalComplete T}
  {k : Type} [Field k] [CharZero k] (R : TCReading k (LabelBicat hT oneLabel))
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
  (hzig : BicatCoslice.homMk (X := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 (R.pt (VecG.finTensorCat k ω)), R.one c))
        (bracketedCell hu ht hr β u) ≫
      BicatCoslice.homMk (Y := ⟨R.pt (VecG.finTensorCat k ω), u⟩)
        (evBesideSelf wt uz (R.one P.evaluation)) (closedCell wt hl ε u) =
    𝟙 (⟨R.pt (VecG.finTensorCat k ω), u⟩ : BicatCoslice (R.pt (vect k))))
  (hone : ∀ adjc : R.one c ⊣ R.one P.evaluation,
    (∀ f : regular (vect k) ⟶ regular (vect k),
      adjc.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from
          f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
      adjc.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε = 𝟙 _)

include adj iu iv hju hjv hzig hone

universe w₂ v₂ u₃

/-- **The selected circle.** The circle of the squares is cut by labels `u₁`, `u₂` along a counit
of the evaluation, and loops composing as `G` with different classes for different elements,
absorbed in images of `u₁`, `u₂`, fix a split non-zero transformation from an invertible `j` into
`u₁ ≫ u₂`; some cap closes the circle and has non-zero value at `j`, and only `j` has
transformations fixed by each loop among the endomorphisms with split transformations and value
at most one at the circle. -/
theorem exists_regularSelectedCircle :
    ∃ (adj' : R.one P.evaluation ⊣ R.one c)
      (i : (TensorObj.tensor ue wm).obj (u, v) ≅ R.one (vectRegular E))
      (u₁ : c ⟶ vectRegular E) (u₂ : vectRegular E ⟶ c),
      R.two u₁ = (β ≫ κ.hom.app (v, u)) ≫ i.hom ∧
      R.two u₂ ▷ R.one P.evaluation ≫ adj'.counit = i.inv ▷ R.one P.evaluation ≫ ε ∧
      ∀ {B₂ : Type u₃} [Bicategory.{w₂, v₂} B₂] {p : Fin 2 → B₂}
        (Φ : HomTransfer ![c, vectRegular E] p)
        {b : p 0 ⟶ p 1} {b' : p 1 ⟶ p 0} {s : G → (p 1 ⟶ p 1)}
        (eu : (Φ.equiv 0 1).functor.obj u₁ ≅ b) (eu' : (Φ.equiv 1 0).functor.obj u₂ ≅ b')
        (_ : ∀ g g', Nonempty (s g ≫ s g' ≅ s (g * g'))) (_ : Nonempty (s 1 ≅ 𝟙 (p 1)))
        (_ : ∀ g g', Nonempty (s g ≅ s g') → g = g')
        (φ : ∀ g, b ≫ s g ⟶ b) (ψ : ∀ g, b' ⟶ s g ≫ b'),
        (∀ g, IsIso (φ g)) → (∀ g, IsIso (ψ g)) →
        (∀ g g', (b ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ b') ≫
            (b ◁ ψ g' ≫ (Bicategory.associator _ _ _).inv ≫ φ g' ▷ b') =
          b ◁ ψ (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * g') ▷ b') →
        ∃ A : G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂),
          (∀ g, (Φ.equiv 0 0).functor.map (A g) =
            ((Φ.compIso (i := 0) (j := 1) (l := 0) u₁ u₂).inv ≫
              eu.hom ▷ (Φ.equiv 1 0).functor.obj u₂ ≫ b ◁ eu'.hom) ≫
              (b ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ b') ≫
                b ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u₂ ≫
                  (Φ.compIso (i := 0) (j := 1) (l := 0) u₁ u₂).hom) ∧
          ∃ (j j' : c ⟶ c) (σ : j ⟶ u₁ ≫ u₂) (adjc : R.one c ⊣ R.one P.evaluation)
            (f₀ : regular (vect k) ⟶ regular (vect k)),
            Nonempty (j ≫ j' ≅ 𝟙 c) ∧ Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ IsSplitMono σ ∧
            (∀ g, σ ≫ A g = σ) ∧
            adjc.unit ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε = 𝟙 _ ∧
            adjc.unit ≫ R.two j ▷ R.one P.evaluation ≫ adj'.counit =
              (R.unit (vect k)).inv ≫ R.two f₀ ≫ (R.unit (vect k)).hom ∧
            finrank k ((show FGModuleCat.{0} k from
              f₀.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0 ∧
            ∀ (l : c ⟶ c) (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation),
              (∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ) →
              (∀ f : regular (vect k) ⟶ regular (vect k),
                η ≫ R.two l ▷ R.one P.evaluation ≫ adj'.counit =
                    (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
                  finrank k ((show FGModuleCat.{0} k from
                    f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
              (∀ f : regular (vect k) ⟶ regular (vect k),
                η ≫ (β ≫ κ.hom.app (v, u)) ▷ R.one P.evaluation ≫ ε =
                    (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
                  finrank k ((show FGModuleCat.{0} k from
                    f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1) →
              (∀ g, ∃ τ : l ⟶ u₁ ≫ u₂, τ ≠ 0 ∧ τ ≫ A g = τ) → Nonempty (l ≅ j) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  have : IsSemisimple P.evaluation.carrier := ‹IsSemisimple (VecG.finTensorCat k ω).carrier›
  obtain ⟨N, -, ⟨adjN⟩, ⟨adjN'⟩⟩ :=
    Dualizable.exists_swap_adjunctions_toVect R hE hs P.evaluation hV.scalar
  let adj' : R.one P.evaluation ⊣ R.one c := Canon.BicatAdjunction.ofIsoRight adjN
    ((Bicategory.conjugateIsoEquiv adj adjN').symm (Iso.refl _))
  obtain ⟨Q, ⟨cQ⟩⟩ := FinBimodCat.exists_composite (vectRegular E) P.evaluation
  obtain ⟨i, u₁, u₂, τ, L, z, h₁, h₂, hτ, hsimple, hL, hz, hz'⟩ :=
    exists_circle_labels R P hu ht hl hr κ adj iu iv ju hju jv hjv β ε hzig adj' cQ
  refine ⟨adj', i, u₁, u₂, h₁, h₂, fun {_} _ {_} Φ {_ _ _} eu eu' hcomp hid hinj φ ψ _ _ hmul => ?_⟩
  let _ := Fintype.ofFinite G
  exact exists_selected_circle P R cQ Φ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hE hs hV.scalar
    adj adj' h₁ h₂ hone hτ hL z hz hz' eu eu' hcomp hid hinj φ ψ hmul

end FusionFieldTheory.Boundary
