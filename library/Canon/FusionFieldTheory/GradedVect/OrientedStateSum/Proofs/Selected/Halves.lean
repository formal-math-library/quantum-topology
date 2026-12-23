/-
The halves of the circle at the regular boundary with the selection by their loops.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.GradedVect
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedCircle
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedWitness
import Canon.Lemmas.FusionFieldTheory.Dualizable.LevelOne

/-!
# The halves of the circle and their selection

The circle of squares at the regular boundary of `Vec_G^ω` is cut along a counit of the evaluation
in two halves which are labels, with the classes of those of a zigzag. A selection by loops of the
halves is an invertible label `j` with a split transformation into the composite of the halves
which they fix, through which every transformation they fix factors, and a cap which closes the
circle and has non-zero value at `j`.

## Main results

* `FusionFieldTheory.Boundary.CircleHalves`: the halves with their classes.
* `FusionFieldTheory.Boundary.LoopSelection`: the selection by loops of the halves.
* `FusionFieldTheory.Boundary.exists_circleHalves`: **the halves exist.**
* `FusionFieldTheory.Boundary.CircleHalves.exists_loopSelection`: **loops select.**
-/

open CategoryTheory MonoidalOpposite Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open CobordismLow.DimensionTwo.DualPart HigherCat
open FusionFieldTheory.Dualizable (HomTransfer TCReading)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁]

section Data

variable (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  (R : TCReading k B₁) {c : FinBimodCat k (vect k) E} (adj : R.one c ⊣ R.one P.evaluation)
  {X : R.pt (vect k) ⟶ R.pt E} (φ : R.one c ⟶ X)
  (ε : X ≫ R.one P.evaluation ⟶ 𝟙 (R.pt (vect k)))

/-- The halves of the circle of `φ` and `ε`: labels of `φ` and, along a counit of the evaluation,
of `ε`, with the classes of the halves of a zigzag: simple along the unit, one line along the
counit. -/
structure CircleHalves where
  /-- The counit of the evaluation along which the second half is taken. -/
  adj' : R.one P.evaluation ⊣ R.one c
  /-- The middle of the circle is the regular boundary. -/
  iso : X ≅ R.one (vectRegular E)
  /-- The first half. -/
  left : c ⟶ vectRegular E
  /-- The second half. -/
  right : vectRegular E ⟶ c
  /-- The composite of the regular boundary and the evaluation. -/
  middle : FinBimodCat k (vect k) (vect k)
  /-- Its composition. -/
  composite : Composite (vectRegular E) P.evaluation middle
  /-- The class of the first half. -/
  unitClass : FinBimodCat.regular (vect k) ⟶ middle
  /-- The class of the second half. -/
  counitClass : middle ⟶ FinBimodCat.regular (vect k)
  /-- The line of the second half. -/
  line : G
  two_left : R.two left = φ ≫ iso.hom
  two_right : R.two right ▷ R.one P.evaluation ≫ adj'.counit =
    iso.inv ▷ R.one P.evaluation ≫ ε
  unit_left : adj.unit ≫ R.two left ▷ R.one P.evaluation =
    (R.unit _).inv ≫ R.two unitClass ≫ (R.comp composite).inv
  simple_unitClass :
    Simple (unitClass.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (vect k).carrier))
  counit_right : R.two right ▷ R.one P.evaluation ≫ adj'.counit =
    (R.comp composite).hom ≫ R.two counitClass ≫ (R.unit _).hom
  finrank_line : finrank k ((show FGModuleCat.{0} k from
    counitClass.toFunctor.obj ((unitTensor composite).obj (single k ω line)))) = 1
  finrank_ne : ∀ g : G, g ≠ line → finrank k ((show FGModuleCat.{0} k from
    counitClass.toFunctor.obj ((unitTensor composite).obj (single k ω g)))) = 0

variable {P R adj φ ε}

/-- A selection by the loops `A` of the halves: an invertible `j`, a split `σ` into the composite
of the halves fixed by the loops, through which all that they fix factors, and a cap which closes
the circle and has non-zero value at `j`. The loops moreover span the endomorphisms of the
composite of the halves. -/
structure LoopSelection (h : CircleHalves P R adj φ ε)
    (A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)) where
  /-- The selected label. -/
  label : c ⟶ c
  /-- Its inverse. -/
  labelInv : c ⟶ c
  /-- The fixed transformation. -/
  σ : label ⟶ h.left ≫ h.right
  /-- The cap. -/
  cap : R.one c ⊣ R.one P.evaluation
  /-- The value of the cap at the selected label. -/
  value : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k)
  label_comp_inv : Nonempty (label ≫ labelInv ≅ 𝟙 c)
  inv_comp_label : Nonempty (labelInv ≫ label ≅ 𝟙 c)
  σ_ne_zero : σ ≠ 0
  isSplitMono_σ : IsSplitMono σ
  loop_mul : ∀ g g', A g ≫ A g' = A (g * g')
  loop_span : ∀ χ : h.left ≫ h.right ⟶ h.left ≫ h.right, χ ∈ Submodule.span k (Set.range A)
  σ_loop : ∀ g, σ ≫ A g = σ
  exists_factor : ∀ (i : c ⟶ c) (τ : i ⟶ h.left ≫ h.right), (∀ g, τ ≫ A g = τ) →
    ∃ ρ : i ⟶ label, ρ ≫ σ = τ
  cap_closes : cap.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _
  cap_label : cap.unit ≫ R.two label ▷ R.one P.evaluation ≫ h.adj'.counit =
    (R.unit (vect k)).inv ≫ R.two value ≫ (R.unit (vect k)).hom
  finrank_value : finrank k ((show FGModuleCat.{0} k from
    value.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0

variable [CharZero k]

/-- **Uniqueness of the selection.** An endomorphism of `c` whose non-zero transformations split,
with non-zero value at some cell whose value at the circle is at most one, is the selected label if
each loop fixes a non-zero transformation from it into the composite of the halves. -/
theorem LoopSelection.nonempty_iso_of_fixed {h : CircleHalves P R adj φ ε}
    {A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right)} (S : LoopSelection h A) (l : c ⟶ c)
    (η : 𝟙 (R.pt (vect k)) ⟶ R.one c ≫ R.one P.evaluation)
    (hsplit : ∀ {Y : c ⟶ c} (τ : l ⟶ Y), τ ≠ 0 → IsSplitMono τ)
    (hne : ∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
      η ≫ R.two l ▷ R.one P.evaluation ≫ h.adj'.counit =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from
          f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0)
    (hle : ∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
      η ≫ φ ▷ R.one P.evaluation ≫ ε =
          (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
        finrank k ((show FGModuleCat.{0} k from
          f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≤ 1)
    (hfix : ∀ g, ∃ τ : l ⟶ h.left ≫ h.right, τ ≠ 0 ∧ τ ≫ A g = τ) :
    Nonempty (l ≅ S.label) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  exact nonempty_iso_of_fixed_separately R P
    (Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable))
    (Dualizable.exists_eq_smul_id_product P hV.scalar
      (Dualizable.exists_eq_smul_id_mop hV.scalar))
    hV.scalar adj h.adj' h.two_left h.two_right S.label_comp_inv S.inv_comp_label S.exists_factor
    hsplit hne hle hfix

/-- **Loops select.** Loops in the middle composing as `G`, with different classes for different
elements, absorbed in images of the halves, have actions on the composite of the halves with a
selection, if every cap of non-zero value at the circle closes it. -/
theorem CircleHalves.exists_loopSelection (h : CircleHalves P R adj φ ε)
    (hone : ∀ adjc : R.one c ⊣ R.one P.evaluation,
      (∀ f : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k),
        adjc.unit ≫ φ ▷ R.one P.evaluation ≫ ε =
            (R.unit (vect k)).inv ≫ R.two f ≫ (R.unit (vect k)).hom →
          finrank k ((show FGModuleCat.{0} k from
            f.toFunctor.obj (MonoidalCategoryStruct.tensorUnit (FGModuleCat.{0} k)))) ≠ 0) →
        adjc.unit ≫ φ ▷ R.one P.evaluation ≫ ε = 𝟙 _)
    {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] {p : Fin 2 → B₂}
    (Φ : HomTransfer ![c, vectRegular E] p) {b : p 0 ⟶ p 1} {b' : p 1 ⟶ p 0}
    {s : G → (p 1 ⟶ p 1)} (eu : (Φ.equiv 0 1).functor.obj h.left ≅ b)
    (eu' : (Φ.equiv 1 0).functor.obj h.right ≅ b')
    (hcomp : ∀ g g', Nonempty (s g ≫ s g' ≅ s (g * g'))) (hid : Nonempty (s 1 ≅ 𝟙 (p 1)))
    (hinj : ∀ g g', Nonempty (s g ≅ s g') → g = g')
    (a : ∀ g, b ≫ s g ⟶ b) (a' : ∀ g, b' ⟶ s g ≫ b') [∀ g, IsIso (a g)] [∀ g, IsIso (a' g)]
    (hmul : ∀ g g', (b ◁ a' g ≫ (Bicategory.associator _ _ _).inv ≫ a g ▷ b') ≫
        (b ◁ a' g' ≫ (Bicategory.associator _ _ _).inv ≫ a g' ▷ b') =
      b ◁ a' (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ a (g * g') ▷ b') :
    ∃ A : G → (h.left ≫ h.right ⟶ h.left ≫ h.right),
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) h.left h.right).inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj h.right ≫ b ◁ eu'.hom) ≫
          (b ◁ a' g ≫ (Bicategory.associator _ _ _).inv ≫ a g ▷ b') ≫
            b ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj h.right ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) h.left h.right).hom) ∧
      Nonempty (LoopSelection h A) := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have hE : IsSeparable k E.carrier :=
    Separable.isSeparable_product P hV.separable (FinTensorCat.isSeparable_mop _ hV.separable)
  have hs := Dualizable.exists_eq_smul_id_product P hV.scalar
    (Dualizable.exists_eq_smul_id_mop hV.scalar)
  have := h.simple_unitClass
  let _ := Fintype.ofFinite G
  obtain ⟨A, hA, hspan, j, j', σ, hj, hj', hσ, hfix, hfac⟩ :=
    exists_selected_pair_loops P R h.composite Φ
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hE hs hV.scalar adj h.adj' h.unit_left h.counit_right
    h.line h.finrank_line h.finrank_ne eu eu' hcomp hid hinj a a' hmul
  obtain ⟨adjc, f₀, hclose, hval, hne⟩ := exists_selected_adjunction R P hE hs hV.scalar adj h.adj'
    h.two_left h.two_right hone hj hj' hσ
  let C := (Φ.compIso (i := 0) (j := 1) (l := 0) h.left h.right).symm ≪≫
    Bicategory.whiskerRightIso eu ((Φ.equiv 1 0).functor.obj h.right) ≪≫
      Bicategory.whiskerLeftIso b eu'
  let M : G → (b ≫ b' ⟶ b ≫ b') := fun g =>
    b ◁ a' g ≫ (Bicategory.associator _ _ _).inv ≫ a g ▷ b'
  have hA' : ∀ g, (Φ.equiv 0 0).functor.map (A g) = C.hom ≫ M g ≫ C.inv := fun g =>
    (hA g).trans (by
      simp only [C, M, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Category.assoc]
      rfl)
  refine ⟨A, hA, ⟨⟨j, j', σ, adjc, f₀, hj, hj', hσ,
    isSplitMono_of_ne_zero R P hE hs hV.scalar adj hj hj' hσ,
    fun g g' => (Φ.equiv 0 0).functor.map_injective (((Φ.equiv 0 0).functor.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (hA' g) (hA' g')).trans (Eq.trans ?_ (hA' (g * g')).symm))),
    fun χ => Submodule.mem_span_range_iff_exists_fun k |>.2 ((hspan χ).imp fun _ h => h.symm),
    hfix, hfac,
    hclose, hval, hne⟩⟩⟩
  show (C.hom ≫ M g ≫ C.inv) ≫ C.hom ≫ M g' ≫ C.inv = C.hom ≫ M (g * g') ≫ C.inv
  rw [show M (g * g') = M g ≫ M g' from (hmul g g').symm]
  simp only [Category.assoc, C.inv_hom_id_assoc]

end Data

section Existence

variable [CharZero k] {T : SegalGamma ⥤ NUpleSimplicialSpace.{u₂} 2}
  {hT : IsSymmetricMonoidalComplete T} (R : TCReading k (LabelBicat hT oneLabel))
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

include iu iv hju hjv hzig

/-- **The halves exist.** A zigzag of squares at the regular boundary which is the identity cuts
its circle in halves with the classes of a selection. -/
theorem exists_circleHalves :
    Nonempty (CircleHalves P R adj (β ≫ κ.hom.app (v, u)) ε) := by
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
  exact ⟨⟨adj', i, u₁, u₂, Q, cQ, τ, L, z, h₁, h₂, hτ, hsimple, hL, hz, hz'⟩⟩

end Existence

end FusionFieldTheory.Boundary
