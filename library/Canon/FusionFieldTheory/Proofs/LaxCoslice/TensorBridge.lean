import Canon.FusionFieldTheory.Proofs.Extension.TensorTriangle
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal

/-!
# Tensor products of triangles as tensor products of arrows

For a tensor product of objects `c` of `a` and `b`, the tensor product under the units of objects
`(a, f)` and `(b, g)` is `(c, f ⊗ g)`, and the tensor product of two triangles is the triangle of
the tensor product of their 1-morphisms with the interchange and the tensor product of their
cells.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.unitTensor`: the tensor product of the units.
* `FusionFieldTheory.UnderUnits.tensorIso`: the isomorphism.
* `FusionFieldTheory.UnderUnits.tensor_map_comp_tensorIso`: the tensor product of triangles.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The tensor product of the units is the unit. -/
def unitTensor : TensorObj hC (U oneLabel) (U oneLabel) (U oneLabel) :=
  ⟨U twoLabel, hU _, hU _, hU _⟩

/-- The image of an object is that of its 1-morphism. -/
theorem push_obj_mk {k k' : SegalGamma} (g : k ⟶ k') {x : LabelBicat hC k}
    {a : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (F : U k ⟶ x) :
    (push hU g).obj (⟨x, F⟩ : BicatCoslice (U k)) =
      ⟨a, (labelHom hC g (hU g) hx).obj F⟩ := by
  have key : ∀ (u : LabelBicat hC k') (ho : (labelMap hC g).obj (U k) = u),
      (BicatCoslice.map (labelMap hC g) ho).obj (⟨x, F⟩ : BicatCoslice (U k)) =
        ⟨a, (labelHom hC g ho hx).obj F⟩ := by
    rintro u rfl
    subst hx
    rfl
  exact key _ (hU g)

/-- The image of a triangle is that of its cell. -/
theorem push_map_mk {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    {F : U k ⟶ x} {G : U k ⟶ y} (θ : x ⟶ y) (c : F ≫ θ ⟶ G) :
    (push hU g).map (BicatCoslice.homMk (X := (⟨x, F⟩ : BicatCoslice (U k))) (Y := ⟨y, G⟩) θ c) =
      eqToHom (push_obj_mk hU g hx F) ≫
        BicatCoslice.homMk (X := (⟨a, _⟩ : BicatCoslice (U k'))) (Y := ⟨b, _⟩)
          ((labelHom hC g hx hy).obj θ)
          ((labelHomCompNat hC g (hU g) hx hy).inv.app (F, θ) ≫
            (labelHom hC g (hU g) hy).map c) ≫
        eqToHom (push_obj_mk hU g hy G).symm := by
  have key : ∀ (u : LabelBicat hC k') (ho : (labelMap hC g).obj (U k) = u)
      (p : (BicatCoslice.map (labelMap hC g) ho).obj (⟨x, F⟩ : BicatCoslice (U k)) =
        ⟨a, (labelHom hC g ho hx).obj F⟩)
      (q : (BicatCoslice.map (labelMap hC g) ho).obj (⟨y, G⟩ : BicatCoslice (U k)) =
        ⟨b, (labelHom hC g ho hy).obj G⟩),
      (BicatCoslice.map (labelMap hC g) ho).map
          (BicatCoslice.homMk (X := (⟨x, F⟩ : BicatCoslice (U k))) (Y := ⟨y, G⟩) θ c) =
        eqToHom p ≫
          BicatCoslice.homMk (X := (⟨a, _⟩ : BicatCoslice u)) (Y := ⟨b, _⟩)
            ((labelHom hC g hx hy).obj θ)
            ((labelHomCompNat hC g ho hx hy).inv.app (F, θ) ≫
              (labelHom hC g ho hy).map c) ≫
          eqToHom q.symm := by
    rintro u rfl p q
    subst hx hy
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rfl
  exact key _ (hU g) (push_obj_mk hU g hx F) (push_obj_mk hU g hy G)

/-- The image of a triangle, moved along invertible cells. -/
theorem push_map_mk_cellIso {k k' : SegalGamma} (g : k ⟶ k') {x y : LabelBicat hC k}
    {a b : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
    {F : U k ⟶ x} {G : U k ⟶ y} {Θ : x ⟶ y} {A : F ≫ Θ ⟶ G} {f : U k' ⟶ a} {f' : U k' ⟶ b}
    {θ : a ⟶ b} {α : f ≫ θ ⟶ f'} (κ : (labelHom hC g (hU g) hx).obj F ≅ f)
    (κ' : (labelHom hC g (hU g) hy).obj G ≅ f') (μ : (labelHom hC g hx hy).obj Θ ≅ θ)
    (h : (labelHomCompNat hC g (hU g) hx hy).inv.app (F, Θ) ≫
        (labelHom hC g (hU g) hy).map A = κ.hom ▷ _ ≫ f ◁ μ.hom ≫ α ≫ κ'.inv) :
    (BicatCoslice.cellIso κ.symm ≪≫ eqToIso (push_obj_mk hU g hx F).symm).hom ≫
        (push hU g).map
          (BicatCoslice.homMk (X := (⟨x, F⟩ : BicatCoslice (U k))) (Y := ⟨y, G⟩) Θ A) =
      BicatCoslice.homMk (X := (⟨a, f⟩ : BicatCoslice (U k'))) (Y := ⟨b, f'⟩) θ α ≫
        (BicatCoslice.cellIso κ'.symm ≪≫ eqToIso (push_obj_mk hU g hy G).symm).hom := by
  refine (congrArg ((BicatCoslice.cellIso κ.symm ≪≫ eqToIso _).hom ≫ ·)
    ((push_map_mk hU g hx hy Θ A).trans (congrArg (fun t ↦ eqToHom _ ≫
      BicatCoslice.homMk (X := (⟨a, _⟩ : BicatCoslice (U k'))) (Y := ⟨b, _⟩) _ t ≫ eqToHom _)
      h))).trans ?_
  simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← Category.assoc, BicatCoslice.cellIso_hom_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ _) (BicatCoslice.comp_cellIso_hom κ'.symm θ α).symm).trans
    (Category.assoc _ _ _))
  congr 1
  exact BicatCoslice.homMk_eq μ (by simp)

/-- The regrouping of a fold of cells with the interchange. -/
private theorem fold_cell {B : Type*} [Bicategory B] {o p r : B} {P Pf LF : o ⟶ p}
    {Q Qt LT : p ⟶ r} {N D T₀ T₁ T₂ T₃ : o ⟶ r} (x : P ≅ LF) (y : Q ≅ LT) (n : N ≅ LF ≫ LT)
    {tk : P ⟶ Pf} {tm : Q ⟶ Qt} {I' : P ≫ Q ⟶ T₀} {I : Pf ≫ Qt ⟶ T₁} {Tpc : T₀ ⟶ T₁}
    {Ta : T₁ ⟶ T₂} {Tk : T₂ ⟶ T₃} {pI : T₃ ⟶ D} {M : N ⟶ D}
    (ht : (x.hom ▷ Q ≫ LF ◁ y.hom ≫ n.inv) ≫ M = I' ≫ (Tpc ≫ Ta ≫ Tk) ≫ pI)
    (hn : (tk ▷ Q ≫ Pf ◁ tm) ≫ I = I' ≫ Tpc) :
    n.inv ≫ M = (x.inv ≫ tk) ▷ LT ≫ Pf ◁ (y.inv ≫ tm) ≫ (I ≫ Ta) ≫ Tk ≫ pI := by
  have e : I' ≫ (Tpc ≫ Ta ≫ Tk) ≫ pI = (tk ▷ Q ≫ Pf ◁ tm) ≫ I ≫ Ta ≫ Tk ≫ pI := by
    rw [← Category.assoc (tk ▷ Q ≫ Pf ◁ tm), hn]
    simp only [Category.assoc]
  rw [e, Category.assoc, Category.assoc] at ht
  rw [← cancel_epi (LF ◁ y.hom), ← cancel_epi (x.hom ▷ Q), ht]
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [Bicategory.whisker_exchange_assoc (x.inv), ← Bicategory.comp_whiskerRight_assoc x.hom,
    Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp,
    Bicategory.whisker_exchange_assoc tk, ← Bicategory.whiskerLeft_comp_assoc Pf y.hom,
    Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp]

/-- Naturality of a comparison, conjugated. -/
private theorem conj_naturality {P₁ P₂ M : Type*} [Category P₁] [Category P₂] [Category M]
    (T : P₁ ⥤ M) {G : P₂ ⥤ P₁} {H : P₂ ⥤ M} (τ : ∀ t, T.obj (G.obj t) ⟶ H.obj t)
    (hτ : ∀ {t t' : P₂} (φ : t ⟶ t'), T.map (G.map φ) ≫ τ t' = τ t ≫ H.map φ)
    {t t' : P₂} (φ : t ⟶ t') {A A' : P₁} {r : A ⟶ A'} (i : A ≅ G.obj t) (i' : A' ≅ G.obj t')
    {D D' : M} (j : D ≅ H.obj t) (j' : D' ≅ H.obj t') (R : D ⟶ D')
    (h : r ≫ i'.hom = i.hom ≫ G.map φ) (h' : j.hom ≫ H.map φ = R ≫ j'.hom) :
    T.map r ≫ T.map i'.hom ≫ τ t' ≫ j'.inv = (T.map i.hom ≫ τ t ≫ j.inv) ≫ R := by
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% hτ φ]
  simp only [Category.assoc]
  congr 2
  rw [Iso.eq_inv_comp, ← Category.assoc, h', Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {a b c a' b' c' : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
  (w' : TensorObj hC a' b' c') {f : U oneLabel ⟶ a} {g : U oneLabel ⟶ b}
  {f' : U oneLabel ⟶ a'} {g' : U oneLabel ⟶ b'}

/-- The tensor product of two objects, over a pair of components isomorphic to them. -/
def tensorIsoOfPair {F : U twoLabel ⟶ w.pair}
    (κ : (TensorObj.pairFun (unitTensor hU) w).obj F ≅ (f, g)) :
    (segalDiagram hU).tensorFunctor.obj
        ((⟨a, f⟩ : BicatCoslice (U oneLabel)), (⟨b, g⟩ : BicatCoslice (U oneLabel))) ≅
      (⟨c, (TensorObj.tensor (unitTensor hU) w).obj (f, g)⟩ : BicatCoslice (U oneLabel)) :=
  (segalDiagram hU).tensorFunctor.mapIso
      ((BicatCoslice.cellIso ((CategoryTheory.Prod.fst _ _).mapIso κ).symm ≪≫
          eqToIso (push_obj_mk hU fstLabel w.fst_eq F).symm).prod
        (BicatCoslice.cellIso ((CategoryTheory.Prod.snd _ _).mapIso κ).symm ≪≫
          eqToIso (push_obj_mk hU sndLabel w.snd_eq F).symm)) ≪≫
    (segalDiagram hU).pairIso.app ⟨w.pair, F⟩ ≪≫
    eqToIso (push_obj_mk hU gammaFold w.fold_eq F) ≪≫
    BicatCoslice.cellIso (((TensorObj.pairIso (unitTensor hU) w).app F).symm ≪≫
      (TensorObj.tensor (unitTensor hU) w).mapIso κ)

/-- The tensor product of two objects is the tensor product of their 1-morphisms. -/
def tensorIso (f : U oneLabel ⟶ a) (g : U oneLabel ⟶ b) :
    (segalDiagram hU).tensorFunctor.obj
        ((⟨a, f⟩ : BicatCoslice (U oneLabel)), (⟨b, g⟩ : BicatCoslice (U oneLabel))) ≅
      (⟨c, (TensorObj.tensor (unitTensor hU) w).obj (f, g)⟩ : BicatCoslice (U oneLabel)) :=
  tensorIsoOfPair hU w
    ((TensorObj.pairFun (unitTensor hU) w).asEquivalence.counitIso.app (f, g))

set_option maxHeartbeats 400000 in
/-- The tensor product of two triangles, at any objects over a pair with the given components. -/
theorem tensor_map_comp_tensorIsoOfPair {F : U twoLabel ⟶ w.pair} {F' : U twoLabel ⟶ w'.pair}
    {Θ : w.pair ⟶ w'.pair} (κ : (TensorObj.pairFun (unitTensor hU) w).obj F ≅ (f, g))
    (κ' : (TensorObj.pairFun (unitTensor hU) w').obj F' ≅ (f', g')) {θ₁ : a ⟶ a'} {θ₂ : b ⟶ b'}
    (μ : (TensorObj.pairFun w w').obj Θ ≅ (θ₁, θ₂)) (α₁ : f ≫ θ₁ ⟶ f') (α₂ : g ≫ θ₂ ⟶ g') :
    (segalDiagram hU).tensorFunctor.map
        (Prod.mkHom
          (BicatCoslice.homMk (X := (⟨a, f⟩ : BicatCoslice (U oneLabel))) (Y := ⟨a', f'⟩) θ₁ α₁)
          (BicatCoslice.homMk (X := (⟨b, g⟩ : BicatCoslice (U oneLabel))) (Y := ⟨b', g'⟩)
            θ₂ α₂)) ≫
        (tensorIsoOfPair hU w' κ').hom =
      (tensorIsoOfPair hU w κ).hom ≫
        BicatCoslice.homMk
          (X := (⟨c, (TensorObj.tensor (unitTensor hU) w).obj (f, g)⟩ :
            BicatCoslice (U oneLabel)))
          (Y := ⟨c', (TensorObj.tensor (unitTensor hU) w').obj (f', g')⟩)
          ((TensorObj.tensor w w').obj (θ₁, θ₂))
          ((TensorObj.interchangeApp (unitTensor hU) w w' f g θ₁ θ₂).hom ≫
            (TensorObj.tensor (unitTensor hU) w').map
              (Prod.mkHom α₁ α₂ : (f ≫ θ₁, g ≫ θ₂) ⟶ (f', g'))) := by
  let ue := unitTensor hU
  obtain ⟨A, hA⟩ := (TensorObj.isEquivalence_pairFun ue w').full.map_surjective
    (X := F ≫ Θ) (Y := F')
    ((Extension.splitComp ue w w' F Θ).hom ≫
      TensorObj.pairComp.map (Prod.mkHom κ.hom μ.hom) ≫ (Prod.mkHom α₁ α₂) ≫ κ'.inv)
  let ρ := BicatCoslice.homMk (X := (⟨w.pair, F⟩ : BicatCoslice (U twoLabel)))
    (Y := ⟨w'.pair, F'⟩) Θ A
  have hA₁ := congrArg Prod.fst hA
  have hA₂ := congrArg Prod.snd hA
  have h₁ := push_map_mk_cellIso hU fstLabel w.fst_eq w'.fst_eq
    ((CategoryTheory.Prod.fst _ _).mapIso κ) ((CategoryTheory.Prod.fst _ _).mapIso κ')
    ((CategoryTheory.Prod.fst _ _).mapIso μ) (A := A) (α := α₁) (by
      refine (congrArg (_ ≫ ·) hA₁).trans ?_
      exact (Iso.inv_hom_id_assoc ((labelHomCompNat hC fstLabel _ _ _).app (F, Θ)) _).trans
        (Category.assoc _ _ _))
  have h₂ := push_map_mk_cellIso hU sndLabel w.snd_eq w'.snd_eq
    ((CategoryTheory.Prod.snd _ _).mapIso κ) ((CategoryTheory.Prod.snd _ _).mapIso κ')
    ((CategoryTheory.Prod.snd _ _).mapIso μ) (A := A) (α := α₂) (by
      refine (congrArg (_ ≫ ·) hA₂).trans ?_
      exact (Iso.inv_hom_id_assoc ((labelHomCompNat hC sndLabel _ _ _).app (F, Θ)) _).trans
        (Category.assoc _ _ _))
  have h₃ := push_map_mk_cellIso hU gammaFold w.fold_eq w'.fold_eq
    (((TensorObj.pairIso ue w).app F).symm ≪≫ (TensorObj.tensor ue w).mapIso κ)
    (((TensorObj.pairIso ue w').app F').symm ≪≫ (TensorObj.tensor ue w').mapIso κ')
    (((TensorObj.pairIso w w').app Θ).symm ≪≫ (TensorObj.tensor w w').mapIso μ) (A := A)
    (α := (TensorObj.interchangeApp ue w w' f g θ₁ θ₂).hom ≫
      (TensorObj.tensor ue w').map (Prod.mkHom α₁ α₂ : (f ≫ θ₁, g ≫ θ₂) ⟶ (f', g'))) (by
      have ht := Extension.tensor_triangle ue w w' A
      rw [hA, Iso.inv_hom_id_assoc] at ht
      exact fold_cell _ _ _ ((ht.trans (congrArg (fun t ↦ _ ≫ t ≫ _)
        (((TensorObj.tensor ue w').map_comp _ _).trans
          (congrArg (_ ≫ ·) ((TensorObj.tensor ue w').map_comp _ _))))))
        ((TensorObj.interchange ue w w').hom.naturality
          (X := ((TensorObj.pairFun ue w).obj F, (TensorObj.pairFun w w').obj Θ))
          (Y := ((f, g), (θ₁, θ₂))) (Prod.mkHom κ.hom μ.hom)))
  let P := segalDiagram hU
  let R := BicatCoslice.homMk
    (X := (⟨c, (TensorObj.tensor ue w).obj (f, g)⟩ : BicatCoslice (U oneLabel)))
    (Y := ⟨c', (TensorObj.tensor ue w').obj (f', g')⟩) ((TensorObj.tensor w w').obj (θ₁, θ₂))
    ((TensorObj.interchangeApp ue w w' f g θ₁ θ₂).hom ≫
      (TensorObj.tensor ue w').map (Prod.mkHom α₁ α₂ : (f ≫ θ₁, g ≫ θ₂) ⟶ (f', g')))
  let κf := ((TensorObj.pairIso ue w).app F).symm ≪≫ (TensorObj.tensor ue w).mapIso κ
  let κf' := ((TensorObj.pairIso ue w').app F').symm ≪≫ (TensorObj.tensor ue w').mapIso κ'
  let J := BicatCoslice.cellIso κf.symm ≪≫ eqToIso (push_obj_mk hU gammaFold w.fold_eq F).symm
  let J' := BicatCoslice.cellIso κf'.symm ≪≫ eqToIso (push_obj_mk hU gammaFold w'.fold_eq F').symm
  let I := (BicatCoslice.cellIso ((CategoryTheory.Prod.fst _ _).mapIso κ).symm ≪≫
      eqToIso (push_obj_mk hU fstLabel w.fst_eq F).symm).prod
    (BicatCoslice.cellIso ((CategoryTheory.Prod.snd _ _).mapIso κ).symm ≪≫
      eqToIso (push_obj_mk hU sndLabel w.snd_eq F).symm)
  let I' := (BicatCoslice.cellIso ((CategoryTheory.Prod.fst _ _).mapIso κ').symm ≪≫
      eqToIso (push_obj_mk hU fstLabel w'.fst_eq F').symm).prod
    (BicatCoslice.cellIso ((CategoryTheory.Prod.snd _ _).mapIso κ').symm ≪≫
      eqToIso (push_obj_mk hU sndLabel w'.snd_eq F').symm)
  have e : (tensorIsoOfPair hU w κ).hom =
      P.tensorFunctor.map I.hom ≫ P.pairIso.hom.app ⟨w.pair, F⟩ ≫ J.inv := rfl
  have e' : (tensorIsoOfPair hU w' κ').hom =
      P.tensorFunctor.map I'.hom ≫ P.pairIso.hom.app ⟨w'.pair, F'⟩ ≫ J'.inv := rfl
  rw [e, e']
  exact conj_naturality P.tensorFunctor (G := SegalDiagram.pair (diagram hU))
    (H := gammaPr (diagram hU) gammaFold) (fun t ↦ P.pairIso.hom.app t)
    (fun φ ↦ P.pairIso.hom.naturality φ) ρ I I' J J' R (Prod.ext h₁.symm h₂.symm) h₃

/-- **The tensor product of triangles**: the tensor product of the arrows is the triangle of the
tensor product of the 1-morphisms, with the interchange and the tensor product of the cells. -/
theorem tensor_map_comp_tensorIso (f : U oneLabel ⟶ a) (g : U oneLabel ⟶ b)
    (f' : U oneLabel ⟶ a') (g' : U oneLabel ⟶ b') (θ₁ : a ⟶ a') (θ₂ : b ⟶ b')
    (α₁ : f ≫ θ₁ ⟶ f') (α₂ : g ≫ θ₂ ⟶ g') :
    (segalDiagram hU).tensorFunctor.map
        (Prod.mkHom
          (BicatCoslice.homMk (X := (⟨a, f⟩ : BicatCoslice (U oneLabel))) (Y := ⟨a', f'⟩) θ₁ α₁)
          (BicatCoslice.homMk (X := (⟨b, g⟩ : BicatCoslice (U oneLabel))) (Y := ⟨b', g'⟩)
            θ₂ α₂)) ≫
        (tensorIso hU w' f' g').hom =
      (tensorIso hU w f g).hom ≫
        BicatCoslice.homMk
          (X := (⟨c, (TensorObj.tensor (unitTensor hU) w).obj (f, g)⟩ :
            BicatCoslice (U oneLabel)))
          (Y := ⟨c', (TensorObj.tensor (unitTensor hU) w').obj (f', g')⟩)
          ((TensorObj.tensor w w').obj (θ₁, θ₂))
          ((TensorObj.interchangeApp (unitTensor hU) w w' f g θ₁ θ₂).hom ≫
            (TensorObj.tensor (unitTensor hU) w').map
              (Prod.mkHom α₁ α₂ : (f ≫ θ₁, g ≫ θ₂) ⟶ (f', g'))) :=
  tensor_map_comp_tensorIsoOfPair hU w w' _ _
    ((TensorObj.pairFun w w').asEquivalence.counitIso.app (θ₁, θ₂)) α₁ α₂

end FusionFieldTheory.UnderUnits
