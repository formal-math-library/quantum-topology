/-
The value of an elbow at a boundary over three labels as the side of an exchange.
-/
import Canon.FusionFieldTheory.Proofs.Extension.ExchangeUniversal
import Canon.FusionFieldTheory.Proofs.Extension.ClosingCells
import Canon.FusionFieldTheory.Proofs.Extension.RowValue

/-!
# The value of an elbow at a boundary over three labels

A boundary over three labels has two images over two labels, the first two objects folded beside
the last and the first beside the last two folded.  At them the value of an elbow beside a strand
on the second image is the side of an exchange, moved along the reading of the first two objects.
So it is universal when the value of the elbow is the evaluation of an exact pairing, and closing
by it keeps two different arrows when the elbow is an evaluation beside an invertible strand.

## Main results

* `FusionFieldTheory.Extension.boundary_bracketing`, `boundary_bracketing_of_iso`: the two readings
  of the boundary.
* `FusionFieldTheory.Extension.lastReading_eq`: the last two components over the last pair.
* `FusionFieldTheory.Extension.elbowValue_eq_exchangeSideValue`: the value of the elbow.
* `FusionFieldTheory.Extension.bijective_elbowValue`: it is universal.
* `FusionFieldTheory.Extension.hasTwoCells_bendValue_elbowValue_iff`: **closing by the elbow**.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory
open FusionFieldTheory.UnderUnits (unitTensor tensorIso)

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

section Reading

variable {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel} (v : TensorObj hC a b c)
  (w : TensorObj hC a' b' c') (w' : TensorObj hC a'' b'' c'') {H : v.pair ⟶ w.pair}
  {n : w.pair ⟶ w'.pair} {N : v.pair ⟶ w'.pair} {FT : c ⟶ c'} {fo : c ⟶ c''}
  (ρH : (labelHom hC gammaFold v.fold_eq w.fold_eq).obj H ≅ FT)
  (ρN : (labelHom hC gammaFold v.fold_eq w'.fold_eq).obj N ≅ fo)

/-- Cancelling the reading of a boundary around a cell after it. -/
private theorem reading_regroup {B : Type*} [Bicategory B] {o x y : B} {F₀ F₁ F₂ : o ⟶ x}
    {u g : x ⟶ y} {M N' D : o ⟶ y} (p : F₀ ≅ F₁) (ρ : F₁ ≅ F₂) (π : u ⟶ g) (c : F₁ ≫ g ⟶ M)
    (m : M ⟶ N') (r : N' ⟶ D) :
    (p ≪≫ ρ).hom ▷ u ≫ F₂ ◁ π ≫ ρ.inv ▷ g ≫ (c ≫ m) ≫ r =
      ((p.hom ▷ u ≫ F₁ ◁ π ≫ c) ≫ m) ≫ r := by
  rw [Iso.trans_hom, Bicategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc ρ.hom,
    Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp]

/-- The fold of a cell over two labels, read at boundaries on the folds. -/
def foldReading (B : H ≫ n ⟶ N) :
    FT ≫ (labelHom hC gammaFold w.fold_eq w'.fold_eq).obj n ⟶ fo :=
  ρH.inv ▷ _ ≫ ((labelHomCompNat hC gammaFold v.fold_eq w.fold_eq w'.fold_eq).inv.app (H, n) ≫
    (labelHom hC gammaFold v.fold_eq w'.fold_eq).map B) ≫ ρN.hom

/-- The fold of a cell over two labels at boundaries, through the tensor product of its
components. -/
theorem fold_reading (B : H ≫ n ⟶ N) :
    ((TensorObj.pairIso v w).app H ≪≫ ρH).hom ▷
          (TensorObj.tensor w w').obj ((TensorObj.pairFun w w').obj n) ≫
        FT ◁ ((TensorObj.pairIso w w').app n).hom ≫ foldReading v w w' ρH ρN B =
      (TensorObj.interchange v w w').hom.app
          ((TensorObj.pairFun v w).obj H, (TensorObj.pairFun w w').obj n) ≫
        (TensorObj.tensor v w').map ((splitComp v w w' H n).inv ≫
          (TensorObj.pairFun v w').map B) ≫
        (TensorObj.pairIso v w').hom.app N ≫ ρN.hom := by
  rw [foldReading]
  refine (reading_regroup ((TensorObj.pairIso v w).app H) ρH _ _ _ _).trans ?_
  refine Eq.trans ((congrArg (· ≫ ρN.hom) (tensor_triangle v w w' B))) ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end Reading

section Bracketing

/-- A pair of isomorphisms followed by one in the second variable. -/
private theorem prod_hom_comp {A B : Type*} [Category A] [Category B] {a a' : A} {b b' b'' : B}
    (i : a ≅ a') (j : b ≅ b') (j' : b' ≅ b'') :
    (i.prod (j ≪≫ j')).hom = Prod.mkHom i.hom j.hom ≫ ((Iso.refl a').prod j').hom :=
  Prod.ext (Category.comp_id _).symm rfl

/-- A composite of readings, regrouped. -/
private theorem reading_hom {D : Type*} [Category D] {A B B' P M M' : D} (c : A ≅ B) {c' : B' ≅ B}
    {j : B ≅ M} {t : M ≅ M'} {p : B' ≅ P} {m : P ⟶ M} {k : P ≅ M'}
    (hi : j.hom = c'.inv ≫ p.hom ≫ m) (hk : k.hom = m ≫ t.hom) :
    (c ≪≫ j ≪≫ t).hom = ((c ≪≫ c'.symm) ≪≫ p ≪≫ k).hom := by
  simp [hi, hk]

variable {a b c d d' t a' b' c' e₁ e₂ t' : LabelBicat hC oneLabel} {zu : TripleObj hC a b c}
  {zt : TripleObj hC a' b' c'} {lu : TensorObj hC a b d} {olu : TensorObj hC d c t}
  {ru : TensorObj hC b c d'} {oru : TensorObj hC a d' t} {l : TensorObj hC a' b' e₁}
  {ol : TensorObj hC e₁ c' t'} {r : TensorObj hC b' c' e₂} {or' : TensorObj hC a' e₂ t'}
  (hu : TripleObj.Bracketing zu lu olu ru oru) (ht : TripleObj.Bracketing zt l ol r or')
  (F : zu.triple ⟶ zt.triple) {FT : t ⟶ t'}
  (ρ : (labelHom hC foldThree (TripleObj.obj_foldThree hu) (TripleObj.obj_foldThree ht)).obj F ≅ FT)

/-- The image of a boundary over three labels, the first two folded. -/
abbrev headImage : olu.pair ⟶ ol.pair :=
  (labelHom hC foldHead hu.outerLeft ht.outerLeft).obj F

/-- The image of a boundary over three labels, the last two folded. -/
abbrev lastImage : oru.pair ⟶ or'.pair :=
  (labelHom hC foldLast hu.outerRight ht.outerRight).obj F

/-- The fold of the first image. -/
abbrev headFoldIso :
    (labelHom hC gammaFold olu.fold_eq ol.fold_eq).obj (headImage hu ht F) ≅ FT :=
  (labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft
    ht.outerLeft olu.fold_eq ol.fold_eq (TripleObj.obj_foldThree hu)
    (TripleObj.obj_foldThree ht)).app F ≪≫ ρ

/-- The fold of the second image. -/
abbrev lastFoldIso :
    (labelHom hC gammaFold oru.fold_eq or'.fold_eq).obj (lastImage hu ht F) ≅ FT :=
  (labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) hu.outerRight
    ht.outerRight oru.fold_eq or'.fold_eq (TripleObj.obj_foldThree hu)
    (TripleObj.obj_foldThree ht)).app F ≪≫ ρ

/-- The first component, on the first object. -/
abbrev headPart : a ⟶ a' := ((TensorObj.pairFun oru or').obj (lastImage hu ht F)).1

/-- The middle component. -/
abbrev midPart : b ⟶ b' := (labelHom hC midLabel zu.mid_eq zt.mid_eq).obj F

/-- The last component, on the last object. -/
abbrev lastPart : c ⟶ c' := ((TensorObj.pairFun olu ol).obj (headImage hu ht F)).2

/-- The first two components read as the tensor product of the first and the middle one. -/
abbrev headReading : ((TensorObj.pairFun olu ol).obj (headImage hu ht F)).1 ≅
    (TensorObj.tensor lu l).obj (headPart hu ht F, midPart F) :=
  (labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide +revert))
      hu.outerLeft ht.outerLeft olu.fst_eq ol.fst_eq (TripleObj.obj_headFold hu)
      (TripleObj.obj_headFold ht)).app F ≪≫
    (TensorObj.labelIso lu l (g := headPair) (g₀ := headLabel) (g₁ := midLabel)
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq
      zt.mid_eq (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).symm.app F ≪≫
    (TensorObj.tensor lu l).mapIso (((labelHomComp hC (h := headLabel)
      (SegalGamma.hom_ext (by decide +revert)) hu.outerRight ht.outerRight oru.fst_eq or'.fst_eq
      zu.head_eq zt.head_eq).app F).symm.prod (Iso.refl _))

/-- The last two components read as the tensor product of the middle and the last one. -/
abbrev lastReading : ((TensorObj.pairFun oru or').obj (lastImage hu ht F)).2 ≅
    (TensorObj.tensor ru r).obj (midPart F, lastPart hu ht F) :=
  (labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide +revert))
      hu.outerRight ht.outerRight oru.snd_eq or'.snd_eq (TripleObj.obj_lastFold hu)
      (TripleObj.obj_lastFold ht)).app F ≪≫
    (TensorObj.labelIso ru r (g := lastPair) (g₀ := midLabel) (g₁ := lastLabel)
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) hu.right ht.right zu.mid_eq zt.mid_eq zu.last_eq
      zt.last_eq (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).symm.app F ≪≫
    (TensorObj.tensor ru r).mapIso ((Iso.refl _).prod ((labelHomComp hC (h := lastLabel)
      (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft olu.snd_eq ol.snd_eq
      zu.last_eq zt.last_eq).app F).symm)

/-- The two bracketings of the boundary differ by the associator. -/
theorem boundary_bracketing :
    ((TensorObj.pairIso olu ol).app (headImage hu ht F) ≪≫ headFoldIso hu ht F ρ).inv ≫
        (TensorObj.tensor olu ol).map (Prod.mkHom (headReading hu ht F).hom (𝟙 _)) =
      ((TensorObj.pairIso oru or').app (lastImage hu ht F) ≪≫ lastFoldIso hu ht F ρ).inv ≫
        (TensorObj.tensor oru or').map (Prod.mkHom (𝟙 _) (lastReading hu ht F).hom) ≫
          (TripleObj.assocIso hu ht).inv.app
            (headPart hu ht F, (midPart F, lastPart hu ht F)) := by
  let c₀ := (labelHomComp hC (h := headLabel) (SegalGamma.hom_ext (by decide +revert))
    hu.outerRight ht.outerRight oru.fst_eq or'.fst_eq zu.head_eq zt.head_eq).app F
  let c₂ := (labelHomComp hC (h := lastLabel) (SegalGamma.hom_ext (by decide +revert))
    hu.outerLeft ht.outerLeft olu.snd_eq ol.snd_eq zu.last_eq zt.last_eq).app F
  have h := leftReading_eq hu ht F c₀.inv (𝟙 (midPart F)) c₂.inv
  rw [labelIso_inv_app olu ol, labelIso_inv_app oru or'] at h
  simp only [Category.assoc, Iso.trans_inv, Iso.app_inv] at h ⊢
  refine congrArg (ρ.inv ≫ ·) (Eq.trans ?_ (h.trans ?_))
  · refine congrArg (_ ≫ _ ≫ ·) (Eq.trans ?_ ((TensorObj.tensor olu ol).map_comp _ _))
    exact congrArg (TensorObj.tensor olu ol).map (Prod.ext rfl c₂.hom_inv_id.symm)
  · refine congrArg (_ ≫ _ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    refine ((TensorObj.tensor oru or').map_comp _ _).symm.trans ?_
    exact congrArg (TensorObj.tensor oru or').map (Prod.ext c₀.hom_inv_id rfl)

/-- The fold of the last two components is the fold of the image over the last pair. -/
abbrev lastPairFold : ((TensorObj.pairFun oru or').obj (lastImage hu ht F)).2 ≅
    (labelHom hC gammaFold ru.fold_eq r.fold_eq).obj
      ((labelHom hC lastPair hu.right ht.right).obj F) :=
  (labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide +revert))
      hu.outerRight ht.outerRight oru.snd_eq or'.snd_eq (TripleObj.obj_lastFold hu)
      (TripleObj.obj_lastFold ht)).app F ≪≫
    ((labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1]) (SegalGamma.hom_ext (by decide +revert))
      hu.right ht.right ru.fold_eq r.fold_eq (TripleObj.obj_lastFold hu)
      (TripleObj.obj_lastFold ht)).app F).symm

/-- The components of the image over the last pair. -/
abbrev lastPairParts :
    (TensorObj.pairFun ru r).obj ((labelHom hC lastPair hu.right ht.right).obj F) ≅
    (midPart F, lastPart hu ht F) :=
  ((labelHomComp hC (h := midLabel) (SegalGamma.hom_ext (by decide +revert)) hu.right ht.right
      ru.fst_eq r.fst_eq zu.mid_eq zt.mid_eq).app F).prod
    ((labelHomComp hC (h := lastLabel) (SegalGamma.hom_ext (by decide +revert)) hu.right ht.right
        ru.snd_eq r.snd_eq zu.last_eq zt.last_eq).app F ≪≫
      ((labelHomComp hC (h := lastLabel) (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft
        ht.outerLeft olu.snd_eq ol.snd_eq zu.last_eq zt.last_eq).app F).symm)

/-- The reading of the last two components through the image over the last pair. -/
theorem lastReading_eq : lastReading hu ht F = lastPairFold hu ht F ≪≫
    ((TensorObj.pairIso ru r).app _).symm ≪≫
      (TensorObj.tensor ru r).mapIso (lastPairParts hu ht F) := by
  refine Iso.ext (reading_hom _ (labelIso_inv_app ru r _ _ _ hu.right ht.right _ _ _ _ _ _ F)
    (Eq.trans ?_ ((TensorObj.tensor ru r).map_comp _ _)))
  exact congrArg (TensorObj.tensor ru r).map (prod_hom_comp _ _ _)

end Bracketing

section Exchange

/-- Replacing the reading of a boundary around a cell after it. -/
private theorem exchange_regroup {B : Type*} [Bicategory B] {e T o : B} {F₀ F₁ F₂ F₃ FT : e ⟶ T}
    {R : T ⟶ o} {D I₁' I₂' D' : e ⟶ o} (bG : F₀ ≅ FT) (bH : F₂ ≅ FT) {h : F₀ ⟶ F₁}
    {k : F₂ ⟶ F₃} {k' : F₃ ⟶ F₂} (hk : k ≫ k' = 𝟙 F₂) (a : F₁ ≅ F₃)
    (hb : bG.inv ≫ h = bH.inv ≫ k ≫ a.inv) {Z : FT ≫ R ⟶ D} {I₂ : F₂ ≫ R ⟶ I₂'}
    {Q : I₂' ⟶ D} (hZ : bH.hom ▷ R ≫ Z = I₂ ≫ Q) {I₁ : F₃ ≫ R ⟶ I₁'} {K : I₁' ⟶ I₂'}
    (hI : k' ▷ R ≫ I₂ = I₁ ≫ K) {M : I₁' ⟶ D'} {S : D' ⟶ D} (hM : K ≫ Q = M ≫ S)
    {S' : F₀ ≫ R ⟶ F₁ ≫ R} (hS : S' = h ▷ R ≫ F₁ ◁ 𝟙 R) :
    bG.hom ▷ R ≫ Z = S' ≫ a.hom ▷ R ≫ (I₁ ≫ M) ≫ S := by
  have hG : bG.hom = h ≫ a.hom ≫ k' ≫ bH.hom := by
    rw [Iso.inv_comp_eq] at hb
    simp [hb, reassoc_of% hk]
  subst hS
  simp only [hG, Bicategory.whiskerLeft_id, Category.comp_id, Bicategory.comp_whiskerRight,
    Category.assoc]
  rw [← hM, ← reassoc_of% hI, ← hZ]

/-- Two steps along images of a functor, replaced by two others. -/
private theorem map_regroup {A B : Type*} [Category A] [Category B] (T : A ⥤ B) {a b b' c : A}
    {k : a ⟶ b} {m : b ⟶ c} {m' : a ⟶ b'} {e : b' ⟶ c} (h : k ≫ m = m' ≫ e) {d d' : B}
    (p : T.obj c ⟶ d) (r : d ⟶ d') :
    T.map k ≫ T.map m ≫ p ≫ r = T.map m' ≫ T.map e ≫ p ≫ r := by
  rw [← T.map_comp_assoc, h, T.map_comp_assoc]

/-- A morphism of pairs after one in the second variable, its end moved along an isomorphism. -/
private theorem prod_regroup {A B : Type*} [Category A] [Category B] {b : B} {p q : A × B}
    {u : B} (f : p ⟶ q) (l : b ⟶ p.2) (i : q.2 ≅ u) :
    Prod.mkHom (𝟙 p.1) l ≫ f =
      Prod.mkHom f.1 (l ≫ f.2 ≫ i.hom) ≫ ((Iso.refl q.1).prod i.symm).hom :=
  Prod.ext (by simp) (by simp)

/-- A reading of an image moved along an isomorphism. -/
private theorem moved_reading {W A B D : Type*} [Category W] [Category A] [Category B] [Category D]
    {Φ : W ⥤ A × B} {T : A × B ⥤ D} {Ψ : W ⥤ D} (p : Φ ⋙ T ≅ Ψ) {G' G : W} (ε : G' ≅ G) {X : D}
    (r : Ψ.obj G ≅ X) {k : A} (κ : (Φ.obj G).1 ≅ k) :
    (p.app G' ≪≫ (Ψ.mapIso ε ≪≫ r)).inv ≫
        T.map (Prod.mkHom ((Φ.map ε.hom).1 ≫ κ.hom) (𝟙 _)) =
      (p.app G ≪≫ r).inv ≫ T.map (Prod.mkHom κ.hom (𝟙 _)) ≫
        T.map (Prod.mkHom (𝟙 k) (Φ.map ε.inv).2) := by
  have hn : Ψ.map ε.inv ≫ p.inv.app G' = p.inv.app G ≫ T.map (Φ.map ε.inv) := p.inv.naturality ε.inv
  have h₁ : (Φ.map ε.inv).1 ≫ (Φ.map ε.hom).1 = 𝟙 (Φ.obj G).1 :=
    (congrArg Prod.fst (Φ.mapIso ε).inv_hom_id :)
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc]
  rw [reassoc_of% hn, ← T.map_comp, ← T.map_comp]
  refine congrArg (fun m ↦ r.inv ≫ p.inv.app G ≫ T.map m) (Prod.ext ?_ ?_) <;>
    simp [reassoc_of% h₁]

/-- Two morphisms in the second variable. -/
private theorem map_snd_comp {A B D : Type*} [Category A] [Category B] [Category D]
    (T : A × B ⥤ D) (x : A) {u v w : B} (f : u ⟶ v) (g : v ⟶ w) :
    T.map (Prod.mkHom (𝟙 x) f) ≫ T.map (Prod.mkHom (𝟙 x) g) = T.map (Prod.mkHom (𝟙 x) (f ≫ g)) := by
  rw [← T.map_comp]
  exact congrArg T.map (Prod.ext (Category.id_comp _) rfl)

/-- A reading followed by a move of the last object. -/
private theorem move_last {D : Type*} [Category D] {X A₁ A₂ A₂' B₀ B B' : D} {p : X ⟶ A₁}
    {m m' : A₂ ⟶ A₂'} {k : A₁ ⟶ A₂} {q : X ⟶ B₀} {u : B₀ ⟶ B} {u' : B₀ ⟶ B'} {v : B ⟶ B'}
    {a : B ⟶ A₂} {a' : B' ⟶ A₂'} (hb : p ≫ k = q ≫ u ≫ a) (h : v ≫ a' = a ≫ m')
    (hm : m = m') (hu : u ≫ v = u') : p ≫ k ≫ m = q ≫ u' ≫ a' := by
  subst hm hu
  rw [reassoc_of% hb, Category.assoc, h]

/-- An isomorphism in the second variable, then its inverse. -/
private theorem map_snd_hom_inv {A B D : Type*} [Category A] [Category B] [Category D]
    (T : A × B ⥤ D) (x : A) {u v : B} (i : u ≅ v) :
    T.map (Prod.mkHom (𝟙 x) i.hom) ≫ T.map (Prod.mkHom (𝟙 x) i.inv) = 𝟙 (T.obj (x, u)) := by
  rw [← T.map_comp, ← T.map_id]
  exact congrArg T.map (Prod.ext (Category.id_comp _) i.hom_inv_id)

/-- A cell beside a boundary, then the elbow. -/
private theorem sideBend_map {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e)
    (wP : TensorObj hC P z T) (R : T ⟶ o) (fz : e ⟶ z) {v v' : e ⟶ P} (h : v ⟶ v') :
    (sideBend ue wP R fz).map h =
      (TensorObj.tensor ue wP).map (Prod.mkHom h (𝟙 fz)) ▷ R ≫
        (TensorObj.tensor ue wP).obj (v', fz) ◁ 𝟙 R :=
  rfl

/-- The interchange is natural in the second component of the first factor. -/
private theorem interchangeApp_whiskerRight {a b c a' b' c' a'' b'' c'' : LabelBicat hC oneLabel}
    (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') (w'' : TensorObj hC a'' b'' c'')
    (f : a ⟶ a') {g g₂ : b ⟶ b'} (m : g₂ ⟶ g) (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    (TensorObj.tensor w w').map (Prod.mkHom (𝟙 f) m) ▷ (TensorObj.tensor w' w'').obj (f', g') ≫
        (TensorObj.interchangeApp w w' w'' f g f' g').hom =
      (TensorObj.interchangeApp w w' w'' f g₂ f' g').hom ≫
        (TensorObj.tensor w w'').map (Prod.mkHom (𝟙 (f ≫ f')) (m ▷ g')) := by
  have h := (TensorObj.interchange w w' w'').hom.naturality
    (Prod.mkHom (Prod.mkHom (𝟙 f) m) (𝟙 (f', g')))
  refine Eq.trans (congrArg (· ≫ _) ?_) (h.trans (congrArg (_ ≫ ·) ?_))
  · exact ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) ((Bicategory.whiskerLeft_id _ _).symm.trans
        (congrArg (_ ◁ ·) ((TensorObj.tensor w' w'').map_id _).symm))))
  · refine congrArg (TensorObj.tensor w w'').map (Prod.ext ?_ ?_)
    · simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
      exact Category.id_comp _
    · simp [TensorObj.pairComp, Bicategory.compFunctor, Bicategory.precomposing]
      exact Category.comp_id _

variable {U : ∀ m : SegalGamma, LabelBicat hC m}
  {hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'}
  {x y z P Q T o : LabelBicat hC oneLabel}
  {zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel)} {zt : TripleObj hC x y z}
  {l : TensorObj hC x y P} {ol : TensorObj hC P z T} {wy : TensorObj hC y z Q}
  {or' : TensorObj hC x Q T}
  (hu : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU) (unitTensor hU))
  (ht : TripleObj.Bracketing zt l ol wy or') {FT : U oneLabel ⟶ T}
  {G : (unitTensor hU).pair ⟶ ol.pair}
  {ρG : (labelHom hC gammaFold (unitTensor hU).fold_eq ol.fold_eq).obj G ≅ FT}
  {H : (unitTensor hU).pair ⟶ or'.pair}
  {ρH : (labelHom hC gammaFold (unitTensor hU).fold_eq or'.fold_eq).obj H ≅ FT}
  {fy : U oneLabel ⟶ y}
  (κ : ((TensorObj.pairFun (unitTensor hU) ol).obj G).1 ≅ (TensorObj.tensor (unitTensor hU) l).obj
    (((TensorObj.pairFun (unitTensor hU) or').obj H).1, fy))
  (Λ : ((TensorObj.pairFun (unitTensor hU) or').obj H).2 ≅ (TensorObj.tensor (unitTensor hU) wy).obj
    (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G).2))
  (eu : TensorObj hC o (U oneLabel) o) {n : or'.pair ⟶ eu.pair}
  {N : (unitTensor hU).pair ⟶ eu.pair} (Bn : H ≫ n ⟶ N) {fo : U oneLabel ⟶ o}
  (ρN : (labelHom hC gammaFold (unitTensor hU).fold_eq eu.fold_eq).obj N ≅ fo)
  (ν : ((TensorObj.pairFun (unitTensor hU) eu).obj N).2 ≅ 𝟙 _)

/-- The value of the strand, on the first object. -/
abbrev strandCell : ((TensorObj.pairFun (unitTensor hU) or').obj H).1 ≫
    ((TensorObj.pairFun or' eu).obj n).1 ⟶ ((TensorObj.pairFun (unitTensor hU) eu).obj N).1 :=
  ((splitComp (unitTensor hU) or' eu H n).inv ≫ (TensorObj.pairFun (unitTensor hU) eu).map Bn).1

/-- The value of the elbow, at the last two objects. -/
abbrev evaluationCell :
    (sideBend (unitTensor hU) wy ((TensorObj.pairFun or' eu).obj n).2
      ((TensorObj.pairFun (unitTensor hU) ol).obj G).2).obj fy ⟶ 𝟙 (U oneLabel) :=
  Λ.inv ▷ _ ≫ ((splitComp (unitTensor hU) or' eu H n).inv ≫
    (TensorObj.pairFun (unitTensor hU) eu).map Bn).2 ≫ ν.hom

/-- The end of the strand beside the unit. -/
abbrev strandSplit : (TensorObj.tensor (unitTensor hU) eu).obj
    (((TensorObj.pairFun (unitTensor hU) eu).obj N).1, 𝟙 _) ≅ fo :=
  (TensorObj.tensor (unitTensor hU) eu).mapIso ((Iso.refl _).prod ν.symm) ≪≫
    (TensorObj.pairIso (unitTensor hU) eu).app N ≪≫ ρN

/-- **The value of the elbow at the first image is the side of an exchange**, moved along the
reading of the first two objects. -/
theorem elbowValue_eq_exchangeSideValue
    (hb : (boundaryIso (unitTensor hU) ol G ρG).inv ≫
        (TensorObj.tensor (unitTensor hU) ol).map (Prod.mkHom κ.hom (𝟙 _)) =
      (boundaryIso (unitTensor hU) or' H ρH).inv ≫
        (TensorObj.tensor (unitTensor hU) or').map (Prod.mkHom (𝟙 _) Λ.hom) ≫
          (TripleObj.assocIso hu ht).inv.app (((TensorObj.pairFun (unitTensor hU) or').obj H).1,
            (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G).2))) :
    elbowValue (unitTensor hU) ol _ G ρG ((TensorObj.pairIso or' eu).app n)
        (foldReading (unitTensor hU) or' eu ρH ρN Bn) =
      (sideBend (unitTensor hU) ol _ ((TensorObj.pairFun (unitTensor hU) ol).obj G).2).map κ.hom ≫
        exchangeSideValue hU hu ht eu ((TensorObj.pairFun or' eu).obj n).1
          (strandCell eu Bn) ((TensorObj.pairFun or' eu).obj n).2
          (evaluationCell Λ eu Bn ν) (strandSplit eu ρN ν) := by
  let T₂ := TensorObj.tensor (unitTensor hU) or'
  rw [exchangeSideValue]
  refine exchange_regroup (k' := T₂.map (Prod.mkHom (𝟙 _) Λ.inv))
    (boundaryIso (unitTensor hU) ol G ρG) (boundaryIso (unitTensor hU) or' H ρH) ?_
    ((TripleObj.assocIso hu ht).app (((TensorObj.pairFun (unitTensor hU) or').obj H).1,
      (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G).2))) hb
    (fold_reading (unitTensor hU) or' eu ρH ρN Bn)
    (interchangeApp_whiskerRight (unitTensor hU) or' eu _ Λ.inv _ _) ?_
    (sideBend_map (unitTensor hU) ol _ _ κ.hom)
  · exact map_snd_hom_inv T₂ _ Λ
  · exact map_regroup (TensorObj.tensor (unitTensor hU) eu)
      (prod_regroup ((splitComp (unitTensor hU) or' eu H n).inv ≫
        (TensorObj.pairFun (unitTensor hU) eu).map Bn)
        (Λ.inv ▷ ((TensorObj.pairFun or' eu).obj n).2) ν) _ _

/-- The two readings of a boundary move along isomorphisms of the first image. -/
theorem boundary_bracketing_of_iso {G' : (unitTensor hU).pair ⟶ ol.pair} (ε : G' ≅ G)
    (hb : (boundaryIso (unitTensor hU) ol G ρG).inv ≫
        (TensorObj.tensor (unitTensor hU) ol).map (Prod.mkHom κ.hom (𝟙 _)) =
      (boundaryIso (unitTensor hU) or' H ρH).inv ≫
        (TensorObj.tensor (unitTensor hU) or').map (Prod.mkHom (𝟙 _) Λ.hom) ≫
          (TripleObj.assocIso hu ht).inv.app (((TensorObj.pairFun (unitTensor hU) or').obj H).1,
            (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G).2))) :
    (boundaryIso (unitTensor hU) ol G'
          ((labelHom hC gammaFold (unitTensor hU).fold_eq ol.fold_eq).mapIso ε ≪≫ ρG)).inv ≫
        (TensorObj.tensor (unitTensor hU) ol).map (Prod.mkHom
          ((labelHom hC fstLabel (unitTensor hU).fst_eq ol.fst_eq).mapIso ε ≪≫ κ).hom (𝟙 _)) =
      (boundaryIso (unitTensor hU) or' H ρH).inv ≫
        (TensorObj.tensor (unitTensor hU) or').map (Prod.mkHom (𝟙 _) (Λ ≪≫
          (TensorObj.tensor (unitTensor hU) wy).mapIso ((Iso.refl fy).prod
            ((labelHom hC sndLabel (unitTensor hU).snd_eq ol.snd_eq).mapIso ε.symm))).hom) ≫
          (TripleObj.assocIso hu ht).inv.app (((TensorObj.pairFun (unitTensor hU) or').obj H).1,
            (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G').2)) :=
  (moved_reading (TensorObj.pairIso (unitTensor hU) ol) ε ρG κ).trans <| by
    let e := ((labelHom hC sndLabel (unitTensor hU).snd_eq ol.snd_eq).mapIso ε.symm).hom
    let fx := ((TensorObj.pairFun (unitTensor hU) or').obj H).1
    have h := (TripleObj.assocIso hu ht).inv.naturality
      (Prod.mkHom (𝟙 fx) (Prod.mkHom (𝟙 fy) e))
    exact move_last hb h (congrArg (TensorObj.tensor (unitTensor hU) ol).map
      (Prod.ext ((TensorObj.tensor (unitTensor hU) l).map_id _).symm rfl))
      (map_snd_comp (TensorObj.tensor (unitTensor hU) or') fx Λ.hom
        ((TensorObj.tensor (unitTensor hU) wy).map (Prod.mkHom (𝟙 fy) e)))

section Closing

open MonoidalCategory

variable [ExactPairing (underObj hU ((TensorObj.pairFun (unitTensor hU) ol).obj G).2)
    (underObj hU fy)]
  (uz : TensorObj hC (U oneLabel) z z)
  (split : (TensorObj.tensor (unitTensor hU) uz).obj
    (𝟙 (U oneLabel), ((TensorObj.pairFun (unitTensor hU) ol).obj G).2) ≅
      ((TensorObj.pairFun (unitTensor hU) ol).obj G).2)
  [(TensorObj.bendBefore uz wy ((TensorObj.pairFun or' eu).obj n).2).Full]
  (i₀ : 𝟙_ (gammaLevel (UnderUnits.diagram hU) 1) ≅ underObj hU (𝟙 (U oneLabel)))
  (hε : (tensorIso hU wy fy ((TensorObj.pairFun (unitTensor hU) ol).obj G).2).hom ≫
      BicatCoslice.homMk (X := (⟨Q, _⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨U oneLabel, 𝟙 _⟩) ((TensorObj.pairFun or' eu).obj n).2
          (evaluationCell Λ eu Bn ν) =
    ε_ (underObj hU ((TensorObj.pairFun (unitTensor hU) ol).obj G).2) (underObj hU fy) ≫ i₀.hom)
  (hzu : zu.triple = U threeLabel)
  (hb : (boundaryIso (unitTensor hU) ol G ρG).inv ≫
      (TensorObj.tensor (unitTensor hU) ol).map (Prod.mkHom κ.hom (𝟙 _)) =
    (boundaryIso (unitTensor hU) or' H ρH).inv ≫
      (TensorObj.tensor (unitTensor hU) or').map (Prod.mkHom (𝟙 _) Λ.hom) ≫
        (TripleObj.assocIso hu ht).inv.app (((TensorObj.pairFun (unitTensor hU) or').obj H).1,
          (fy, ((TensorObj.pairFun (unitTensor hU) ol).obj G).2)))

omit ht in
/-- Universality beside a boundary moves along isomorphisms of the boundary of the pair. -/
private theorem bijective_map_comp {v v' : U oneLabel ⟶ P} (k : v ≅ v') {R : T ⟶ o}
    {fz : U oneLabel ⟶ z}
    (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), fz) ≅ fz)
    {D : U oneLabel ⟶ o} (α : (sideBend (unitTensor hU) ol R fz).obj v' ⟶ D)
    (h : ∀ m : z ⟶ o, Function.Bijective fun η : m ⟶ (TensorObj.bendBefore uz ol R).obj v' ↦
      Bicategory.whiskerLeft fz η ≫
        ((sideBendIso (unitTensor hU) ol R split).app v').inv ≫ α) (m : z ⟶ o) :
    Function.Bijective fun η : m ⟶ (TensorObj.bendBefore uz ol R).obj v ↦
      Bicategory.whiskerLeft fz η ≫ ((sideBendIso (unitTensor hU) ol R split).app v).inv ≫
        (sideBend (unitTensor hU) ol R fz).map k.hom ≫ α := by
  let ψ := sideBendIso (unitTensor hU) ol R split
  let B := TensorObj.bendBefore uz ol R
  have hψ : ψ.inv.app v ≫ (sideBend (unitTensor hU) ol R fz).map k.hom =
      Bicategory.whiskerLeft fz (B.map k.hom) ≫ ψ.inv.app v' := by
    refine (ψ.inv.naturality k.hom).symm.trans (congrArg (· ≫ _) ?_)
    simp [Bicategory.compose, B]
  have e : (fun η : m ⟶ B.obj v ↦ Bicategory.whiskerLeft fz η ≫ (ψ.app v).inv ≫
        (sideBend (unitTensor hU) ol R fz).map k.hom ≫ α) =
      (fun η : m ⟶ B.obj v' ↦ Bicategory.whiskerLeft fz η ≫ (ψ.app v').inv ≫ α) ∘
        (B.mapIso k).homToEquiv := by
    funext η
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ α) hψ).trans
      (Category.assoc _ _ _)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (Bicategory.whiskerLeft_comp _ _ _).symm
  exact e ▸ (h m).comp (Equiv.bijective _)

/-- An isomorphism of elbows carried past the reading of a boundary. -/
private theorem elbow_regroup {B : Type*} [Bicategory B] {e T o : B} {F₀ F₁ FT : e ⟶ T}
    {R R₀ g g₀ : T ⟶ o} {D : e ⟶ o} (b : F₀ ≅ FT) (πg : R ≅ g) {A : FT ≫ g ⟶ D} (j : R ≅ R₀)
    {πn : R₀ ≅ g₀} {A₀ : FT ≫ g₀ ⟶ D}
    (h : Bicategory.whiskerLeft FT πg.hom ≫ A =
      Bicategory.whiskerLeft FT j.hom ≫ Bicategory.whiskerLeft FT πn.hom ≫ A₀)
    {k : F₀ ⟶ F₁} {S : F₀ ≫ R ⟶ F₁ ≫ R}
    (hS : S = Bicategory.whiskerRight k R ≫ Bicategory.whiskerLeft F₁ (𝟙 R))
    {S₀ : F₀ ≫ R₀ ⟶ F₁ ≫ R₀}
    (hS₀ : S₀ = Bicategory.whiskerRight k R₀ ≫ Bicategory.whiskerLeft F₁ (𝟙 R₀))
    {E : F₁ ≫ R₀ ⟶ D}
    (hE : Bicategory.whiskerRight b.hom R₀ ≫ Bicategory.whiskerLeft FT πn.hom ≫ A₀ = S₀ ≫ E) :
    Bicategory.whiskerRight b.hom R ≫ Bicategory.whiskerLeft FT πg.hom ≫ A =
      S ≫ Bicategory.whiskerLeft F₁ j.hom ≫ E := by
  subst hS hS₀
  rw [h, ← Bicategory.whisker_exchange_assoc, hE]
  simp [Bicategory.whisker_exchange_assoc]

variable {R g : T ⟶ o} (πg : R ≅ g) (A : FT ≫ g ⟶ fo)
  (j : R ≅ (TensorObj.tensor or' eu).obj ((TensorObj.pairFun or' eu).obj n))
  (hA₀ : Bicategory.whiskerLeft FT πg.hom ≫ A = Bicategory.whiskerLeft FT j.hom ≫
    Bicategory.whiskerLeft FT ((TensorObj.pairIso or' eu).app n).hom ≫
      foldReading (unitTensor hU) or' eu ρH ρN Bn)

include hε hzu hb hA₀ in
/-- **The value of the elbow is universal.** -/
theorem bijective_elbowValue [IsIso (strandCell eu Bn)] (m : z ⟶ o) :
    Function.Bijective fun η : m ⟶ (TensorObj.bendBefore uz ol R).obj
        ((TensorObj.pairFun (unitTensor hU) ol).obj G).1 ↦
      Bicategory.whiskerLeft ((TensorObj.pairFun (unitTensor hU) ol).obj G).2 η ≫
        ((sideBendIso (unitTensor hU) ol R split).app _).inv ≫
          elbowValue (unitTensor hU) ol R G ρG πg A := by
  let E := exchangeSideValue hU hu ht eu ((TensorObj.pairFun or' eu).obj n).1 (strandCell eu Bn)
    ((TensorObj.pairFun or' eu).obj n).2 (evaluationCell Λ eu Bn ν) (strandSplit eu ρN ν)
  have e : elbowValue (unitTensor hU) ol R G ρG πg A =
      (sideBend (unitTensor hU) ol R _).map κ.hom ≫ Bicategory.whiskerLeft _ j.hom ≫ E :=
    elbow_regroup (boundaryIso (unitTensor hU) ol G ρG) πg j hA₀ (sideBend_map _ ol R _ κ.hom)
      (sideBend_map _ ol _ _ κ.hom)
      (elbowValue_eq_exchangeSideValue hu ht κ Λ eu Bn ρN ν hb)
  rw [e]
  exact bijective_map_comp uz κ split _ (isUniversal_exchangeSide_of_iso hU hu ht eu _
    (strandCell eu Bn) _ (evaluationCell Λ eu Bn ν) (strandSplit eu ρN ν) uz split i₀ hε hzu
    j).bijective m

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C) (hi : i ≫ t = 𝟙 C)

include hε hzu hb hA₀ split in
/-- **Closing by the elbow keeps two different arrows**, if it is an evaluation beside an
invertible strand and its value is that of an exact pairing. -/
theorem hasTwoCells_bendValue_elbowValue_iff [IsIso (strandCell eu Bn)]
    (hj : IsInvertible ((TensorObj.pairFun or' eu).obj n).1)
    (hev : IsEvaluation wy ((TensorObj.pairFun or' eu).obj n).2) {θ : P ⟶ P}
    (Y Y' : ((TensorObj.pairFun (unitTensor hU) ol).obj G).1 ≫ θ ⟶
      ((TensorObj.pairFun (unitTensor hU) ol).obj G).1) :
    HasTwoCells hA hs hi
        (bendValue (unitTensor hU) ol _ _ (elbowValue (unitTensor hU) ol R G ρG πg A) Y)
        (bendValue (unitTensor hU) ol _ _ (elbowValue (unitTensor hU) ol R G ρG πg A) Y') ↔
      HasTwoCells hA hs hi Y Y' := by
  obtain ⟨adj, -⟩ := exists_adjunction_bendBefore hU uz wy _ (evaluationCell Λ eu Bn ν) split i₀ hε
  exact hasTwoCells_bendValue_iff_of_isEvaluation hs hi (unitTensor hU) ol R split hev ht hj j adj
    _ _ (bijective_elbowValue hu ht κ Λ eu Bn ρN ν uz split i₀ hε hzu hb πg A j hA₀) Y Y'

end Closing

end Exchange

end FusionFieldTheory.Extension
