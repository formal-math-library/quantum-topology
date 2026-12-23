/-
The coherence laws of an algebra over the oriented discs.
-/
import Canon.Lemmas.FactorizationHomology.DiskRecognition.FullTurn
import Canon.Lemmas.FactorizationHomology.DiskRecognition.Isotopies

/-!
# Coherence of the standard isotopies

Both sides of a coherence law are isomorphisms of paths of boxes with the same labels.

* `DiskFrame.pentagon`, `DiskFrame.triangle`, `DiskFrame.hexagon_forward`,
  `DiskFrame.hexagon_reverse`
* `DiskFrame.twist_mul`: the twist of a product.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.DiskRecognition.DiskFrame

open PrTensor PrTensor.PrOp.Fam Bridge CellMap Disk2Op

universe w

variable {k : Type w} [CommRing k] {D : CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2})}
  {A : CategoryTheory.Pr.{w, w, w+1} k} {F : DiskFrame D A} {n : ℕ}

/-- The reading is a family of boxes with these labels. -/
def IsBox (l : Fin n → Option Bool) (r : F.family n ⟶ F.plane.frame) : Prop :=
  IsBoxPath l (Path.refl r.hom)

/-- The label of a single plane. -/
def label (v : Fin n → Bool) (j i : Fin n) : Option Bool :=
  if i = j then some (v i) else none

variable {l l' l'' : Fin n → Option Bool} {r s t r' s' : F.family n ⟶ F.plane.frame}
  {x : Fin n → A.carrier}

theorem IsBoxCell.congr {c c' : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor s.read).obj x 0}
    (hc : IsBoxCell l r s c) (h : c = c') : IsBoxCell l r s c' :=
  h ▸ hc

theorem IsBoxCell.inv {e : (Hom.functor r.read).obj x 0 ≅ (Hom.functor s.read).obj x 0}
    (he : IsBoxCell l r s e.hom) : IsBoxCell l s r e.inv := by
  obtain ⟨γ, hγ, h⟩ := he
  refine ⟨γ.symm, hγ.symm, (cancel_epi e.hom).1 (Eq.trans ?_ e.hom_inv_id.symm)⟩
  have h' : Frame.cell r s γ ≫ Frame.cell s r γ.symm = 𝟙 r.read :=
    (Frame.cell_trans γ γ.symm).symm.trans ((Frame.cell_congr
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ⟩)).trans (Frame.cell_refl r))
  exact (congrArg (· ≫ _) h.symm).trans (congrFun (congrArg (cellApp · x) h') 0)

variable (F) in
theorem isBox_proj (v : Fin n → Bool) (j : Fin n) : IsBox (label v j) (F.proj j) :=
  isBoxPath_refl_memberHom fun i => by
    unfold label
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => Option.some_ne_none _⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

variable (F) in
theorem isBox_one : IsBox (fun _ : Fin n => none) (F.one (F.family n)) :=
  isBoxPath_refl_of_index_eq_none (index_one_hom (F.family n))

theorem IsBox.mul (hr : IsBox l r) (hs : IsBox l' s) (h : Apart r s)
    (h₁ : ∀ i, l i = none ∨ l' i = none := by decide)
    (h₂ : ∀ i i' b, l i = some b → l' i' = some b → i < i' := by decide) :
    IsBox (fun i => l i <|> l' i) (F.mul r s h) :=
  IsBoxPath.mul hr hs h₁ h₂ _ fun _ => F.mul_hom r s h

theorem isBoxCell_assoc (hr : IsBox l r) (hs : IsBox l' s) (ht : IsBox l'' t) (h : Apart₃ r s t)
    (h₁ : ∀ i, l i = none ∨ l' i = none := by decide)
    (h₂ : ∀ i, l i = none ∨ l'' i = none := by decide)
    (h₃ : ∀ i, l' i = none ∨ l'' i = none := by decide)
    (h₁' : ∀ i i' b, l i = some b → l' i' = some b → i < i' := by decide)
    (h₂' : ∀ i i' b, l i = some b → l'' i' = some b → i < i' := by decide)
    (h₃' : ∀ i i' b, l' i = some b → l'' i' = some b → i < i' := by decide) :
    IsBoxCell (fun i => l i <|> l' i <|> l'' i) (mulLeft h) (mulRight h)
      (F.assocIso ((Hom.functor r.read).obj x 0) ((Hom.functor s.read).obj x 0)
        ((Hom.functor t.read).obj x 0)).hom := by
  let γ : Path (mulLeft h).hom (mulRight h).hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp (triple h).hom F.assocPath
      (congrArg Frame.Reading.hom (triple_comp_mulLeft h))
      (congrArg Frame.Reading.hom (triple_comp_mulRight h))
  have e : (fun j => (![r, s, t] j).hom) = ![r.hom, s.hom, t.hom] :=
    funext fun j => by fin_cases j <;> rfl
  exact ⟨γ, isBoxPath_assoc hr hs ht h₁ h₂ h₃ h₁' h₂' h₃' γ fun u => congrArg
    (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 3) f ≫ (assocIsotopy u).toHom) e,
    cellApp_assoc h γ (fun _ => rfl) x⟩

theorem IsBoxCell.whiskerRight {c : (Hom.functor r.read).obj x 0 ⟶ (Hom.functor r'.read).obj x 0}
    (hc : IsBoxCell l r r' c) (hs : IsBox l' s) (h : Apart r s) (h' : Apart r' s)
    (h₁ : ∀ i, l i = none ∨ l' i = none := by decide)
    (h₂ : ∀ i i' b, l i = some b → l' i' = some b → i < i' := by decide) :
    IsBoxCell (fun i => l i <|> l' i) (F.mul r s h) (F.mul r' s h')
      ((F.product.tensor.map c).app ((Hom.functor s.read).obj x 0)) :=
  (hc.mul (isBoxCell_id hs) h₁ h₂ h h').congr
    ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))

theorem IsBoxCell.whiskerLeft {d : (Hom.functor s.read).obj x 0 ⟶ (Hom.functor s'.read).obj x 0}
    (hd : IsBoxCell l' s s' d) (hr : IsBox l r) (h : Apart r s) (h' : Apart r s')
    (h₁ : ∀ i, l i = none ∨ l' i = none := by decide)
    (h₂ : ∀ i i' b, l i = some b → l' i' = some b → i < i' := by decide) :
    IsBoxCell (fun i => l i <|> l' i) (F.mul r s h) (F.mul r s' h')
      ((F.product.tensor.obj ((Hom.functor r.read).obj x 0)).map d) :=
  ((isBoxCell_id hr).mul hd h₁ h₂ h h').congr ((congrArg (· ≫ _) (congrArg (NatTrans.app · _)
    (F.product.tensor.map_id _))).trans (Category.id_comp _))

theorem isBoxCell_leftUnit (hr : IsBox l r) :
    IsBoxCell l r (F.mul (F.one _) r (apart_one r))
      (F.leftUnitIso ((Hom.functor r.read).obj x 0)).hom := by
  let γ : Path r.hom (F.mul (F.one _) r (apart_one r)).hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp r.hom F.leftUnitPath
      (Category.comp_id r.hom) (congrArg Frame.Reading.hom
        (comp_mul_eq r (apart_one _) (apart_one r) (comp_one r) (Category.comp_id r)))
  exact ⟨γ, isBoxPath_unit hr _ γ fun _ => rfl, cellApp_leftUnit r γ (fun _ => rfl) x⟩

theorem isBoxCell_rightUnit (hr : IsBox l r) :
    IsBoxCell l r (F.mul r (F.one _) (apart_one r).symm)
      (F.rightUnitIso ((Hom.functor r.read).obj x 0)).hom := by
  let γ : Path r.hom (F.mul r (F.one _) (apart_one r).symm).hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp r.hom F.rightUnitPath
      (Category.comp_id r.hom) (congrArg Frame.Reading.hom
        (comp_mul_eq r (apart_one _).symm (apart_one r).symm (Category.comp_id r) (comp_one r)))
  exact ⟨γ, isBoxPath_unit hr _ γ fun _ => rfl, cellApp_rightUnit r γ (fun _ => rfl) x⟩

theorem isBoxCell_braid (hr : IsBox l r) (hs : IsBox l' s) (h : Apart r s)
    (h₀ : ∀ i, l i ≠ some true := by decide) (h₁ : ∀ i, l' i ≠ some false := by decide)
    (h₂ : ∀ i, l i = none ∨ l' i = none := by decide) :
    IsBoxCell (fun i => l i <|> l' i) (F.mul r s h) (F.mul s r h.symm)
      (F.braidIso ((Hom.functor r.read).obj x 0) ((Hom.functor s.read).obj x 0)).hom := by
  let γ : Path (F.mul r s h).hom (F.mul s r h.symm).hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp (couple h).hom F.braidPath
      (congrArg Frame.Reading.hom (comp_mul_eq _ F.apart_zero_one h (couple_comp_proj h 0)
        (couple_comp_proj h 1)))
      (congrArg Frame.Reading.hom (comp_mul_eq _ F.apart_zero_one.symm h.symm
        (couple_comp_proj h 1) (couple_comp_proj h 0)))
  have e : (fun j => (![r, s] j).hom) = ![r.hom, s.hom] :=
    funext fun j => by fin_cases j <;> rfl
  exact ⟨γ, isBoxPath_braid hr hs h₀ h₁ h₂ γ fun u => congrArg
    (fun f => OperadicNerve.Fam.Hom.tuple (Y := planes 2) f ≫ (braidIsotopy u).toHom) e,
    cellApp_braid h γ (fun _ => rfl) x⟩

variable (F)

variable {F} in
theorem apart_mul_left {G : Frame D} {r s t : G ⟶ F.plane.frame} (h : Apart r s) (hr : Apart r t)
    (hs : Apart s t) : Apart (F.mul r s h) t :=
  F.product.apart_mul h hr hs

variable {F} in
theorem apart_mul_right {G : Frame D} {r s t : G ⟶ F.plane.frame} (h : Apart s t)
    (hs : Apart r s) (ht : Apart r t) : Apart r (F.mul s t h) :=
  (F.product.apart_mul h hs.symm ht.symm).symm

theorem pentagon (W X Y Z : A.carrier) :
    (F.product.tensor.map (F.assocIso W X Y).hom).app Z ≫
      (F.assocIso W ((F.product.tensor.obj X).obj Y) Z).hom ≫
        (F.product.tensor.obj W).map (F.assocIso X Y Z).hom =
      (F.assocIso ((F.product.tensor.obj W).obj X) Y Z).hom ≫
        (F.assocIso W X ((F.product.tensor.obj Y).obj Z)).hom := by
  have b := F.isBox_proj fun _ : Fin 4 => false
  have h {i j : Fin 4} (h : i ≠ j) : Apart (F.proj i) (F.proj j) := F.apart_proj h
  have h₁ := h (i := 0) (j := 1) (by decide)
  have h₂ := h (i := 0) (j := 2) (by decide)
  have h₃ := h (i := 0) (j := 3) (by decide)
  have h₄ := h (i := 1) (j := 2) (by decide)
  have h₅ := h (i := 1) (j := 3) (by decide)
  have h₆ := h (i := 2) (j := 3) (by decide)
  exact IsBoxCell.eq (x := ![W, X, Y, Z])
    (((isBoxCell_assoc (b 0) (b 1) (b 2) ⟨h₁, h₂, h₄⟩).whiskerRight (b 3)
      (apart_mul_left _ (apart_mul_left h₁ h₃ h₅) h₆)
      (apart_mul_left _ h₃ (apart_mul_left h₄ h₅ h₆))).comp
    ((isBoxCell_assoc (b 0) ((b 1).mul (b 2) h₄) (b 3)
      ⟨apart_mul_right h₄ h₁ h₂, h₃, apart_mul_left h₄ h₅ h₆⟩).comp
    ((isBoxCell_assoc (b 1) (b 2) (b 3) ⟨h₄, h₅, h₆⟩).whiskerLeft (b 0)
      (apart_mul_right _ (apart_mul_right h₄ h₁ h₂) h₃)
      (apart_mul_right _ h₁ (apart_mul_right h₆ h₂ h₃)))))
    ((isBoxCell_assoc ((b 0).mul (b 1) h₁) (b 2) (b 3)
      ⟨apart_mul_left h₁ h₂ h₄, apart_mul_left h₁ h₃ h₅, h₆⟩).comp
    (isBoxCell_assoc (b 0) (b 1) ((b 2).mul (b 3) h₆)
      ⟨h₁, apart_mul_right h₆ h₂ h₃, apart_mul_right h₆ h₄ h₅⟩))

theorem triangle (X Y : A.carrier) :
    (F.assocIso X F.unit Y).hom ≫ (F.product.tensor.obj X).map (F.leftUnitIso Y).inv =
      (F.product.tensor.map (F.rightUnitIso X).inv).app Y := by
  have b := F.isBox_proj fun _ : Fin 2 => false
  exact IsBoxCell.eq (x := ![X, Y])
    ((isBoxCell_assoc (b 0) F.isBox_one (b 1)
      ⟨(apart_one _).symm, F.apart_zero_one, apart_one _⟩).comp
      ((isBoxCell_leftUnit (b 1)).inv.whiskerLeft (b 0)
        (apart_mul_right _ (apart_one _).symm F.apart_zero_one) F.apart_zero_one))
    ((isBoxCell_rightUnit (b 0)).inv.whiskerRight (b 1)
      (apart_mul_left _ F.apart_zero_one (apart_one _)) F.apart_zero_one)

theorem hexagon_forward (X Y Z : A.carrier) :
    (F.assocIso X Y Z).hom ≫ (F.braidIso X ((F.product.tensor.obj Y).obj Z)).hom ≫
        (F.assocIso Y Z X).hom =
      (F.product.tensor.map (F.braidIso X Y).hom).app Z ≫ (F.assocIso Y X Z).hom ≫
        (F.product.tensor.obj Y).map (F.braidIso X Z).hom := by
  have b := F.isBox_proj (![false, true, true] : Fin 3 → Bool)
  have h {i j : Fin 3} (h : i ≠ j) : Apart (F.proj i) (F.proj j) := F.apart_proj h
  have h₁ := h (i := 0) (j := 1) (by decide)
  have h₂ := h (i := 0) (j := 2) (by decide)
  have h₃ := h (i := 1) (j := 2) (by decide)
  exact IsBoxCell.eq (x := ![X, Y, Z])
    ((isBoxCell_assoc (b 0) (b 1) (b 2) ⟨h₁, h₂, h₃⟩).comp
      ((isBoxCell_braid (b 0) ((b 1).mul (b 2) h₃) (apart_mul_right h₃ h₁ h₂)).comp
        (isBoxCell_assoc (b 1) (b 2) (b 0) ⟨h₃, h₁.symm, h₂.symm⟩)))
    (((isBoxCell_braid (b 0) (b 1) h₁).whiskerRight (b 2) (apart_mul_left h₁ h₂ h₃)
      (apart_mul_left h₁.symm h₃ h₂)).comp
      ((isBoxCell_assoc (b 1) (b 0) (b 2) ⟨h₁.symm, h₃, h₂⟩).comp
        ((isBoxCell_braid (b 0) (b 2) h₂).whiskerLeft (b 1) (apart_mul_right h₂ h₁.symm h₃)
          (apart_mul_right h₂.symm h₃ h₁.symm))))

theorem hexagon_reverse (X Y Z : A.carrier) :
    (F.assocIso X Y Z).inv ≫ (F.braidIso ((F.product.tensor.obj X).obj Y) Z).hom ≫
        (F.assocIso Z X Y).inv =
      (F.product.tensor.obj X).map (F.braidIso Y Z).hom ≫ (F.assocIso X Z Y).inv ≫
        (F.product.tensor.map (F.braidIso X Z).hom).app Y := by
  have b := F.isBox_proj (![false, false, true] : Fin 3 → Bool)
  have h {i j : Fin 3} (h : i ≠ j) : Apart (F.proj i) (F.proj j) := F.apart_proj h
  have h₁ := h (i := 0) (j := 1) (by decide)
  have h₂ := h (i := 0) (j := 2) (by decide)
  have h₃ := h (i := 1) (j := 2) (by decide)
  exact IsBoxCell.eq (x := ![X, Y, Z])
    ((isBoxCell_assoc (b 0) (b 1) (b 2) ⟨h₁, h₂, h₃⟩).inv.comp
      ((isBoxCell_braid ((b 0).mul (b 1) h₁) (b 2) (apart_mul_left h₁ h₂ h₃)).comp
        (isBoxCell_assoc (b 2) (b 0) (b 1) ⟨h₂.symm, h₃.symm, h₁⟩).inv))
    (((isBoxCell_braid (b 1) (b 2) h₃).whiskerLeft (b 0) (apart_mul_right h₃ h₁ h₂)
      (apart_mul_right h₃.symm h₂ h₁)).comp
      ((isBoxCell_assoc (b 0) (b 2) (b 1) ⟨h₂, h₁, h₃.symm⟩).inv.comp
        ((isBoxCell_braid (b 0) (b 2) h₂).whiskerRight (b 1) (apart_mul_left h₂ h₁ h₃.symm)
          (apart_mul_left h₂.symm h₃.symm h₁))))

private theorem homotopic_fullTurn' {f g : planes.{w + 1} 2 ⟶ planes 1} (hf : f = mulMap.toHom)
    (hg : g = swapMap.toHom ≫ mulMap.toHom) (γ ρ : Path f f) (β : Path f g) (β' : Path g f)
    (hγ : ∀ t, γ t = mulMap.toHom ≫ (rotationIsotopy t).toHom)
    (hβ : ∀ t, β t = (braidIsotopy t).toHom)
    (hβ' : ∀ t, β' t = swapMap.toHom ≫ (braidIsotopy t).toHom)
    (hρ : ∀ t : unitInterval, ρ t = (turn 2 (2 * Real.pi * t)).toHom ≫ mulMap.toHom) :
    γ.Homotopic ((β.trans β').trans ρ) := by
  subst hf hg
  exact homotopic_fullTurn γ ρ β β' hγ hβ hβ' hρ

theorem twist_mul (X Y : A.carrier) :
    (F.twistIso ((F.product.tensor.obj X).obj Y)).hom =
      ((F.braidIso X Y).hom ≫ (F.braidIso Y X).hom) ≫
        (F.product.tensor.map (F.twistIso X).hom).app Y ≫
          (F.product.tensor.obj X).map (F.twistIso Y).hom := by
  have h := F.apart_zero_one
  let x : Fin 2 → A.carrier := ![X, Y]
  let loop (r : F.family 2 ⟶ F.plane.frame) : Path r.hom r.hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp r.hom F.twistPath
      (Category.comp_id r.hom) (Category.comp_id r.hom)
  let β' : Path (F.mul _ _ h.symm).hom (F.mul _ _ h).hom :=
    pathPrecomp (fullPart IsDiskFamily.{w}).continuous_comp (couple h.symm).hom F.braidPath
      (congrArg Frame.Reading.hom (comp_mul_eq _ F.apart_zero_one h.symm
        (couple_comp_proj h.symm 0) (couple_comp_proj h.symm 1)))
      (congrArg Frame.Reading.hom (comp_mul_eq _ F.apart_zero_one.symm h
        (couple_comp_proj h.symm 1) (couple_comp_proj h.symm 0)))
  have e₁ : (fun j => (![F.proj 1, F.proj 0] j).hom) =
      ![OperadicNerve.Fam.memberHom (planes 2) 1, OperadicNerve.Fam.memberHom (planes 2) 0] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have e₂ (t : unitInterval) : (fun j => IsOperadic.path₂ (loop (F.proj 0)) (loop (F.proj 1)) j t) =
      ![OperadicNerve.Fam.memberHom (planes 2) 0 ≫ (turn 1 (2 * Real.pi * t)).toHom,
        OperadicNerve.Fam.memberHom (planes 2) 1 ≫ (turn 1 (2 * Real.pi * t)).toHom] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have H := homotopic_fullTurn' F.mul_proj_hom F.mul_proj_symm_hom
    (loop (F.mul _ _ h)) (F.product.mulPath h h (loop (F.proj 0)) (loop (F.proj 1))) F.braidPath β'
    (fun t => congrArg (· ≫ (rotationIsotopy t).toHom) F.mul_proj_hom) (fun _ => rfl)
    (fun t => congrArg (· ≫ (braidIsotopy t).toHom)
      ((congrArg (OperadicNerve.Fam.Hom.tuple (Y := planes 2)) e₁).trans toHom_swapMap.symm))
    fun t => congrArg (· ≫ mulMap.toHom)
      ((congrArg (OperadicNerve.Fam.Hom.tuple (Y := planes 2)) (e₂ t)).trans
        (toHom_turn_two _).symm)
  have e := congrFun (congrArg (cellApp · x) ((Frame.cell_congr H).trans
    ((Frame.cell_trans (F.braidPath.trans β') _).trans
      (congrArg (· ≫ _) (Frame.cell_trans F.braidPath β'))))) 0
  refine (cellApp_twist (F.mul _ _ h) (loop _) (fun _ => rfl) x).symm.trans (e.trans ?_)
  refine congrArg₂ (· ≫ ·) (congrArg ((F.braidIso X Y).hom ≫ ·)
    (cellApp_braid h.symm β' (fun _ => rfl) x)) ((F.product.cellApp_cell_mul h h _ _ x).trans ?_)
  exact congrArg₂ (fun (u : X ⟶ X) (v : Y ⟶ Y) => (F.product.tensor.map u).app Y ≫
    (F.product.tensor.obj X).map v) (cellApp_twist (F.proj 0) _ (fun _ => rfl) x)
    (cellApp_twist (F.proj 1) _ (fun _ => rfl) x)

end FactorizationHomology.DiskRecognition.DiskFrame

end
