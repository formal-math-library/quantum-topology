/-
Discs with objects as labels: the product, the exchange and the empty disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Untwisting
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanePaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CompareImages

/-!
# Discs read in labels

Let one, two and no planes map to a disc, two discs and no disc of a functor, compatibly with the
projections, the product and the empty disc. When planes have coordinates on which the isotopies
of strips act as the unitors and the braiding, the labels turn the product of discs into the
tensor product, the exchange into the braiding and the empty disc into the unit.

## Main definitions

* `FactorizationHomology.Bridge.DiscLabels`: planes over discs; `DiscLabels.label`.
* `DiscLabels.mulIso`, `DiscLabels.oneIso`: the product and the empty disc in labels.

## Main results

* `DiscLabels.braid_mulIso`: the exchange is the braiding.
* `DiscLabels.unitRight_eq`, `DiscLabels.unitLeft_eq`: no disc beside a disc is the unitor.
-/

universe v w uA vA vC uC

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates Disk2Op

variable {C' : Type uC} [Category.{vC} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {F : DiskFunctor.{v, v + 1} hC' P'}
  {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {Φ : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) ⥤ C'}
  {hΦ : ∀ X Y : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false), Continuous fun f : X ⟶ Y => Φ.map f}
  {hP : ∀ X, P X → P' (Φ.obj X)} {A : Type uA} [Category.{vA} A]

/-- One, two and no planes over the disc, two discs and no disc. -/
structure DiscLabels (D : F.DiscOperations)
    (K : PlaneCoordinates (F.comap (hC := hC) Φ hΦ hP) A) where
  /-- A plane over the disc. -/
  ofOne : Φ.obj (planes 1) ⟶ D.disc.1
  /-- Two planes over two discs. -/
  ofTwo : Φ.obj (planes 2) ⟶ D.two.1
  ofTwo_fst : ofTwo ≫ D.pair.fst = Φ.map (planeProj 0) ≫ ofOne
  ofTwo_snd : ofTwo ≫ D.pair.snd = Φ.map (planeProj 1) ≫ ofOne
  ofTwo_mul : ofTwo ≫ D.mulMap = Φ.map Disk2Op.mulMap.toHom ≫ ofOne
  /-- No plane over no disc. -/
  ofNone : Φ.obj (planes 0) ⟶ D.none.1
  ofNone_one : ofNone ≫ D.oneMap = Φ.map Disk2Op.unitMap.toHom ≫ ofOne

namespace DiscLabels

variable {D : F.DiscOperations} {K : PlaneCoordinates (F.comap (hC := hC) Φ hΦ hP) A}
  (L : DiscLabels D K)

/-- The label of a disc. -/
def label : A ⥤ F.obj D.disc :=
  K.one ⋙ F.app (X := comapObj Φ hP (K.planesObj 1)) L.ofOne

/-- A plane of a label as a disc of the label. -/
abbrev toLabel (a : A) : comapElement (K.val a) ⟶ ⟨D.disc, L.label.obj a⟩ :=
  postHom (X := comapObj Φ hP (K.planesObj 1)) L.ofOne (K.one.obj a)

instance isIso_toLabel (a : A) : IsIso (Hom.fibre (L.toLabel a)) :=
  inferInstanceAs (IsIso (𝟙 (L.label.obj a)))

/-- A morphism to a plane of a label, read at the disc. -/
def readLabel {Z : (F.comap (hC := hC) Φ hΦ hP).Elements} {a : A} (f : Z ⟶ K.val a) :
    comapElement Z ⟶ ⟨D.disc, L.label.obj a⟩ :=
  comapHom f ≫ L.toLabel a

theorem isIso_readLabel {Z : (F.comap (hC := hC) Φ hΦ hP).Elements} {a : A} (f : Z ⟶ K.val a)
    (hf : IsIso (Hom.fibre f)) :
    @IsIso _ _ (no_index ((F.app (Hom.base (L.readLabel f))).obj (comapElement Z).fibre))
      (no_index (L.label.obj a)) (Hom.fibre (L.readLabel f)) :=
  have := hf
  have := isIso_comapHom f
  isIso_fibre_comp' (comapHom f) (L.toLabel a)

theorem readLabel_comp {Y Z : (F.comap (hC := hC) Φ hΦ hP).Elements} {a : A} (g : Y ⟶ Z)
    (f : Z ⟶ K.val a) : comapHom g ≫ L.readLabel f = L.readLabel (g ≫ f) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.toLabel a) (comapHom_comp g f).symm)

theorem lift_toLabel {a b : A} (φ : a ⟶ b) :
    L.toLabel a ≫ lift (L.label.map φ) =
      comapHom (lift (F := F.comap (hC := hC) Φ hΦ hP) (K.one.map φ)) ≫ L.toLabel b :=
  (lift_postHom (X := comapObj Φ hP (K.planesObj 1)) L.ofOne _).symm.trans
    (congrArg (· ≫ L.toLabel b) (comapHom_lift _).symm)

/-- A map of labels after a morphism. -/
theorem readLabel_lift {Z : (F.comap (hC := hC) Φ hΦ hP).Elements} {a b : A} (f : Z ⟶ K.val a)
    (φ : a ⟶ b) :
    L.readLabel f ≫ lift (L.label.map φ) =
      L.readLabel (f ≫ lift (K.one.map φ)) :=
  (Category.assoc _ _ _).trans ((congrArg (comapHom f ≫ ·) (L.lift_toLabel φ)).trans
    (L.readLabel_comp f (lift (K.one.map φ))))

/-- Reading commutes with moves. -/
theorem move_readLabel {Z : (F.comap (hC := hC) Φ hΦ hP).Elements} {a : A} (f : Z ⟶ K.val a)
    {g : Z.base.1 ⟶ planes 1} (γ : Path (Hom.base f) g)
    {g' : Φ.obj Z.base.1 ⟶ D.disc.1} (δ : Path (Hom.base (L.readLabel f)) g')
    (h : ∀ t, δ t = Φ.map (γ t) ≫ L.ofOne) :
    move (L.readLabel f) δ = L.readLabel (move f γ) := by
  refine Eq.trans ?_ (congrArg (· ≫ L.toLabel a) (comapHom_move f γ).symm)
  refine Eq.trans ?_ (move_comp (comapHom f) (L.toLabel a) _).symm
  exact move_ext rfl _ _ fun t => (h t).trans
    (pathPostcomp_apply hC' (γ.map (hΦ Z.base.1 (planes 1))) L.ofOne rfl rfl t).symm

/-- Two planes over two discs, labelled. -/
def pairMor (a b : A) :
    comapElement (K.pt 2 (pairObj a b)) ⟶ D.pair.pt (L.label.obj a) (L.label.obj b) :=
  D.pair.toPair _ _ (L.readLabel (a := a) (K.π (pairObj a b) 0))
    (L.readLabel (a := b) (K.π (pairObj a b) 1))
    L.ofTwo L.ofTwo_fst L.ofTwo_snd

instance isIso_pairMor (a b : A) : IsIso (Hom.fibre (L.pairMor a b)) :=
  have := L.isIso_readLabel (a := a) (K.π (pairObj a b) 0)
    (inferInstanceAs (IsIso (Hom.fibre (K.π (pairObj a b) 0))))
  have := L.isIso_readLabel (a := b) (K.π (pairObj a b) 1)
    (inferInstanceAs (IsIso (Hom.fibre (K.π (pairObj a b) 1))))
  D.pair.isIso_toPair _ _ _ _ _ _ _

@[reassoc]
theorem pairMor_proj₁ (a b : A) :
    L.pairMor a b ≫ D.pair.proj₁ _ _ = L.readLabel (a := a) (K.π (pairObj a b) 0) :=
  D.pair.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem pairMor_proj₂ (a b : A) :
    L.pairMor a b ≫ D.pair.proj₂ _ _ = L.readLabel (a := b) (K.π (pairObj a b) 1) :=
  D.pair.toPair_proj₂ _ _ _ _ _ _ _

/-- The labelled discs exchanged. -/
theorem pairMor_swap (a b : A) :
    L.pairMor a b ≫ D.swapMor _ _ =
      comapHom (StripMultiplication.swapS K a b) ≫ L.pairMor b a := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (D.pair.toPair_proj₁ _ _ _ _ _ _ _)).trans (L.pairMor_proj₂ a b))).trans ?_
    rw [Category.assoc, pairMor_proj₁]
    exact ((L.readLabel_comp _ _).trans
      (congrArg L.readLabel (StripMultiplication.swapS_π_zero K a b))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (D.pair.toPair_proj₂ _ _ _ _ _ _ _)).trans (L.pairMor_proj₁ a b))).trans ?_
    rw [Category.assoc, pairMor_proj₂]
    exact ((L.readLabel_comp _ _).trans
      (congrArg L.readLabel (StripMultiplication.swapS_π_one K a b))).symm

variable [MonoidalCategory A] (S : StripMultiplication K)

theorem base_mulS (a b : A) :
    Hom.base (L.pairMor a b ≫ D.toMul _ _) =
      Hom.base (L.readLabel (a := a ⊗ b) (S.mulS (pairObj a b))) :=
  L.ofTwo_mul

/-- The product of labelled discs is the disc of the product. -/
def mulIso (a b : A) :
    (D.mul.obj (L.label.obj a)).obj (L.label.obj b) ≅ L.label.obj (a ⊗ b) :=
  have := L.isIso_readLabel (a := a ⊗ b) (S.mulS (pairObj a b))
    (inferInstanceAs (IsIso (Hom.fibre (S.mulS (pairObj a b)))))
  pathCompare (L.pairMor a b ≫ D.toMul _ _) (L.readLabel (a := a ⊗ b) (S.mulS (pairObj a b)))
    ((Path.refl _).cast rfl (L.base_mulS S a b).symm)

@[reassoc]
theorem comp_mulIso (a b : A) :
    L.pairMor a b ≫ D.toMul _ _ ≫ lift (L.mulIso S a b).hom =
      L.readLabel (a := a ⊗ b) (S.mulS (pairObj a b)) := by
  have := L.isIso_readLabel (a := a ⊗ b) (S.mulS (pairObj a b))
    (inferInstanceAs (IsIso (Hom.fibre (S.mulS (pairObj a b)))))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_
    (move_comp_lift_pathCompare (n := L.pairMor a b ≫ D.toMul _ _)
      (n' := L.readLabel (a := a ⊗ b) (S.mulS (pairObj a b)))
      ((Path.refl _).cast rfl (L.base_mulS S a b).symm)))
  exact congrArg (· ≫ lift (L.mulIso S a b).hom) (move_eq_self (L.pairMor a b ≫ D.toMul _ _)
    ((Path.refl _).cast rfl (L.base_mulS S a b).symm) fun _ => rfl).symm

theorem base_unit :
    Hom.base (D.toPoint (W := comapElement (K.pt 0 Fin.elim0)) L.ofNone ≫ D.toOne) =
      Hom.base (L.readLabel (a := 𝟙_ A) (K.ofNatIso S.unit Fin.elim0)) :=
  L.ofNone_one

/-- The empty disc is the disc of the unit. -/
def oneIso : D.one ≅ L.label.obj (𝟙_ A) :=
  have := L.isIso_readLabel (a := 𝟙_ A) (K.ofNatIso S.unit Fin.elim0)
    (inferInstanceAs (IsIso (Hom.fibre (K.ofNatIso S.unit Fin.elim0))))
  pathCompare (D.toPoint (W := comapElement (K.pt 0 Fin.elim0)) L.ofNone ≫ D.toOne)
    (L.readLabel (a := 𝟙_ A) (K.ofNatIso S.unit Fin.elim0))
    ((Path.refl _).cast rfl (L.base_unit S).symm)

/-- The empty disc under a plane, in labels. -/
theorem comp_oneIso {Z : (F.comap (hC := hC) Φ hΦ hP).Elements} (g : Z ⟶ K.pt 0 Fin.elim0)
    (f : Φ.obj Z.base.1 ⟶ D.none.1) :
    D.toPoint (W := comapElement Z) f ≫ D.toOne ≫ lift (L.oneIso S).hom =
      L.readLabel (g ≫ K.ofNatIso S.unit Fin.elim0) := by
  have := L.isIso_readLabel (a := 𝟙_ A) (K.ofNatIso S.unit Fin.elim0)
    (inferInstanceAs (IsIso (Hom.fibre (K.ofNatIso S.unit Fin.elim0))))
  refine Eq.trans ?_ (L.readLabel_comp g (K.ofNatIso S.unit Fin.elim0))
  refine Eq.trans ?_ (congrArg (comapHom g ≫ ·)
    (move_comp_lift_pathCompare
      (n := D.toPoint (W := comapElement (K.pt 0 Fin.elim0)) L.ofNone ≫ D.toOne)
      (n' := L.readLabel (a := 𝟙_ A) (K.ofNatIso S.unit Fin.elim0))
      ((Path.refl _).cast rfl (L.base_unit S).symm)))
  refine Eq.trans ?_ (congrArg (fun m => comapHom g ≫ m ≫ lift (L.oneIso S).hom)
    (move_eq_self (D.toPoint (W := comapElement (K.pt 0 Fin.elim0)) L.ofNone ≫ D.toOne)
      ((Path.refl _).cast rfl (L.base_unit S).symm) fun _ => rfl).symm)
  refine Eq.trans ?_ (congrArg (comapHom g ≫ ·) (Category.assoc _ _ _).symm)
  exact (congrArg (· ≫ _) (D.point_ext _ _)).trans (Category.assoc _ _ _)

omit [MonoidalCategory A] in
/-- Two labelled discs with labels changed by maps. -/
theorem pairMor_natural {a a' b b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    comapHom (lift ((K.mult 2).map (pairHom f g))) ≫ L.pairMor a' b' =
      L.pairMor a b ≫ D.pair.liftMap (L.label.map f) (L.label.map g) := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁, pairMor_proj₁, pairMor_proj₁_assoc]
    exact (L.readLabel_comp _ _).trans
      ((congrArg L.readLabel (K.lift_comp_π (pairHom f g) 0)).trans (L.readLabel_lift _ f).symm)
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂, pairMor_proj₂, pairMor_proj₂_assoc]
    exact (L.readLabel_comp _ _).trans
      ((congrArg L.readLabel (K.lift_comp_π (pairHom f g) 1)).trans (L.readLabel_lift _ g).symm)

omit [MonoidalCategory A] in
/-- A morphism moved back is the morphism it was moved from. -/
theorem move_back {X Y : (F.comap (hC := hC) Φ hΦ hP).Elements} {m n : X ⟶ Y}
    {g g' : X.base.1 ⟶ Y.base.1} (γ : Path (Hom.base m) g) (e : move m γ = n)
    (δ : Path (Hom.base n) g') (h : ∀ t, δ t = γ (σ t)) : move n δ = m := by
  subst e
  refine (move_ext rfl δ γ.symm h).trans ((move_trans m γ γ.symm).trans ?_)
  exact (move_congr m ⟨(Path.Homotopy.reflTransSymm γ).symm⟩).trans (move_refl m)

section Braiding

variable [BraidedCategory A] [Canon.BalancedBraided A]
  (hS : S.HasCells (fun a b c => α_ a b c) (fun a => λ_ a) (fun a => ρ_ a) (fun a b => β_ a b)
    fun a => Canon.BalancedBraided.twist a)

include hS in
/-- **The exchange of labelled discs is the braiding**, when it moves the product as the isotopy
of the braiding. -/
theorem braid_mulIso (hβ : ∀ t, L.ofTwo ≫ D.braidPath t =
      Φ.map (braidIsotopy t).toHom ≫ L.ofOne) (a b : A) :
    (D.braid (L.label.obj a) (L.label.obj b)).hom ≫ (L.mulIso S b a).hom =
      (L.mulIso S a b).hom ≫ L.label.map (β_ a b).hom := by
  have := isIso_move (D.toMul (L.label.obj a) (L.label.obj b)) D.braidPath
  refine lift_injective_comp (L.pairMor a b ≫ move (D.toMul _ _) D.braidPath) ?_
  refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (lift_comp_lift _ _))
  simp only [Category.assoc]
  refine (congrArg (L.pairMor a b ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (move_comp_lift_pathCompare (n := D.toMul (L.label.obj a) (L.label.obj b))
      (n' := D.swapMor _ _ ≫ D.toMul (L.label.obj b) (L.label.obj a)) D.braidPath)))).trans ?_
  rw [Category.assoc, ← Category.assoc (L.pairMor a b), L.pairMor_swap, Category.assoc,
    L.comp_mulIso]
  refine (L.readLabel_comp _ _).trans ?_
  let n₀ := S.mulS (pairObj a b) ≫ lift (K.one.map (β_ a b).hom)
  let n₁ := StripMultiplication.swapS K a b ≫ S.mulS (pairObj b a)
  let γ := familyPath (H := fun t => braidIsotopy (σ t))
    (isTame_braidIsotopy.comp_right unitInterval.continuous_symm) (a := Hom.base n₁)
    (b := (braidIsotopy 0).toHom)
    (by rw [unitInterval.symm_zero, StripMultiplication.braidIsotopy_one', ← S.swapS_mulS_base a b])
    (by rw [unitInterval.symm_one])
  have e : move n₁ γ = n₀ := hS.braiding a b _ γ fun _ => rfl
  let γ' := γ.symm.cast (congrArg Hom.base e).symm (rfl : Hom.base n₁ = _)
  have hn : (L.pairMor a b ≫ D.toMul _ _) ≫ lift (L.mulIso S a b).hom ≫
      lift (L.label.map (β_ a b).hom) = L.readLabel n₀ :=
    (Category.assoc _ _ _).trans ((congrArg (L.pairMor a b ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.comp_mulIso S a b)).trans
        (L.readLabel_lift _ _))))
  let δ := pathPostcomp hC'
    (pathPrecomp hC' (Hom.base (L.pairMor a b)) D.braidPath rfl rfl :
      Path (Hom.base (L.pairMor a b ≫ D.toMul (L.label.obj a) (L.label.obj b))) _)
    (Hom.base (lift (L.mulIso S a b).hom ≫ lift (L.label.map (β_ a b).hom))) rfl rfl
  symm
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (comp_move (L.pairMor a b) (D.toMul _ _) D.braidPath)).trans (move_comp _ _ _))).trans ?_
  refine (move_ext hn δ (δ.cast (congrArg Hom.base hn).symm rfl) fun _ => rfl).trans ?_
  refine (L.move_readLabel n₀ γ' _ fun t => ?_).trans
    (congrArg L.readLabel (move_back γ e γ' fun _ => rfl))
  refine (Eq.trans ?_ (hβ t)).trans
    (congrArg (fun f => Φ.map (PlanesEmbedding.toHom f) ≫ L.ofOne)
      (congrArg braidIsotopy (unitInterval.symm_symm t).symm))
  show (L.ofTwo ≫ D.braidPath t) ≫ (𝟙 D.disc.1 ≫ 𝟙 D.disc.1) = _
  exact (congrArg (fun f => (L.ofTwo ≫ D.braidPath t) ≫ f) (Category.id_comp _)).trans
    (Category.comp_id _)

omit [MonoidalCategory A] in
/-- No disc added after a labelled disc. -/
def addRightMor {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = 𝟙 D.disc.1) (h₂ : addOne ≫ D.pair.snd = forget ≫ D.oneMap) (a : A) :
    (⟨D.disc, L.label.obj a⟩ : F.Elements) ⟶ D.pair.pt (L.label.obj a) D.one :=
  D.pair.toPair (L.label.obj a) D.one (𝟙 _)
    (D.toPoint (W := ⟨D.disc, L.label.obj a⟩) forget ≫ D.toOne) addOne h₁ h₂

omit [MonoidalCategory A] in
instance isIso_addRightMor {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = 𝟙 D.disc.1) (h₂ : addOne ≫ D.pair.snd = forget ≫ D.oneMap) (a : A) :
    IsIso (Hom.fibre (L.addRightMor h₁ h₂ a)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

include hS in
/-- **No disc after a disc is the right unitor**, when the product with it moves to the disc as
the isotopy of the unit. -/
theorem unitRight_eq {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = 𝟙 D.disc.1) (h₂ : addOne ≫ D.pair.snd = forget ≫ D.oneMap)
    (p : Path (addOne ≫ D.mulMap) (𝟙 D.disc.1))
    (hp : ∀ t, L.ofOne ≫ p t = Φ.map (unitIsotopy .negExp (σ t)).toHom ≫ L.ofOne) (a : A) :
    (pathCompare (L.addRightMor h₁ h₂ a ≫ D.toMul _ _)
      (𝟙 (⟨D.disc, L.label.obj a⟩ : F.Elements)) p).hom =
      (D.mul.obj (L.label.obj a)).map (L.oneIso S).hom ≫
        (L.mulIso S a (𝟙_ A)).hom ≫ L.label.map (ρ_ a).hom := by
  let x : Fin 1 → A := Fin.cons a Fin.elim0
  let r : K.pt 1 x ⟶ K.pt 2 (pairObj a (𝟙_ A)) := S.unitRightS x
  let j := L.readLabel (a := a) (K.π x 0)
  let Q := L.addRightMor h₁ h₂ a
  have := L.isIso_readLabel (a := a) (K.π x 0) (inferInstanceAs (IsIso (Hom.fibre (K.π x 0))))
  have := isIso_move (Q ≫ D.toMul _ _) p
  refine lift_injective_comp (j ≫ move (Q ≫ D.toMul _ _) p) ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (move_comp_lift_pathCompare
    (n := Q ≫ D.toMul _ _) (n' := 𝟙 (⟨D.disc, L.label.obj a⟩ : F.Elements)) p)).trans
      (Category.comp_id j))).trans ?_
  have hq : (j ≫ Q) ≫ D.pair.liftMap (𝟙 (L.label.obj a)) (L.oneIso S).hom =
      comapHom r ≫ L.pairMor a (𝟙_ A) := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        reassoc_of% (show Q ≫ D.pair.proj₁ _ _ = _ from D.pair.toPair_proj₁ _ _ _ _ _ _ _),
          L.pairMor_proj₁]
      refine Eq.trans ?_ ((L.readLabel_comp _ _).trans
        (congrArg L.readLabel (S.unitRightS_π_zero a))).symm
      exact (congrArg (j ≫ ·) (lift_id _)).trans (Category.comp_id j)
    · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        reassoc_of% (show Q ≫ D.pair.proj₂ _ _ = _ from D.pair.toPair_proj₂ _ _ _ _ _ _ _),
          L.pairMor_proj₂]
      refine Eq.trans ?_ ((L.readLabel_comp _ _).trans
        (congrArg L.readLabel (S.unitRightS_π_one a))).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (D.point_ext _
        (D.toPoint (W := comapElement (K.pt 1 x)) (Hom.base j ≫ forget)))).trans
          (L.comp_oneIso S _ (Hom.base j ≫ forget)))
  let n₀ := (r ≫ S.mulS (pairObj a (𝟙_ A))) ≫ lift (K.one.map (ρ_ a).hom)
  let u := (D.mul.obj (L.label.obj a)).map (L.oneIso S).hom
  let l := lift u ≫ lift (L.mulIso S a (𝟙_ A)).hom ≫ lift (L.label.map (ρ_ a).hom)
  have hn : (j ≫ Q ≫ D.toMul _ _) ≫ l = L.readLabel (a := a) n₀ := by
    refine Eq.trans ?_ (L.readLabel_lift (r ≫ S.mulS (pairObj a (𝟙_ A))) (ρ_ a).hom)
    refine Eq.trans ?_ (congrArg (· ≫ _) (L.readLabel_comp r _))
    refine Eq.trans ?_ (congrArg (fun m => (_ ≫ m) ≫ _) (L.comp_mulIso S a (𝟙_ A)))
    refine Eq.trans ?_ (congrArg (fun m => m ≫ _) (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (fun m => (m ≫ _) ≫ _) hq)
    simp only [Category.assoc]
    refine (congrArg (fun m => j ≫ Q ≫ m)
      (D.pair.liftMap_toAlong_assoc D.mulMap (𝟙 (L.label.obj a)) (L.oneIso S).hom _).symm).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (Q ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).symm
  let γ := familyPath (H := fun t => unitIsotopy .negExp t) (isTame_unitIsotopy _)
    (a := Hom.base (K.π x (0 : Fin 1))) (b := Hom.base n₀)
    (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero)
    ((Category.comp_id _).trans planesRightUnitPath.target.symm)
  have e : move (K.π x (0 : Fin 1)) γ = n₀ := ((hS.unit_right a).eq_of_base
    (RowEq.of_family (fun t => isAxial_unitIsotopy _ t) (isTame_unitIsotopy _) γ fun _ => rfl)
    rfl).symm
  let γ' := γ.symm.cast (congrArg Hom.base e).symm (rfl : Hom.base (K.π x (0 : Fin 1)) = _)
  let δ := pathPostcomp hC' (pathPrecomp hC' (Hom.base j) p rfl rfl :
    Path (Hom.base (j ≫ Q ≫ D.toMul _ _)) _) (Hom.base l) rfl rfl
  symm
  refine (congrArg (_ ≫ ·) ((lift_comp_lift _ _).symm.trans
    (congrArg (lift u ≫ ·) (lift_comp_lift _ _).symm))).trans ?_
  refine ((congrArg (· ≫ l) (comp_move j (Q ≫ D.toMul _ _) p)).trans (move_comp _ _ _)).trans ?_
  refine (move_ext hn δ (δ.cast (congrArg Hom.base hn).symm rfl) fun _ => rfl).trans ?_
  refine (L.move_readLabel n₀ γ' _ fun t => ?_).trans
    (congrArg L.readLabel (move_back γ e γ' fun _ => rfl))
  show ((Φ.map (planeProj 0) ≫ L.ofOne) ≫ p t) ≫ (𝟙 D.disc.1 ≫ 𝟙 D.disc.1 ≫ 𝟙 D.disc.1) =
    Φ.map (unitIsotopy .negExp (σ t)).toHom ≫ L.ofOne
  simp only [Category.comp_id, planeProj_zero, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hp t

omit [MonoidalCategory A] in
/-- No disc added before a labelled disc. -/
def addLeftMor {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = forget ≫ D.oneMap) (h₂ : addOne ≫ D.pair.snd = 𝟙 D.disc.1) (a : A) :
    (⟨D.disc, L.label.obj a⟩ : F.Elements) ⟶ D.pair.pt D.one (L.label.obj a) :=
  D.pair.toPair D.one (L.label.obj a)
    (D.toPoint (W := ⟨D.disc, L.label.obj a⟩) forget ≫ D.toOne) (𝟙 _) addOne h₁ h₂

omit [MonoidalCategory A] in
instance isIso_addLeftMor {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = forget ≫ D.oneMap) (h₂ : addOne ≫ D.pair.snd = 𝟙 D.disc.1) (a : A) :
    IsIso (Hom.fibre (L.addLeftMor h₁ h₂ a)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

include hS in
/-- **No disc before a disc is the left unitor**, when the product with it moves to the disc as
the isotopy of the unit. -/
theorem unitLeft_eq {addOne : D.disc.1 ⟶ D.two.1} {forget : D.disc.1 ⟶ D.none.1}
    (h₁ : addOne ≫ D.pair.fst = forget ≫ D.oneMap) (h₂ : addOne ≫ D.pair.snd = 𝟙 D.disc.1)
    (p : Path (addOne ≫ D.mulMap) (𝟙 D.disc.1))
    (hp : ∀ t, L.ofOne ≫ p t = Φ.map (unitIsotopy .exp (σ t)).toHom ≫ L.ofOne) (a : A) :
    (pathCompare (L.addLeftMor h₁ h₂ a ≫ D.toMul _ _)
      (𝟙 (⟨D.disc, L.label.obj a⟩ : F.Elements)) p).hom =
      (D.mul.map (L.oneIso S).hom).app (L.label.obj a) ≫
        (L.mulIso S (𝟙_ A) a).hom ≫ L.label.map (λ_ a).hom := by
  let x : Fin 1 → A := Fin.cons a Fin.elim0
  let r : K.pt 1 x ⟶ K.pt 2 (pairObj (𝟙_ A) a) := S.unitLeftS x
  let j := L.readLabel (a := a) (K.π x 0)
  let Q := L.addLeftMor h₁ h₂ a
  have := L.isIso_readLabel (a := a) (K.π x 0) (inferInstanceAs (IsIso (Hom.fibre (K.π x 0))))
  have := isIso_move (Q ≫ D.toMul _ _) p
  refine lift_injective_comp (j ≫ move (Q ≫ D.toMul _ _) p) ?_
  refine ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (move_comp_lift_pathCompare
    (n := Q ≫ D.toMul _ _) (n' := 𝟙 (⟨D.disc, L.label.obj a⟩ : F.Elements)) p)).trans
      (Category.comp_id j))).trans ?_
  have hq : (j ≫ Q) ≫ D.pair.liftMap (L.oneIso S).hom (𝟙 (L.label.obj a)) =
      comapHom r ≫ L.pairMor (𝟙_ A) a := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        reassoc_of% (show Q ≫ D.pair.proj₁ _ _ = _ from D.pair.toPair_proj₁ _ _ _ _ _ _ _),
          L.pairMor_proj₁]
      refine Eq.trans ?_ ((L.readLabel_comp _ _).trans
        (congrArg L.readLabel (S.unitLeftS_π_zero a))).symm
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (D.point_ext _
        (D.toPoint (W := comapElement (K.pt 1 x)) (Hom.base j ≫ forget)))).trans
          (L.comp_oneIso S _ (Hom.base j ≫ forget)))
    · rw [Category.assoc, Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        reassoc_of% (show Q ≫ D.pair.proj₂ _ _ = _ from D.pair.toPair_proj₂ _ _ _ _ _ _ _),
          L.pairMor_proj₂]
      refine Eq.trans ?_ ((L.readLabel_comp _ _).trans
        (congrArg L.readLabel (S.unitLeftS_π_one a))).symm
      exact (congrArg (j ≫ ·) (lift_id _)).trans (Category.comp_id j)
  let n₀ := (r ≫ S.mulS (pairObj (𝟙_ A) a)) ≫ lift (K.one.map (λ_ a).hom)
  let u := (D.mul.map (L.oneIso S).hom).app (L.label.obj a)
  let l := lift u ≫ lift (L.mulIso S (𝟙_ A) a).hom ≫ lift (L.label.map (λ_ a).hom)
  have hn : (j ≫ Q ≫ D.toMul _ _) ≫ l = L.readLabel (a := a) n₀ := by
    refine Eq.trans ?_ (L.readLabel_lift (r ≫ S.mulS (pairObj (𝟙_ A) a)) (λ_ a).hom)
    refine Eq.trans ?_ (congrArg (· ≫ _) (L.readLabel_comp r _))
    refine Eq.trans ?_ (congrArg (fun m => (_ ≫ m) ≫ _) (L.comp_mulIso S (𝟙_ A) a))
    refine Eq.trans ?_ (congrArg (fun m => m ≫ _) (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (fun m => (m ≫ _) ≫ _) hq)
    simp only [Category.assoc]
    refine (congrArg (fun m => j ≫ Q ≫ m)
      (D.pair.liftMap_toAlong_assoc D.mulMap (L.oneIso S).hom (𝟙 (L.label.obj a)) _).symm).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (j ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (Q ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).symm
  let γ := familyPath (H := fun t => unitIsotopy .exp t) (isTame_unitIsotopy _)
    (a := Hom.base (K.π x (0 : Fin 1))) (b := Hom.base n₀)
    (by rw [unitIsotopy_zero, PlanesEmbedding.toHom_refl]; exact planeProj_zero)
    ((Category.comp_id _).trans planesLeftUnitPath.target.symm)
  have e : move (K.π x (0 : Fin 1)) γ = n₀ := ((hS.unit_left a).eq_of_base
    (RowEq.of_family (fun t => isAxial_unitIsotopy _ t) (isTame_unitIsotopy _) γ fun _ => rfl)
    rfl).symm
  let γ' := γ.symm.cast (congrArg Hom.base e).symm (rfl : Hom.base (K.π x (0 : Fin 1)) = _)
  let δ := pathPostcomp hC' (pathPrecomp hC' (Hom.base j) p rfl rfl :
    Path (Hom.base (j ≫ Q ≫ D.toMul _ _)) _) (Hom.base l) rfl rfl
  symm
  refine (congrArg (_ ≫ ·) ((lift_comp_lift _ _).symm.trans
    (congrArg (lift u ≫ ·) (lift_comp_lift _ _).symm))).trans ?_
  refine ((congrArg (· ≫ l) (comp_move j (Q ≫ D.toMul _ _) p)).trans (move_comp _ _ _)).trans ?_
  refine (move_ext hn δ (δ.cast (congrArg Hom.base hn).symm rfl) fun _ => rfl).trans ?_
  refine (L.move_readLabel n₀ γ' _ fun t => ?_).trans
    (congrArg L.readLabel (move_back γ e γ' fun _ => rfl))
  show ((Φ.map (planeProj 0) ≫ L.ofOne) ≫ p t) ≫ (𝟙 D.disc.1 ≫ 𝟙 D.disc.1 ≫ 𝟙 D.disc.1) =
    Φ.map (unitIsotopy .exp (σ t)).toHom ≫ L.ofOne
  simp only [Category.comp_id, planeProj_zero, CategoryTheory.Functor.map_id, Category.id_comp]
  exact hp t

end Braiding

end DiscLabels

end FactorizationHomology.Bridge

end
