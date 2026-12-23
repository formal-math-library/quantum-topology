/-
The morphisms of renumbering, pair and drop on coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ConfigModel
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Coordinates
import Canon.Other.Proofs.FactorizationHomology.Balanced

/-!
# Generators on coordinates

From a multiplication and a unit at two discs in one and at no disc in one, the morphisms over
renumbering, over two discs in the first and over forgetting the first, with their coordinates.

## Main definitions

* `FactorizationHomology.Bridge.PlaneMultiplication`: a multiplication and a unit.
* `PlaneMultiplication.relabelHom`, `fuseHom`, `dropHom`: the three generators.
* `PlaneMultiplication.mulAt`, `unitAt`: the coordinates that they have.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  (K : PlaneCoordinates F A)

/-- A multiplication at two round discs in one and a unit at no disc in one, natural. -/
structure PlaneMultiplication where
  /-- The multiplication. -/
  mul : ∀ x : Fin 2 → A, K.pt 2 x ⟶ K.val (x 0 ⊗ x 1)
  mul_base : ∀ x, Hom.base (mul x) = configHom (DiscConfiguration.pair 0)
  isIso_mul : ∀ x, IsIso (Hom.fibre (mul x))
  mul_natural : ∀ {x y : Fin 2 → A} (φ : x ⟶ y),
    Elements.lift ((K.mult 2).map φ) ≫ mul y =
      mul x ≫ Elements.lift (K.one.map (φ 0 ⊗ₘ φ 1))
  /-- The unit. -/
  unit : ∀ x : Fin 0 → A, K.pt 0 x ⟶ K.val (𝟙_ A)
  unit_base : ∀ x, Hom.base (unit x) = configHom (DiscConfiguration.drop 0)
  isIso_unit : ∀ x, IsIso (Hom.fibre (unit x))
  unit_natural : ∀ {x y : Fin 0 → A} (φ : x ⟶ y),
    Elements.lift ((K.mult 0).map φ) ≫ unit y = unit x

theorem elim0_injective {n : ℕ} : Function.Injective (Fin.elim0 : Fin 0 → Fin n) :=
  fun i => i.elim0

namespace PlaneMultiplication

variable {K} (O : PlaneMultiplication K) {l n r : ℕ}

/-- The multiplication, compared with an equal object. -/
def mulTo (y : Fin 2 → A) {a : A} (h : y 0 ⊗ y 1 = a) : K.pt 2 y ⟶ K.val a :=
  O.mul y ≫ Elements.lift (K.one.map (eqToHom h))

theorem mulTo_rfl (y : Fin 2 → A) : O.mulTo y rfl = O.mul y := by
  rw [mulTo, eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

theorem mulTo_base (y : Fin 2 → A) {a : A} (h : y 0 ⊗ y 1 = a) :
    Hom.base (O.mulTo y h) = configHom (DiscConfiguration.pair 0) :=
  (Category.comp_id _).trans (O.mul_base y)

theorem isIso_mulTo (y : Fin 2 → A) {a : A} (h : y 0 ⊗ y 1 = a) :
    IsIso (Hom.fibre (O.mulTo y h)) := by
  subst h
  rw [O.mulTo_rfl]
  exact O.isIso_mul y

/-- The product of two chosen coordinates. -/
def mulAt (x : Fin n → A) (σ : Fin 2 → Fin n) (hσ : Function.Injective σ) {a : A}
    (h : x (σ 0) ⊗ x (σ 1) = a) : K.pt n x ⟶ K.val a :=
  K.sel σ hσ x _ (fun _ => rfl) ≫ O.mulTo _ h

theorem mulAt_base (x : Fin n → A) (σ : Fin 2 → Fin n) (hσ : Function.Injective σ) {a : A}
    (h : x (σ 0) ⊗ x (σ 1) = a) :
    Hom.base (O.mulAt x σ hσ h) = pick σ ≫ configHom (DiscConfiguration.pair 0) :=
  congrArg (pick σ ≫ ·) (O.mulTo_base _ h)

theorem mulAt_congr (x : Fin n → A) {σ σ' : Fin 2 → Fin n} (e : σ = σ')
    (hσ : Function.Injective σ) (hσ' : Function.Injective σ') {a : A}
    (h : x (σ 0) ⊗ x (σ 1) = a) (h' : x (σ' 0) ⊗ x (σ' 1) = a) :
    O.mulAt x σ hσ h = O.mulAt x σ' hσ' h' := by
  subst e
  rfl

/-- The product of two chosen coordinates along an equal choice. -/
theorem mulAt_eq (x : Fin n → A) {σ σ' : Fin 2 → Fin n} (e : σ = σ') {hσ : Function.Injective σ}
    {a : A} {h : x (σ 0) ⊗ x (σ 1) = a} :
    O.mulAt x σ hσ h = O.mulAt x σ' (e ▸ hσ) (e ▸ h) := by
  subst e
  rfl

@[reassoc]
theorem sel_mulTo {σ : Fin 2 → Fin n} (hσ : Function.Injective σ) (x : Fin n → A) (y : Fin 2 → A)
    (h : ∀ j, x (σ j) = y j) {a : A} (h' : y 0 ⊗ y 1 = a) :
    K.sel σ hσ x y h ≫ O.mulTo y h' = O.mulAt x σ hσ (by rw [h, h, h']) := by
  obtain rfl : y = fun j => x (σ j) := funext fun j => (h j).symm
  rfl

@[reassoc]
theorem sel_mulAt {σ : Fin n → Fin l} (hσ : Function.Injective σ) (x : Fin l → A) (y : Fin n → A)
    (h : ∀ j, x (σ j) = y j) {ρ : Fin 2 → Fin n} (hρ : Function.Injective ρ) {a : A}
    (h' : y (ρ 0) ⊗ y (ρ 1) = a) :
    K.sel σ hσ x y h ≫ O.mulAt y ρ hρ h' =
      O.mulAt x (σ ∘ ρ) (hσ.comp hρ) ((congrArg₂ (· ⊗ ·) (h _) (h _)).trans h') := by
  rw [mulAt, ← Category.assoc, K.sel_sel, sel_mulTo]

@[reassoc]
theorem lift_eqToHom_mulAt {x y : Fin n → A} (e : x = y) {σ : Fin 2 → Fin n}
    (hσ : Function.Injective σ) {a : A} (h : y (σ 0) ⊗ y (σ 1) = a) :
    Elements.lift ((K.mult n).map (eqToHom e)) ≫ O.mulAt y σ hσ h =
      O.mulAt x σ hσ (by rw [e]; exact h) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]

@[reassoc]
theorem mulAt_comp_lift (x : Fin n → A) {σ : Fin 2 → Fin n} (hσ : Function.Injective σ) {a b : A}
    (h : x (σ 0) ⊗ x (σ 1) = a) (e : a = b) :
    O.mulAt x σ hσ h ≫ Elements.lift (K.one.map (eqToHom e)) = O.mulAt x σ hσ (h.trans e) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

/-- The unit at a family of planes. -/
def unitAt (x : Fin n → A) {a : A} (h : 𝟙_ A = a) : K.pt n x ⟶ K.val a :=
  K.sel Fin.elim0 elim0_injective x Fin.elim0 (fun i => i.elim0) ≫
    O.unit Fin.elim0 ≫ Elements.lift (K.one.map (eqToHom h))

theorem unitAt_base (x : Fin n → A) {a : A} (h : 𝟙_ A = a) :
    Hom.base (O.unitAt x h) = pick Fin.elim0 ≫ configHom (DiscConfiguration.drop 0) :=
  congrArg (pick Fin.elim0 ≫ ·) ((Category.comp_id _).trans (O.unit_base _))

theorem isIso_unitTo {a : A} (h : 𝟙_ A = a) (x : Fin 0 → A) :
    IsIso (Hom.fibre (O.unit x ≫ Elements.lift (K.one.map (eqToHom h)))) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]
  exact O.isIso_unit x

theorem isIso_fibre_comp {X Y Z : F.Elements} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (Hom.fibre f)]
    [IsIso (Hom.fibre g)] : IsIso (Hom.fibre (f ≫ g)) := by
  rw [comp_fibre]
  exact IsIso.comp_isIso' ((F.mapComp (Hom.base f) (Hom.base g) _ rfl).app X.fibre).isIso_hom
    inferInstance

theorem isIso_mulAt (x : Fin n → A) {σ : Fin 2 → Fin n} (hσ : Function.Injective σ) {a : A}
    (h : x (σ 0) ⊗ x (σ 1) = a) : IsIso (Hom.fibre (O.mulAt x σ hσ h)) :=
  have := O.isIso_mulTo (fun j => x (σ j)) h
  isIso_fibre_comp _ _

theorem isIso_unitAt (x : Fin n → A) {a : A} (h : 𝟙_ A = a) :
    IsIso (Hom.fibre (O.unitAt x h)) :=
  have := O.isIso_unitTo h (Fin.elim0 : Fin 0 → A)
  isIso_fibre_comp _ _

@[reassoc]
theorem sel_unitAt {σ : Fin n → Fin l} (hσ : Function.Injective σ) (x : Fin l → A) (y : Fin n → A)
    (h : ∀ j, x (σ j) = y j) {a : A} (h' : 𝟙_ A = a) :
    K.sel σ hσ x y h ≫ O.unitAt y h' = O.unitAt x h' := by
  rw [unitAt, ← Category.assoc, K.sel_sel]
  simp only [show σ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun i => i.elim0]
  rfl

@[reassoc]
theorem lift_eqToHom_unitAt {x y : Fin n → A} (e : x = y) {a : A} (h : 𝟙_ A = a) :
    Elements.lift ((K.mult n).map (eqToHom e)) ≫ O.unitAt y h = O.unitAt x h := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]

/-! ### The generators -/

variable (K) in
/-- Renumbering. -/
def relabelHom (τ : Equiv.Perm (Fin r)) (X : Fin r → A) : K.pt r (X ∘ τ) ⟶ K.pt r X :=
  K.ofProj (configHom (DiscConfiguration.relabel τ))
    (fun j => K.πTo (X ∘ τ) (τ.symm j) (congrArg X (τ.apply_symm_apply j)))
    fun _ => (congrArg (· ≫ _) (configHom_relabel τ)).trans
      ((pick_comp _ _ τ.symm.injective (Function.injective_of_subsingleton _)).trans
        (K.πTo_base _ _ _).symm)

omit [MonoidalCategory A] in
theorem relabelHom_eq_sel (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    relabelHom K τ X = K.sel τ.symm τ.symm.injective (X ∘ τ) X
      fun j => congrArg X (τ.apply_symm_apply j) :=
  K.hom_ext fun j => (K.ofProj_π _ _ _ j).trans (K.sel_π _ _ _ _ j).symm

instance isIso_relabelHom (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    IsIso (Hom.fibre (relabelHom K τ X)) :=
  K.isIso_ofProj _ _ _

/-- The base of a coordinate of two discs in the first one. -/
theorem fuse_base_comp_planeProj (x : Fin (r + 2) → A) (j : Fin (r + 1)) :
    configHom (DiscConfiguration.pair r) ≫ planeProj j = Hom.base (Fin.cases
      (motive := fun j => K.pt (r + 2) x ⟶ K.val ((DiscTuple.merge A r).obj x j))
      (O.mulAt x (firstTwo r) (firstTwo_injective r) rfl)
      (fun j => K.π x j.succ.succ) j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (pair_comp_planeProj_zero r).trans (O.mulAt_base _ _ _ _).symm
  · exact pair_comp_planeProj_succ j

/-- Two discs in the first one take the product. -/
def fuseHom (x : Fin (r + 2) → A) : K.pt (r + 2) x ⟶ K.pt (r + 1) ((DiscTuple.merge A r).obj x) :=
  K.ofProj (configHom (DiscConfiguration.pair r)) _ (O.fuse_base_comp_planeProj x)

@[reassoc (attr := simp)]
theorem fuseHom_πTo_zero (x : Fin (r + 2) → A) {a : A}
    (h : (DiscTuple.merge A r).obj x 0 = a) :
    O.fuseHom x ≫ K.πTo _ 0 h = O.mulAt x (firstTwo r) (firstTwo_injective r) h := by
  subst h
  rw [K.πTo_rfl]
  exact K.ofProj_π _ _ _ 0

@[reassoc (attr := simp)]
theorem fuseHom_πTo_succ (x : Fin (r + 2) → A) (j : Fin r) {a : A}
    (h : (DiscTuple.merge A r).obj x j.succ = a) :
    O.fuseHom x ≫ K.πTo _ j.succ h = K.πTo x j.succ.succ h := by
  subst h
  rw [K.πTo_rfl]
  exact (K.ofProj_π _ _ _ j.succ).trans (K.πTo_rfl _ _).symm

instance isIso_fuseHom (x : Fin (r + 2) → A) : IsIso (Hom.fibre (O.fuseHom x)) :=
  have : ∀ j, IsIso (Hom.fibre (Fin.cases
      (motive := fun j => K.pt (r + 2) x ⟶ K.val ((DiscTuple.merge A r).obj x j))
      (O.mulAt x (firstTwo r) (firstTwo_injective r) rfl) (fun j => K.π x j.succ.succ) j)) :=
    Fin.cases (O.isIso_mulAt _ _ _) fun j => inferInstanceAs (IsIso (Hom.fibre (K.π x j.succ.succ)))
  K.isIso_ofProj _ _ _

/-- The base of a coordinate of forgetting the first disc. -/
theorem drop_base_comp_planeProj (x : Fin r → A) (j : Fin (r + 1)) :
    configHom (DiscConfiguration.drop r) ≫ planeProj j = Hom.base (Fin.cases
      (motive := fun j => K.pt r x ⟶ K.val ((DiscTuple.addUnit A r).obj x j))
      (O.unitAt x rfl) (fun j => K.π x j) j) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · exact (drop_comp_planeProj_zero r).trans (O.unitAt_base _ _).symm
  · exact drop_comp_planeProj_succ j

/-- An empty first disc takes the unit. -/
def dropHom (x : Fin r → A) : K.pt r x ⟶ K.pt (r + 1) ((DiscTuple.addUnit A r).obj x) :=
  K.ofProj (configHom (DiscConfiguration.drop r)) _ (O.drop_base_comp_planeProj x)

@[reassoc (attr := simp)]
theorem dropHom_πTo_zero (x : Fin r → A) {a : A}
    (h : (DiscTuple.addUnit A r).obj x 0 = a) :
    O.dropHom x ≫ K.πTo _ 0 h = O.unitAt x h := by
  subst h
  rw [K.πTo_rfl]
  exact K.ofProj_π _ _ _ 0

@[reassoc (attr := simp)]
theorem dropHom_πTo_succ (x : Fin r → A) (j : Fin r) {a : A}
    (h : (DiscTuple.addUnit A r).obj x j.succ = a) :
    O.dropHom x ≫ K.πTo _ j.succ h = K.πTo x j h := by
  subst h
  rw [K.πTo_rfl]
  exact (K.ofProj_π _ _ _ j.succ).trans (K.πTo_rfl _ _).symm

instance isIso_dropHom (x : Fin r → A) : IsIso (Hom.fibre (O.dropHom x)) :=
  have : ∀ j, IsIso (Hom.fibre (Fin.cases
      (motive := fun j => K.pt r x ⟶ K.val ((DiscTuple.addUnit A r).obj x j))
      (O.unitAt x rfl) (fun j => K.π x j) j)) :=
    Fin.cases (O.isIso_unitAt _ _) fun j => inferInstanceAs (IsIso (Hom.fibre (K.π x j)))
  K.isIso_ofProj _ _ _

/-! ### Coordinates after the generators -/

end PlaneMultiplication

end FactorizationHomology.Bridge

end
