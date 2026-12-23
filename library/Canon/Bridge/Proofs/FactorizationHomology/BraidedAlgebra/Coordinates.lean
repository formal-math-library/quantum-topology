/-
Coordinates on the values at families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks

/-!
# Coordinates at families of planes

For a functor on families of oriented surfaces whose value at `n` planes has `n` coordinates in a
category `A`, read by the projections to one plane, morphisms into the values at families of
planes are given coordinate by coordinate.

## Main definitions

* `FactorizationHomology.Bridge.PlaneCoordinates`: the coordinates.
* `PlaneCoordinates.pt`, `PlaneCoordinates.val`, `PlaneCoordinates.π`: objects of given
  coordinates and their projections.
* `PlaneCoordinates.ofProj`: a morphism from its coordinates; `PlaneCoordinates.sel`: picking;
  `PlaneCoordinates.πTo`: a coordinate compared with an equal object.

## Main results

* `PlaneCoordinates.hom_ext`, `PlaneCoordinates.isIso_ofProj`.
-/

universe vA uA v u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  (F : DiskFunctor.{v, u} hC P) (A : Type uA) [Category.{vA} A]

/-- Coordinates in `A` at all families of planes, read by the projections to one plane. -/
structure PlaneCoordinates where
  mem : ∀ n, P (planes n)
  /-- One coordinate. -/
  one : A ⥤ F.obj ⟨planes 1, mem 1⟩
  /-- The object of given coordinates. -/
  mult : ∀ n, (Fin n → A) ⥤ F.obj ⟨planes n, mem n⟩
  /-- The projections read the coordinates. -/
  projIso : ∀ {n} (i : Fin n),
    mult n ⋙ F.app (X := ⟨planes n, mem n⟩) (Y := ⟨planes 1, mem 1⟩) (planeProj i) ≅
      Pi.eval (fun _ : Fin n => A) i ⋙ one
  /-- The projections are jointly fully faithful. -/
  fullyFaithful : ∀ n, (Functor.pi' fun i : Fin n =>
    F.app (X := ⟨planes n, mem n⟩) (Y := ⟨planes 1, mem 1⟩) (planeProj i)).FullyFaithful

namespace PlaneCoordinates

open DiskFunctor DiskFunctor.Elements

variable {F} {A} (K : PlaneCoordinates F A) {m n : ℕ}

/-- The family of `n` planes, with the property. -/
abbrev planesObj (n : ℕ) : {D : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false) // P D} :=
  ⟨planes n, K.mem n⟩

/-- The comparison of a morphism to planes followed by a projection. -/
abbrev compProj {X : F.Elements} (f : X.base.1 ⟶ planes n) (i : Fin n)
    {g : X.base.1 ⟶ planes 1} (h : f ≫ planeProj i = g) :=
  F.mapComp (D := X.base) (D' := K.planesObj n) (D'' := K.planesObj 1) f (planeProj i) g h

/-- The object of given coordinates. -/
abbrev pt (n : ℕ) (x : Fin n → A) : F.Elements :=
  ⟨⟨planes n, K.mem n⟩, (K.mult n).obj x⟩

/-- The object of one coordinate. -/
abbrev val (a : A) : F.Elements :=
  ⟨⟨planes 1, K.mem 1⟩, K.one.obj a⟩

/-- A coordinate. -/
def π (x : Fin n → A) (i : Fin n) : K.pt n x ⟶ K.val (x i) :=
  ⟨planeProj i, (K.projIso i).hom.app x⟩

@[simp]
theorem π_base (x : Fin n → A) (i : Fin n) : Hom.base (K.π x i) = planeProj i :=
  rfl

instance (x : Fin n → A) (i : Fin n) : IsIso (Hom.fibre (K.π x i)) :=
  ((K.projIso i).app x).isIso_hom

/-- Coordinates are natural. -/
@[reassoc]
theorem lift_comp_π {x y : Fin n → A} (φ : x ⟶ y) (i : Fin n) :
    Elements.lift ((K.mult n).map φ) ≫ K.π y i = K.π x i ≫ Elements.lift (K.one.map (φ i)) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) ((K.projIso i).hom.naturality φ)

theorem iso_conj {E : Type*} [Category E] {a b c d : E} (p : a ≅ b) (q : c ≅ d) (m : a ⟶ d) :
    p.hom ≫ (p.inv ≫ m ≫ q.inv) ≫ q.hom = m := by
  simp

section Ext

variable {X : F.Elements}

/-- The morphism into a family of planes with given coordinates. -/
def ofProj (f : X.base.1 ⟶ planes n) {x : Fin n → A} (c : ∀ i, X ⟶ K.val (x i))
    (h : ∀ i, f ≫ planeProj i = Hom.base (c i)) : X ⟶ K.pt n x :=
  ⟨f, (K.fullyFaithful n).preimage fun i =>
    (K.compProj f i (h i)).inv.app X.fibre ≫ Hom.fibre (c i) ≫
      (K.projIso i).inv.app x⟩

@[simp]
theorem ofProj_base (f : X.base.1 ⟶ planes n) {x : Fin n → A} (c : ∀ i, X ⟶ K.val (x i))
    (h : ∀ i, f ≫ planeProj i = Hom.base (c i)) : Hom.base (K.ofProj f c h) = f :=
  rfl

@[reassoc (attr := simp)]
theorem ofProj_π (f : X.base.1 ⟶ planes n) {x : Fin n → A} (c : ∀ i, X ⟶ K.val (x i))
    (h : ∀ i, f ≫ planeProj i = Hom.base (c i)) (i : Fin n) :
    K.ofProj f c h ≫ K.π x i = c i := by
  refine (Hom.comp_eq _ _ (h i)).trans (congrArg (Hom.mk _) ?_)
  have e := congrFun ((K.fullyFaithful n).map_preimage fun i =>
    (K.compProj f i (h i)).inv.app X.fibre ≫ Hom.fibre (c i) ≫
      (K.projIso i).inv.app x) i
  exact (congrArg (fun e => _ ≫ e ≫ _) e).trans
    (iso_conj ((K.compProj f i (h i)).app X.fibre) ((K.projIso i).app x) (Hom.fibre (c i)))

/-- Morphisms into a family of planes with the same coordinates are equal. -/
theorem hom_ext {x : Fin n → A} {g g' : X ⟶ K.pt n x}
    (hp : ∀ i, g ≫ K.π x i = g' ≫ K.π x i) : g = g' := by
  have h : Hom.base g = Hom.base g' := hom_ext_planeProj (f := Hom.base g) (g := Hom.base g')
    fun i => congrArg Hom.base (hp i)
  obtain ⟨f, a⟩ := g
  obtain ⟨f', b⟩ := g'
  dsimp only at h
  subst h
  exact congrArg (Hom.mk f) ((K.fullyFaithful n).map_injective
    (funext fun i => map_fibre_eq_of_comp_eq (K.π x i) (hp i)))

/-- A morphism with invertible coordinates is invertible. -/
theorem isIso_ofProj (f : X.base.1 ⟶ planes n) {x : Fin n → A} (c : ∀ i, X ⟶ K.val (x i))
    (h : ∀ i, f ≫ planeProj i = Hom.base (c i)) [∀ i, IsIso (Hom.fibre (c i))] :
    IsIso (Hom.fibre (K.ofProj f c h)) :=
  ((K.fullyFaithful n).preimageIso (Pi.isoMk fun i =>
    ((K.compProj f i (h i)).app X.fibre).symm ≪≫ asIso (Hom.fibre (c i)) ≪≫
      ((K.projIso i).app x).symm)).isIso_hom

end Ext

/-- A coordinate, compared with an equal object. -/
def πTo (x : Fin n → A) (i : Fin n) {a : A} (h : x i = a) : K.pt n x ⟶ K.val a :=
  K.π x i ≫ Elements.lift (K.one.map (eqToHom h))

theorem πTo_rfl (x : Fin n → A) (i : Fin n) : K.πTo x i rfl = K.π x i := by
  rw [πTo, eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

/-- Morphisms into a family of planes with the same compared coordinates are equal. -/
theorem hom_ext_πTo {X : F.Elements} {x : Fin n → A} {g g' : X ⟶ K.pt n x}
    (hp : ∀ i, g ≫ K.πTo x i rfl = g' ≫ K.πTo x i rfl) : g = g' :=
  K.hom_ext fun i => by simpa only [K.πTo_rfl] using hp i

theorem πTo_base (x : Fin n → A) (i : Fin n) {a : A} (h : x i = a) :
    Hom.base (K.πTo x i h) = planeProj i :=
  Category.comp_id _

@[reassoc (attr := simp)]
theorem πTo_comp_lift (x : Fin n → A) (i : Fin n) {a b : A} (h : x i = a) (h' : a = b) :
    K.πTo x i h ≫ Elements.lift (K.one.map (eqToHom h')) = K.πTo x i (h.trans h') := by
  subst h'
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem lift_eqToHom_comp_πTo {x y : Fin n → A} (e : x = y) (i : Fin n) {a : A} (h : y i = a) :
    Elements.lift ((K.mult n).map (eqToHom e)) ≫ K.πTo y i h =
      K.πTo x i ((congrFun e i).trans h) := by
  subst e
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]

instance (x : Fin n → A) (i : Fin n) {a : A} (h : x i = a) :
    IsIso (Hom.fibre (K.πTo x i h)) := by
  subst h
  rw [K.πTo_rfl]
  infer_instance

/-- Picking, on objects of given coordinates. -/
def sel (σ : Fin n → Fin m) (hσ : Function.Injective σ) (x : Fin m → A) (y : Fin n → A)
    (h : ∀ j, x (σ j) = y j) : K.pt m x ⟶ K.pt n y :=
  K.ofProj (pick σ) (fun j => K.πTo x (σ j) (h j))
    fun j => (pick_comp σ _ hσ (Function.injective_of_subsingleton _)).trans
      (K.πTo_base x (σ j) (h j)).symm

variable {σ : Fin n → Fin m} (hσ : Function.Injective σ) (x : Fin m → A) (y : Fin n → A)
  (h : ∀ j, x (σ j) = y j)

@[simp]
theorem sel_base : Hom.base (K.sel σ hσ x y h) = pick σ :=
  rfl

@[reassoc (attr := simp)]
theorem sel_π (j : Fin n) : K.sel σ hσ x y h ≫ K.π y j = K.πTo x (σ j) (h j) :=
  K.ofProj_π _ _ _ j

@[reassoc (attr := simp)]
theorem sel_πTo (j : Fin n) {a : A} (h' : y j = a) :
    K.sel σ hσ x y h ≫ K.πTo y j h' = K.πTo x (σ j) ((h j).trans h') := by
  subst h'
  rw [K.πTo_rfl, sel_π]

instance : IsIso (Hom.fibre (K.sel σ hσ x y h)) :=
  K.isIso_ofProj _ _ _

/-- Picking twice is picking. -/
@[reassoc (attr := simp)]
theorem sel_sel {l : ℕ} {ρ : Fin l → Fin n} (hρ : Function.Injective ρ) (z : Fin l → A)
    (h' : ∀ i, y (ρ i) = z i) :
    K.sel σ hσ x y h ≫ K.sel ρ hρ y z h' =
      K.sel (σ ∘ ρ) (hσ.comp hρ) x z fun i => (h (ρ i)).trans (h' i) :=
  K.hom_ext fun i => by
    rw [Category.assoc, sel_π, sel_πTo, sel_π]
    rfl

end PlaneCoordinates

end FactorizationHomology.Bridge

end
