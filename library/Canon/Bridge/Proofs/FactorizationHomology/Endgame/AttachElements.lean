/-
Values at families of planes over a surface, read as morphisms of elements.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Products
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Values over a surface as morphisms of elements

For a round model of an object in the families of surfaces, whose value is identified with a
category `M`, the values of several labels at families of planes are objects of `M`.  A map out of
such a value is a morphism of elements out of the planes with the labels, and then renumbering,
splitting, forgetting and transport become composition with generators and moving along paths.

## Main definitions

* `PlaneMultiplication.surfaceValue`, `PlaneMultiplication.surfaceOps`: values and operations.
* `PlaneMultiplication.toSurface`: a map out of a value as a morphism of elements.

## Main results

* `toSurface_relabelAt`, `toSurface_fuseAt`, `toSurface_unitAt`, `toSurface_transport`,
  `toSurface_map`, `toSurface_cast`, `toSurface_bijective`.
-/

universe vA uA v u w vM uM uY

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A}

namespace PlaneMultiplication

variable (O : PlaneMultiplication K)
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) // P D}}
  {M : Type uM} [Category.{vM} M] (e : M ≌ F.obj X₀)
  (R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1)

/-- The values of labels at the families of a round model, in the category of the object. -/
abbrev surfaceValue : R.system.Value A M :=
  O.products.value R ((F.tautCocone X₀).postcomp e.inverse)

/-- Their operations. -/
abbrev surfaceOps : DiscSystem.Ops (O.surfaceValue e R) :=
  O.products.ops R ((F.tautCocone X₀).postcomp e.inverse)

/-- The elements of the object. -/
abbrev surfacePt (m : M) : F.Elements :=
  ⟨X₀, e.functor.obj m⟩

variable {e R} {r : ℕ} {m m' : M}

/-- A map out of a value, as a morphism of elements. -/
def toSurface {y : R.system.Y r} {X : Fin r → A} (k : (O.surfaceValue e R).obj y X ⟶ m) :
    K.pt r X ⟶ surfacePt e m :=
  ⟨R.map r y, e.counitInv.app _ ≫ e.functor.map k⟩

theorem toSurface_bijective {y : R.system.Y r} {X : Fin r → A} :
    Function.Bijective fun k : (O.surfaceValue e R).obj y X ⟶ m =>
      (e.counitInv.app _ ≫ e.functor.map k :
        (F.app (R.map r y)).obj (K.pt r X).fibre ⟶ e.functor.obj m) := by
  refine ⟨fun k k' h => e.functor.map_injective
    (((e.counitIso.app _).symm.cancel_iso_hom_left _ _).1 h), fun a => ?_⟩
  exact ⟨e.functor.preimage (e.counit.app _ ≫ a),
    (congrArg (e.counitInv.app _ ≫ ·) (e.functor.map_preimage _)).trans
      ((e.counitIso.app _).inv_hom_id_assoc a)⟩

theorem toSurface_injective {y : R.system.Y r} {X : Fin r → A} :
    Function.Injective (O.toSurface (e := e) (R := R) (m := m) (y := y) (X := X)) :=
  fun _ _ h => O.toSurface_bijective.1 (eq_of_heq (Hom.mk.inj h).2)

/-- Every morphism over a family of the model is of a map out of its value. -/
theorem exists_toSurface {y : R.system.Y r} {X : Fin r → A} (g : K.pt r X ⟶ surfacePt e m)
    (hg : Hom.base g = R.map r y) :
    ∃ k : (O.surfaceValue e R).obj y X ⟶ m, O.toSurface k = g := by
  obtain ⟨f, a⟩ := g
  dsimp only at hg
  subst hg
  obtain ⟨k, hk⟩ := O.toSurface_bijective.2 a
  exact ⟨k, congrArg (Hom.mk _) hk⟩

@[reassoc]
theorem toSurface_comp {y : R.system.Y r} {X : Fin r → A}
    (k : (O.surfaceValue e R).obj y X ⟶ m) (g : m ⟶ m') :
    O.toSurface (k ≫ g) = O.toSurface k ≫ Elements.lift (e.functor.map g) := by
  rw [comp_lift]
  exact congrArg (Hom.mk _) ((congrArg (_ ≫ ·) (e.functor.map_comp k g)).trans
    (Category.assoc _ _ _).symm)

omit [MonoidalCategory A] in
/-- The counit inverse is natural. -/
theorem counitInv_map {Z Z' : F.obj X₀} (f : Z ⟶ Z') {W : F.obj X₀}
    (g : e.functor.obj (e.inverse.obj Z') ⟶ W) :
    e.counitInv.app Z ≫ e.functor.map (e.inverse.map f) ≫ g = f ≫ e.counitInv.app Z' ≫ g := by
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (e.counitInv.naturality f).symm

omit [MonoidalCategory A] in
/-- An operation followed by a map, in elements. -/
theorem fibre_operation {s : ℕ} {a : F.obj (K.planesObj s)} {b : F.obj (K.planesObj r)}
    {c : (planes.{w} s) ⟶ planes r} (y : planes r ⟶ X₀.1) {h : planes s ⟶ X₀.1} (hh : c ≫ y = h)
    (φ : (F.app (X := K.planesObj s) (Y := K.planesObj r) c).obj a ⟶ b)
    (k : e.inverse.obj ((F.app (X := K.planesObj r) y).obj b) ⟶ m) :
    e.counitInv.app _ ≫ e.functor.map (((e.inverse.map
          ((F.mapComp (D := K.planesObj s) (D' := K.planesObj r) c y h hh).hom.app a) ≫ 𝟙 _) ≫
        e.inverse.map ((F.app (X := K.planesObj r) y).map φ)) ≫ k) =
      (F.mapComp (D := K.planesObj s) (D' := K.planesObj r) c y h hh).hom.app a ≫
        (F.app (X := K.planesObj r) y).map φ ≫ e.counitInv.app _ ≫ e.functor.map k := by
  simp only [Category.comp_id, Functor.map_comp, Category.assoc]
  exact (counitInv_map _ _).trans (congrArg (_ ≫ ·) (counitInv_map _ _))

theorem toSurface_relabelAt (τ : Equiv.Perm (Fin r)) (y : R.system.Y r) (X : Fin r → A)
    (k : (O.surfaceValue e R).obj y X ⟶ m) :
    O.toSurface (((O.surfaceOps e R).relabelAt τ y X).hom ≫ k) =
      relabelHom K τ X ≫ O.toSurface k := by
  refine Eq.trans ?_ (Hom.comp_eq (relabelHom K τ X) (O.toSurface k) (R.map_pre _ y).symm).symm
  exact congrArg (Hom.mk _) (fibre_operation (K := K) (e := e) _ (R.map_pre _ y).symm _ k)

theorem toSurface_fuseAt (y : R.system.Y (r + 1)) (X : Fin (r + 2) → A)
    (k : (O.surfaceValue e R).obj y ((DiscTuple.merge A r).obj X) ⟶ m) :
    O.toSurface (((O.surfaceOps e R).fuseAt y X).hom ≫ k) = O.fuseHom X ≫ O.toSurface k := by
  refine Eq.trans ?_ (Hom.comp_eq (O.fuseHom X) (O.toSurface k) (R.map_pre _ y).symm).symm
  exact congrArg (Hom.mk _) (fibre_operation (K := K) (e := e) _ (R.map_pre _ y).symm _ k)

theorem toSurface_unitAt (y : R.system.Y (r + 1)) (X : Fin r → A)
    (k : (O.surfaceValue e R).obj y ((DiscTuple.addUnit A r).obj X) ⟶ m) :
    O.toSurface (((O.surfaceOps e R).unitAt y X).hom ≫ k) = O.dropHom X ≫ O.toSurface k := by
  refine Eq.trans ?_ (Hom.comp_eq (O.dropHom X) (O.toSurface k) (R.map_pre _ y).symm).symm
  exact congrArg (Hom.mk _) (fibre_operation (K := K) (e := e) _ (R.map_pre _ y).symm _ k)

theorem toSurface_cast {y y' : R.system.Y r} {X X' : Fin r → A} (hy : y = y') (hX : X = X')
    (k : (O.surfaceValue e R).obj y' X' ⟶ m) :
    O.toSurface (((O.surfaceValue e R).cast hy hX).hom ≫ k) =
      Elements.lift ((K.mult r).map (eqToHom hX)) ≫ O.toSurface k := by
  subst hy hX
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]
  exact congrArg O.toSurface (Category.id_comp k)

theorem toSurface_map (y : R.system.Y r) {X X' : Fin r → A} (φ : X ⟶ X')
    (k : (O.surfaceValue e R).obj y X' ⟶ m) :
    O.toSurface ((((O.surfaceValue e R) r).obj ⟨y⟩).map φ ≫ k) =
      Elements.lift ((K.mult r).map φ) ≫ O.toSurface k := by
  rw [lift_comp]
  refine congrArg (Hom.mk _) ?_
  change e.counitInv.app _ ≫ e.functor.map (e.inverse.map _ ≫ k) = _
  exact (congrArg (_ ≫ ·) (e.functor.map_comp _ _)).trans (counitInv_map _ _)

theorem toSurface_transport {y y' : R.system.Y r} (p : Path y y') (X : Fin r → A)
    (k : (O.surfaceValue e R).obj y' X ⟶ m) :
    O.toSurface (((O.surfaceValue e R).transport p X).hom ≫ k) =
      move (O.toSurface k) (p.symm.map (R.map r).continuous) := by
  refine congrArg (Hom.mk (X := K.pt r X) (Y := surfacePt e m) (R.map r y)) ?_
  change e.counitInv.app _ ≫ e.functor.map (e.inverse.map _ ≫ k) = _
  refine ((congrArg (_ ≫ ·) (e.functor.map_comp _ _)).trans (counitInv_map _ _)).trans
    (congrArg (· ≫ _) ?_)
  refine congrArg (fun q => ((F.map (K.planesObj r) X₀).map q).app _) ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    congrArg (fun t => R.map r (p t)) (unitInterval.symm_symm t).symm))

end PlaneMultiplication

end FactorizationHomology.Bridge

end
