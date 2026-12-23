/-
The functors of several variables at families of planes with their three generators.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Generators
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Reading

/-!
# Products at families of planes

The generators of a multiplication at families of planes are natural and give functors of several
variables with renumbering, tensor product and unit. Isomorphisms of the values inside planes are
read as morphisms of elements, where their composites become composites of generators.

## Main definitions

* `PlaneMultiplication.products`: the functors of several variables with the three operations.
* `PlaneMultiplication.toElements`: an isomorphism of values read as a morphism of elements.

## Main results

* `toElements_relabelAt`, `toElements_fuseAt`, `toElements_unitAt`, `toElements_transport`.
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
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A}

theorem app_comp_eqToHom {ι : Type*} {x y : ι → A} (φ : x ⟶ y) {i j : ι} (e : i = j) :
    φ i ≫ eqToHom (congrArg y e) = eqToHom (congrArg x e) ≫ φ j := by
  subst e
  simp

theorem fibre_comm {X Y : {D : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false) // P D}} {u u' : F.obj X} {v v' : F.obj Y}
    {f : X.1 ⟶ Y.1} (a : (F.app f).obj u ⟶ v) (a' : (F.app f).obj u' ⟶ v') {φ : u ⟶ u'}
    {ψ : v ⟶ v'}
    (h : Elements.lift φ ≫ (Hom.mk f a' : (⟨X, u'⟩ : F.Elements) ⟶ ⟨Y, v'⟩) =
      (Hom.mk f a : (⟨X, u⟩ : F.Elements) ⟶ ⟨Y, v⟩) ≫ Elements.lift ψ) :
    (F.app f).map φ ≫ a' = a ≫ ψ := by
  rw [lift_comp, comp_lift] at h
  exact eq_of_heq (Hom.mk.inj h).2

namespace PlaneCoordinates

variable {m n : ℕ}

theorem lift_comp_πTo {x y : Fin n → A} (φ : x ⟶ y) (i : Fin n) {a : A} (h : y i = a) :
    Elements.lift ((K.mult n).map φ) ≫ K.πTo y i h =
      K.π x i ≫ Elements.lift (K.one.map (φ i ≫ eqToHom h)) := by
  rw [πTo, K.lift_comp_π_assoc, lift_comp_lift, ← K.one.map_comp]

/-- Picking is natural. -/
theorem lift_comp_sel {σ : Fin n → Fin m} (hσ : Function.Injective σ) {x x' : Fin m → A}
    (φ : x ⟶ x') :
    Elements.lift ((K.mult m).map φ) ≫ K.sel σ hσ x' _ (fun _ => rfl) =
      K.sel σ hσ x _ (fun _ => rfl) ≫
        Elements.lift ((K.mult n).map (fun i => φ (σ i) :
          (fun i => x (σ i)) ⟶ fun i => x' (σ i))) := by
  refine K.hom_ext fun i => ?_
  rw [Category.assoc, Category.assoc, K.sel_π, K.lift_comp_π, K.lift_comp_πTo, K.sel_π_assoc,
    K.πTo_rfl]
  simp

end PlaneCoordinates

variable [MonoidalCategory A]

namespace PlaneMultiplication

variable (O : PlaneMultiplication K) {n r s : ℕ}

omit [MonoidalCategory A] in
theorem relabelHom_natural (τ : Equiv.Perm (Fin r)) {X Y : Fin r → A} (φ : X ⟶ Y) :
    Elements.lift ((K.mult r).map ((DiscTuple.relabel A τ).map φ)) ≫ relabelHom K τ Y =
      relabelHom K τ X ≫ Elements.lift ((K.mult r).map φ) := by
  refine K.hom_ext fun i => ?_
  rw [Category.assoc, Category.assoc, relabelHom_eq_sel, relabelHom_eq_sel, K.sel_π,
    K.lift_comp_π, K.sel_π_assoc]
  erw [K.lift_comp_πTo]
  simp only [PlaneCoordinates.πTo, Category.assoc, lift_comp_lift, ← K.one.map_comp]
  exact congrArg (fun e => K.π (X ∘ τ) (τ.symm i) ≫ Elements.lift (K.one.map e))
    (app_comp_eqToHom φ (τ.apply_symm_apply i))

theorem fuseHom_natural {X Y : Fin (r + 2) → A} (φ : X ⟶ Y) :
    Elements.lift ((K.mult (r + 2)).map φ) ≫ O.fuseHom Y =
      O.fuseHom X ≫ Elements.lift ((K.mult (r + 1)).map ((DiscTuple.merge A r).map φ)) := by
  refine K.hom_ext (Fin.cases ?_ fun i => ?_)
  · rw [Category.assoc, Category.assoc, K.lift_comp_π, ← K.πTo_rfl,
      fuseHom_πTo_zero, ← K.πTo_rfl, fuseHom_πTo_zero_assoc]
    refine (congrArg (fun e => _ ≫ K.sel _ (firstTwo_injective r) Y _ (fun _ => rfl) ≫ e)
      (O.mulTo_rfl fun j => Y (firstTwo r j))).trans ?_
    refine Eq.trans ?_ (congrArg (fun e =>
      (K.sel _ (firstTwo_injective r) X _ (fun _ => rfl) ≫ e) ≫
        Elements.lift (K.one.map (φ 0 ⊗ₘ φ 1))) (O.mulTo_rfl fun j => X (firstTwo r j))).symm
    rw [← Category.assoc, K.lift_comp_sel, Category.assoc, O.mul_natural]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, K.lift_comp_π, ← K.πTo_rfl,
      fuseHom_πTo_succ, ← K.πTo_rfl, fuseHom_πTo_succ_assoc]
    exact (congrArg (_ ≫ ·) (K.πTo_rfl Y i.succ.succ)).trans ((K.lift_comp_π φ _).trans
      (congrArg (· ≫ _) (K.πTo_rfl X i.succ.succ).symm))

theorem dropHom_natural {X Y : Fin r → A} (φ : X ⟶ Y) :
    Elements.lift ((K.mult r).map φ) ≫ O.dropHom Y =
      O.dropHom X ≫ Elements.lift ((K.mult (r + 1)).map ((DiscTuple.addUnit A r).map φ)) := by
  refine K.hom_ext (Fin.cases ?_ fun i => ?_)
  · rw [Category.assoc, Category.assoc, K.lift_comp_π, ← K.πTo_rfl,
      dropHom_πTo_zero, ← K.πTo_rfl, dropHom_πTo_zero_assoc]
    show _ = O.unitAt X rfl ≫ Elements.lift (K.one.map (𝟙 (𝟙_ A)))
    rw [CategoryTheory.Functor.map_id, lift_id, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact K.hom_ext fun j => j.elim0
  · rw [Category.assoc, Category.assoc, K.lift_comp_π, ← K.πTo_rfl,
      dropHom_πTo_succ, ← K.πTo_rfl, dropHom_πTo_succ_assoc]
    exact (congrArg (_ ≫ ·) (K.πTo_rfl Y i)).trans ((K.lift_comp_π φ _).trans
      (congrArg (· ≫ _) (K.πTo_rfl X i).symm))

/-- The functors of several variables at families of planes, with their three operations. -/
def products : PlaneProducts F (configModel K.mem) A where
  mult := K.mult
  relabel τ := NatIso.ofComponents
    (fun X => @asIso _ _ _ _ (Hom.fibre (relabelHom K τ X)) (isIso_relabelHom τ X))
    fun φ => fibre_comm _ _ (relabelHom_natural τ φ)
  fuse _ := NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (Hom.fibre (O.fuseHom x)) (O.isIso_fuseHom x))
    fun φ => fibre_comm _ _ (O.fuseHom_natural φ)
  unit _ := NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (Hom.fibre (O.dropHom x)) (O.isIso_dropHom x))
    fun φ => fibre_comm _ _ (O.dropHom_natural φ)

/-! ### Values inside planes -/

/-- A map out of a value inside planes, as a morphism of elements. -/
def toElements {e : DiscConfiguration r n} {X : Fin r → A} {z : F.obj (K.planesObj n)}
    (k : (O.products.selfValue n).obj e X ⟶ z) : K.pt r X ⟶ ⟨K.planesObj n, z⟩ :=
  ⟨configHom e, k⟩

theorem toElements_injective {e : DiscConfiguration r n} {X : Fin r → A}
    {z : F.obj (K.planesObj n)} : Function.Injective (O.toElements (e := e) (X := X) (z := z)) :=
  fun _ _ h => eq_of_heq (Hom.mk.inj h).2

variable {z : F.obj (K.planesObj n)}

theorem toElements_relabelAt (τ : Equiv.Perm (Fin r)) (e : DiscConfiguration r n) (X : Fin r → A)
    (k : (O.products.selfValue n).obj e X ⟶ z) :
    O.toElements (e := (DiscSystem.conf n).pre (DiscConfiguration.relabel τ) e)
        (((O.products.selfOps n).relabelAt τ e X).hom ≫ k) =
      relabelHom K τ X ≫ O.toElements k := by
  refine Eq.trans ?_ (Hom.comp_eq (relabelHom K τ X) (O.toElements k) (configHom_comp _ e)).symm
  refine congrArg (Hom.mk _) ((congrArg (· ≫ k) ?_).trans (Category.assoc _ _ _))
  rfl

theorem toElements_fuseAt (e : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A)
    (k : (O.products.selfValue n).obj e ((DiscTuple.merge A r).obj X) ⟶ z) :
    O.toElements (e := (DiscSystem.conf n).pre (DiscConfiguration.pair r) e)
        (((O.products.selfOps n).fuseAt e X).hom ≫ k) =
      O.fuseHom X ≫ O.toElements k := by
  refine Eq.trans ?_ (Hom.comp_eq (O.fuseHom X) (O.toElements k) (configHom_comp _ e)).symm
  refine congrArg (Hom.mk _) ((congrArg (· ≫ k) ?_).trans (Category.assoc _ _ _))
  rfl

theorem toElements_unitAt (e : DiscConfiguration (r + 1) n) (X : Fin r → A)
    (k : (O.products.selfValue n).obj e ((DiscTuple.addUnit A r).obj X) ⟶ z) :
    O.toElements (e := (DiscSystem.conf n).pre (DiscConfiguration.drop r) e)
        (((O.products.selfOps n).unitAt e X).hom ≫ k) =
      O.dropHom X ≫ O.toElements k := by
  refine Eq.trans ?_ (Hom.comp_eq (O.dropHom X) (O.toElements k) (configHom_comp _ e)).symm
  refine congrArg (Hom.mk _) ((congrArg (· ≫ k) ?_).trans (Category.assoc _ _ _))
  rfl

theorem toElements_cast {e e' : DiscConfiguration r n} {X X' : Fin r → A} (he : e = e')
    (hX : X = X') (k : (O.products.selfValue n).obj e' X' ⟶ z) :
    O.toElements ((DiscSystem.Value.cast (O.products.selfValue n) he hX).hom ≫ k) =
      Elements.lift ((K.mult r).map (eqToHom hX)) ≫ O.toElements k := by
  subst he hX
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]
  exact congrArg O.toElements (Category.id_comp k)

theorem toElements_mapIso (e : DiscConfiguration r n) {X X' : Fin r → A} (φ : X ≅ X')
    (k : (O.products.selfValue n).obj e X' ⟶ z) :
    O.toElements ((DiscSystem.Value.mapIso (O.products.selfValue n) e φ).hom ≫ k) =
      Elements.lift ((K.mult r).map φ.hom) ≫ O.toElements k :=
  (lift_comp _ (O.toElements k)).symm

theorem toElements_transport {e e' : DiscConfiguration r n} (p : Path e e') (X : Fin r → A)
    (k : (O.products.selfValue n).obj e' X ⟶ z) :
    O.toElements ((DiscSystem.Value.transport (O.products.selfValue n) p X).hom ≫ k) =
      move (O.toElements k) ((p.symm.map configHom.continuous)) := by
  refine congrArg (Hom.mk (X := K.pt r X) (Y := ⟨K.planesObj n, z⟩) (configHom e)) ?_
  refine congrArg (· ≫ k) ?_
  refine congrArg (fun q => ((F.map (K.planesObj r) (K.planesObj n)).map q).app _) ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    congrArg (fun t => configHom (p t)) (unitInterval.symm_symm t).symm))

end PlaneMultiplication

end FactorizationHomology.Bridge

end
