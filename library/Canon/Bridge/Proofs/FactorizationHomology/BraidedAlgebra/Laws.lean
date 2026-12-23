/-
The laws of the products at families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.MotionLaws

/-!
# Laws of products at families of planes

A balanced multiplication gives products that obey all laws of a cocone inside planes: each law
becomes an equation of composites of generators followed by the morphism of a configuration.

## Main results

* `PlaneMultiplication.IsBalanced.laws_products`
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {l m n r : ℕ}

namespace PlaneCoordinates

@[reassoc]
theorem lift_eqToHom_sel {x x' : Fin m → A} (h : x = x') {s : Fin n → Fin m}
    (hs : Function.Injective s) (y : Fin n → A) (e : ∀ i, x' (s i) = y i) :
    Elements.lift ((K.mult m).map (eqToHom h)) ≫ K.sel s hs x' y e =
      K.sel s hs x y fun i => (congrFun h (s i)).trans (e i) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id, Category.id_comp]

/-- Picking all is the identity. -/
theorem sel_id (x : Fin n → A) {s : Fin n → Fin n} (e : s = id) (hs : Function.Injective s)
    (h : ∀ i, x (s i) = x i) : K.sel s hs x x h = 𝟙 (K.pt n x) := by
  subst e
  exact K.hom_ext fun i => by rw [K.sel_π, Category.id_comp]; exact K.πTo_rfl x i

theorem lift_eqToHom_refl (x : Fin n → A) :
    Elements.lift ((K.mult n).map (eqToHom (Eq.refl x))) = 𝟙 (K.pt n x) := by
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, lift_id]

end PlaneCoordinates

variable [MonoidalCategory A]

namespace PlaneMultiplication

variable (O : PlaneMultiplication K)

/-- An isomorphism of values inside planes is read by a morphism of elements when composing with it
is composing with that morphism. -/
def Reads {e : DiscConfiguration r n} {e' : DiscConfiguration l n} {X : Fin r → A} {Y : Fin l → A}
    (i : (O.products.selfValue n).obj e X ≅ (O.products.selfValue n).obj e' Y)
    (W : K.pt r X ⟶ K.pt l Y) : Prop :=
  ∀ (z : F.obj (K.planesObj n)) (k : (O.products.selfValue n).obj e' Y ⟶ z),
    O.toElements (i.hom ≫ k) = W ≫ O.toElements k

section Reads

variable {O} {e e' : DiscConfiguration r n} {e'' : DiscConfiguration l n}
  {d : DiscConfiguration m n} {X X' : Fin r → A} {Y : Fin l → A} {Z : Fin m → A}

theorem Reads.trans {i : (O.products.selfValue n).obj e X ≅ (O.products.selfValue n).obj e'' Y}
    {j : (O.products.selfValue n).obj e'' Y ≅ (O.products.selfValue n).obj d Z}
    {W : K.pt r X ⟶ K.pt l Y} {V : K.pt l Y ⟶ K.pt m Z} (hi : O.Reads i W) (hj : O.Reads j V) :
    O.Reads (i ≪≫ j) (W ≫ V) := fun z k => by
  refine (congrArg O.toElements (Category.assoc _ _ _)).trans ((hi _ _).trans ?_)
  rw [hj, Category.assoc]

variable (O) in
theorem reads_cast (he : e = e') (hX : X = X') :
    O.Reads (DiscSystem.Value.cast (O.products.selfValue n) he hX)
      (Elements.lift ((K.mult r).map (eqToHom hX))) :=
  fun _ k => O.toElements_cast he hX k

variable (O) in
theorem reads_mapIso (f : X ≅ X') :
    O.Reads (DiscSystem.Value.mapIso (O.products.selfValue n) e f)
      (Elements.lift ((K.mult r).map f.hom)) :=
  fun _ k => O.toElements_mapIso e f k

variable (O) in
theorem reads_refl :
    O.Reads (e' := e) (Iso.refl ((O.products.selfValue n).obj e X)) (𝟙 (K.pt r X)) :=
  fun _ k => (congrArg O.toElements (Category.id_comp k)).trans (Category.id_comp _).symm

variable (O) in
theorem reads_relabel (τ : Equiv.Perm (Fin r)) (e : DiscConfiguration r n) (X : Fin r → A) :
    O.Reads ((O.products.selfOps n).relabelAt τ e X)
      (K.sel τ.symm τ.symm.injective (X ∘ τ) X fun j => congrArg X (τ.apply_symm_apply j)) :=
  fun _ k => (O.toElements_relabelAt τ e X k).trans
    (congrArg (· ≫ O.toElements k) (relabelHom_eq_sel τ X))

variable (O) in
theorem reads_fuse (e : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A) :
    O.Reads ((O.products.selfOps n).fuseAt e X)
      (O.fuseTo X ((DiscTuple.merge A r).obj X) rfl) :=
  fun _ k => (O.toElements_fuseAt e X k).trans
    (congrArg (· ≫ O.toElements k) (O.fuseTo_rfl X).symm)

variable (O) in
theorem reads_unit (e : DiscConfiguration (r + 1) n) (X : Fin r → A) :
    O.Reads ((O.products.selfOps n).unitAt e X)
      (O.dropTo X ((DiscTuple.addUnit A r).obj X) rfl) :=
  fun _ k => (O.toElements_unitAt e X k).trans
    (congrArg (· ≫ O.toElements k) (O.dropTo_rfl X).symm)

/-- A cast and a renumbering pick. -/
theorem Reads.castRelabel (τ : Equiv.Perm (Fin r)) {e₀ : DiscConfiguration r n}
    (he : e₀ = compConfig (DiscConfiguration.relabel τ) e) (hX : X' = X ∘ τ)
    {j : (O.products.selfValue n).obj e X ≅ (O.products.selfValue n).obj d Z}
    {V : K.pt r X ⟶ K.pt m Z} (hj : O.Reads j V) :
    O.Reads (DiscSystem.Value.cast (O.products.selfValue n) he hX ≪≫
      (O.products.selfOps n).relabelAt τ e X ≪≫ j)
      (K.sel τ.symm τ.symm.injective X' X
        (fun i => (congrFun hX _).trans (congrArg X (τ.apply_symm_apply i))) ≫ V) := by
  intro z k
  refine ((O.reads_cast he hX).trans ((O.reads_relabel τ e X).trans hj) z k).trans
    (congrArg (· ≫ O.toElements k) ?_)
  exact K.lift_eqToHom_sel_assoc hX _ _ _ V

variable (O) in
/-- A last cast and renumbering pick. -/
theorem reads_castRelabel (τ : Equiv.Perm (Fin r)) {e₀ : DiscConfiguration r n}
    (he : e₀ = compConfig (DiscConfiguration.relabel τ) e) (hX : X' = X ∘ τ) :
    O.Reads (DiscSystem.Value.cast (O.products.selfValue n) he hX ≪≫
      (O.products.selfOps n).relabelAt τ e X)
      (K.sel τ.symm τ.symm.injective X' X
        (fun i => (congrFun hX _).trans (congrArg X (τ.apply_symm_apply i)))) := fun z k =>
  ((O.reads_cast he hX).trans (O.reads_relabel τ e X) z k).trans
    (congrArg (· ≫ O.toElements k) (K.lift_eqToHom_sel hX _ _ _))

/-- Isomorphisms read by equal morphisms are equal. -/
theorem Reads.eq {i j : (O.products.selfValue n).obj e X ≅ (O.products.selfValue n).obj e'' Y}
    {W V : K.pt r X ⟶ K.pt l Y} (hi : O.Reads i W) (hj : O.Reads j V) (h : W = V) : i = j := by
  refine Iso.ext ((Category.comp_id _).symm.trans
    ((O.toElements_injective ?_).trans (Category.comp_id _)))
  exact ((hi _ _).trans (congrArg (· ≫ O.toElements (e := e'') (𝟙 _)) h)).trans (hj _ _).symm

/-- An isomorphism is a transport along a motion followed by another when the motion carries the
morphism that reads the second to the morphism that reads the first. -/
theorem Reads.eq_transport (M : DiscMotion r l) (e : DiscConfiguration l n)
    {x y : DiscConfiguration r n} (hx : compConfig (M.config 0) e = x)
    (hy : compConfig (M.config 1) e = y)
    {i : (O.products.selfValue n).obj x X ≅ (O.products.selfValue n).obj e Y}
    {j : (O.products.selfValue n).obj y X ≅ (O.products.selfValue n).obj e Y}
    {W V : K.pt r X ⟶ K.pt l Y} (hi : O.Reads i W) (hj : O.Reads j V)
    (hV : Hom.base V = configHom (M.config 1))
    (h : ∀ {g : planes.{w} r ⟶ planes.{w} l} (γ : Path (Hom.base V) g),
      (∀ t, γ t = configHom (M.config (σ t))) → Elements.move V γ = W) :
    i = DiscSystem.Value.transportMotion (O.products.selfValue n) M e hx hy X ≪≫ j := by
  refine Iso.ext ((Category.comp_id _).symm.trans
    ((O.toElements_injective ?_).trans (Category.comp_id _)))
  refine (hi _ _).trans ((congrArg O.toElements (Category.assoc _ _ _)).trans
    ((O.toElements_transport _ X _).trans ?_)).symm
  refine (((congrArg (· ≫ _) (h (motionBack M hV) (motionBack_apply M hV))).symm.trans
    (move_comp _ _ _)).trans (move_ext (hj _ _).symm _ _ fun t => ?_)).symm
  exact configHom_comp _ e

end Reads

variable {O} [BraidedCategory A] [BalancedBraided A] (h : O.IsBalanced)
include h

/-- The products of a balanced multiplication obey the laws. -/
theorem IsBalanced.laws_products : O.products.Laws := fun _ =>
  { relabel_one := fun e _ X => (O.reads_relabel 1 e X).eq (O.reads_cast _ _)
      ((K.sel_id X rfl _ _).trans (K.lift_eqToHom_refl X).symm)
    relabel_mul := fun τ τ' e _ X => (O.reads_relabel (τ * τ') e X).eq
      (Reads.castRelabel τ' _ rfl (O.reads_relabel τ e X))
        (K.sel_sel τ'.symm.injective (X ∘ ⇑(τ * τ'))
        (X ∘ τ) (fun i => congrArg (X ∘ τ) (τ'.apply_symm_apply i)) τ.symm.injective X
        fun i => congrArg X (τ.apply_symm_apply i)).symm
    fuse_relabel := fun τ e _ X =>
      ((O.reads_relabel _ _ X).trans (O.reads_fuse e X)).eq
        ((O.reads_cast _ _).trans ((O.reads_fuse _ _).trans (O.reads_castRelabel _ _ _)))
        ((O.fuseTo_sel τ _ _ _ _).trans ((congrArg (· ≫ _) (K.lift_eqToHom_refl _)).trans
          (Category.id_comp _)).symm)
    unit_relabel := fun τ e _ X =>
      ((O.reads_relabel τ _ X).trans (O.reads_unit e X)).eq
        ((O.reads_cast _ _).trans ((O.reads_unit _ _).trans (O.reads_castRelabel _ _ _)))
        ((O.dropTo_sel τ _ _ _ _).trans ((congrArg (· ≫ _) (K.lift_eqToHom_refl _)).trans
          (Category.id_comp _)).symm)
    fuse_fuse := fun e _ _ _ _ _ _ =>
      ((O.reads_fuse _ _).trans (Reads.castRelabel _ _ _ (O.reads_fuse e _))).eq
        (Reads.castRelabel _ _ _ ((O.reads_fuse _ _).trans (Reads.castRelabel _ _ _
          ((O.reads_fuse _ _).trans (O.reads_castRelabel _ _ _)))))
        (O.fuseTo_fuseTo _ _ _ _ _ _ _ _)
    unit_unit := fun e _ T =>
      ((O.reads_unit _ T).trans (O.reads_unit e _)).eq
        ((O.reads_cast _ _).trans ((O.reads_unit _ T).trans
          ((O.reads_unit _ _).trans (O.reads_castRelabel _ _ _))))
        ((O.dropTo_dropTo _ _ _ _ _).trans ((congrArg (· ≫ _) (K.lift_eqToHom_refl _)).trans
          (Category.id_comp _)).symm)
    fuse_unit := fun e _ _ _ _ =>
      ((O.reads_fuse _ _).trans ((O.reads_unit _ _).trans (O.reads_castRelabel _ _ _))).eq
        (Reads.castRelabel _ _ _ ((O.reads_unit _ _).trans
          (Reads.castRelabel _ _ _ (O.reads_fuse e _))))
        (O.fuseTo_dropTo _ _ _ _ _ _ _)
    fuse_assoc := fun e _ a b c T => Reads.eq_transport _ e _ _
      ((O.reads_fuse _ _).trans ((O.reads_fuse _ _).trans (O.reads_mapIso _)))
      (Reads.castRelabel _ _ _ ((O.reads_fuse _ _).trans
        (Reads.castRelabel _ _ _ (O.reads_fuse e _))))
      (O.assocRight_base a b c T) (h.move_assocRight a b c T)
    fuse_unit_left := fun e _ a T => (Reads.eq_transport _ e _ _
      ((O.reads_unit _ _).trans ((O.reads_fuse _ _).trans (O.reads_mapIso _))) O.reads_refl
      (id_base_grow _ _ _) (h.move_unitLeft a T)).trans (Iso.trans_refl _)
    fuse_unit_right := fun e _ a T => (Reads.eq_transport _ e _ _
      ((O.reads_unit _ _).trans (Reads.castRelabel _ _ _
        ((O.reads_fuse _ _).trans (O.reads_mapIso _)))) O.reads_refl
      (id_base_grow _ _ _) (h.move_unitRight a T)).trans (Iso.trans_refl _)
    fuse_braiding := fun e _ a b T => Reads.eq_transport _ e _ _
      ((O.reads_fuse _ _).trans (O.reads_mapIso _))
      (Reads.castRelabel _ _ _ (O.reads_fuse e _))
      (O.braidRight_base a b T) (h.move_braidRight a b T)
    turn_twist := fun e _ a T => ((Reads.eq_transport _ e _ _ (O.reads_mapIso _) O.reads_refl
      (id_base_fullTurn _) (h.move_twist a T)).trans (Iso.trans_refl _)).symm }

end PlaneMultiplication

end FactorizationHomology.Bridge

end
