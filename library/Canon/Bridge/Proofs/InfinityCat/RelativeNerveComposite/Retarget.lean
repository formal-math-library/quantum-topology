import Canon.Bridge.Proofs.InfinityCat.Directions.Evaluation
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Other.Proofs.HigherCategory.Morita.Composite

/-!
# Pushing forward to the corolla in a relative nerve

The fibre of a relative nerve over an object is the value of the diagram there. A map into the
relative nerve all whose chains are active pushes forward to the value at the corolla along the
maps onto the end points, and a map can be pushed along a natural transformation of its chains.

## Main results

* `InfinityCat.fibreValueIso`
* `InfinityCat.pushToOne`
* `InfinityCat.pushNerve`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open HigherCat.Bridge (diagramBase base_eq_const)
open Canon (MultiSimplex)

namespace InfinityCat

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {K K' : SSet.{u}}

theorem fibreIncl_diagramBase (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (J : Fin n → SimplexCategory) :
    Canon.RelativeNerve.fibreIncl F (op J) ≫ diagramBase F = SSet.const (NDelta.pt.{u} J) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl

/-- The fibre of a relative nerve over an object is the value there. -/
def fibreValueIso (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (J : Fin n → SimplexCategory) :
    (fibre (diagramBase F) (NDelta.pt.{u} J) : SSet.{u}) ≅ F.obj (op (J : MultiSimplex n)) where
  hom := Canon.RelativeNerve.valueMap (fibre (diagramBase F) (NDelta.pt.{u} J)).ι _
    (base_eq_const _ _ (fibre_ι_comp _ _))
  inv := Subcomplex.lift (Canon.RelativeNerve.fibreIncl F (op J))
    (range_le_fibre _ _ _ (fibreIncl_diagramBase F J))
  hom_inv_id := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext
    (Canon.RelativeNerve.fibreIncl_toFibre _ t.1 (base_eq_const _ _ (fibre_ι_comp _ _) _ t))
  inv_hom_id := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => by
    show (F.map (𝟙 (op J))).app m
      ((F.obj (op J)).map (Canon.RelativeNerve.initialSegment (Fin.last _)).op x) = x
    rw [CategoryTheory.Functor.map_id]
    exact (F.obj (op J)).map_id_apply _ x

theorem fibreValueIso_inv_ι (J : Fin n → SimplexCategory) :
    (fibreValueIso F J).inv ≫ (fibre (diagramBase F) (NDelta.pt.{u} J)).ι =
      Canon.RelativeNerve.fibreIncl F (op J) :=
  rfl

/-! ### Active chains -/

/-- All the morphisms in the chains of the images are active. -/
def HasActiveChains (ψ : K ⟶ Canon.relativeNerve F) : Prop :=
  ∀ m (x : K.obj m) (i j : Fin (m.unop.len + 1)) (h : i ≤ j),
    MultiSimplex.IsActive ((ψ.app m x).base.map (homOfLE h)).unop

theorem HasActiveChains.comp {ψ : K ⟶ Canon.relativeNerve F} (hψ : HasActiveChains ψ)
    (f : K' ⟶ K) : HasActiveChains (f ≫ ψ) := fun m x => hψ m (f.app m x)

/-- Chains are active when those of the edges are. -/
theorem hasActiveChains_of_edges {ψ : K ⟶ Canon.relativeNerve F}
    (h : ∀ e : K _⦋1⦌, MultiSimplex.IsActive
      ((ψ.app _ e).base.map (homOfLE (Fin.zero_le (1 : Fin 2)))).unop) :
    HasActiveChains ψ := fun m x i j hij => by
  have h' := h (K.map (SimplexCategory.mkOfLe i j hij).op x)
  rw [show ψ.app _ (K.map (SimplexCategory.mkOfLe i j hij).op x) =
    (ψ.app m x).pull (SimplexCategory.mkOfLe i j hij) from NatTrans.naturality_apply ψ _ x] at h'
  exact h'

/-- The last component pushed forward along the map onto the end points. -/
abbrev pushValue {m : ℕ} (t : Canon.RelativeNerve.Simplex F m) :
    (F.obj (op (MultiSimplex.one n))).obj (op ⦋m⦌) :=
  (F.map (MultiSimplex.endsMap (t.base.obj (Fin.last m)).unop).op).app _ (t.fibre (Fin.last m))

theorem pushValue_pull {a b : SimplexCategory} (u : a ⟶ b)
    (t : Canon.RelativeNerve.Simplex F b.len)
    (ht : ∀ (i j : Fin (b.len + 1)) (h : i ≤ j),
      MultiSimplex.IsActive (t.base.map (homOfLE h)).unop) :
    pushValue (t.pull u) = (F.obj (op (MultiSimplex.one n))).map u.op (pushValue t) := by
  let i := u.toOrderHom (Fin.last a.len)
  have hi : i ≤ Fin.last b.len := Fin.le_last _
  have he : (MultiSimplex.endsMap (t.base.obj i).unop).op =
      t.base.map (homOfLE hi) ≫ (MultiSimplex.endsMap (t.base.obj (Fin.last b.len)).unop).op :=
    Quiver.Hom.unop_inj (MultiSimplex.endsMap_comp (ht i _ hi)).symm
  show (F.map (MultiSimplex.endsMap (t.base.obj i).unop).op).app _
    ((F.obj (t.base.obj i)).map _ (t.fibre i)) = _
  rw [he, F.map_comp]
  refine (congrArg ((F.map _).app _)
    ((NatTrans.naturality_apply (F.map (t.base.map (homOfLE hi))) _ _).trans
      (congrArg _ (t.compat i _ hi)))).trans ?_
  refine (congrArg ((F.map _).app _) (((F.obj _).map_comp_apply _ _ _).symm.trans
    (congrArg (fun k => (F.obj _).map k (t.fibre (Fin.last b.len))) (Quiver.Hom.unop_inj
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl) :
        (Canon.RelativeNerve.initialRestrict u (Fin.last a.len) ≫
          Canon.RelativeNerve.initialIncl hi) = u))))).trans ?_
  exact NatTrans.naturality_apply (F.map _) u.op _

/-- A map with active chains pushed forward to the value at the corolla. -/
def pushToOne (ψ : K ⟶ Canon.relativeNerve F) (hψ : HasActiveChains ψ) :
    K ⟶ F.obj (op (MultiSimplex.one n)) where
  app m := ↾fun x => pushValue (ψ.app m x)
  naturality m _ g := ConcreteCategory.hom_ext _ _ fun x =>
    (congrArg pushValue (NatTrans.naturality_apply ψ g x)).trans
      (pushValue_pull g.unop _ (hψ m x))

theorem comp_pushToOne (f : K' ⟶ K) (ψ : K ⟶ Canon.relativeNerve F) (hψ : HasActiveChains ψ) :
    f ≫ pushToOne ψ hψ = pushToOne (f ≫ ψ) (hψ.comp f) :=
  rfl

theorem pushToOne_congr {ψ ψ' : K ⟶ Canon.relativeNerve F} (h : ψ = ψ') (hψ : HasActiveChains ψ)
    (hψ' : HasActiveChains ψ') : pushToOne ψ hψ = pushToOne ψ' hψ' := by
  subst h; rfl

/-- Pushing forward does nothing in the value at the corolla. -/
theorem pushToOne_fibreIncl (h : K ⟶ F.obj (op (MultiSimplex.one n)))
    (hψ : HasActiveChains (h ≫ Canon.RelativeNerve.fibreIncl F _)) :
    pushToOne (h ≫ Canon.RelativeNerve.fibreIncl F _) hψ = h := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  show (F.map (MultiSimplex.endsMap (MultiSimplex.one n)).op).app _
    ((F.obj _).map (Canon.RelativeNerve.initialSegment (Fin.last _)).op (h.app m x)) = _
  rw [MultiSimplex.endsMap_one, op_id, CategoryTheory.Functor.map_id]
  exact (F.obj _).map_id_apply _ _

/-- Pushing forward a map into the fibre over the corolla gives its value. -/
theorem pushToOne_fibre_ι
    (h : K ⟶ (fibre (diagramBase F) (NDelta.pt.{u} (MultiSimplex.one n)) : SSet.{u}))
    (hψ : HasActiveChains (h ≫ (fibre (diagramBase F) (NDelta.pt.{u} (MultiSimplex.one n))).ι)) :
    pushToOne (h ≫ (fibre (diagramBase F) (NDelta.pt.{u} (MultiSimplex.one n))).ι) hψ =
      h ≫ (fibreValueIso F (MultiSimplex.one n)).hom := by
  have e : h ≫ (fibre (diagramBase F) (NDelta.pt.{u} (MultiSimplex.one n))).ι =
      (h ≫ (fibreValueIso F (MultiSimplex.one n)).hom) ≫ Canon.RelativeNerve.fibreIncl F _ := by
    rw [← fibreValueIso_inv_ι, Category.assoc, Iso.hom_inv_id_assoc]
  exact (pushToOne_congr e hψ (e ▸ hψ)).trans (pushToOne_fibreIncl _ _)

/-- A coCartesian edge pushes forward to an equivalence. -/
theorem isEquivalenceEdge_pushToOne {ψ : K ⟶ Canon.relativeNerve F} (hψ : HasActiveChains ψ)
    (e : K _⦋1⦌) (he : Canon.RelativeNerve.IsCocartesianEdge (ψ.app _ e)) :
    IsEquivalenceEdge_o (Edge.mk' ((pushToOne ψ hψ).app _ e)) :=
  isEquivalenceEdge_mk'_app he (F.map (MultiSimplex.endsMap ((ψ.app _ e).base.obj 1).unop).op)

/-! ### Pushing along a natural transformation -/

variable {E : Type u} [Category.{0} E] {A B : E ⥤ (MultiSimplex n)ᵒᵖ}

/-- A map into the relative nerve pushed along a transformation of the chains under it. -/
def pushNerve (β : A ⟶ B) (π : K ⟶ nerve E) (ψ : K ⟶ Canon.relativeNerve F)
    (h : ∀ m (x : K.obj m), (ψ.app m x).base = π.app m x ⋙ A) : K ⟶ Canon.relativeNerve F where
  app m := ↾fun x => Canon.RelativeNerve.pushBase (ψ.app m x)
    (b := π.app m x ⋙ B) (eqToHom (h m x) ≫ Functor.whiskerLeft _ β)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x => by
    refine Eq.trans ?_ (Canon.RelativeNerve.pull_pushBase g.unop (ψ.app m x)
      (eqToHom (h m x) ≫ Functor.whiskerLeft (π.app m x) β)).symm
    refine Canon.RelativeNerve.pushBase_congr ?_ (NatTrans.naturality_apply ψ g x) fun j => ?_
    · exact congrArg (fun c : ComposableArrows E _ => c ⋙ B) (NatTrans.naturality_apply π g x)
    · refine (Canon.RelativeNerve.eqToHom_comp_app_heq (h m' (K.map g x))
        (Functor.whiskerLeft (π.app m' (K.map g x)) β) j).trans (HEq.trans ?_
        (Canon.RelativeNerve.eqToHom_comp_app_heq (h m x) (Functor.whiskerLeft (π.app m x) β)
          (g.unop.toOrderHom j)).symm)
      exact congr_arg_heq β.app (Functor.congr_obj (NatTrans.naturality_apply π g x) j)

end InfinityCat
