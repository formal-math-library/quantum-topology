/-
The values of products inside planes are the objects of given coordinates.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateReading

/-!
# Values inside planes from coordinates

When the values of a cocone of the half plane at configurations in the whole disc compare with the
values of products inside one plane, the values of the products inside any number of planes are
the objects of the coordinates of the configurations, compatibly with the operations.

## Main definitions

* `PlaneMultiplication.coordHom`: the coordinates of a configuration as one morphism of elements.
* `PlaneMultiplication.coordComparison`: the comparison of coordinates with values inside planes.
-/

universe w' vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements HalfPlane

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {m n r : ℕ} [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] {k : Type w'} [CommRing k] [Preadditive A] [Linear k A]

namespace PlaneCoordinates

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Morphisms into families of planes that agree coordinate by coordinate, up to a map. -/
theorem hom_ext_lift {X Y : F.Elements} {x y : Fin n → A} {g : X ⟶ Y} {a : Y ⟶ K.pt n y}
    {b : X ⟶ K.pt n x} {φ : x ⟶ y}
    (h : ∀ i, g ≫ a ≫ K.π y i = (b ≫ K.π x i) ≫ Elements.lift (K.one.map (φ i))) :
    g ≫ a = b ≫ Elements.lift ((K.mult n).map φ) :=
  K.hom_ext fun i => (Category.assoc _ _ _).trans ((h i).trans ((Category.assoc _ _ _).trans
    ((congrArg (b ≫ ·) (K.lift_comp_π φ i).symm).trans (Category.assoc _ _ _).symm)))

end PlaneCoordinates

namespace PlaneMultiplication

variable {O : PlaneMultiplication K} {σ : DiscCocone k A A orientation}
  (κ : DiscSystem.Comparison (wholeCocone σ).ops (O.products.selfOps 1)
    (DiscSystem.Map.id _) K.one)

/-- The coordinates of a configuration as one morphism of elements. -/
def coordHom (d : DiscConfiguration r n) (X : Fin r → A) :
    K.pt r X ⟶ K.pt n (((coordValue σ n r).obj ⟨d⟩).obj X) :=
  K.ofProj (configHom d)
    (fun i => coordProj κ d (numbering (Fibre (Mor.ofConfig d).index i)) X)
    fun _ => (coordProj_base κ d _ X).symm

theorem coordHom_π (d : DiscConfiguration r n) (X : Fin r → A) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    coordHom κ d X ≫ K.π (((coordValue σ n r).obj ⟨d⟩).obj X) i = coordProj κ d ν X :=
  (K.ofProj_π _ _ _ i).trans (coordProj_congr κ d ν _ X)

instance isIso_coordHom (d : DiscConfiguration r n) (X : Fin r → A) :
    IsIso (Hom.fibre (coordHom κ d X)) :=
  K.isIso_ofProj _ _ _

/-- The coordinates are natural in the labels. -/
theorem coordHom_natural (d : DiscConfiguration r n) {X Y : Fin r → A} (φ : X ⟶ Y) :
    Elements.lift ((K.mult r).map φ) ≫ coordHom κ d Y = coordHom κ d X ≫
      Elements.lift ((K.mult n).map (((coordValue σ n r).obj ⟨d⟩).map φ)) :=
  K.hom_ext_lift fun _ => (congrArg (_ ≫ ·) (coordHom_π κ d Y (numbering _))).trans
    ((coordProj_natural κ d _ φ).trans (congrArg (· ≫ _) (coordHom_π κ d X (numbering _)).symm))

/-- The coordinates carry renumbering to the renumbering of coordinates. -/
theorem relabelHom_coordHom (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) (X : Fin r → A) :
    relabelHom K τ X ≫ coordHom κ d X =
      coordHom κ (compConfig (DiscConfiguration.relabel τ) d) (X ∘ τ) ≫
        Elements.lift ((K.mult n).map ((coordOps σ n).relabelAt τ d X).hom) :=
  K.hom_ext_lift fun i => by
    let ν := numbering (Fibre (Mor.ofConfig d).index i)
    let u : Fibre (Mor.ofConfig d).index i ≃
        Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i :=
      τ.symm.subtypeEquiv fun j => by
        show _ ↔ some (d.target (τ (τ.symm j))) = some i
        rw [Equiv.apply_symm_apply]
        rfl
    exact (congrArg (_ ≫ ·) (coordHom_π κ d X ν)).trans
      ((relabelHom_coordProj κ τ d (ν.trans u) ν (fun a => τ.apply_symm_apply _) X).trans
        (congrArg (· ≫ _) (coordHom_π κ _ _ (ν.trans u)).symm))

/-- The coordinates carry the product to the splitting of coordinates. -/
theorem fuseHom_coordHom (d : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A) :
    O.fuseHom X ≫ coordHom κ d ((DiscTuple.merge A r).obj X) =
      coordHom κ (compConfig (DiscConfiguration.pair r) d) X ≫
        Elements.lift ((K.mult n).map ((coordOps σ n).fuseAt d X).hom) :=
  K.hom_ext_lift fun i => by
    by_cases h : (Mor.ofConfig d).index 0 = some i
    · let ν := numbering {j : Fin r // (Mor.ofConfig d).index j.succ = some i}
      exact (congrArg (_ ≫ ·) (coordHom_π κ d _ _)).trans ((fuseHom_coordProj κ d h ν X).trans
        (congrArg (· ≫ _) (coordHom_π κ _ X _).symm))
    · let μ := numbering
        (Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
      let ν := μ.trans (pairEquiv r (Mor.ofConfig d).index i h)
      refine (congrArg (_ ≫ ·) (coordHom_π κ d _ ν)).trans
        ((fuseHom_coordProj_of_ne κ d h μ ν (fun a => ?_) X).trans
          (congrArg (· ≫ _) (coordHom_π κ _ X μ).symm))
      exact congrArg Subtype.val
        ((pairEquiv r (Mor.ofConfig d).index i h).symm_apply_apply (μ a)).symm

/-- The coordinates carry the unit to the forgetting of coordinates. -/
theorem dropHom_coordHom (d : DiscConfiguration (r + 1) n) (X : Fin r → A) :
    O.dropHom X ≫ coordHom κ d ((DiscTuple.addUnit A r).obj X) =
      coordHom κ (compConfig (DiscConfiguration.drop r) d) X ≫
        Elements.lift ((K.mult n).map ((coordOps σ n).unitAt d X).hom) :=
  K.hom_ext_lift fun i => by
    by_cases h : (Mor.ofConfig d).index 0 = some i
    · let ν := numbering {j : Fin r // (Mor.ofConfig d).index j.succ = some i}
      exact (congrArg (_ ≫ ·) (coordHom_π κ d _ _)).trans ((dropHom_coordProj κ d h ν X).trans
        (congrArg (· ≫ _) (coordHom_π κ _ X _).symm))
    · let μ := numbering
        (Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
      let ν := μ.trans (dropEquiv r (Mor.ofConfig d).index i h)
      exact (congrArg (_ ≫ ·) (coordHom_π κ d _ ν)).trans
        ((dropHom_coordProj_of_ne κ d h μ ν (fun _ => rfl) X).trans
          (congrArg (· ≫ _) (coordHom_π κ _ X μ).symm))

/-- The coordinates along a path of configurations. -/
theorem move_coordHom {d d' : DiscConfiguration r n} (p : Path d d') (X : Fin r → A) :
    Elements.move (coordHom κ d' X) (p.symm.map configHom.continuous) = coordHom κ d X ≫
      Elements.lift ((K.mult n).map
        (((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨d'⟩)
          (Path.Homotopic.Quotient.mk p)).app X)) := by
  refine K.hom_ext fun i => ?_
  let ν := numbering (Fibre (Mor.ofConfig d).index i)
  let ν' : _ ≃ Fibre (Mor.ofConfig d').index i := ν.trans (Equiv.subtypeEquivRight fun j => by
    have := Mor.index_path (p.map ofConfigMap.continuous) 1
    rw [show (Mor.ofConfig d).index = (Mor.ofConfig d').index by
      refine this.symm.trans ?_
      simp
      rfl])
  have h : O.toElements ((coordTo κ d ν X).inv ≫ K.one.map (((coordValue σ n r).map (X := ⟨d⟩)
      (Y := ⟨d'⟩) (Path.Homotopic.Quotient.mk p)).app X i)) =
      Elements.move (O.toElements (coordTo κ d' ν' X).inv)
        ((subPath p ν ν' fun _ => rfl).symm.map configHom.continuous) :=
    (congrArg O.toElements ((comp_inv_of_square _ _
      (coordTo_map κ p ν ν' (fun _ => rfl) X)).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.id_comp _))))).trans
      (O.toElements_transport (subPath p ν ν' fun _ => rfl) (fun a => X (ν a).1) _)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (coordHom κ d X ≫ ·)
    (K.lift_comp_π _ i).symm) |>.trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (((congrArg (· ≫ _) (coordHom_π κ d X ν)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((toElements_comp _ _).symm.trans h)))).trans (Elements.comp_move _ _ _)).symm
  exact (Elements.move_comp _ _ _).trans
    (move_ext (coordHom_π κ d' X ν') _ _ fun t => configHom_comp_planeProj (p _) _)

/-- The value inside planes at a configuration is the object of its coordinates. -/
def coordValueIso (d : DiscConfiguration r n) (X : Fin r → A) :
    (K.mult n).obj (((coordValue σ n r).obj ⟨d⟩).obj X) ≅ (O.products.selfValue n).obj d X :=
  (@asIso _ _ _ _ (Hom.fibre (coordHom κ d X)) (isIso_coordHom κ d X)).symm

/-- The values inside `n` planes, natural in labels and paths, are the objects of the
coordinates. -/
def coordValueNatIso (n r : ℕ) :
    coordValue σ n r ⋙ (Functor.whiskeringRight _ _ _).obj (K.mult n) ≅
      FundamentalGroupoid.map ((DiscSystem.Map.id (DiscSystem.conf n)).toMap r) ⋙
        O.products.selfValue n r :=
  NatIso.ofComponents
    (fun d => NatIso.ofComponents (coordValueIso κ d.as) fun {X Y} φ =>
      (comp_inv_of_square (coordValueIso κ d.as X).symm (coordValueIso κ d.as Y).symm
        (O.toElements_injective ((toElements_map φ _).trans
          ((coordHom_natural κ d.as φ).trans (toElements_comp _ _).symm)))))
    (by
      rintro ⟨d⟩ ⟨d'⟩ g
      obtain ⟨p⟩ := g
      refine NatTrans.ext (funext fun X => ?_)
      refine comp_inv_of_square (coordValueIso κ d X).symm (coordValueIso κ d' X).symm
        (f := (DiscSystem.Value.transport (O.products.selfValue n) p X).hom)
        (O.toElements_injective ((O.toElements_transport p X _).trans
          ((move_coordHom κ p X).trans (toElements_comp _ _).symm))) |>.trans ?_
      refine congrArg (_ ≫ ·) ?_
      show ((O.products.selfValue n r).map (Path.Homotopic.Quotient.mk p)).app X = _
      rw [show p = p.map continuous_id from Path.ext rfl]
      rfl)

/-- **The values inside planes are the objects of the coordinates**, compatibly with the
operations. -/
def coordComparison (n : ℕ) :
    DiscSystem.Comparison (coordOps σ n) (O.products.selfOps n) (DiscSystem.Map.id _)
      (K.mult n) where
  app := coordValueNatIso κ n
  relabel_comm τ d X :=
    (comp_inv_of_square (coordValueIso κ _ (X ∘ τ)).symm (coordValueIso κ d X).symm
      (O.toElements_injective ((O.toElements_relabelAt τ d X _).trans
        ((relabelHom_coordHom κ τ d X).trans (toElements_comp _ _).symm)))).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  fuse_comm d X :=
    (comp_inv_of_square (coordValueIso κ _ X).symm (coordValueIso κ d _).symm
      (O.toElements_injective ((O.toElements_fuseAt d X _).trans
        ((fuseHom_coordHom κ d X).trans (toElements_comp _ _).symm)))).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  unit_comm d X :=
    (comp_inv_of_square (coordValueIso κ _ X).symm (coordValueIso κ d _).symm
      (O.toElements_injective ((O.toElements_unitAt d X _).trans
        ((dropHom_coordHom κ d X).trans (toElements_comp _ _).symm)))).trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)

end PlaneMultiplication

end FactorizationHomology.Bridge

end
