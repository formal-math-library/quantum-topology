import Canon.AlgebraicGeometry.Adic.GenericFiber

/-!
# Isomorphisms in the category `(V)`

A morphism of `(V)` whose underlying map of topologically ringed spaces is invertible is an
isomorphism of `(V)`: the inverse respects the valuations automatically. Consequences: an object
of `(V)` is isomorphic to its restriction to the whole space, and any two objects of `(V)` on
empty spaces are isomorphic.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.ValuedRingedSpace

variable {X Y : ValuedRingedSpace.{u}}

/-- The comparison of two germs at a point does not depend on how the point is written. -/
theorem vle_germ_congr (Y : ValuedRingedSpace.{u}) {V : Opens Y.carrier} {z y : Y.carrier}
    (h : z = y) (hz : z ∈ V) (hy : y ∈ V) (s t : Y.presheaf.obj (op V)) :
    (Y.valuation z).vle
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V z hz s)
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V z hz t) ↔
      (Y.valuation y).vle
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V y hy s)
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) V y hy t) := by
  subst h
  exact Iff.rfl

/-- If the underlying map of a morphism `f` of `(V)` has a two-sided inverse `g`, then `g`
respects the valuations as well. -/
theorem vle_germ_iff_of_inverse (f : X ⟶ Y) (g : Y.toPresheafedSpace ⟶ X.toPresheafedSpace)
    (hfg : f.hom ≫ g = 𝟙 _) (hgf : g ≫ f.hom = 𝟙 _) (y : Y.carrier) (V : Opens X.carrier)
    (hy : g.base y ∈ V) (a b : X.presheaf.obj (op V)) :
    (Y.valuation y).vle
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) _ y hy (g.c.app (op V) a))
        (TopCat.Presheaf.germ (Y.presheaf ⋙ forget₂ _ CommRingCat) _ y hy (g.c.app (op V) b)) ↔
      (X.valuation (g.base y)).vle
        (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) V _ hy a)
        (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) V _ hy b) := by
  have hbase : f.hom.base (g.base y) = y :=
    congrArg (fun φ : Y.toPresheafedSpace ⟶ Y.toPresheafedSpace => φ.base y) hgf
  have hx : f.hom.base (g.base y) ∈ (Opens.map g.base).obj V := by
    rw [hbase]; exact hy
  have key := f.vle_germ_iff (g.base y) ((Opens.map g.base).obj V) hx
    (g.c.app (op V) a) (g.c.app (op V) b)
  have hc := PresheafedSpace.congr_app hfg (op V)
  rw [PresheafedSpace.comp_c_app, PresheafedSpace.id_c_app] at hc
  have e : op V = op ((Opens.map f.hom.base).obj ((Opens.map g.base).obj V)) :=
    congrArg (fun φ : X.toPresheafedSpace ⟶ X.toPresheafedSpace =>
      op ((Opens.map φ.base).obj V)) hfg.symm
  have hgerm : ∀ s : X.presheaf.obj (op V),
      TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) _ (g.base y) hx
          (f.hom.c.app (op ((Opens.map g.base).obj V)) (g.c.app (op V) s)) =
        TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ _ CommRingCat) V (g.base y) hy s := by
    intro s
    have h1 : f.hom.c.app (op ((Opens.map g.base).obj V)) (g.c.app (op V) s) =
        X.presheaf.map (eqToHom e) s :=
      (congrArg (fun φ : X.presheaf.obj (op V) ⟶ _ => φ s) hc).trans
        (congrArg (fun t => X.presheaf.map (eqToHom e) t)
          (congrArg (fun φ : X.presheaf.obj (op V) ⟶ _ => φ s) (X.presheaf.map_id (op V))))
    rw [h1]
    exact TopCat.Presheaf.germ_res_apply' (X.presheaf ⋙ forget₂ _ CommRingCat) _ _ _ s
  rw [hgerm a, hgerm b] at key
  exact (key.trans (vle_germ_congr Y hbase hx hy _ _)).symm

/-- A morphism of `(V)` whose underlying map of topologically ringed spaces is one half of an
isomorphism `e` is an isomorphism of `(V)`. -/
def isoOfHomEq (f : X ⟶ Y) (e : X.toPresheafedSpace ≅ Y.toPresheafedSpace) (h : f.hom = e.hom) :
    X ≅ Y where
  hom := f
  inv := ⟨e.inv, vle_germ_iff_of_inverse f e.inv (h.symm ▸ e.hom_inv_id)
    (h.symm ▸ e.inv_hom_id)⟩
  hom_inv_id := Hom.ext ((congrArg (· ≫ e.inv) h).trans e.hom_inv_id)
  inv_hom_id := Hom.ext ((congrArg (e.inv ≫ ·) h).trans e.inv_hom_id)

/-- An object of `(V)` is isomorphic in `(V)` to its restriction to the whole space. -/
def restrictTopIso (X : ValuedRingedSpace.{u}) : X.restrict ⊤ ≅ X :=
  isoOfHomEq (X.ofRestrict ⊤) (PresheafedSpace.restrictTopIso X.toPresheafedSpace) rfl

/-- The underlying isomorphism of topologically ringed spaces of an isomorphism of `(V)`. -/
def isoHom (e : X ≅ Y) : X.toPresheafedSpace ≅ Y.toPresheafedSpace where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg Hom.hom e.hom_inv_id
  inv_hom_id := congrArg Hom.hom e.inv_hom_id

/-- The map of points underlying an isomorphism of `(V)` is surjective. -/
theorem base_surjective (e : X ≅ Y) : Function.Surjective e.hom.hom.base := fun y =>
  ⟨e.inv.hom.base y, congrArg (fun φ : Y.toPresheafedSpace ⟶ Y.toPresheafedSpace => φ.base y)
    (isoHom e).inv_hom_id⟩

/-- Over an empty space every ring of sections of an object of `(V)` is the zero ring, that is,
a terminal topological ring (the sheaf condition for the empty cover). -/
def isTerminalObjOfIsEmpty (X : ValuedRingedSpace.{u}) [IsEmpty X.carrier]
    (V : Opens X.carrier) : Limits.IsTerminal (X.presheaf.obj (op V)) :=
  (Opens.ext (Set.eq_empty_of_isEmpty (V : Set X.carrier)) : V = ⊥).symm ▸
    TopCat.Sheaf.isTerminalOfEmpty (⟨X.presheaf, X.IsSheaf⟩ : TopCat.Sheaf _ X.carrier)

/-- Two objects of `(V)` on empty spaces have isomorphic underlying topologically ringed
spaces. -/
def presheafedIsoOfIsEmpty (X Y : ValuedRingedSpace.{u}) [IsEmpty X.carrier]
    [IsEmpty Y.carrier] : X.toPresheafedSpace ≅ Y.toPresheafedSpace :=
  PresheafedSpace.isoOfComponents (TopCat.isoOfHomeo Homeomorph.empty)
    (NatIso.ofComponents
      (fun V => (isTerminalObjOfIsEmpty X _).uniqueUpToIso (isTerminalObjOfIsEmpty Y V.unop))
      (fun _ => (isTerminalObjOfIsEmpty Y _).hom_ext _ _))

/-- Two objects of `(V)` on empty spaces are isomorphic in `(V)`: there is no point at which the
valuations could differ. -/
def isoOfIsEmpty (X Y : ValuedRingedSpace.{u}) [IsEmpty X.carrier] [IsEmpty Y.carrier] :
    X ≅ Y where
  hom := ⟨(presheafedIsoOfIsEmpty X Y).hom, fun x => isEmptyElim x⟩
  inv := ⟨(presheafedIsoOfIsEmpty X Y).inv, fun y => isEmptyElim y⟩
  hom_inv_id := Hom.ext (presheafedIsoOfIsEmpty X Y).hom_inv_id
  inv_hom_id := Hom.ext (presheafedIsoOfIsEmpty X Y).inv_hom_id

end AlgebraicGeometry.ValuedRingedSpace
