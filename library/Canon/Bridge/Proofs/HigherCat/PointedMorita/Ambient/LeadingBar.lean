import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.LeadingOver
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.TrailingRestriction

/-!
# The bar index beside a cellular unit cell in leading directions

At a map from the unit cell whose block in the leading directions is cellular, adjoining that block
carries the bar index of the other block to the whole bar index. This functor is left adjoint to
the projection, so it is final on opposites and colimit cylinders are seen along it.

## Main definitions

* `Canon.MultiSimplex.leadingIncl`

## Main results

* `Canon.MultiSimplex.isColimitCylinder_leadingIncl_iff`
* `Canon.MultiSimplex.isCellular_of_len_le_one`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon.MultiSimplex

variable {n r k : ℕ}

/-- Every map into a multi-simplex of lengths at most one is cellular. -/
theorem isCellular_of_len_le_one {a b : MultiSimplex n} (hb : ∀ i, (b i).len ≤ 1) (f : a ⟶ b) :
    IsCellular f := fun i j ↦ by
  have := ((f i).toOrderHom j.succ).isLt
  have := hb i
  omega

/-- A cellular map moved along equalities is cellular. -/
theorem isCellular_conj {a a' b b' : MultiSimplex n} (e : a' = a) (e' : b = b') {f : a ⟶ b}
    (hf : IsCellular f) : IsCellular (eqToHom e ≫ f ≫ eqToHom e') := by
  subst e e'
  simpa using hf

/-- The end points of a map moved along equalities. -/
theorem endsMap_conj {a a' b b' : MultiSimplex n} (e : a' = a) (e' : b = b') (f : a ⟶ b) :
    endsMap a' ≫ eqToHom e ≫ f ≫ eqToHom e' = (endsMap a ≫ f) ≫ eqToHom e' := by
  subst e e'
  simp

/-- Moving along an equality and back. -/
theorem comp_eqToHom_cancel {C : Type*} [Category C] {x y z : C} (f : x ⟶ y) (e : y = z)
    (e' : z = y) : (f ≫ eqToHom e) ≫ eqToHom e' = f := by
  subst e
  simp

/-- A cellular map into a multi-simplex moved along an equality is cellular. -/
theorem isCellular_comp_eqToHom {a b b' : MultiSimplex n} (e : b = b') {f : a ⟶ b}
    (hf : IsCellular f) : IsCellular (f ≫ eqToHom e) := by
  subst e
  simpa using hf

/-- The leading block of a map from a join into a multi-simplex. -/
theorem outerProj_map_join_eqToHom {b : MultiSimplex r} {c : MultiSimplex k}
    {w : MultiSimplex (r + k)} (f : b ⟶ (outerProj r k).obj w) (g : c ⟶ (innerProj r k).obj w) :
    (outerProj r k).map ((joinIndex r k).map (CategoryTheory.Prod.mkHom f g : (b, c) ⟶ _) ≫
      (joinSplitIso r k).hom.app w) = eqToHom (outerProj_joinIndex b c) ≫ f := by
  simp [outerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]

/-- The last block of a map from a join into a multi-simplex. -/
theorem innerProj_map_join_eqToHom {b : MultiSimplex r} {c : MultiSimplex k}
    {w : MultiSimplex (r + k)} (f : b ⟶ (outerProj r k).obj w) (g : c ⟶ (innerProj r k).obj w) :
    (innerProj r k).map ((joinIndex r k).map (CategoryTheory.Prod.mkHom f g : (b, c) ⟶ _) ≫
      (joinSplitIso r k).hom.app w) = eqToHom (innerProj_joinIndex b c) ≫ g := by
  simp [innerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]

variable {a : MultiSimplex r} {v : MultiSimplex k}

/-- The leading block of a pair of maps into the blocks. -/
theorem outerProj_map_leadingOver (z : Over v × Over a) :
    (outerProj r k).map ((leadingOver a v).obj z).hom =
      eqToHom (outerProj_joinIndex z.2.left z.1.left) ≫ z.2.hom ≫
        eqToHom (outerProj_joinIndex a v).symm := by
  simp [joinOver, outerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]

/-- The other block of a pair of maps into the blocks. -/
theorem innerProj_map_leadingOver (z : Over v × Over a) :
    (innerProj r k).map ((leadingOver a v).obj z).hom =
      eqToHom (innerProj_joinIndex z.2.left z.1.left) ≫ z.1.hom ≫
        eqToHom (innerProj_joinIndex a v).symm := by
  simp [joinOver, innerProj_map_joinIndex, eqToHom_map, joinSplitIso_hom_app]

variable (φ : one (r + k) ⟶ (joinIndex r k).obj (a, v))

/-- The leading block of a map from the unit cell. -/
abbrev leadingUnit : one r ⟶ a :=
  (outerProj r k).map φ ≫ eqToHom (outerProj_joinIndex a v)

/-- The other block of a map from the unit cell. -/
abbrev leadingRest : one k ⟶ v :=
  (innerProj r k).map φ ≫ eqToHom (innerProj_joinIndex a v)

variable {φ} (hu : IsCellular (leadingUnit φ))

/-- A cellular map with the given ends, beside the leading block of the unit cell. -/
def leadingInclObj (ξ : BarIndex (leadingRest φ)) : BarIndex φ :=
  ⟨⟨(leadingOver a v).obj (ξ.obj.obj, Over.mk (leadingUnit φ))⟩,
    isCellular_of_blocks
      (Eq.mpr (congrArg IsCellular (outerProj_map_leadingOver _)) (isCellular_conj _ _ hu))
      (Eq.mpr (congrArg IsCellular (innerProj_map_leadingOver _))
        (isCellular_conj _ _ ξ.property.1)),
    hom_ext_blocks
      (((outerProj r k).map_comp _ _).trans ((congrArg (_ ≫ ·) (outerProj_map_leadingOver _)).trans
        ((endsMap_conj _ _ _).trans ((congrArg (· ≫ _) ((congrArg (· ≫ leadingUnit φ)
          endsMap_one).trans (Category.id_comp _))).trans (comp_eqToHom_cancel _ _ _)))))
      (((innerProj r k).map_comp _ _).trans ((congrArg (_ ≫ ·) (innerProj_map_leadingOver _)).trans
        ((endsMap_conj _ _ _).trans
          ((congrArg (· ≫ _) ξ.property.2).trans (comp_eqToHom_cancel _ _ _)))))⟩

/-- The bar index of the other block, beside the leading block of the unit cell, as part of the
bar index. -/
def leadingIncl : BarIndex (leadingRest φ) ⥤ BarIndex φ where
  obj := leadingInclObj hu
  map {ξ η} g := ObjectProperty.homMk ⟨(leadingOver a v).map
      ((g.hom.1, 𝟙 (Over.mk (leadingUnit φ))) : (ξ.obj.obj, _) ⟶ (η.obj.obj, _)),
    by exact isActive_joinIndex_map (fun _ ↦ ⟨rfl, rfl⟩) g.hom.2⟩
  map_id ξ := by
    refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
    exact (leadingOver a v).map_id (ξ.obj.obj, _)
  map_comp {ξ η ζ} f g := by
    refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext ?_)
    refine (congrArg (leadingOver a v).map ?_).trans
      ((leadingOver a v).map_comp (X := (ξ.obj.obj, _)) (Y := (η.obj.obj, _))
        (Z := (ζ.obj.obj, _)) (f.hom.1, 𝟙 _) (g.hom.1, 𝟙 _))
    exact Prod.ext rfl (Category.comp_id _).symm

variable (φ) in
/-- The other block of an index of the bar construction. -/
def leadingProj (X : BarIndex φ) : BarIndex (leadingRest φ) :=
  ⟨⟨(moveOver (innerProj_joinIndex a v)).obj ((Over.post (innerProj r k)).obj X.obj.obj)⟩,
    isCellular_comp_eqToHom (innerProj_joinIndex a v) fun i ↦ X.property.1 (Fin.natAdd r i),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (((innerProj r k).map_comp _ _).symm.trans (congrArg (innerProj r k).map X.property.2)))⟩

/-- The underlying map of the counit. -/
abbrev leadingCounitMap (X : BarIndex φ) :
    ((leadingIncl hu).obj (leadingProj φ X)).obj.obj.left ⟶ X.obj.obj.left :=
  (joinIndex r k).map (CategoryTheory.Prod.mkHom
    (endsMap ((outerProj r k).obj X.obj.obj.left)) (𝟙 ((innerProj r k).obj X.obj.obj.left)) :
      (one r, _) ⟶ (_, _)) ≫ (joinSplitIso r k).hom.app X.obj.obj.left

/-- The counit lies over the multi-simplex. -/
theorem leadingCounitMap_comp (X : BarIndex φ) :
    leadingCounitMap hu X ≫ X.obj.obj.hom =
      ((leadingIncl hu).obj (leadingProj φ X)).obj.obj.hom := by
  have h₁ : endsMap ((outerProj r k).obj X.obj.obj.left) ≫ (outerProj r k).map X.obj.obj.hom =
      (outerProj r k).map φ :=
    ((outerProj r k).map_comp _ _).symm.trans (congrArg (outerProj r k).map X.property.2)
  refine hom_ext_blocks ?_ ?_
  · refine ((outerProj r k).map_comp _ _).trans ((congrArg (· ≫ _)
      (outerProj_map_join_eqToHom _ _)).trans ?_)
    refine Eq.trans ?_ (outerProj_map_leadingOver
      ((leadingProj φ X).obj.obj, Over.mk (leadingUnit φ))).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact h₁.trans (comp_eqToHom_cancel _ _ _).symm
  · refine ((innerProj r k).map_comp _ _).trans ((congrArg (· ≫ _)
      (innerProj_map_join_eqToHom _ _)).trans ?_)
    refine Eq.trans ?_ (innerProj_map_leadingOver
      ((leadingProj φ X).obj.obj, Over.mk (leadingUnit φ))).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.id_comp _).trans
      (comp_eqToHom_cancel _ (innerProj_joinIndex a v) _).symm

/-- The map from the other block of an index, beside the leading block, to the index. -/
def leadingCounit (X : BarIndex φ) : (leadingIncl hu).obj (leadingProj φ X) ⟶ X :=
  ObjectProperty.homMk ⟨Over.homMk (leadingCounitMap hu X) (leadingCounitMap_comp hu X),
    isActive_comp (isActive_joinIndex_map (fun _ ↦ ⟨rfl, rfl⟩) fun _ ↦ ⟨rfl, rfl⟩)
      (isActive_iso_hom ((joinSplitIso r k).app _))⟩

/-- A map out of an index beside the leading block factors uniquely through the counit. -/
theorem existsUnique_leadingLift {X : BarIndex φ} {ξ : BarIndex (leadingRest φ)}
    (h : (leadingIncl hu).obj ξ ⟶ X) :
    ∃! g : ξ ⟶ leadingProj φ X, (leadingIncl hu).map g ≫ leadingCounit hu X = h := by
  let e := eqToIso (innerProj_joinIndex (one r) ξ.obj.obj.left)
  let e₁ := eqToIso (outerProj_joinIndex (one r) ξ.obj.obj.left)
  let b : ξ.obj.obj.left ⟶ (innerProj r k).obj X.obj.obj.left :=
    e.inv ≫ (innerProj r k).map h.hom.1.left
  have key : ∀ g : ξ ⟶ leadingProj φ X,
      (innerProj r k).map ((leadingIncl hu).map g ≫ leadingCounit hu X).hom.1.left =
        e.hom ≫ g.hom.1.left := fun g ↦
    ((innerProj r k).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (innerProj_map_joinIndex _ _)
      ((innerProj_map_join_eqToHom _ _).trans (Category.comp_id _))).trans
        (by simp [e]; exact congrArg (_ ≫ ·) (comp_eqToHom_cancel _ _ _)))
  have hb : b ≫ (leadingProj φ X).obj.obj.hom = ξ.obj.obj.hom := by
    have hw := ((innerProj r k).map_comp _ _).symm.trans
      ((congrArg (innerProj r k).map (Over.w h.hom.1)).trans (innerProj_map_leadingOver _))
    refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq e).2 ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hw)).trans
      ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
        (comp_eqToHom_cancel _ _ (innerProj_joinIndex a v)))
  have hactive : IsActive b := isActive_comp (isActive_iso_hom e.symm)
    fun i ↦ h.hom.2 (Fin.natAdd r i)
  refine ⟨ObjectProperty.homMk ⟨Over.homMk b hb, hactive⟩, ?_, fun g hg ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
      (hom_ext_blocks ?_ ((key _).trans (Iso.hom_inv_id_assoc _ _)))))
    refine (((outerProj r k).map_comp _ _).trans ((congrArg₂ (· ≫ ·)
      (outerProj_map_joinIndex _ _) (outerProj_map_join_eqToHom _ _)).trans ?_)).trans
        ((Iso.eq_inv_comp e₁).1 (eq_endsMap (isActive_comp (isActive_iso_hom e₁.symm)
          fun i ↦ h.hom.2 (Fin.castAdd k i))).symm)
    simp [e₁]
    rfl
  · refine ObjectProperty.hom_ext _ (InducedWideCategory.Hom.ext (Over.OverMorphism.ext
      ((Iso.eq_inv_comp _).2 ?_)))
    exact (key g).symm.trans
      (congrArg (fun f : (leadingIncl hu).obj ξ ⟶ X ↦ (innerProj r k).map f.hom.1.left) hg)

/-- The inclusion beside the leading block is final on opposites. -/
theorem isWeakEquivalence_nerve_structuredArrow_leadingIncl (l : (BarIndex φ)ᵒᵖ) :
    IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (leadingIncl hu).op))) := by
  let d : StructuredArrow l (leadingIncl hu).op :=
    StructuredArrow.mk (Y := op (leadingProj φ l.unop)) (leadingCounit hu l.unop).op
  have huniq : ∀ (Y : StructuredArrow l (leadingIncl hu).op) (f g : d ⟶ Y), f = g :=
    fun Y f g ↦ StructuredArrow.ext _ _ (Quiver.Hom.unop_inj
      ((existsUnique_leadingLift hu Y.hom.unop).unique
        (congrArg Quiver.Hom.unop (StructuredArrow.w f))
        (congrArg Quiver.Hom.unop (StructuredArrow.w g))))
  refine isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj d) d
    { app := fun Y ↦ StructuredArrow.homMk
        (existsUnique_leadingLift hu Y.hom.unop).choose.op
        (congrArg Quiver.Hom.op (existsUnique_leadingLift hu Y.hom.unop).choose_spec.1)
      naturality := fun _ _ _ ↦ huniq _ _ _ } (𝟙 _)

/-- A cylinder on the bar index with constant end is a colimit exactly when it is one on the bar
index of the block beside the leading one. -/
theorem isColimitCylinder_leadingIncl_iff {X : SSet.{u}} [SSet.Quasicategory X]
    {c : SSet.uliftFunctor.{u, 0}.obj (nerve (BarIndex φ)ᵒᵖ) ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hc : SSet.ι₁ ≫ c = SSet.const z) :
    SSet.IsColimitCylinder
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (leadingIncl hu).op) ▷ Δ[1] ≫ c) z ↔
      SSet.IsColimitCylinder c z :=
  SSet.IsColimitCylinder.precomp_iff hc _ fun H H' ↦
    SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_structuredArrow_leadingIncl hu) H H'

end Canon.MultiSimplex
