import Canon.HigherFusion.Ribbon.Proofs.ArrowPaths
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveData
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.EdgeImage

/-!
# A space maps to the classification diagram of its homotopy category

For a simplicial space whose space of objects is a Kan complex the objects, the paths and the
arrows at its vertices give level data in its homotopy category, so a map to the classification
diagram of that category, natural in the space.

## Main definitions

* `HigherFusion.Ribbon.zeroSliceMapOf f`: a map on the simplicial spaces of levels.
* `HigherFusion.Ribbon.homotopyData Z`: the level data in the homotopy category.

## Main results

* `HigherFusion.Ribbon.LevelData.toIsoNerve_natural`: compatible data give compatible maps.
* `HigherFusion.Ribbon.homotopyData_natural`: the map is natural.
-/

open CategoryTheory Simplicial Opposite HigherCat SSet HigherCat.NUpleSimplicialSpace
open InfinityCat (vertexOf edgeOf vertexOf_map edgeOf_map_edge)

noncomputable section

namespace HigherFusion.Ribbon

namespace LevelData

variable {X X' : SimplicialObject SSet.{0}} {C C' : Type} [SmallCategory C] [SmallCategory C']

/-- Morphisms of chains in a groupoid that agree componentwise between equal chains agree. -/
theorem core_hom_heq {J B : Type} [SmallCategory J] [SmallCategory B] {a b a' b' : Core (J ⥤ B)}
    {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b')
    (h : ∀ j, HEq (f.iso.hom.app j) (f'.iso.hom.app j)) : HEq f f' := by
  subst ha hb
  exact heq_of_eq (Core.hom_ext (NatTrans.ext (funext fun j => eq_of_heq (h j))))

variable (D : LevelData X C) (D' : LevelData X' C') (φ : X ⟶ X') (K : C ⥤ C')

/-- **Compatible data give compatible maps to the classification diagrams.** -/
theorem toIsoNerve_natural
    (ho : ∀ v, D'.obj ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) v) = K.obj (D.obj v))
    (hi : ∀ {x y : (X _⦋0⦌) _⦋0⦌} (e : Edge x y) {x' y' : (X' _⦋0⦌) _⦋0⦌}
      (_ : x' = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) (_ : y' = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
      (e' : Edge x' y'), e'.edge = (φ.app (op ⦋0⦌)).app (op ⦋1⦌) e.edge →
        HEq (D'.iso e').hom (K.map (D.iso e).hom))
    (hh : ∀ {x y : (X _⦋0⦌) _⦋0⦌} (a : (X _⦋1⦌) _⦋0⦌) (hs : edgeSource X a = x)
      (ht : edgeTarget X a = y) {x' y' : (X' _⦋0⦌) _⦋0⦌}
      (_ : x' = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) (_ : y' = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
      (a' : (X' _⦋1⦌) _⦋0⦌) (hs' : edgeSource X' a' = x') (ht' : edgeTarget X' a' = y'),
        a' = (φ.app (op ⦋1⦌)).app (op ⦋0⦌) a →
          HEq (D'.hom a' hs' ht') (K.map (D.hom a hs ht))) :
    φ ≫ D'.toIsoNerve = D.toIsoNerve ≫ isoNerveMap K := by
  let ψ : vertexRow X ⟶ vertexRow X' := Functor.whiskerRight φ _
  have hvert : ∀ {n : SimplexCategoryᵒᵖ} (v : (X.obj n) _⦋0⦌) (i : Fin (n.unop.len + 1)),
      vertexOf (X := vertexRow X') ((φ.app n).app (op ⦋0⦌) v) i =
        (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (vertexOf (X := vertexRow X) v i) := fun v i =>
    (NatTrans.naturality_apply ψ _ v).symm
  have hchain : ∀ {n : SimplexCategoryᵒᵖ} (v : (X.obj n) _⦋0⦌),
      D'.chain ((φ.app n).app (op ⦋0⦌) v) = D.chain v ⋙ K := by
    intro n v
    refine CategoryTheory.Functor.hext
      (fun i => (congrArg D'.obj (hvert v i)).trans (ho _)) fun i i' f => ?_
    exact hh (edgeOf (A := vertexRow X) v i i' (leOfHom f)).edge (edgeSource_edge _)
      (edgeTarget_edge _) (hvert v i) (hvert v i') _ (edgeSource_edge _) (edgeTarget_edge _)
      (NatTrans.naturality_apply ψ _ v).symm
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun σ => ?_))
  have hv : ∀ i : Fin (k.unop.len + 1), vertexOf ((φ.app n).app k σ) i =
      (φ.app n).app (op ⦋0⦌) (vertexOf σ i) := fun i =>
    (NatTrans.naturality_apply (φ.app n) _ σ).symm
  have hobj : ∀ i, Core.mk (D'.chain (vertexOf ((φ.app n).app k σ) i)) =
      Core.mk (D.chain (vertexOf σ i) ⋙ K) := fun i =>
    congrArg Core.mk ((congrArg D'.chain (hv i)).trans (hchain _))
  refine CategoryTheory.Functor.hext hobj fun i i' f => core_hom_heq (hobj i) (hobj i') fun j => ?_
  have hx : ∀ w : Fin (k.unop.len + 1),
      (X'.map (SimplexCategory.const ⦋0⦌ n.unop j).op).app (op ⦋0⦌)
          (vertexOf ((φ.app n).app k σ) w) =
        (φ.app (op ⦋0⦌)).app (op ⦋0⦌)
          ((X.map (SimplexCategory.const ⦋0⦌ n.unop j).op).app (op ⦋0⦌) (vertexOf σ w)) :=
    fun w => (congrArg _ (hv w)).trans (congrArg (fun g => g.app (op ⦋0⦌) (vertexOf σ w))
      (φ.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op).symm)
  refine hi (edgeAt (edgeOf σ i i' (leOfHom f)) j) (hx i) (hx i') _ ?_
  refine (congrArg ((X'.map (SimplexCategory.const ⦋0⦌ n.unop j).op).app (op ⦋1⦌))
    (NatTrans.naturality_apply (φ.app n) _ σ).symm).trans ?_
  exact congrArg (fun g => g.app (op ⦋1⦌) (edgeOf σ i i' (leOfHom f)).edge)
    (φ.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op).symm

end LevelData

variable (Z : NUpleSimplicialSpace.{0} (0 + 1)) [SSet.KanComplex (Z.zeroSlice _⦋0⦌)]

/-- **The level data in the homotopy category.** -/
def homotopyData : LevelData Z.zeroSlice (hoCat Z) where
  obj v := hoCat.mk (objAt v)
  iso e := pathAtIso e
  iso_comp h := pathAt_comp h
  hom a hs ht := arrowAt a hs ht
  hom_natural ε _ _ _ _ hs ht hs' ht' ex ey hx hy := arrowAt_natural ε hs ht hs' ht' ex ey hx hy
  hom_comp t x y z hs₂ ht₂ _ ht₀ _ _ :=
    hoCat.homOfEdge_comp_of_triangle Z t
      (((edgeSource_δ Z.zeroSlice t 2).symm.trans hs₂).trans (objZero_objAt x).symm)
      (((edgeTarget_δ Z.zeroSlice t 2).symm.trans ht₂).trans (objZero_objAt y).symm)
      (((edgeTarget_δ Z.zeroSlice t 0).symm.trans ht₀).trans (objZero_objAt z).symm)
  hom_degenerate x _ _ := hoCat.homOfEdge_σ Z (objAt x) x _ _

variable {Z} {Z' : NUpleSimplicialSpace.{0} (0 + 1)} [SSet.KanComplex (Z'.zeroSlice _⦋0⦌)]

/-- A map of spaces on the simplicial spaces of levels. -/
abbrev zeroSliceMapOf (f : Z ⟶ Z') : Z.zeroSlice ⟶ Z'.zeroSlice :=
  Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))

omit [SSet.KanComplex (Z.zeroSlice _⦋0⦌)] [SSet.KanComplex (Z'.zeroSlice _⦋0⦌)] in
/-- Objects at vertices are natural. -/
theorem objAt_map (f : Z ⟶ Z') (v : (Z.zeroSlice _⦋0⦌) _⦋0⦌) :
    objAt (((zeroSliceMapOf f).app (op ⦋0⦌)).app (op ⦋0⦌) v) = objMap f (objAt v) := by
  refine (objZero_bijective Z').1 ((objZero_objAt _).trans ?_)
  refine (congrArg (((zeroSliceMapOf f).app (op ⦋0⦌)).app (op ⦋0⦌))
    (objZero_objAt v)).symm.trans ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) (objAt v))
    (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)

omit [SSet.KanComplex (Z'.zeroSlice _⦋0⦌)] in
/-- The morphisms of equal paths between equal objects agree. -/
theorem homOfPath_heq {x x' y y' : Z'.Obj} (hx : x = x') (hy : y = y')
    {p p' : Δ[1] ⟶ Z'.zeroSlice _⦋0⦌} (hp : p = p')
    (a₀ : intervalVertex 0 ≫ p = SSet.const (Z'.objZero x))
    (a₁ : intervalVertex 1 ≫ p = SSet.const (Z'.objZero y))
    (b₀ : intervalVertex 0 ≫ p' = SSet.const (Z'.objZero x'))
    (b₁ : intervalVertex 1 ≫ p' = SSet.const (Z'.objZero y')) :
    HEq (hoCat.homOfPath p a₀ a₁) (hoCat.homOfPath p' b₀ b₁) := by
  subst hx hy hp
  rfl

omit [SSet.KanComplex (Z'.zeroSlice _⦋0⦌)] in
/-- The morphisms of equal arrows between equal objects agree. -/
theorem homOfEdge_heq {x x' y y' : Z'.Obj} (hx : x = x') (hy : y = y')
    {a a' : (Z'.zeroSlice _⦋1⦌) _⦋0⦌} (ha : a = a')
    (s : edgeSource Z'.zeroSlice a = Z'.objZero x) (t : edgeTarget Z'.zeroSlice a = Z'.objZero y)
    (s' : edgeSource Z'.zeroSlice a' = Z'.objZero x')
    (t' : edgeTarget Z'.zeroSlice a' = Z'.objZero y') :
    HEq (hoCat.homOfEdge a s t) (hoCat.homOfEdge a' s' t') := by
  subst hx hy ha
  rfl

/-- **The map to the classification diagram of the homotopy category is natural.** -/
theorem homotopyData_natural (f : Z ⟶ Z') :
    zeroSliceMapOf f ≫ (homotopyData Z').toIsoNerve =
      (homotopyData Z).toIsoNerve ≫ isoNerveMap (hoCat.map f) := by
  refine LevelData.toIsoNerve_natural _ _ _ _ (fun v => congrArg hoCat.mk (objAt_map f v))
    (fun {x y} e {x' y'} hx hy e' he => ?_) fun {x y} a hs ht {x' y'} hx hy a' hs' ht' ha => ?_
  · subst hx hy
    obtain ⟨g₀, g₁, hg⟩ := FusionFieldTheory.RotationSphere.exists_map_homOfPath_eq f
      (SSet.yonedaEquiv.symm e.edge) (edgePath_zero_objAt e) (edgePath_one_objAt e)
    refine (homOfPath_heq (objAt_map f x) (objAt_map f y) ?_ (edgePath_zero_objAt e')
      (edgePath_one_objAt e') g₀ g₁).trans (heq_of_eq hg.symm)
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact he
  · subst hx hy
    obtain ⟨s', t', hg⟩ := hoCat.exists_map_homOfEdge_eq f a
      (hs.trans (objZero_objAt x).symm) (ht.trans (objZero_objAt y).symm)
    exact (homOfEdge_heq (objAt_map f x) (objAt_map f y) ha _ _ s' t').trans (heq_of_eq hg.symm)

end HigherFusion.Ribbon

end
