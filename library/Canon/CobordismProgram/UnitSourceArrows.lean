import Canon.HigherCat.HomotopyFiberProduct
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The 1-morphisms that start at the unit

A symmetric monoidal functor `Z` sends a 1-morphism whose source is empty to a 1-morphism whose
source is identified with the unit, the identification being part of `Z`: a functor is a
homotopy coherent map, so it carries a path from the source of the value to the value at the
source, and a path from the image of the unit to the same value.  The space of 1-morphisms with
such an identification is the homotopy fibre product of the map that takes the source and of the
unit `C⟨0⟩ ⟶ C⟨1⟩`, in the form in which both paths end at a common object.  For a symmetric
monoidal `C` the space `C⟨0⟩` is contractible, and this is the homotopy fibre of the source over
any one unit object.

## Main definitions

* `CobordismProgram.unitSourceArrows C`: the space of 1-morphisms of `C⟨1⟩` with source
  identified with the unit.
* `CobordismProgram.unitFiberArrows C e`: the homotopy fibre of the source over the unit object
  given by `e`.
* `CobordismProgram.unitSourceArrows.ofFiber C e`: its comparison with the homotopy fibre over
  the unit object given by `e`.

The helper `CobordismProgram.unitSourceEval` evaluates symmetric monoidal functors at a
1-morphism whose source is the image of an object of the value at `⟨0⟩`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismProgram

open HigherCat

variable {n : ℕ}

/-- The multi-index `(1, 0, …, 0)` of the 1-morphisms. -/
abbrev arrowIndex (n : ℕ) : Fin (n + 1) → SimplexCategory :=
  (consFunctor n).obj (⦋1⦌, zeroIndex n)

/-- The morphism of multi-indices from `(0, …, 0)` to `(1, 0, …, 0)` that picks the vertex `0`
in every direction: the source of a 1-morphism. -/
def sourceHom (n : ℕ) : zeroIndex (n + 1) ⟶ arrowIndex n :=
  fun _ => SimplexCategory.const ⦋0⦌ _ 0

/-- The map that takes the source of a 1-morphism, from the space of 1-morphisms to the space of
objects. -/
def sourceMap (X : NUpleSimplicialSpace.{u} (n + 1)) : X.obj (op (arrowIndex n)) ⟶ X.core :=
  X.map (sourceHom n).op

/-- The unit as a map from the space of objects of `C⟨0⟩` to that of `C⟨1⟩`; the image of an
object `e` is the unit object `HigherCat.gammaBase C e ⟨1⟩`. -/
def unitMap {m : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} m) :
    (C.obj (0 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
  (C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex m))

/-- The space of 1-morphisms of `C` whose source is identified with the unit, for a functor `C`
from Segal's category `Γ` to (n+1)-uple simplicial spaces.  A simplex is a 1-morphism `f`, an
object `x`, an object `e` of `C⟨0⟩`, a path from the source of `f` to `x` and a path from the
image of `e` in `C⟨1⟩` to `x`: the homotopy fibre product of the map that takes the source with
the projection to `x` of the space of pairs of `e` and such a path, the objects of `C⟨1⟩` with an
identification with the unit.  For a symmetric monoidal `C` the space of objects of `C⟨0⟩` is
contractible, so that it is the homotopy fibre of the source over the unit object of any `e`.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the framed variation, so no equivariance: "1 → C" is a 1-morphism with an identification of its source with the unit; the unit is the image of the contractible space C⟨0⟩, and the identification is a pair of paths to a common object, as coherent functors give it; for symmetric monoidal complete C equivalent to the homotopy fibre over one unit object (`ofFiber`). -/
noncomputable def unitSourceArrows (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    SSet.{u} :=
  hoPullback (sourceMap (C.obj (1 : ℕ))) (hoPullback.snd (unitMap C) (𝟙 (C.obj (1 : ℕ)).core))

/-- The homotopy fibre, over the unit object given by an object `e` of `C⟨0⟩`, of the map that
takes the source of a 1-morphism: a simplex is a 1-morphism of `C⟨1⟩` with a path from its source
to that unit object, the image of `e` under `⟨0⟩ ⟶ ⟨1⟩`.

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the framed variation, so no equivariance; 1-morphisms 1 → C for a chosen unit object: the unit is the image of an object e of C⟨0⟩, whose space of objects is contractible for symmetric monoidal C; the identification is a path. -/
noncomputable def unitFiberArrows (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (C.obj (0 : ℕ)).Obj) : SSet.{u} :=
  hoFiber (sourceMap (C.obj (1 : ℕ))) (gammaBase C e (1 : ℕ))

/-- The 1-morphism of a simplex of the homotopy fibre over a unit object. -/
noncomputable def unitFiberArrows.arrow (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (C.obj (0 : ℕ)).Obj) : unitFiberArrows C e ⟶ (C.obj (1 : ℕ)).obj (op (arrowIndex n)) :=
  hoFiber.ι (sourceMap (C.obj (1 : ℕ))) (gammaBase C e (1 : ℕ))

/-- The 1-morphism of a simplex of the space of 1-morphisms with source identified with the
unit. -/
noncomputable def unitSourceArrows.arrow (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    unitSourceArrows C ⟶ (C.obj (1 : ℕ)).obj (op (arrowIndex n)) :=
  hoPullback.fst _ _

/-- The comparison with the homotopy fibre of the source over the unit object given by an
object `e` of `C⟨0⟩`: a 1-morphism `f` with a path `γ` from its source to that unit object goes
to `f`, the unit object, `e`, the path `γ` and the constant path at the unit object.

See more: standard textbooks
Convention: any object e of C⟨0⟩ gives a unit object; for symmetric monoidal C the choice is contractible and the comparison is a weak equivalence. -/
noncomputable def unitSourceArrows.ofFiber (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (C.obj (0 : ℕ)).Obj) :
    unitFiberArrows C e ⟶ unitSourceArrows C :=
  hoPullback.map (𝟙 _)
    (hoPullback.lift (a := SSet.const e) (b := SSet.const (gammaBase C e (1 : ℕ)))
      (f := unitMap C) (g := 𝟙 (C.obj (1 : ℕ)).core) (SSet.const_comp _ _))
    (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
    ((Category.comp_id _).trans (hoPullback.lift_snd _).symm)

section Edge

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The value of homotopy coherent natural transformations on an arrow `α` at a vertex `x`: a
family of paths in the target at `d'`. -/
noncomputable def evalEdge {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    coherentNat F G ⟶ pathSpace (G.obj d') :=
  MonoidalClosed.curry (lift (SSet.const x) (𝟙 (Δ[1] ⊗ coherentNat F G)) ≫
    coherentNat.universal F G 1 (ComposableArrows.mk₁ α))

/-- The value on an arrow at the vertex `i` of `Δ[1]` is the value of the universal family on the
arrow, restricted to that vertex. -/
theorem evalEdge_ev {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) (i : Fin 2) :
    evalEdge (G := G) α x ≫ pathSpace.ev _ i =
      lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 _)) ≫
        coherentNat.universal F G 1 (ComposableArrows.mk₁ α) := by
  have h1 : evalEdge (G := G) α x ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (pathSpace (G.obj d'))) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (coherentNat F G)) ≫
        (Δ[1] ◁ evalEdge (G := G) α x) := by
    ext : 1 <;> simp [SSet.comp_const]
  rw [pathSpace.ev, ← Category.assoc, h1, Category.assoc, evalEdge, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_curry]
  exact (lift_const_lift x _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The path on an arrow runs from the image of the value at `x` to the value at the image of
`x`. -/
theorem evalEdge_ev_zero {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    evalEdge (G := G) α x ≫ pathSpace.ev _ 0 = coherentNat.evalAt d x ≫ G.map α := by
  rw [evalEdge_ev, ← coherentNat.universal_evalAt]
  let φ := coherentNat.universal F G
  let L : coherentNat F G ⟶ Δ[0] ⊗ coherentNat F G :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have h := (coherentNat.universal_isCoherent F G) 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (ComposableArrows.mk₁ α)
  have hid : F.map (𝟙 d) ▷ (Δ[0] ⊗ coherentNat F G) ≫
      φ 0 (ComposableArrows.mk₀ d) ≫ G.map α = φ 0 (ComposableArrows.mk₀ d) ≫ G.map α :=
    (congrArg (fun t => t ▷ (Δ[0] ⊗ coherentNat F G) ≫
        φ 0 (ComposableArrows.mk₀ d) ≫ G.map α) (F.map_id d)).trans
      ((congrArg (fun t => t ≫ φ 0 (ComposableArrows.mk₀ d) ≫ G.map α)
        (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).trans ((congrArg (fun t => lift (SSet.const x) L ≫ t)
    hid.symm).trans ((congrArg (fun t => lift (SSet.const x) L ≫ t) h).trans ?_))
  refine (lift_const_whiskerLeft x L _ _).trans ?_
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The path on an arrow ends at the value at the image of `x`. -/
theorem evalEdge_ev_one {d d' : D} (α : d ⟶ d') (x : F.obj d _⦋0⦌) :
    evalEdge (G := G) α x ≫ pathSpace.ev _ 1 = coherentNat.evalAt d' ((F.map α).app _ x) := by
  rw [evalEdge_ev, ← coherentNat.universal_evalAt]
  let φ := coherentNat.universal F G
  let L : coherentNat F G ⟶ Δ[0] ⊗ coherentNat F G :=
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)
  have h := (coherentNat.universal_isCoherent F G) 0 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (ComposableArrows.mk₁ α)
  have hid : φ 0 (ComposableArrows.mk₀ d') ≫ G.map (𝟙 d') = φ 0 (ComposableArrows.mk₀ d') :=
    (congrArg (fun t => φ 0 (ComposableArrows.mk₀ d') ≫ t) (G.map_id d')).trans
      (Category.comp_id _)
  refine Eq.symm ?_
  refine (lift_const_whiskerRight x L (F.map α) (φ 0 (ComposableArrows.mk₀ d'))).trans
    ((congrArg (fun t => lift (SSet.const x) L ≫ (F.map α ▷ (Δ[0] ⊗ coherentNat F G) ≫ t))
      hid.symm).trans ((congrArg (fun t => lift (SSet.const x) L ≫ t) h).trans ?_))
  refine (lift_const_whiskerLeft x L _ _).trans ?_
  rfl

end Edge

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
  (f : ((A.obj (1 : ℕ)).obj (op (arrowIndex n))) _⦋0⦌) (p : (A.obj (0 : ℕ)).Obj)

/-- The diagram out of which the space of objects of the symmetric monoidal functors from `A` is
formed: `A` paired with the one cell of the multi-index `(0, …, 0)`. -/
abbrev objectsDiagram (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
    (Fin (n + 1) → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} (n + 1)).obj (zeroIndex (n + 1)))

/-- The arrow of the category of pairs that takes the source of a 1-morphism. -/
abbrev sourceArrow (n : ℕ) :
    (((1 : ℕ), op (arrowIndex n)) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op (zeroIndex (n + 1))) :=
  Prod.mkHom (𝟙 _) (sourceHom n).op

/-- The arrow of the category of pairs that takes the unit. -/
abbrev unitArrow (n : ℕ) :
    (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op (zeroIndex (n + 1))) :=
  Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 _)

/-- On the source arrow the diagram of `C` takes the source. -/
theorem uncurry_map_sourceArrow :
    (Functor.uncurry.obj C).map (sourceArrow n) = sourceMap (C.obj (1 : ℕ)) := by
  show (C.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫
    (C.obj (1 : ℕ)).map (sourceHom n).op = _
  rw [C.map_id]
  exact Category.id_comp _

/-- On the unit arrow the diagram of `C` is the unit. -/
theorem uncurry_map_unitArrow :
    (Functor.uncurry.obj C).map (unitArrow n) = unitMap C := by
  show (C.map (SegalGamma.unitHom (1 : ℕ))).app _ ≫ (C.obj (1 : ℕ)).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- A vertex of `A` at a pair, with the one cell over it. -/
abbrev withCell {d : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (x : ((A.obj d.1).obj d.2) _⦋0⦌) : (objectsDiagram A).obj d _⦋0⦌ :=
  ⟨x, ULift.up (Quot.mk _ (toZero d.2.unop))⟩

/-- When the source of `f` is the image of `p`, the source arrow at `f` and the unit arrow at
`p` end at the same vertex. -/
theorem sourceArrow_withCell
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    ((objectsDiagram A).map (sourceArrow n)).app _ (withCell f) =
      ((objectsDiagram A).map (unitArrow n)).app _ (withCell p) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (h.trans ?_)
    · show ((A.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫
        (A.obj (1 : ℕ)).map (sourceHom n).op).app _ f = _
      rw [A.map_id]
      rfl
    · show _ = ((A.map (SegalGamma.unitHom (1 : ℕ))).app _ ≫
        (A.obj (1 : ℕ)).map (𝟙 _)).app _ p
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
  · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _)

/-- Evaluation of symmetric monoidal functors at a 1-morphism `f` of `A⟨1⟩` whose source is the
image of an object `p` of `A⟨0⟩`: a functor `Z` goes to `Z f`, the value of `Z` at the source of
`f`, the object `Z p` of `C⟨0⟩`, and the two paths of `Z` on the source arrow and on the unit
arrow. -/
noncomputable def unitSourceEval
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    (symmMonoidalFun A C).core ⟶ unitSourceArrows C :=
  hoPullback.mk (symmMonoidalFun.evalAt C (op (arrowIndex n)) f)
    (hoPullback.mk
      (coherentNat.evalAt (F := objectsDiagram A) (G := Functor.uncurry.obj C)
        (((0 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _) (withCell p))
      (coherentNat.evalAt (F := objectsDiagram A) (G := Functor.uncurry.obj C)
        (((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)
        (((objectsDiagram A).map (sourceArrow n)).app _ (withCell f)))
      (evalEdge (F := objectsDiagram A) (G := Functor.uncurry.obj C) (unitArrow n) (withCell p))
      ((congrArg (_ ≫ ·) (uncurry_map_unitArrow C).symm).trans
        (evalEdge_ev_zero (unitArrow n) (withCell p)).symm)
      ((Category.comp_id _).trans
        ((congrArg (coherentNat.evalAt _) (sourceArrow_withCell f p h)).trans
          (evalEdge_ev_one (unitArrow n) (withCell p)).symm)))
    (evalEdge (F := objectsDiagram A) (G := Functor.uncurry.obj C) (sourceArrow n) (withCell f))
    ((congrArg (_ ≫ ·) (uncurry_map_sourceArrow C).symm).trans
      (evalEdge_ev_zero (sourceArrow n) (withCell f)).symm)
    ((hoPullback.mk_snd _ _ _ _ _).trans (evalEdge_ev_one (sourceArrow n) (withCell f)).symm)

/-- The 1-morphism of the value is the value at `f`. -/
theorem unitSourceEval_fst
    (h : (sourceMap (A.obj (1 : ℕ))).app _ f = (unitMap A).app _ p) :
    unitSourceEval C f p h ≫ hoPullback.fst _ _ =
      symmMonoidalFun.evalAt C (op (arrowIndex n)) f :=
  hoPullback.mk_fst _ _ _ _ _

end CobordismProgram
