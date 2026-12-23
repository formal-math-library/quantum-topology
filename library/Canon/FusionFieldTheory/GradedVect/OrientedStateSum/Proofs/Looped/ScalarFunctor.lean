/-
The functor of a theory on closed cells of dimension two, and the scalar at a closed cell.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ClosedThree
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Target
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitEnds
import Canon.Lemmas.HigherCat.ClosedValue

/-!
# The looped functor of a theory

A theory with values in the target of tensor categories sends the closed cells of dimension two of
its source to bimodule functors from `Vect` to itself, and those given by cells of the unit part
to the identity functor.  In these terms it has the scalar `z` at a cell of multi-index
`(1, 1, 1)` between two of the latter exactly when the class of the cell goes to multiplication
by `z`.

## Main results

* `FusionFieldTheory.hasUnitFaces_three_of_ends`: such a cell has unit faces in three directions.
* `FusionFieldTheory.ofCell_three_heq`, `FusionFieldTheory.ofLoop_three_heq`: closed cells of
  dimension three as arrows of those of dimension two.
* `FusionFieldTheory.exists_loopedInverse`: **the looped functor** and its scalars.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat TensorCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory

/-- For the inverse of an equivalence, a square into images of the equivalence is one into their
sources. -/
theorem inv_map_comp_eq_iff {C D : Type*} [Category C] [Category D] (L : C ⥤ D) [L.IsEquivalence]
    {c : C} {a b : D} (α : a ≅ L.obj c) (β : b ≅ L.obj c) (f : a ⟶ b) (s : c ⟶ c) :
    L.inv.map f ≫ (L.inv.mapIso β ≪≫ (L.asEquivalence.unitIso.app c).symm).hom =
        (L.inv.mapIso α ≪≫ (L.asEquivalence.unitIso.app c).symm).hom ≫ s ↔
      f ≫ β.hom = α.hom ≫ L.map s := by
  let u : L.inv.obj (L.obj c) ⟶ c := (L.asEquivalence.unitIso.app c).inv
  have h : L.inv.map (L.map s) ≫ u = u ≫ s := L.asEquivalence.unitIso.inv.naturality s
  change L.inv.map f ≫ L.inv.map β.hom ≫ u = (L.inv.map α.hom ≫ u) ≫ s ↔ _
  have : IsIso u := Iso.isIso_inv _
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, cancel_mono]
  exact ⟨fun e => L.inv.map_injective e, fun e => congrArg L.inv.map e⟩

/-- A square of classes of arrows, read between equal objects. -/
theorem comp_eqToIso_trans_iff {D : Type*} [Category D] {a a' b x x' y : D} (e : x = a)
    (e' : x' = a') (hb : b = y) (ja : a ≅ b) (ja' : a' ≅ b) {M : x ⟶ x'} {f : a ⟶ a'}
    {g : b ⟶ b} {s : y ⟶ y} (hf : f = eqToHom e.symm ≫ M ≫ eqToHom e')
    (hs : s = eqToHom hb.symm ≫ g ≫ eqToHom hb) :
    f ≫ ja'.hom = ja.hom ≫ g ↔
      M ≫ (eqToIso e' ≪≫ ja' ≪≫ eqToIso hb).hom =
        (eqToIso e ≪≫ ja ≪≫ eqToIso hb).hom ≫ s := by
  subst e e' hb hf hs
  simp

/-- The class of the image of an arrow between named objects. -/
theorem homMk_homSpaceMapOfEq {X Y : NUpleSimplicialSpace.{w} 1} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (g : (X.homSpace x y).Obj) :
    hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) g) =
      eqToHom (congrArg hoCat.mk hx.symm) ≫ hoCat.homMk (objMap (homSpaceMap f x y) g) ≫
        eqToHom (congrArg hoCat.mk hy) := by
  subst hx hy
  simp [homSpaceMapOfEq_rfl]

/-- A conjugate by equalities of objects, conjugated again. -/
theorem eqToHom_conj_trans {D : Type*} [Category D] {a b c : D} (p : a = b) (q : c = b)
    (f : b ⟶ b) :
    eqToHom p ≫ f ≫ eqToHom p.symm =
      eqToHom (p.trans q.symm) ≫ (eqToHom q ≫ f ≫ eqToHom q.symm) ≫
        eqToHom (q.trans p.symm) := by
  subst q p
  simp

/-- A cell carried along an equality of multi-indices is the cell. -/
theorem map_eqToHom_heq {L L' : Fin 3 → SimplexCategory} (X : NUpleSimplicialSpace.{w} 3)
    (f : L' = L) (p : (X.obj (op L)) _⦋0⦌) :
    (X.map (eqToHom f).op).app (op ⦋0⦌) p ≍ p := by
  subst f
  simp

/-- Images of corresponding objects under corresponding maps correspond. -/
theorem objMap_heq {T T' S S' : NUpleSimplicialSpace.{w} 0} (e : T = S) (e' : T' = S')
    {f : T ⟶ T'} {g : S ⟶ S'} (hfg : f ≍ g) {c : T.Obj} {c' : S.Obj} (hc : c ≍ c') :
    objMap f c ≍ objMap g c' := by
  subst e e' hfg hc
  rfl

/-- Images under a map corresponding to a composite correspond to images of images. -/
theorem objMap_comp_heq {T T' S M S' : NUpleSimplicialSpace.{w} 0} (e : T = S) (e' : T' = S')
    {f : T ⟶ T'} {g₁ : S ⟶ M} {g₂ : M ⟶ S'} (hfg : f ≍ g₁ ≫ g₂) {c : T.Obj} {c' : S.Obj}
    (hc : c ≍ c') : objMap f c ≍ objMap g₂ (objMap g₁ c') :=
  objMap_heq e e' hfg hc

/-- Objects of equal spaces lie in one component when the corresponding ones do. -/
theorem π₀_mk_eq_iff_of_heq {T S : NUpleSimplicialSpace.{w} 0} (e : T = S) {x x' : T.Obj}
    {y y' : S.Obj} (hx : x ≍ y) (hx' : x' ≍ y') :
    SSet.π₀.mk x = SSet.π₀.mk x' ↔ SSet.π₀.mk y = SSet.π₀.mk y' := by
  subst e hx hx'
  rfl

variable {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 2)}

/-- A map of functors out of `Γ` sends the closed cell given by an object of the unit part to the
one given by its image. -/
theorem objMap_closedCellsMap_unitObject (σ : F ⟶ F')
    (d : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj) :
    objMap (closedCellsMap 2 (n := 1) σ) (unitObject F d) =
      objMap (closedCells.ofZero 2 (n := 1) F')
        (objMap (onesCellsMap 2 (n := 1) (σ.app (0 : ℕ))) d) :=
  congrArg (fun t => objMap t d) (closedCells.ofZero_comp_closedCellsMap 2 (n := 1) σ)

/-- A cell with unit faces in two directions whose edge joins closed cells of the unit part has
unit faces in three directions. -/
theorem hasUnitFaces_three_of_ends
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {d₀ d₁ : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₁)) :
    closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) q := by
  have key : ∀ j : Fin 2,
      ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌) q =
        ((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌)
          (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 3 (zeroIndex 0)))).app (op ⦋0⦌)
            (closedCells.unitCell F _ q)) := by
    intro j
    obtain ⟨d, hd⟩ : ∃ d : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj,
        ((closedCells 2 (n := 1) F).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
            (op ⦋0⦌) (loopedCell F ⦋1⦌ q h₂) =
          (closedCells 2 (n := 1) F).objZero (unitObject F d) := by
      fin_cases j
      exacts [⟨d₀, hs⟩, ⟨d₁, ht⟩]
    have e := (loopedCell_map F (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) q h₂).symm.trans
      (hd.trans (NoAdjointGenerator.objZero_objMap (closedCells.ofZero 2 (n := 1) F) d).symm)
    have e' := congrArg ((closedCells.toCell 2 (n := 1) F
      ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).app (op ⦋0⦌)) e
    have e'' := ((closedCells.toCell_ofCell 2 (n := 1) F _ _ _).symm.trans e').trans
      (congrArg (fun t => t.app (op ⦋0⦌) ((onesCells 2 (n := 1) (F.obj (0 : ℕ))).objZero d))
        (closedCells.ofZero_app_toCell 2 (n := 1) F ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
    have hu := congrArg (closedCells.unitCell F _) e''
    erw [closedCells.unitCell_map, closedCells.unitCell_unit] at hu
    refine e''.trans ((congrArg _ hu.symm).trans ?_)
    exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.unitCell F _ q))
      ((F.map (SegalGamma.unitHom (1 : ℕ))).naturality
        (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op)
  intro L φ i hi hφ
  by_cases hi' : (i : ℕ) < 2
  · exact h₂ L φ i hi' hφ
  · obtain rfl : i = (2 : Fin 3) := Fin.ext (by change (i : ℕ) = 2; omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ a, (φ (2 : Fin 3)).toOrderHom a = j :=
      ⟨(φ (2 : Fin 3)).toOrderHom 0, fun a => hφ a 0⟩
    let ψ : L ⟶ loopIndex 2 ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) := fun a =>
      match a with
      | 0 => φ 0
      | 1 => φ 1
      | 2 => SimplexCategory.const _ _ 0
    have hψ : φ = ψ ≫ loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) := by
      funext a
      match a with
      | 0 => exact (Category.comp_id _).symm
      | 1 => exact (Category.comp_id _).symm
      | 2 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hj))
    have hc : ∀ t, ((F.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) t =
        ((F.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
          (((F.obj (1 : ℕ)).map (loopedMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op).app (op ⦋0⦌)
            t) := fun t =>
      congrArg (fun s => s.app (op ⦋0⦌) t)
        ((congrArg (fun χ => (F.obj (1 : ℕ)).map χ.op) hψ).trans
          ((congrArg (F.obj (1 : ℕ)).map (op_comp ..)).trans ((F.obj (1 : ℕ)).map_comp _ _)))
    exact (hc _).trans ((congrArg _ (key j)).trans (hc _).symm)

/-- The closed cells of dimension three are the arrows of those of dimension two with both ends
in those of the unit part. -/
theorem closedCells_three (F : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) :
    closedCells 3 (n := 0) F = relHom (n := 0) (closedCells.ofZero 2 (n := 1) F) :=
  relLooping_three _

/-- The map of closed cells of dimension three is induced from that of those of dimension two. -/
theorem closedCellsMap_three (σ : F ⟶ F') :
    closedCellsMap 3 (n := 0) σ ≍
      relHomMap (n := 0) (onesCellsMap 2 (n := 1) (σ.app (0 : ℕ)))
        (closedCellsMap 2 (n := 1) σ) (closedCells.ofZero_comp_closedCellsMap 2 (n := 1) σ) :=
  relLoopingMap_three _ _ _ _ (σ.naturality (SegalGamma.unitHom (1 : ℕ)))

/-- The closed cell on a cell is the one along any map equal to that of the unit. -/
theorem ofCell_heq_ofParallel {k n : ℕ} (G : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + k))
    (K : Fin n → SimplexCategory) (q : ((G.obj (1 : ℕ)).obj (op (loopIndex k K))) _⦋0⦌)
    (h : closedCells.HasUnitFaces k G K q) {U' X' : NUpleSimplicialSpace.{w} (n + k)}
    (hU : G.obj (0 : ℕ) = U') (hX : G.obj (1 : ℕ) = X') {u' : U' ⟶ X'}
    (hu : G.map (SegalGamma.unitHom (1 : ℕ)) ≍ u') {q' : (X'.obj (op (loopIndex k K))) _⦋0⦌}
    (hq : q ≍ q') {e' : (U'.obj (op (loopIndex k K))) _⦋0⦌}
    (he : closedCells.unitCell G _ q ≍ e') (h') :
    closedCells.ofCell k G K q h ≍ relLooping.ofParallel k u' K q' e' h' := by
  subst hU hX hu hq he
  exact (closedCells.ofCell_eq_ofParallel k G K q h).heq

/-- Equal edges of equal spaces give equal arrows with both ends in the source. -/
theorem endsVertex_heq {V Y Y' : NUpleSimplicialSpace.{w} 1} (hY : Y = Y') {v : V ⟶ Y}
    {v' : V ⟶ Y'} (hv : v ≍ v') {f : ((Y.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌}
    {f' : ((Y'.curry _⦋1⦌).obj (op (zeroIndex 0))) _⦋0⦌} (hf : f ≍ f')
    {y : ((V.curry _⦋0⦌ ⊗ V.curry _⦋0⦌).obj (op (zeroIndex 0))) _⦋0⦌} (h h') :
    endsVertex v f y h ≍ endsVertex v' f' y h' := by
  subst hY hv hf
  rfl

/-- The closed cell of dimension three on a cell is its edge, with the ends of the edge. -/
theorem ofCell_three_heq
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (h₃ : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) q)
    (h₂ : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {d₀ d₁ : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₀))
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h₂) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d₁)) :
    closedCells.ofCell 3 (n := 0) F (zeroIndex 0) q h₃ ≍
      objMap (homSpaceToRelHom (closedCells.ofZero 2 (n := 1) F) d₀ d₁)
        (hoCat.edgeArrow _ (loopedCell F ⦋1⦌ q h₂) hs ht) := by
  have he := ends_unitEdge_of_ends h₃ h₂ hs ht
  have hcell : loopedCell F ⦋1⦌ q h₂ = relLooping.ofParallel 2 (n := 1)
      (F.map (SegalGamma.unitHom (1 : ℕ))) ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q
      (closedCells.unitCell F _ q) h₂ :=
    closedCells.ofCell_eq_ofParallel 2 (n := 1) F _ q h₂
  have hends : ((closedCells 2 (n := 1) F).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
        (loopedCell F ⦋1⦌ q h₂) =
      (((curryMap (closedCells.ofZero 2 (n := 1) F)).app (op ⦋0⦌) ⊗ₘ
          (curryMap (closedCells.ofZero 2 (n := 1) F)).app (op ⦋0⦌)).app
            (op (zeroIndex 0))).app (op ⦋0⦌)
        (((onesCells 2 (n := 1) (F.obj (0 : ℕ))).ends.app (op (zeroIndex 0))).app (op ⦋0⦌)
          (unitEdge F q)) :=
    Prod.ext
      (hs.trans ((NoAdjointGenerator.objZero_objMap
        (closedCells.ofZero 2 (n := 1) F) d₀).symm.trans
        (congrArg _ he.1.symm)))
      (ht.trans ((NoAdjointGenerator.objZero_objMap
        (closedCells.ofZero 2 (n := 1) F) d₁).symm.trans
        (congrArg _ he.2.symm)))
  have hY : relLooping 2 (n := 1) (F.map (SegalGamma.unitHom (1 : ℕ))) =
      closedCells 2 (n := 1) F := rfl
  have hv : relLooping.ofSource 2 (n := 1) (F.map (SegalGamma.unitHom (1 : ℕ))) ≍
      closedCells.ofZero 2 (n := 1) F := HEq.rfl
  exact (((ofCell_heq_ofParallel (k := 3) (n := 0) F _ q h₃ (U' := F.obj (0 : ℕ))
      (X' := F.obj (1 : ℕ)) (u' := F.map (SegalGamma.unitHom (1 : ℕ))) rfl rfl HEq.rfl
      (q' := q) HEq.rfl (e' := closedCells.unitCell F _ q) HEq.rfl h₃).trans
    (ofParallel_three (F.map (SegalGamma.unitHom (1 : ℕ))) q (closedCells.unitCell F _ q)
      h₃ h₂ (hcell ▸ hends))).trans (endsVertex_heq hY hv hcell.symm.heq _ hends)).trans
    (objMap_homSpaceToRelHom_point (closedCells.ofZero 2 (n := 1) F) _ (unitEdge F q) d₀ d₁
      he.1 he.2 hs ht hends).symm.heq

variable (e : (F.obj (0 : ℕ)).Obj)

/-- The iterated identity of the unit goes to the closed cell given by the image of the degenerate
cell of the unit. -/
theorem objMap_ofLoop_comp_closedCellsMap_base (α : F ⟶ F') :
    objMap (closedCells.ofLoop 2 (n := 1) F e ≫ closedCellsMap 2 (n := 1) α)
        (iteratedLooping.base 2 (n := 1) (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ))) =
      objMap (closedCells.ofZero 2 (n := 1) F')
        (objMap (onesCellsMap 2 (n := 1) (α.app (0 : ℕ)))
          (degenerateCell 2 (n := 1) (F.obj (0 : ℕ)) e)) :=
  (congrArg (objMap (closedCellsMap 2 (n := 1) α))
    (closedCells.objMap_ofLoop_base 2 (n := 1) F e)).trans (objMap_closedCellsMap_unitObject α _)

/-- A threefold loop as a closed cell, for maps that are those of the loops. -/
theorem objMap_heq_of_heq_loopToRel {U X : NUpleSimplicialSpace.{w} 3} (u : U ⟶ X) (e : U.Obj)
    {x : X.Obj} {T₂ : NUpleSimplicialSpace.{w} 1} {T₃ : NUpleSimplicialSpace.{w} 0}
    {T : NUpleSimplicialSpace.{w} 0} {f₃ : T ⟶ T₃} {f₂ : iteratedLooping 2 (n := 1) X x ⟶ T₂}
    {v : onesCells 2 (n := 1) U ⟶ T₂} (hx : x = objMap (m := 0 + 3) u e) (h₂ : T₂ = relLooping 2 (n := 1) u)
    (h₃ : T₃ = relLooping 3 (n := 0) u) (hf₃ : f₃ ≍ loopToRel 3 (n := 0) u e)
    (hf₂ : f₂ ≍ loopToRel 2 (n := 1) u e) (hv : v ≍ relLooping.ofSource 2 (n := 1) u)
    (hT : T = iteratedLooping 3 (n := 0) X x)
    (hd : objMap f₂ (iteratedLooping.base 2 (n := 1) X x) =
      objMap v (degenerateCell 2 (n := 1) U e))
    (hT' : T = (iteratedLooping 2 (n := 1) X x).homSpace (iteratedLooping.base 2 (n := 1) X x)
      (iteratedLooping.base 2 (n := 1) X x))
    (ℓ : T.Obj) :
    objMap f₃ ℓ ≍
      objMap (homSpaceToRelHom v (degenerateCell 2 (n := 1) U e) (degenerateCell 2 (n := 1) U e))
        (objMap (homSpaceMapOfEq f₂ hd hd)
          (cast (congrArg NUpleSimplicialSpace.Obj hT') ℓ)) := by
  subst hx h₂ h₃ hT hf₃ hf₂ hv
  exact objMap_comp_heq (iteratedLooping_three_eq_homSpace _ _) (relLooping_three u)
    (loopToRel_three u e) (cast_heq _ ℓ).symm

/-- The threefold looping at the unit, the dimension written as for threefold and twofold
loops. -/
theorem iteratedLooping_three_gammaBase :
    iteratedLooping 3 (n := 0) (CategoryTheory.Functor.obj (D := NUpleSimplicialSpace.{w} (0 + 3))
        F (1 : ℕ)) (gammaBase (n := 0 + 3) F e (1 : ℕ)) =
      (iteratedLooping 2 (n := 1) (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ))).homSpace
        (iteratedLooping.base 2 (n := 1) (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ)))
        (iteratedLooping.base 2 (n := 1) (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ))) :=
  iteratedLooping_three_eq_homSpace (F.obj (1 : ℕ)) (gammaBase F e (1 : ℕ))

/-- The closed cell of a threefold loop is the loop, carried to the closed cells of dimension
two. -/
theorem ofLoop_three_heq
    (ℓ : (iteratedLooping 3 (n := 0) (CategoryTheory.Functor.obj
      (D := NUpleSimplicialSpace.{w} (0 + 3)) F (1 : ℕ))
      (gammaBase (n := 0 + 3) F e (1 : ℕ))).Obj) :
    objMap (closedCells.ofLoop 3 (n := 0) F e) ℓ ≍
      objMap (homSpaceToRelHom (closedCells.ofZero 2 (n := 1) F)
          (degenerateCell 2 (n := 1) (F.obj (0 : ℕ)) e)
          (degenerateCell 2 (n := 1) (F.obj (0 : ℕ)) e))
        (objMap (homSpaceMapOfEq (closedCells.ofLoop 2 (n := 1) F e)
            (closedCells.objMap_ofLoop_base 2 (n := 1) F e)
            (closedCells.objMap_ofLoop_base 2 (n := 1) F e))
          (cast (congrArg NUpleSimplicialSpace.Obj (iteratedLooping_three_gammaBase e)) ℓ)) :=
  objMap_heq_of_heq_loopToRel (x := gammaBase F e (1 : ℕ)) (T₂ := closedCells 2 (n := 1) F)
    (T₃ := closedCells 3 (n := 0) F) (f₃ := closedCells.ofLoop 3 (n := 0) F e)
    (f₂ := closedCells.ofLoop 2 (n := 1) F e) (v := closedCells.ofZero 2 (n := 1) F)
    (F.map (SegalGamma.unitHom (1 : ℕ))) e rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl rfl
    (closedCells.objMap_ofLoop_base 2 (n := 1) F e) (iteratedLooping_three_gammaBase e) ℓ

variable {e}

/-- The iterated identities at equal objects of equal spaces are equal. -/
theorem base_heq {k n : ℕ} {X X' : NUpleSimplicialSpace.{w} (n + k)} (hX : X = X') {x : X.Obj}
    {x' : X'.Obj} (hx : x ≍ x') :
    iteratedLooping.base k (n := n) X x ≍ iteratedLooping.base k (n := n) X' x' := by
  subst hX hx
  rfl

/-- Images under equal maps of equal objects are equal. -/
theorem objMap_congr {m : ℕ} {Z Z' Y : NUpleSimplicialSpace.{w} m} (hZ : Z = Z') {f : Z ⟶ Y}
    {f' : Z' ⟶ Y} (hf : f ≍ f') {z : Z.Obj} {z' : Z'.Obj} (hz : z ≍ z') :
    objMap f z = objMap f' z' := by
  subst hZ hf hz
  rfl

/-- Images of a loop under equal maps, read in two ways, are equal. -/
theorem objMap_homSpaceMapOfEq_cast {T : NUpleSimplicialSpace.{w} 0}
    {Z Z' Y : NUpleSimplicialSpace.{w} 1} (hZ : Z = Z') {f : Z ⟶ Y} {f' : Z' ⟶ Y} (hf : f ≍ f')
    {z : Z.Obj} {z' : Z'.Obj} (hz : z ≍ z') {y : Y.Obj} (h : objMap f z = y)
    (h' : objMap f' z' = y) (hT : T = Z.homSpace z z) (hT' : T = Z'.homSpace z' z') (ℓ : T.Obj) :
    objMap (homSpaceMapOfEq f h h) (cast (congrArg NUpleSimplicialSpace.Obj hT) ℓ) =
      objMap (homSpaceMapOfEq f' h' h') (cast (congrArg NUpleSimplicialSpace.Obj hT') ℓ) := by
  subst hZ hf hz hT
  rfl

/-- The component of an image of an arrow with both ends in the source, as a class. -/
theorem π₀_mk_relHomMap {U X U' X' : NUpleSimplicialSpace.{w} 1} {v : U ⟶ X} (v' : U' ⟶ X')
    (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') (d₀ d₁ : U.Obj)
    (h₀ : objMap b (objMap v d₀) = objMap v' (objMap a d₀))
    (h₁ : objMap b (objMap v d₁) = objMap v' (objMap a d₁))
    (g : (X.homSpace (objMap v d₀) (objMap v d₁)).Obj) :
    SSet.π₀.mk (objMap (relHomMap a b h) (objMap (homSpaceToRelHom v d₀ d₁) g)) =
      endsClass v' (objMap a d₀) (objMap a d₁) (objMap (homSpaceMapOfEq b h₀ h₁) g) :=
  (SSet.mapπ₀_mk _ _).symm.trans (endsClass_map v v' a b h d₀ d₁ rfl rfl h₀ h₁ g)

/-- The component of an image of an image of an arrow, as a class. -/
theorem π₀_mk_relHomMap_comp {Z U X U' X' : NUpleSimplicialSpace.{w} 1} {v : U ⟶ X}
    (v' : U' ⟶ X') (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') (f : Z ⟶ X) {z : Z.Obj}
    (d : U.Obj) (hf : objMap f z = objMap v d) (h₀ : objMap b (objMap v d) = objMap v' (objMap a d))
    {f' : Z ⟶ X'} (hf' : f ≫ b = f') (hz : objMap f' z = objMap v' (objMap a d))
    (g : (Z.homSpace z z).Obj) :
    SSet.π₀.mk (objMap (relHomMap a b h) (objMap (homSpaceToRelHom v d d)
        (objMap (homSpaceMapOfEq f hf hf) g))) =
      endsClass v' (objMap a d) (objMap a d) (objMap (homSpaceMapOfEq f' hz hz) g) := by
  subst hf'
  refine (π₀_mk_relHomMap v' a b h d d h₀ h₀ _).trans (congrArg (endsClass v' _ _) ?_)
  exact (congrArg (fun t => objMap t g) (homSpaceMapOfEq_comp f b hf hf h₀ h₀ hz hz)).symm

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {e₀ : (A.obj (0 : ℕ)).Obj} (hP : P.IsStrictAtUnit e₀)

/-- The theory has a scalar at a closed cell exactly when the images of the cell and of the loop
of the scalar lie in one component. -/
theorem isScalarValue_iff_π₀_mk_eq (Z : (symmMonoidalFun F A).Obj)
    (p₁ : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌} (hpq : p₁ ≍ q)
    (h₃ : closedCells.HasUnitFaces 3 (n := 0) F (zeroIndex 0) q) (z : k) :
    P.IsScalarValue Z p₁ z ↔
      SSet.π₀.mk (objMap (closedCellsMap 3 (n := 0) (symmMonoidalFun.strictify (n := 0 + 3) Z))
          (closedCells.ofCell 3 F (zeroIndex 0) q h₃)) =
        SSet.π₀.mk (objMap (closedCellsMap 3 (n := 0)
            (symmMonoidalFun.resolutionUnit (n := 0 + 3) A))
          (objMap (closedCells.ofLoop 3 (n := 0) A e₀) (scalarLoop P hP z))) := by
  have hq : ((F.obj (1 : ℕ)).map (eqToHom (loopIndex_zeroIndex 3)).op).app (op ⦋0⦌) p₁ = q :=
    eq_of_heq ((map_eqToHom_heq _ _ _).trans hpq)
  subst hq
  exact ((isScalarValue_iff_scalarLoop P hP Z p₁ z).trans
    (symmMonoidalFun.isLoopValue_iff (k := 3) Z _ h₃ _)).trans
      (symmMonoidalFun.isClosedValue_iff (k := 3) Z _ _)

/-- The iterated identity of the unit in the closed cells of the resolution. -/
theorem objMap_loopToResolution_base :
    objMap (loopToResolution A e₀)
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e₀ (1 : ℕ))) =
      objMap (closedCells.ofZero 2 (n := 1) (symmMonoidalFun.resolution (n := 1 + 2) A))
        (objMap (onesCellsMap 2 (n := 1) ((symmMonoidalFun.resolutionUnit (n := 1 + 2) A).app
            (0 : ℕ)))
          (degenerateCell 2 (n := 1) (CategoryTheory.Functor.obj
            (D := NUpleSimplicialSpace.{w} (1 + 2)) A (0 : ℕ)) e₀)) :=
  (objMap_congr (Z := iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e₀ (1 : ℕ)))
    (f := loopToResolution A e₀)
    (Z' := iteratedLooping 2 (n := 1) (CategoryTheory.Functor.obj
          (D := NUpleSimplicialSpace.{w} (1 + 2)) A (1 : ℕ)) (gammaBase (n := 1 + 2) A e₀ (1 : ℕ)))
    (f' := closedCells.ofLoop 2 (n := 1) A e₀ ≫
      closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))
    rfl HEq.rfl (base_heq rfl HEq.rfl)).trans
    (objMap_ofLoop_comp_closedCellsMap_base e₀ (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))

/-- The theory has a scalar at a cell between closed cells of the unit part exactly when the class
of its image is that of the loop of the scalar. -/
theorem isScalarValue_iff_endsClass (Z : (symmMonoidalFun F A).Obj)
    (p₁ : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
    {q : ((F.obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌} (hpq : p₁ ≍ q)
    (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    {d d' : (onesCells 2 (n := 1) (F.obj (0 : ℕ))).Obj}
    (hs : edgeSource (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d))
    (ht : edgeTarget (closedCells 2 (n := 1) F).zeroSlice (loopedCell F ⦋1⦌ q h) =
      (closedCells 2 (n := 1) F).objZero (unitObject F d')) (z : k) :
    P.IsScalarValue Z p₁ z ↔
      endsClass (closedCells.ofZero 2 (n := 1) (symmMonoidalFun.resolution (n := 1 + 2) A)) _ _
          (objMap (homSpaceMapOfEq (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify (n := 1 + 2) Z))
              (objMap_closedCellsMap_unitObject _ d) (objMap_closedCellsMap_unitObject _ d'))
            (hoCat.edgeArrow _ (loopedCell F ⦋1⦌ q h) hs ht)) =
        endsClass (closedCells.ofZero 2 (n := 1) (symmMonoidalFun.resolution (n := 1 + 2) A)) _ _
          (objMap (homSpaceMapOfEq (loopToResolution A e₀)
              (objMap_loopToResolution_base (e₀ := e₀)) (objMap_loopToResolution_base (e₀ := e₀)))
            (cast (congrArg NUpleSimplicialSpace.Obj iteratedLooping_three_gammaBase_eq_homSpace)
              (scalarLoop P hP z))) := by
  have h₃ := hasUnitFaces_three_of_ends h hs ht
  have e : closedCells 3 (n := 0) (symmMonoidalFun.resolution (n := 0 + 3) A) =
      relHom (n := 0) (closedCells.ofZero 2 (n := 1) (symmMonoidalFun.resolution (n := 1 + 2) A)) :=
    closedCells_three (symmMonoidalFun.resolution (n := 1 + 2) A)
  have e₁ : closedCellsMap 3 (n := 0) (symmMonoidalFun.strictify (n := 0 + 3) Z) ≍
      relHomMap (n := 0) (onesCellsMap 2 (n := 1)
          ((symmMonoidalFun.strictify (n := 1 + 2) Z).app (0 : ℕ)))
        (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify (n := 1 + 2) Z))
        (closedCells.ofZero_comp_closedCellsMap 2 (n := 1) _) :=
    closedCellsMap_three (symmMonoidalFun.strictify (n := 1 + 2) Z)
  have e₂ : closedCellsMap 3 (n := 0) (symmMonoidalFun.resolutionUnit (n := 0 + 3) A) ≍
      relHomMap (n := 0) (onesCellsMap 2 (n := 1)
          ((symmMonoidalFun.resolutionUnit (n := 1 + 2) A).app (0 : ℕ)))
        (closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))
        (closedCells.ofZero_comp_closedCellsMap 2 (n := 1) _) :=
    closedCellsMap_three (symmMonoidalFun.resolutionUnit (n := 1 + 2) A)
  refine (isScalarValue_iff_π₀_mk_eq P hP Z p₁ hpq h₃ z).trans
    ((π₀_mk_eq_iff_of_heq e
      (objMap_heq (closedCells_three F) e e₁ (ofCell_three_heq h₃ h hs ht))
      (objMap_heq (closedCells_three A) e e₂ (ofLoop_three_heq e₀ _))).trans
      (Iff.of_eq (congrArg₂ (· = ·) ?_ ?_)))
  · exact π₀_mk_relHomMap _ _ _ _ d d' _ _ _
  · refine (π₀_mk_relHomMap_comp _ _ _ _ _ _ _ (objMap_closedCellsMap_unitObject _ _) rfl
      (objMap_ofLoop_comp_closedCellsMap_base e₀ (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))
      _).trans ?_
    exact congrArg (endsClass _ _ _) (objMap_homSpaceMapOfEq_cast
      (Z := iteratedLooping 2 (n := 1) (CategoryTheory.Functor.obj
          (D := NUpleSimplicialSpace.{w} (1 + 2)) A (1 : ℕ)) (gammaBase (n := 1 + 2) A e₀ (1 : ℕ)))
      (f := closedCells.ofLoop 2 (n := 1) A e₀ ≫
        closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))
      (Z' := iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e₀ (1 : ℕ)))
      (f' := loopToResolution A e₀)
      (z' := iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e₀ (1 : ℕ))) rfl HEq.rfl
      (base_heq rfl HEq.rfl) _ _ (iteratedLooping_three_gammaBase e₀)
      iteratedLooping_three_gammaBase_eq_homSpace _)

include hP in
/-- **The looped functor of a theory.** The closed cells of dimension two of the resolution of
the target are, by an equivalence, the bimodule functors of `Vect`.  With a theory this gives a
functor on the closed cells of dimension two of the source with the identity functor at those of
the unit part, such that the theory has the scalar `z` at a cell between two of these exactly when
the class of the cell goes to `z`; it is the inverse of the looped target. -/
theorem exists_loopedInverse (Z : (symmMonoidalFun F A).Obj) :
    ∃ Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
        (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)),
      Λ.IsEquivalence ∧
      (haveI := isEquivalence_loopedTarget P hP;
        Nonempty (Λ ≅ (loopedTarget P hP).inv)) ∧
      Nonempty (Λ.obj (hoCat.mk (objMap (loopToResolution A e₀)
          (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e₀ (1 : ℕ))))) ≅
        𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) ∧
      ∃ i : ∀ d, (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).obj
          (hoCat.mk (unitObject F d)) ≅ 𝟙 (FinBimodCat.regular (FinTensorCat.vect k)),
        ∀ {d d'} (p₁ : ((F.obj (1 : ℕ)).obj (op fun _ : Fin 3 => (⦋1⦌ : SimplexCategory))) _⦋0⦌)
          (q : ((F.obj (1 : ℕ)).obj
            (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌)
          (h : closedCells.HasUnitFaces 2 (n := 1) F ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
          (hs) (ht) (z : k), p₁ ≍ q →
          (P.IsScalarValue Z p₁ z ↔
            (hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z)) ⋙ Λ).map
                (loopedHom (x := unitObject F d) (y := unitObject F d') q h hs ht) ≫ (i d').hom =
              (i d).hom ≫ TCPresentation.IsScalarValue.scalar
                (FinBimodCat.regular (FinTensorCat.vect k)) z) := by
  have := isEquivalence_loopedTarget P hP
  have kR : ∀ (m : SegalGamma) M, SSet.KanComplex (((symmMonoidalFun.resolution A).obj m).obj M) :=
    fun _ _ => inferInstance
  have kU : ∀ M, SSet.KanComplex
      ((onesCells 2 (n := 1) ((symmMonoidalFun.resolution A).obj (0 : ℕ))).obj M) :=
    fun _ => kR _ _
  obtain ⟨j, hj⟩ := exists_iso_forall_endsClass_eq_iff
    (closedCells.ofZero 2 (n := 1) (symmMonoidalFun.resolution A))
    (objMap (onesCellsMap 2 (n := 1) ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)))
      (degenerateCell 2 (n := 1) (CategoryTheory.Functor.obj
        (D := NUpleSimplicialSpace.{w} (1 + 2)) A (0 : ℕ)) e₀)) kU
    (kanComplex_closedCells_obj 2 (n := 1) _ kR)
    (isWeakEquivalence_toUnit_onesCells_obj 2 (n := 1) _
      (symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj A
        P.monoidal.1.isWeakEquivalence_toUnit_obj_zero))
    (isSegalSpace_and_isEquivalence_loopToResolution P hP).1
  have hb := (congrArg hoCat.mk (objMap_loopToResolution_base (e₀ := e₀)).symm).trans
    (loopedTarget_obj_id P hP).symm
  refine ⟨(loopedTarget P hP).inv, inferInstance, ⟨Iso.refl _⟩,
    ⟨(loopedTarget P hP).inv.mapIso (eqToIso (loopedTarget_obj_id P hP).symm) ≪≫
      ((loopedTarget P hP).asEquivalence.unitIso.app _).symm⟩,
    fun d => (loopedTarget P hP).inv.mapIso
      (eqToIso (congrArg hoCat.mk (objMap_closedCellsMap_unitObject _ d)) ≪≫
        j (objMap (onesCellsMap 2 (n := 1) ((symmMonoidalFun.strictify Z).app (0 : ℕ))) d) ≪≫
          eqToIso hb) ≪≫ ((loopedTarget P hP).asEquivalence.unitIso.app _).symm,
    fun {d d'} p₁ q h hs ht z hpq => ?_⟩
  refine (isScalarValue_iff_endsClass P hP Z p₁ hpq h hs ht z).trans ((hj _ _ _ _).trans
    (Iff.trans ?_ (inv_map_comp_eq_iff (loopedTarget P hP) _ _
      ((hoCat.map (closedCellsMap 2 (n := 1) (symmMonoidalFun.strictify Z))).map
        (loopedHom q h hs ht)) _).symm))
  refine comp_eqToIso_trans_iff (congrArg hoCat.mk (objMap_closedCellsMap_unitObject _ d))
    (congrArg hoCat.mk (objMap_closedCellsMap_unitObject _ d')) hb _ _ ?_ ?_
  · exact (map_homMk_eq_homSpaceMapOfEq _ _ _ _).symm
  · refine (loopedTarget_map_scalar P hP z).trans ?_
    rw [homMk_homSpaceMapOfEq (loopToResolution A e₀)]
    with_reducible exact eqToHom_conj_trans _ _ _

end FusionFieldTheory
