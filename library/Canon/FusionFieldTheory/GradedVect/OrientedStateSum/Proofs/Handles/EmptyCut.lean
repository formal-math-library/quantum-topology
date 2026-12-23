/-
A cut cell with three empty slices in the looped target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LongSide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.UnitLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Basic
import Canon.Lemmas.HigherCat.ClosedCellsUnitSource

/-!
# A cut at an empty slice

A closed cell of dimension one of the resolution of a target, cut once in the second direction,
whose three slices are cells of the unit part is a triangle between three empty legs.  So if its
two short sides, closed cells of dimension two, are read as bimodule functors in the looped
target, its long side is read as their composite: the looped target takes the composition of
bimodule functors to disjoint union.

## Main definitions

* `FusionFieldTheory.Handles.cutFace`: the faces and slices of a cut cell.
* `FusionFieldTheory.Handles.emptyLeg`: the leg of the empty slices.

## Main results

* `FusionFieldTheory.Handles.exists_emptyVertex`: a cell of the unit part is on the empty leg.
* `FusionFieldTheory.Handles.nonempty_loopedTarget_iso_of_emptyCut`: **the value at an empty
  cut.**
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

/-- The face of a cell cut once in the second direction at some of its three slices. -/
def cutFace {m : SimplexCategory} (φ : m ⟶ ⦋2⦌) :
    loopIndex 1 ((consFunctor 1).obj (m, zeroIndex 1)) ⟶
      loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) :=
  loopIndexMap 1 ((consFunctor 1).map
    ((φ, 𝟙 (zeroIndex 1)) : ((m, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
      (⦋2⦌, zeroIndex 1)))

/-- An isomorphism read through an equality of spaces. -/
theorem nonempty_iso_map_eqToHom_iff {C : Type*} [Category* C] {V V' : NUpleSimplicialSpace.{w} 1}
    (F : C ⥤ hoCat V) (p : V = V') {c : V.Obj} {d : V'.Obj} (h : HEq c d) (x : C) :
    Nonempty ((F ⋙ hoCat.map (eqToHom p)).obj x ≅ hoCat.mk d) ↔
      Nonempty (F.obj x ≅ hoCat.mk c) := by
  subst p
  cases h
  simp [hoCat.map_id]

/-- A composition of the sides of an object, read through an equality of spaces. -/
theorem nonempty_iso_of_read {C : Type*} [Category* C] {T V V' : NUpleSimplicialSpace.{w} 1}
    (F : C ⥤ hoCat V) (G : C ⥤ hoCat V') (p : V = V') (hG : G = F ⋙ hoCat.map (eqToHom p))
    (s₂ s₀ s₁ : T ⟶ V') (X : T.Obj) {c₂ c₀ c₁ : V.Obj}
    (h₂ : HEq c₂ (objMap s₂ X)) (h₀ : HEq c₀ (objMap s₀ X)) (h₁ : HEq c₁ (objMap s₁ X)) {x y z : C}
    (E : ∀ Z : hoCat T, (G.obj x ≅ (hoCat.map s₂).obj Z) → (G.obj y ≅ (hoCat.map s₀).obj Z) →
      (G.obj z ≅ (hoCat.map s₁).obj Z))
    (hx : Nonempty (F.obj x ≅ hoCat.mk c₂)) (hy : Nonempty (F.obj y ≅ hoCat.mk c₀)) :
    Nonempty (F.obj z ≅ hoCat.mk c₁) := by
  subst hG
  exact (nonempty_iso_map_eqToHom_iff F p h₁ z).1
    (((nonempty_iso_map_eqToHom_iff F p h₂ x).2 hx).elim fun i =>
      ((nonempty_iso_map_eqToHom_iff F p h₀ y).2 hy).elim fun j => ⟨E (hoCat.mk (n := 0) X) i j⟩)

section Triangle

variable {n : ℕ} {W : NUpleSimplicialSpace.{w} (n + 1)} {F : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
  (f : F ⟶ W.curry _⦋0⦌) {K : Fin n → SimplexCategory}

/-- Arrows with equal paths are equal. -/
theorem legsArrow_congr {q : ((W.curry _⦋1⦌).obj (op K)) _⦋0⦌} {v w : (F.obj (op K)) _⦋0⦌}
    {p p' r r' : Δ[1] ⟶ (W.curry _⦋0⦌).obj (op K)} (hp : p = p') (hr : r = r')
    {hp₀ hp₁ hr₀ hr₁ hp₀' hp₁' hr₀' hr₁'} :
    legsArrow (f := f) (g := f) q v w p r hp₀ hp₁ hr₀ hr₁ =
      legsArrow (f := f) (g := f) q v w p' r' hp₀' hp₁' hr₀' hr₁' := by
  subst hp hr
  rfl

/-- A triangle whose vertices are on a leg is, with constant paths, a triangle on the legs, and
its sides are the faces with constant paths. -/
theorem exists_constTriangle (T : ((W.curry _⦋2⦌).obj (op K)) _⦋0⦌)
    (v : Fin 3 → (F.obj (op K)) _⦋0⦌)
    (hv : ∀ j, (f.app (op K)).app (op ⦋0⦌) (v j) =
      ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app (op K)).app (op ⦋0⦌) T) :
    ∃ (hy : ∀ i : Fin 3, (W.ends.app (op K)).app (op ⦋0⦌)
        (((W.curry.δ i).app (op K)).app (op ⦋0⦌) T) =
          ((f ⊗ₘ f).app (op K)).app (op ⦋0⦌) (v (i.succAbove 0), v (i.succAbove 1)))
      (Y : ((legsComp f f f).obj (op K)) _⦋0⦌),
      HEq (hoPullback.vertex _ _ (hy 2)) (((legsFirst f f f).app (op K)).app (op ⦋0⦌) Y) ∧
      HEq (hoPullback.vertex _ _ (hy 0)) (((legsSecond f f f).app (op K)).app (op ⦋0⦌) Y) ∧
      HEq (hoPullback.vertex _ _ (hy 1))
        (((legsComposite f f f).app (op K)).app (op ⦋0⦌) Y) := by
  refine ⟨fun i => Prod.ext
    ((vertex_face (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove 0)) T
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))).symm.trans
        (hv _).symm)
    ((vertex_face (β := SimplexCategory.const ⦋0⦌ ⦋2⦌ (i.succAbove 1)) T
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))).symm.trans
        (hv _).symm),
    legsTriangle T (v 0) (v 1) (v 2) (SSet.const _) (SSet.const _) (SSet.const _)
      (SSet.comp_const _ _) ((SSet.comp_const _ _).trans (congrArg SSet.const (hv 0).symm))
      (SSet.comp_const _ _) ((SSet.comp_const _ _).trans (congrArg SSet.const (hv 1).symm))
      (SSet.comp_const _ _) ((SSet.comp_const _ _).trans (congrArg SSet.const (hv 2).symm)),
    heq_of_eq (Eq.symm ?_), heq_of_eq (Eq.symm ?_), heq_of_eq (Eq.symm ?_)⟩
  · refine (legsTriangle_first _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
      (legsArrow_const _ (v _, v _) _))
    exact legsArrow_congr f (congrArg SSet.const (vertex_face T (by decide)))
      (congrArg SSet.const (vertex_face T (by decide)))
  · refine (legsTriangle_second _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
      (legsArrow_const _ (v _, v _) _))
    exact legsArrow_congr f (congrArg SSet.const (vertex_face T (by decide)))
      (congrArg SSet.const (vertex_face T (by decide)))
  · refine (legsTriangle_composite _ _ _ _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
      (legsArrow_const _ (v _, v _) _))
    exact legsArrow_congr f (congrArg SSet.const (vertex_face T (by decide)))
      (congrArg SSet.const (vertex_face T (by decide)))

end Triangle

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- The closed cell on the image of a cell of the unit part lies on the empty leg. -/
theorem exists_emptyVertex {K : Fin 1 → SimplexCategory}
    {p : ((R.obj (1 : ℕ)).obj (op (loopIndex 1 ((consFunctor 1).obj (⦋0⦌, K))))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 1 (n := 2) R ((consFunctor 1).obj (⦋0⦌, K)) p)
    (hp : ∃ e, ((R.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) e = p) :
    ∃ v : ((((R.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌).obj (op K)) _⦋0⦌,
      (((curryMap (relUnit (R.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)).app (op K)).app
          (op ⦋0⦌) v =
        closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (⦋0⦌, K)) p h := by
  obtain ⟨e, he⟩ := hp
  exact ⟨e, (closedCells.ofZero_app_app 1 (n := 2) R ((consFunctor 1).obj (⦋0⦌, K)) e).trans
    (closedCells.ofCell_congr 1 (n := 2) R _ _ _ he)⟩

/-- The faces of a closed cell of dimension one are the closed cells on its faces. -/
theorem curry_map_ofCell {m : SimplexCategory} (φ : m ⟶ ⦋2⦌)
    {t : ((R.obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t) :
    (((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry.map φ.op).app (op (zeroIndex 1))).app
        (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t ht) =
      closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (m, zeroIndex 1))
        (((R.obj (1 : ℕ)).map (cutFace φ).op).app (op ⦋0⦌) t) (ht.map_loopIndexMap _) :=
  closedCells.map_ofCell 1 (n := 2) R ((consFunctor 1).map
    ((φ, 𝟙 (zeroIndex 1)) : ((m, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
      (⦋2⦌, zeroIndex 1))) t ht

variable (R) in
/-- The empty leg: the cells of the unit part as objects of the arrows with ends in it. -/
abbrev emptyLeg : ((R.obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌ ⟶
    (relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).curry _⦋0⦌ :=
  (curryMap (relUnit (R.map (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌)

/-- **The triangle of an empty cut.** A cell cut once whose slices come from the unit part is a
triangle between empty legs, with the closed cells on its sides as sides. -/
theorem exists_emptyTriangle
    {t : ((R.obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t)
    (hs : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) R (zeroIndex 1)
      (((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.δ i)).op).app (op ⦋0⦌) t))
    (hv : ∀ j : Fin 3, ∃ u, ((R.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) u =
      ((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op).app (op ⦋0⦌) t) :
    ∃ X : (legsComp (emptyLeg R) (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1).Obj,
      HEq (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 2))
        (objMap (legsFirst _ _ _) X) ∧
      HEq (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 0))
        (objMap (legsSecond _ _ _) X) ∧
      HEq (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 1))
        (objMap (legsComposite _ _ _) X) := by
  choose v hv' using fun j => exists_emptyVertex (R := R) (K := zeroIndex 1)
    (p := ((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op).app (op ⦋0⦌) t)
    (ht.map_loopIndexMap _) (hv j)
  obtain ⟨hy, Y, h2, h0, h1⟩ := exists_constTriangle (emptyLeg R)
    (closedCells.ofCell 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t ht) v
    (fun j => (hv' j).trans (curry_map_ofCell _ ht).symm)
  have hside : ∀ i : Fin 3, HEq (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs i))
      (hoPullback.vertex _ _ (hy i)) := fun i => by
    have hT := curry_map_ofCell (SimplexCategory.δ i) ht
    refine (heq_ofCell_two (zeroIndex 1) _ (hs i) (ht.map_loopIndexMap _)
      (v (i.succAbove 0), v (i.succAbove 1)) ((congrArg _ hT.symm).trans (hy i))).trans ?_
    exact heq_of_eq (hoPullback.vertex_congr _ hT.symm rfl)
  exact ⟨Y, (hside 2).trans h2, (hside 0).trans h0, (hside 1).trans h1⟩

/-- An empty cut read through a functor into the arrows between empty legs that composes the
sides of triangles. -/
theorem nonempty_iso_of_emptyTriangle {C : Type*} [Category* C]
    (F : C ⥤ hoCat (closedCells 2 (n := 1) R))
    (G : C ⥤ hoCat (n := 0) (legsHom (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1))
    (p : closedCells 2 (n := 1) R =
      (legsHom (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1))
    (hG : G = F ⋙ hoCat.map (eqToHom p))
    {t : ((R.obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) R ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t)
    (hs : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) R (zeroIndex 1)
      (((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.δ i)).op).app (op ⦋0⦌) t))
    (hv : ∀ j : Fin 3, ∃ u, ((R.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) u =
      ((R.obj (1 : ℕ)).map (cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op).app (op ⦋0⦌) t)
    {x y z : C}
    (E : ∀ Z : hoCat (n := 0)
        (legsComp (emptyLeg R) (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1),
      (G.obj x ≅ (hoCat.map (n := 0) (legsFirst _ _ _ :
          (legsComp (emptyLeg R) (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1) ⟶
          (legsHom (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1))).obj Z) →
      (G.obj y ≅ (hoCat.map (n := 0) (legsSecond _ _ _ :
          (legsComp (emptyLeg R) (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1) ⟶
          (legsHom (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1))).obj Z) →
      (G.obj z ≅ (hoCat.map (n := 0) (legsComposite _ _ _ :
          (legsComp (emptyLeg R) (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1) ⟶
          (legsHom (emptyLeg R) (emptyLeg R) : NUpleSimplicialSpace.{w} 1))).obj Z))
    (hx : Nonempty (F.obj x ≅ hoCat.mk (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 2))))
    (hy : Nonempty (F.obj y ≅ hoCat.mk (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 0)))) :
    Nonempty (F.obj z ≅ hoCat.mk (closedCells.ofCell 2 (n := 1) R (zeroIndex 1) _ (hs 1))) := by
  obtain ⟨X, h2, h0, h1⟩ := exists_emptyTriangle ht hs hv
  exact nonempty_iso_of_read F G p hG _ _ _ X h2 h0 h1 E hx hy

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {e : (A.obj (0 : ℕ)).Obj}

/-- **The value at an empty cut.** A cell cut once whose slices come from the unit part: if its
two short sides are bimodule functors in the looped target, the long side is their composite. -/
theorem nonempty_loopedTarget_iso_of_emptyCut (P : TCPresentation k A) (hP : P.IsStrictAtUnit e)
    {t : (((symmMonoidalFun.resolution A).obj (1 : ℕ)).obj
      (op (loopIndex 1 ((consFunctor 1).obj (⦋2⦌, zeroIndex 1))))) _⦋0⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) (symmMonoidalFun.resolution A)
      ((consFunctor 1).obj (⦋2⦌, zeroIndex 1)) t)
    (hs : ∀ i : Fin 3, closedCells.HasUnitFaces 2 (n := 1) (symmMonoidalFun.resolution A)
      (zeroIndex 1) ((((symmMonoidalFun.resolution A).obj (1 : ℕ)).map
        (cutFace (SimplexCategory.δ i)).op).app (op ⦋0⦌) t))
    (hv : ∀ j : Fin 3, ∃ u, (((symmMonoidalFun.resolution A).map
        (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) u =
      (((symmMonoidalFun.resolution A).obj (1 : ℕ)).map
        (cutFace (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)).op).app (op ⦋0⦌) t)
    {x y : FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)}
    (hx : Nonempty ((loopedTarget P hP).obj x ≅ hoCat.mk (closedCells.ofCell 2 (n := 1)
      (symmMonoidalFun.resolution A) (zeroIndex 1) _ (hs 2))))
    (hy : Nonempty ((loopedTarget P hP).obj y ≅ hoCat.mk (closedCells.ofCell 2 (n := 1)
      (symmMonoidalFun.resolution A) (zeroIndex 1) _ (hs 0)))) :
    Nonempty ((loopedTarget P hP).obj (x ≫ y) ≅ hoCat.mk (closedCells.ofCell 2 (n := 1)
      (symmMonoidalFun.resolution A) (zeroIndex 1) _ (hs 1))) := by
  obtain ⟨Φ, c, hc, p, hΦ, -, hlabel, -⟩ := exists_emptyLeg P hP
  have hK : ∀ K, SSet.KanComplex
      ((((symmMonoidalFun.resolution A).obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌ |>.obj K) :=
    fun _ => inferInstanceAs (SSet.KanComplex (((symmMonoidalFun.resolution A).obj (0 : ℕ)).obj _))
  obtain ⟨E, -⟩ := exists_cutIso P Φ hc hc hc
    (kanComplex_relHom_obj _ (fun _ => inferInstance) fun _ => inferInstance) hΦ
    hK (fun _ => isWeakEquivalence_toUnit_resolution P _)
    hK (fun _ => isWeakEquivalence_toUnit_resolution P _)
    hK (fun _ => isWeakEquivalence_toUnit_resolution P _)
  exact nonempty_iso_of_emptyTriangle (R := symmMonoidalFun.resolution (n := 3) A)
    (loopedTarget P hP) _ p hlabel ht hs hv (fun Z => E Z x y) hx hy

end FusionFieldTheory.Handles
