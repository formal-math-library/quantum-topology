/-
Cyclic classes of families over the circle between constant families of objects.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CellsClasses
import Canon.FusionFieldTheory.Proofs.Boundary.PartAdjointArrows
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedCells
import Canon.FusionFieldTheory.Proofs.Powers.DiscreteTop
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyLift

/-!
# Cyclic cells of families over the circle

Families with constant ones as a section are the equaliser of the ends of paths. So where cells
commuting with translations go both ways, exactly one cell is fixed by automorphisms and
1-morphisms have right adjoints at the values, the cells of families have a fixed one, are
symmetric and are kept by cyclic permutation. In a part over the circle this is so between any two
constant families of objects.

## Main results

* `FusionFieldTheory.Boundary.haveCyclicCells_families`: **cyclic cells of families.**
* `FusionFieldTheory.Boundary.hasCyclicClassesAt_circle`: **cyclic classes** between constant
  families of objects in the circle power of a part.
-/

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Simplicial Opposite
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (homImage HaveCyclicCells HasCyclicClassesAt
  hasCyclicClassesAt_of_cells)
open CobordismLow.DimensionOne (evalPower constPower)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

section Named

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F G : Pseudofunctor L D} {a a' b b' : L} {x x' y y' : D}

/-- The symmetry between named images passes to other names. -/
theorem TwistedSymm.named (ea : a = a') (eb : b = b') {fa : F.obj a = x} {ga : G.obj a = x}
    {fb : F.obj b = y} {gb : G.obj b = y} {fa' : F.obj a' = x'} {ga' : G.obj a' = x'}
    {fb' : F.obj b' = y'} {gb' : G.obj b' = y'}
    (h : TwistedSymm (homImage F fa' fb') (homImage G ga' gb')) :
    TwistedSymm (homImage F fa fb) (homImage G ga gb) := by
  subst ea eb
  obtain rfl : x' = x := fa'.symm.trans fa
  obtain rfl : y' = y := fb'.symm.trans fb
  exact h

/-- An equivalence between named images passes to other names. -/
theorem isEquivalence_named (ea : a = a') (eb : b = b') {fa : F.obj a = x} {fb : F.obj b = y}
    {fa' : F.obj a' = x'} {fb' : F.obj b' = y'} (h : (homImage F fa' fb').IsEquivalence) :
    (homImage F fa fb).IsEquivalence := by
  subst ea eb
  obtain rfl : x' = x := fa'.symm.trans fa
  obtain rfl : y' = y := fb'.symm.trans fb
  exact h

end Named

variable {XK XI X : NUpleSimplicialSpace.{0} 2} (hXK : IsCompleteNFoldSegal XK)
  (hXI : IsCompleteNFoldSegal XI) (hX : IsCompleteNFoldSegal X) (τ : X ⟶ XK) (r : XK ⟶ XI)
  (E : Fin 2 → (XI ⟶ X)) (B : XK ⟶ X) (hB : ∀ i, r ≫ E i = B) (hτ : τ ≫ B = 𝟙 X)
  (hr : ∀ j, IsFibredEqualizer (r.app j) ((E 0).app j) ((E 1).app j))
  [∀ i (x y : XI.Obj) (x' y' : X.Obj) (hx : objMap (E i) x = x') (hy : objMap (E i) y = y'),
    (hoCat.map (homSpaceMapOfEq (E i) hx hy)).IsEquivalence]
  [∀ x y : XK.Obj, (hoCat.map (homSpaceMapOfEq B (x := x) (y := y) rfl rfl)).Faithful]

omit [∀ x y : XK.Obj, (hoCat.map (homSpaceMapOfEq B (x := x) (y := y) rfl rfl)).Faithful] in
include hB in
/-- Both ends are equivalences on arrows between families. -/
theorem isEquivalence_endOf
    (e : ∀ i, MarkMapComposition.comp (cellsMarkMap hXK hXI r) (cellsMarkMap hXI hX (E i)) =
      cellsMarkMap hXK hX B)
    (i : Fin 2) (a b : MarkedBicat (isMarked_cells hXK)) :
    (endOf' (fun i => (cellsMarkMap hXI hX (E i)).pseudofunctor)
      (obj_ends (cellsMarkMap hXK hXI r) e)
        i a b).IsEquivalence := by
  obtain ⟨x, rfl⟩ := pt_surjective hXK a
  obtain ⟨y, rfl⟩ := pt_surjective hXK b
  exact isEquivalence_named (obj_cellsMarkMap hXK hXI r rfl) (obj_cellsMarkMap hXK hXI r rfl)
    (isEquivalence_homImage_cells hXI hX (E i) (objMap_restrict r E B hB i x)
      (objMap_restrict r E B hB i y))

variable (hsym : ∀ {c c' : X.Obj} {t : pt hX c ⟶ pt hX c}, IsInvertible t →
  ∀ {t' : pt hX c' ⟶ pt hX c'}, IsInvertible t' →
    TwistedSymm (postcomp (pt hX c) t' ⋙ precomp (pt hX c') t) (𝟭 (pt hX c ⟶ pt hX c')))

omit [∀ x y : XK.Obj, (hoCat.map (homSpaceMapOfEq B (x := x) (y := y) rfl rfl)).Faithful] in
include hXK hB hτ hsym in
/-- The symmetry at the two ends between any families. -/
theorem twistedSymm_endOf
    (e : ∀ i, MarkMapComposition.comp (cellsMarkMap hXK hXI r) (cellsMarkMap hXI hX (E i)) =
      cellsMarkMap hXK hX B)
    (a b : MarkedBicat (isMarked_cells hXK)) :
    TwistedSymm (endOf' (fun i => (cellsMarkMap hXI hX (E i)).pseudofunctor)
        (obj_ends (cellsMarkMap hXK hXI r) e) 0 a b)
      (endOf' (fun i => (cellsMarkMap hXI hX (E i)).pseudofunctor)
        (obj_ends (cellsMarkMap hXK hXI r) e) 1 a b) := by
  obtain ⟨x, rfl⟩ := pt_surjective hXK a
  obtain ⟨y, rfl⟩ := pt_surjective hXK b
  have h : TwistedSymm (pathEnd hXI hX r E B hB 0 x y) (pathEnd hXI hX r E B hB 1 x y) :=
    twistedSymm_ends hXI hX τ r E B hB hτ x y fun t t' ht ht' => hsym ht ht'
  exact @TwistedSymm.named _ _ _ _ (cellsMarkMap hXI hX (E 0)).pseudofunctor
    (cellsMarkMap hXI hX (E 1)).pseudofunctor _ _ _ _ _ _ _ _ (obj_cellsMarkMap hXK hXI r rfl)
    (obj_cellsMarkMap hXK hXI r rfl) _ _ _ _ _ _ _ _ @h

include hXI hB hτ hr hsym in
/-- **Cyclic cells of families**, when exactly one cell is fixed by automorphisms and 1-morphisms
have right adjoints at the values. -/
theorem haveCyclicCells_families
    (hfix : ∀ {c c' : X.Obj} (P Q : pt hX c ⟶ pt hX c'), ∃! z : P ⟶ Q,
      ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (hadj : ∀ {c c' : X.Obj} (d : pt hX c ⟶ pt hX c'),
      ∃ e : pt hX c' ⟶ pt hX c, Nonempty (Bicategory.Adjunction d e))
    (x y : XK.Obj) : HaveCyclicCells hXK x y := by
  have he := comp_cellsMarkMap_ends hXK hXI hX r E B hB
  have hEq := isEndsEqualizer_cells hXK hXI hX r E B hB hr he
  have hS := twistedSymm_endOf hXK hXI hX τ r E B hB hτ hsym he
  have := isEquivalence_endOf hXK hXI hX r E B hB he
  have := fun a b => isEquivalence_endOf hXK hXI hX r E B hB he 0 a b
  refine ⟨fun f g => exists_twisted_fixed hEq (fun a b => ?_) f g,
    fun f g => nontrivial_twisted_symm hEq hS f g, fun d q => ?_⟩
  · obtain ⟨c, hc⟩ := pt_surjective hX ((cellsMarkMap hXK hX B).pseudofunctor.obj a)
    obtain ⟨c', hc'⟩ := pt_surjective hX ((cellsMarkMap hXK hX B).pseudofunctor.obj b)
    rw [← hc, ← hc']
    exact hfix
  · obtain ⟨z, hz⟩ := pt_surjective hX ((cellsMarkMap hXK hX B).pseudofunctor.obj (pt hXK x))
    obtain ⟨z', hz'⟩ := pt_surjective hX ((cellsMarkMap hXK hX B).pseudofunctor.obj (pt hXK y))
    have hadj' : ∀ w : (cellsMarkMap hXK hX B).pseudofunctor.obj (pt hXK x) ⟶
        (cellsMarkMap hXK hX B).pseudofunctor.obj (pt hXK y),
        ∃ w', Nonempty (Bicategory.Adjunction w w') := by
      rw [← hz, ← hz']
      exact hadj
    obtain ⟨e₀, ⟨adj⟩⟩ := hadj' _
    exact nontrivial_twisted_cyclic hEq hS d q adj

section Circle

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TensorCat.TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {F : Set (EdgeClasses A)}
  (hF : F ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (x₀ y₀ : (D.obj oneLabel).Obj)

include P hD hF hι in
/-- **In a part over the circle** the classes of 2-morphisms between constant families of objects
have a fixed one, are symmetric and are kept by cyclic permutation. -/
theorem hasCyclicClassesAt_circle :
    HasCyclicClassesAt ((powerTarget circle).obj D) (constObj circle x₀) (constObj circle y₀) := by
  refine hasCyclicClassesAt_of_cells (isSymmetricMonoidalComplete_powerTarget circle hD) _ _
    fun u v => ?_
  let Y := D.obj oneLabel
  have hY : IsCompleteNFoldSegal Y := hD.2 oneLabel
  let x := constObj (Z := Y) circle x₀
  let y := constObj (Z := Y) circle y₀
  have hx := objMap_evalPower_constObj (Z := Y) circleBase x₀
  have hy := objMap_evalPower_constObj (Z := Y) circleBase y₀
  have hev : ∀ i, circleRestrict Y ≫ pathUple.ev Y i = evalPower Y circleBase := fun i ↦
    (circleRestrict_evalPower Y i).symm ▸ rfl
  have hx' : ∀ i, objMap (pathUple.ev Y i) (objMap (circleRestrict Y) x) = x₀ := fun i ↦
    (congrArg (fun k ↦ objMap k x) (hev i)).trans hx
  have hy' : ∀ i, objMap (pathUple.ev Y i) (objMap (circleRestrict Y) y) = y₀ := fun i ↦
    (congrArg (fun k ↦ objMap k y) (hev i)).trans hy
  have hXI := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hY)
    (objMap (circleRestrict Y) x) (objMap (circleRestrict Y) y)
  have hX := isCompleteNFoldSegal_homSpace hY x₀ y₀
  let E := fun i ↦ homSpaceMapOfEq (pathUple.ev Y i) (hx' i) (hy' i)
  let B := homSpaceMapOfEq (evalPower Y circleBase) hx hy
  let r := homSpaceMapOfEq (circleRestrict Y) (x := x) (y := y) rfl rfl
  have hB : ∀ i, r ≫ E i = B := fun i ↦ (homSpaceMapOfEq_comp _ _ rfl rfl (hx' i) (hy' i)
    ((congrArg (fun k ↦ objMap k x) (hev i)).trans hx)
    ((congrArg (fun k ↦ objMap k y) (hev i)).trans hy)).symm.trans
    (homSpaceMapOfEq_congr (hev i) _ _ hx hy)
  let τ := homSpaceMap (constPower Y circle) x₀ y₀
  have hc := constPower_evalPower (X := Y)
  have hid : ∀ z : Y.Obj, objMap (constPower Y circle ≫ evalPower Y circleBase) z = z :=
    fun z ↦ congrArg (fun k ↦ objMap k z) hc
  have hτ : τ ≫ B = 𝟙 _ :=
    (homSpaceMapOfEq_comp _ _ rfl rfl hx hy (hid x₀) (hid y₀)).symm.trans
      ((homSpaceMapOfEq_congr hc _ _ (congrArg (fun k ↦ objMap k x₀) (rfl : 𝟙 Y = _))
        (congrArg (fun k ↦ objMap k y₀) (rfl : 𝟙 Y = _))).trans
          (homSpaceMapOfEq_id x₀ y₀ _ _))
  have hr : ∀ j, IsFibredEqualizer (r.app j) ((E 0).app j) ((E 1).app j) := fun j ↦
    isFibredEqualizer_homSpaceMapOfEq
      (fun m ↦ isFibredEqualizer_circleRestrict Y m (hY.2.1 m.unop)) rfl rfl (hx' 0) (hy' 0)
        (hx' 1) (hy' 1) j
  have : ∀ i (p q) (p' q') (hp : objMap (E i) p = p') (hq : objMap (E i) q = q'),
      (hoCat.map (homSpaceMapOfEq (E i) hp hq)).IsEquivalence := fun i _ _ _ _ hp hq ↦
    Core.isEquivalence_map_homSpaceMapOfEq hXI hX
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hY i (hx' i) (hy' i)) hp hq
  have : ∀ p q, (hoCat.map (homSpaceMapOfEq B (x := p) (y := q) rfl rfl)).Faithful :=
    fun p q ↦ Powers.faithful_baseValue_part P hD hF hι hx hy rfl rfl
  exact haveCyclicCells_families
    (isCompleteNFoldSegal_homSpace ((isSymmetricMonoidalComplete_powerTarget circle hD).2 oneLabel)
      x y) hXI hX τ r E B hB hτ hr
    (fun {_ _ _} ht {_} ht' ↦ twistedSymm_part P hD hF hι hX ht ht')
    (fun {_ _} f g ↦ existsUnique_fixed_part P hD hF hι hX f g)
    (fun {_ _} d ↦ exists_rightAdjoint_part P hD hF hι hX d) u v

end Circle

end FusionFieldTheory.Boundary
