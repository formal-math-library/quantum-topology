/-
Units at squares of slabs in the two-level lax coslice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LineUnit
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Strict
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LineHorizontal

/-!
# Units at squares of slabs

A slab whose edges at the two ends are a degenerate one and the long side of a triangle of the
undercategory over a simplex of rows has a lowered companion: a slab over the same face and
column ending at the long side of the lowered triangle. If the unit square is below and the start
of the companion is left adjoint to the vertical part of the second short side, then the square of
the slab carries a unit over the triangle, in the two-level lax coslice.

## Main results

* `FusionFieldTheory.Colour.endPoint_eq`: the ends of a slab.
* `FusionFieldTheory.Colour.isUnitSquare_cubeSquare`: **the square of the slab carries a unit.**
-/

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (CubeCells total lowerTriangle splitEdge skewMap shiftTail
  pairIndex lineFunctor skewMap_map skewMap_self skewMap_comp comp_skewMap_proj)
open FusionFieldTheory.CosliceTwo (lineCells lineMap familyObj lineTotal strictTotal linePoint
  cubeLine levels baseLevels toBase firstTwo endPoint rowMap firstRow cubeSquare linePoint_map)
open SimplexCategory (σ δ const)

noncomputable section

namespace FusionFieldTheory.Colour

/-- A map of bisimplicial spaces is cartesian along the end of the boxes at one length. -/
abbrev IsEndSquare {Y Y₁ : SimplicialObject (SimplicialObject SSet.{0})} (φ : Y ⟶ Y₁)
    (a : SimplexCategoryᵒᵖ) : Prop :=
  IsHomotopyPullback ((Y.obj a).δ (n := 0) 0) ((φ.app a).app (op ⦋1⦌))
    ((φ.app a).app (op ⦋0⦌)) ((Y₁.obj a).δ (n := 0) 0)

variable {Z : Canon.GammaSpace.{0} 3} {K : SSet.{0}}

/-- The ends of a slab are those of either of its edges. -/
theorem endPoint_eq {m : ℕ} (c : CubeCells (firstTwo.obj Z) m K) (j i : Fin 2) :
    endPoint c i =
      c.endEdge j ≫ (total (Codiagonal.decalage (firstTwo.obj Z)) m).map
        (const ⦋0⦌ ⦋1⦌ i).op := by
  fin_cases i
  exacts [(c.endEdge_start j).symm, (c.endEdge_end j).symm]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z) (hd : HasDuals (HigherCat.Bridge.ofGammaSpace Z))
  {Y₁ : SimplicialObject (SimplicialObject SSet.{0})}
  (β : lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⟶ Y₁)
  (hr : ∀ a, IsSegalSpace ((lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1).obj a))
  (hc : ∀ b, IsSegalSpace (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1 ⋙
    (evaluation _ _).obj b))
  (hB : ∀ a, IsSegalSpace ((lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1).obj a))
  (hB' : ∀ b, IsSegalSpace (lineCells (baseLevels Z) ((1 : ℕ) : SegalGamma) 1 ⋙
    (evaluation _ _).obj b))
  (hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)) (hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b))
  (hr₂ : ∀ a, IsSegalSpace ((((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1).obj a))
  (hc₂ : ∀ b, IsSegalSpace (((familyObj (levels Z)).obj ((1 : ℕ) : SegalGamma)).cells 1 ⋙
    (evaluation _ _).obj b))
  (h₁ : IsEndSquare (lineMap (toBase Z) _ 1 ≫ β) (op ⦋1⦌))
  (h₀ : IsEndSquare (lineMap (toBase Z) _ 1 ≫ β) (op ⦋0⦌))
  (hY₁ : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((Y₁ _⦋0⦌).map (const ⦋0⦌ ⦋1⦌ j).op))
  (hY₁c : ∀ a, IsCompleteSegalSpace (Y₁.obj a))

include hZ hZ' hd hB hB' h₁ h₀ hY₁ hY₁c in
/-- **The square of the slab carries a unit.** The slab `c` ends at the long side of `u`, and `c'`
has the same face and column and ends at the long side of the lowered triangle. -/
theorem isUnitSquare_cubeSquare {c c' : CubeCells (firstTwo.obj Z) 1 K}
    {u : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋2⦌)}
    {p : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋0⦌)}
    (x : K ⟶ ((Codiagonal.rowCells (firstTwo.obj Z)).obj ((1 : ℕ) : SegalGamma)).obj
      (op (lineFunctor.obj ⦋2⦌)))
    (hu : u ≫ ((Codiagonal.proj (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma)).app
        (op (lineFunctor.obj ⦋2⦌)) =
      x ≫ ((Codiagonal.baseUnit (Codiagonal.rowCells (firstTwo.obj Z))).app
        ((1 : ℕ) : SegalGamma)).app (op (lineFunctor.obj ⦋2⦌)))
    (hp₀ : u ≫ (total _ 1).map (const ⦋0⦌ ⦋2⦌ 0).op = p)
    (hp₂ : u ≫ (total _ 1).map (const ⦋0⦌ ⦋2⦌ 2).op = p)
    (e₀ : c.endEdge 0 = p ≫ (total _ 1).map (σ (0 : Fin 1)).op)
    (e₁ : c.endEdge 1 = u ≫ (total _ 1).map (δ (1 : Fin 3)).op)
    (e₁' : c'.endEdge 1 = u ≫ lowerTriangle 1 _ ≫ (total _ 1).map (δ (1 : Fin 3)).op)
    (hcube : c'.cube ≫ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op =
      c.cube ≫ ((firstTwo.obj Z).obj ((1 : ℕ) : SegalGamma)).map
        (shiftTail.app (pairIndex ⦋1⦌ ⦋1⦌)).op)
    (hcolumn : c'.column = c.column)
    {v₁ : K ⟶ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).obj (op ⦋1⦌)}
    (hv₁ : u ≫ (total (Codiagonal.decalage (firstTwo.obj Z)) 1).map (δ (0 : Fin 3)).op ≫
      splitEdge 1 (Codiagonal.decalage (firstTwo.obj Z)) ≫
        (total (Codiagonal.decalage (firstTwo.obj Z)) 1).map (δ (0 : Fin 3)).op = v₁)
    (t : K _⦋0⦌)
    (hunit : IsUnitSquare hr₁ hc₁ (imageAt (lineMap (toBase Z) _ 1 ≫ β)
      (lineCellAt (T := levels Z) (r := 1) (n := 1) (b := 1) (cubeLine c) t))
      (mapPoint (lineMap (toBase Z) _ 1 ≫ β)
      (linePointAt (T := levels Z) (r := 1) (n := 2)
        (by with_reducible exact u ≫ linePoint Z 1 ⦋2⦌) t)))
    (hadj : IsAdjointable Y₁ (edgeOf Y₁
      (mapPoint (lineMap (toBase Z) _ 1 ≫ β)
      (linePointAt (T := levels Z) (r := 1) (n := 2)
        (by with_reducible exact u ≫ linePoint Z 1 ⦋2⦌) t)) 0 1))
    (hA₀ : ∀ (a₀ a : levelPoint (lineCells (levels Z) ((1 : ℕ) : SegalGamma) 1) 1)
      (j₀ : startOf a = endOf a₀) (j₁ : endOf a = startOf a₀),
      a₀ = linePointAt (T := levels Z) (r := 1) (n := 1)
        (by with_reducible exact c'.endEdge 0 ≫ linePoint Z 1 ⦋1⦌) t →
      a = linePointAt (T := levels Z) (r := 1) (n := 1)
        (by with_reducible exact v₁ ≫ linePoint Z 1 ⦋1⦌) t →
      let F := pinnedMarkMap (strictTotal (levels Z) 1) hr hc hr₂ hc₂
      Nonempty (F.pseudofunctor.map (valueArr hr hc a₀ rfl rfl) ⊣
        F.pseudofunctor.map (valueArr hr hc a j₀ j₁))) :
    IsUnitSquare hr₂ hc₂
      (totalCellAt (T := levels Z) (r := 1) (n := 1) (b := 1)
        (by with_reducible exact cubeSquare c) t)
      (totalPointAt (T := levels Z) (r := 1) (n := 2)
        (by with_reducible exact u ≫ rowMap (levels Z) 1 (firstRow Z) ⦋2⦌) t) := by
  let D := Codiagonal.decalage (firstTwo.obj Z)
  have hm : ∀ {n n' : SimplexCategory} (f : n' ⟶ n) (y : K ⟶ (total D 1).obj (op n)),
      (y ≫ linePoint Z 1 n) ≫ (((levels Z).map f.op).app ((1 : ℕ) : SegalGamma)).app _ =
        (y ≫ (total D 1).map f.op) ≫ linePoint Z 1 n' := fun f y ↦
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (linePoint_map Z 1 f)).trans
      (Category.assoc _ _ _).symm)
  let v := u ≫ (total D 1).map (δ (0 : Fin 3)).op ≫ splitEdge 1 D
  let q := v ≫ (total D 1).map (const ⦋0⦌ ⦋2⦌ 1).op
  have hv : v = u ≫ skewMap (σ (1 : Fin 2) ≫ δ (0 : Fin 3)) (σ (0 : Fin 2) ≫ δ (0 : Fin 3))
      (by decide) 1 D := by
    refine congrArg (u ≫ ·) ((congrArg (· ≫ _) (skewMap_self (C := D) (r := 1) _).symm).trans ?_)
    exact skewMap_comp _ _ _ rfl rfl
  have hp : ∀ i, endPoint c i = p := fun i ↦ by
    rw [endPoint_eq c 1 i, e₁, Category.assoc, ← Functor.map_comp]
    fin_cases i
    exacts [hp₀, hp₂]
  have hp' : ∀ i : Fin 2, endPoint c' i = ![p, q] i := fun i ↦ by
    rw [endPoint_eq c' 1 i, e₁', Category.assoc, Category.assoc, ← Functor.map_comp, ← op_comp]
    fin_cases i
    · refine Eq.trans (congrArg (u ≫ ·) ?_) hp₀
      exact (skewMap_map Codiagonal.lowHom_le _ (fun _ ↦ le_refl _) (χ₀ := const ⦋0⦌ ⦋2⦌ 0)
        (χ₁ := const ⦋0⦌ ⦋2⦌ 0) (by decide) (by decide)).trans (skewMap_self _)
    · change _ = q
      simp only [q, hv, Category.assoc]
      refine congrArg (u ≫ ·) ?_
      rw [skewMap_map Codiagonal.lowHom_le _ (χ₀ := const ⦋0⦌ ⦋2⦌ 2) (χ₁ := const ⦋0⦌ ⦋2⦌ 1)
        (by decide) (by decide) (by decide), skewMap_map _ _ (χ₀ := const ⦋0⦌ ⦋2⦌ 2)
        (χ₁ := const ⦋0⦌ ⦋2⦌ 1) (by decide) (by decide) (by decide)]
  refine isUnitSquare_lineTotal (toBase Z) β hr hc hr₁ hc₁ hr₂ hc₂ h₁ h₀ hY₁ hY₁c
    (k := by with_reducible exact cubeLine c) (k' := by with_reducible exact cubeLine c')
    (z := by with_reducible exact u ≫ linePoint Z 1 ⦋2⦌)
    (w := by with_reducible exact (u ≫ lowerTriangle 1 D) ≫ linePoint Z 1 ⦋2⦌)
    (v := by with_reducible exact v ≫ linePoint Z 1 ⦋2⦌)
    (x₀ := by with_reducible exact p ≫ linePoint Z 1 ⦋0⦌)
    (y := by with_reducible exact q ≫ linePoint Z 1 ⦋0⦌)
    (e₀ := by with_reducible exact c'.endEdge 0 ≫ linePoint Z 1 ⦋1⦌)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    have h := CosliceTwo.cubeLine_column c i
    rw [hp i] at h
    with_reducible exact h
  · intro i
    have h := CosliceTwo.cubeLine_column c' i
    rw [hp' i] at h
    fin_cases i <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] at h ⊢ <;>
      with_reducible exact h
  · have h := CosliceTwo.cubeLine_row c 0
    have he := congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) e₀
    with_reducible exact h.trans (he.trans
      (hm (σ (0 : Fin 1)) p).symm)
  · have h := CosliceTwo.cubeLine_row c 1
    have he := congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) e₁
    with_reducible exact h.trans (he.trans
      (hm (δ (1 : Fin 3)) u).symm)
  · with_reducible exact CosliceTwo.cubeLine_row c' 0
  · have h := CosliceTwo.cubeLine_row c' 1
    have he := congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌)
      (e₁'.trans (Category.assoc u _ _).symm)
    with_reducible exact h.trans (he.trans
      (hm (δ (1 : Fin 3)) (u ≫ lowerTriangle 1 D)).symm)
  · have h := hm (const ⦋0⦌ ⦋2⦌ 0) u
    rw [hp₀] at h
    with_reducible exact h
  · have h := hm (const ⦋0⦌ ⦋2⦌ 2) u
    rw [hp₂] at h
    with_reducible exact h
  · with_reducible exact hm (const ⦋0⦌ ⦋2⦌ 1) v
  · have h : (u ≫ lowerTriangle 1 D) ≫ (total D 1).map (δ (2 : Fin 3)).op =
        u ≫ (total D 1).map (δ (2 : Fin 3)).op :=
      (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (Codiagonal.lowerTriangle_first 1 D))
    with_reducible exact (hm (δ (2 : Fin 3)) (u ≫ lowerTriangle 1 D)).trans ((congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) h).trans
        (hm (δ (2 : Fin 3)) u).symm)
  · have h : (u ≫ lowerTriangle 1 D) ≫ (total D 1).map (δ (0 : Fin 3)).op =
        v ≫ (total D 1).map (δ (2 : Fin 3)).op := by
      simp only [v, Category.assoc, Codiagonal.lowerTriangle_second]
    with_reducible exact (hm (δ (0 : Fin 3)) (u ≫ lowerTriangle 1 D)).trans ((congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) h).trans
        (hm (δ (2 : Fin 3)) v).symm)
  · have h : v ≫ (total D 1).map (δ (1 : Fin 3)).op =
        u ≫ (total D 1).map (δ (0 : Fin 3)).op := by
      simp only [v, Category.assoc, Codiagonal.splitEdge_long, Category.comp_id]
    with_reducible exact (hm (δ (1 : Fin 3)) v).trans ((congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) h).trans
        (hm (δ (0 : Fin 3)) u).symm)
  · have h := (comp_skewMap_proj Codiagonal.lowHom_le u x hu).trans (congrArg (· ≫ _)
      ((congrArg (u ≫ ·) ((congrArg (total D 1).map op_id).trans ((total D 1).map_id _))).trans
        (Category.comp_id u)))
    have h' := CosliceTwo.linePoint_toBase_congr Z 1 (u := u ≫ lowerTriangle 1 D) (u' := u) h
    with_reducible exact h'
  · have h := (comp_skewMap_proj (φ₀ := σ (1 : Fin 2) ≫ δ (0 : Fin 3))
      (φ₁ := σ (0 : Fin 2) ≫ δ (0 : Fin 3)) (by decide) u x hu).trans (congrArg (· ≫ _)
        ((congrArg (u ≫ ·) ((congrArg (total D 1).map op_comp).trans
          ((total D 1).map_comp _ _))).trans (Category.assoc _ _ _).symm))
    have h' := CosliceTwo.linePoint_toBase_congr Z 1 ((congrArg (· ≫ _) hv).trans h)
    have hs := (hm (σ (1 : Fin 2)) (u ≫ (total D 1).map (δ (0 : Fin 3)).op)).symm.trans
      ((congrArg (· ≫ _) (hm (δ (0 : Fin 3)) u).symm).trans (Category.assoc _ _ _))
    with_reducible exact h'.trans (congrArg (· ≫ _) hs)
  · have h := CosliceTwo.cubeLine_toBase_congr c' c hcube hcolumn
    with_reducible exact h
  · intro a b g hg
    refine CosliceTwo.exists_leftAdjoint_horizontal hZ hZ' (hS := hr) (hS' := hc) (hB := hB)
      (hB' := hB')
      (CosliceTwo.exists_leftAdjoint_base hZ hZ' hd hB hB') g hg ?_
    have h : v ≫ (total D 1).map (δ (2 : Fin 3)).op = (u ≫ (total D 1).map (δ (0 : Fin 3)).op) ≫
        splitEdge 1 D ≫ (total D 1).map (δ (2 : Fin 3)).op := by
      simp only [v, Category.assoc]
    have he := (hm (δ (2 : Fin 3)) v).trans (congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) h)
    let u₁₂ := u ≫ (total D 1).map (δ (0 : Fin 3)).op
    let s₁₂ := splitEdge 1 D ≫ (total D 1).map (δ (2 : Fin 3)).op
    have e := edgeOf_linePointAt (T := levels Z) (r := 1) (p := (0 : Fin 3)) (q := (1 : Fin 3))
      (δ (2 : Fin 3)) (by decide)
      (y := by with_reducible exact v ≫ linePoint Z 1 ⦋2⦌)
      (y' := by with_reducible exact u₁₂ ≫ s₁₂ ≫ linePoint Z 1 ⦋1⦌)
      (by with_reducible exact he.trans (Category.assoc _ _ _)) t
    refine (congrArg (CosliceTwo.IsHorizontalLine Z 1) e).mpr ?_
    delta CosliceTwo.IsHorizontalLine
    have el := lineEdge_linePointAt (T := levels Z) (r := 1)
      (by with_reducible exact u₁₂ ≫ s₁₂ ≫ linePoint Z 1 ⦋1⦌) t
    refine (congrArg
      (fun z ↦ CosliceTwo.IsHorizontalEdge _ 1 (CosliceTwo.underEdge Z 1 _ z)) el).mpr ?_
    have hH := CosliceTwo.isHorizontalEdge_linePoint_split Z 1 u₁₂ t
    with_reducible exact hH
  · with_reducible exact hunit
  · with_reducible exact hadj
  · intro a₀ a j₀ j₁ ha₀ ha
    have h : v ≫ (total D 1).map (δ (0 : Fin 3)).op = v₁ := by
      rw [← hv₁]
      simp only [v, Category.assoc]
      rfl
    have he := (hm (δ (0 : Fin 3)) v).trans (congrArg
      (fun z : K ⟶ (total D 1).obj (op ⦋1⦌) ↦ z ≫ linePoint Z 1 ⦋1⦌) h)
    refine hA₀ a₀ a j₀ j₁ ha₀ (ha.trans ?_)
    have e := edgeOf_linePointAt (T := levels Z) (r := 1) (p := (1 : Fin 3))
      (q := (2 : Fin 3)) (δ (0 : Fin 3)) (by decide)
      (y := by with_reducible exact v ≫ linePoint Z 1 ⦋2⦌)
      (y' := by with_reducible exact v₁ ≫ linePoint Z 1 ⦋1⦌) (by with_reducible exact he) t
    with_reducible exact e
  · have h := CosliceTwo.cubeLine_strictLine c
    with_reducible exact h
  · have h := CosliceTwo.linePoint_strictLine Z 1 ⦋2⦌
    with_reducible exact (Category.assoc _ _ _).trans (congrArg (u ≫ ·) h)

end FusionFieldTheory.Colour
