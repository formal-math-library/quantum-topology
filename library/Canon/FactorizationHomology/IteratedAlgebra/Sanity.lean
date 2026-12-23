import Canon.FactorizationHomology.ChiralHomology.Sanity
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.FactorizationHomology.Models.CubeFirstLabelGrid
import Canon.FactorizationHomology.Models.CubeMonoidGrid
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FactorizationHomology.DoubledBase
import Canon.Lemmas.FactorizationHomology.Grid
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesCut

/-!
# Tests for the iterated algebra of an algebra over the little cubes

The grids of boxes in the standard cube, and the iterated algebras of algebras over the little
cubes in truth values, with disjunction as tensor product: the truth value `a` as an algebra
with `n` compatible multiplications is the iterated algebra of an algebra over the little cubes
exactly when the value of the latter at one cube is `a`.  In sets with the cartesian product a
commutative monoid `B` with `n` equal multiplications is the iterated algebra of the algebra of a
commutative monoid `A` exactly when `B` is isomorphic to `A`: a bijection of the underlying sets
is not enough, as `ℕ` and `ℤ` show.  For `n = 1` the monoid of first labels, which is not
commutative, is the iterated algebra of its algebra over the little intervals, and its opposite
is not: the first cell is the left interval.  In every dimension two cells side by side in the
first direction go to two cubes whose first coordinates differ and whose other coordinates agree
(`exists_toCubeFamilies_twoBoxes`).  The base with a section cannot stand for the pullback of the
target along the cut functor (`not_isIteratedAlgebraOf_base`), and a map that does not send the empty
union of cubes to the unit has no iterated algebra (`not_isIteratedAlgebraOf_constTrue`).
-/

namespace FactorizationHomology

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat

variable {n : ℕ}

/-! ### Grids of boxes in the standard cube -/

/-- The boxes of a grid in the standard cube lie in the standard cube. -/
theorem box_subset_cube (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) :
    g.box i ⊆ Cube n := fun y hy d => by
  have h1 := g.2.1 d ((DeltaN.cellEquiv g.shape).symm i d)
  have h2 : g.lo d ((DeltaN.cellEquiv g.shape).symm i d) < y d ∧
      y d < g.hi d ((DeltaN.cellEquiv g.shape).symm i d) := hy d
  exact abs_lt.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2.2.2.1, h2.2]⟩

/-- The box of a cell of a grid is the image of the standard cube under the increasing affine
chart of the box. -/
theorem box_eq_image_boxChart (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) :
    g.box i = RectMap.boxChart (g.cellLo i) (g.cellHi i) '' Cube n := by
  ext y
  constructor
  · intro hy
    have hlt := g.cellLo_lt_cellHi i
    refine ⟨fun d => (2 * y d - g.cellLo i d - g.cellHi i d) / (g.cellHi i d - g.cellLo i d),
      fun d => ?_, funext fun d => ?_⟩
    · have h0 : 0 < g.cellHi i d - g.cellLo i d := by linarith [hlt d]
      rw [abs_div, abs_of_pos h0, div_lt_one h0, abs_lt]
      constructor <;> linarith [(hy d).1, (hy d).2]
    · have h0 : g.cellHi i d - g.cellLo i d ≠ 0 := by linarith [hlt d]
      simp only [RectMap.boxChart]
      field_simp
      ring
  · rintro ⟨x, hx, rfl⟩ d
    exact RectMap.boxChart_mem (g.cellLo_lt_cellHi i) hx d

/-- A morphism of grids sends the cube of a box to the cube of the box of the cell that covers
its cell, by the rectilinear embedding of the two boxes. -/
theorem toCubes_map_val {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some i') :
    ((CubeGrid.toCubes n).map f).1 i = Sum.inr ⟨i', CubeGrid.boxEmb g g' i i'⟩ := by
  change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _ = _
  rw [h]
  exact FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl

/-- A morphism of grids sends the cube of a box whose cell no cell covers to the base
point. -/
theorem toCubes_map_val_of_eq_none {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} (h : Grid.cells.map f i = none) :
    ((CubeGrid.toCubes n).map f).1 i = Sum.inl PUnit.unit := by
  change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _ = _
  rw [h]
  rfl

/-- In the coordinates of the boxes, the rectilinear embedding that a morphism of grids gives
for a box is the inclusion of the box in the box of the covering cell: the chart of the second
box after the embedding is the chart of the first box. -/
theorem boxChart_boxEmb {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some i') (p : Fin 1 × Cube n) :
    RectMap.boxChart (g'.cellLo i') (g'.cellHi i')
        (((CubeGrid.boxEmb g g' i i').map p).2 : Fin n → ℝ) =
      RectMap.boxChart (g.cellLo i) (g.cellHi i) (p.2 : Fin n → ℝ) :=
  RectMap.boxChart_rel (CubeGrid.rel_cond f h) _

/-- The functor to families of cubes sends the inclusion of the box `(-1/2, 1/2)^n` in the box
`(-3/4, 3/4)^n` to a rectilinear embedding of the cube in itself, the map `y ↦ 2/3 y`. -/
theorem toCubes_map_oneBoxHom (i : Fin (DeltaN.numCells (oneBox.{w} n).shape)) :
    ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1),
      ((CubeGrid.toCubes n).map (oneBoxHom.{w} n)).1 i = Sum.inr ⟨i, e⟩ ∧
        ∀ (p : Fin 1 × Cube n) (d : Fin n),
          ((e.map p).2 : Fin n → ℝ) d = 2 / 3 * (p.2 : Fin n → ℝ) d := by
  refine ⟨_, toCubes_map_val (oneBoxHom n) (cells_map_oneBoxHom i), fun p d => ?_⟩
  have hc := CubeGrid.rel_cond (oneBoxHom.{w} n) (cells_map_oneBoxHom i)
  change (RectMap.rel _ _ _ _).scale d * (p.2 : Fin n → ℝ) d + (RectMap.rel _ _ _ _).shift d = _
  rw [RectMap.rel_scale hc, RectMap.rel_shift hc]
  change ((1 / 2 : ℝ) - -1 / 2) / (3 / 4 - -3 / 4) * (p.2 : Fin n → ℝ) d +
    (-1 / 2 + 1 / 2 - -3 / 4 - 3 / 4) / (3 / 4 - -3 / 4) = _
  norm_num

/-- The comparison map sends a morphism of grids to the edge of a morphism of families of cubes
that, in the coordinates of the boxes, includes each box in the box of the covering cell.  The
coordinates of the boxes increase, so the first cell in a direction is the lower box. -/
theorem exists_toCubeFamilies_edge {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    ∃ φ : CubeGrid.cubes g ⟶ CubeGrid.cubes g',
      (CubeGrid.toCubeFamilies.{w} n ≫ (cubeFamilies n).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) ∧
        ∀ i i', Grid.cells.map f i = some i' → ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1),
          φ.1 i = Sum.inr ⟨i', e⟩ ∧ ∀ p : Fin 1 × Cube n,
            RectMap.boxChart (g'.cellLo i') (g'.cellHi i') ((e.map p).2 : Fin n → ℝ) =
              RectMap.boxChart (g.cellLo i) (g.cellHi i) (p.2 : Fin n → ℝ) :=
  ⟨(CubeGrid.toCubes n).map f, by
      rw [CubeGrid.toCubeFamilies, Subcomplex.lift_ι]
      exact congrArg ((FrOp.ofNerve n).app (op ⦋1⦌))
        (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ ((CubeGrid.toCubes n).map f)) rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm),
    fun _ _ h => ⟨_, toCubes_map_val f h, boxChart_boxEmb f h⟩⟩

/-- The multiplication in the first direction is the operation of two cubes side by side in the
first direction: of two cells with the numbers `0` and `1` in that direction the first goes to
the cube whose first coordinate lies in `(-1, -1/3)` and the second to `(0, 2/3)`, and in each
other direction both go to `(-1, -1/3)`. -/
theorem exists_toCubeFamilies_twoBoxes (n : ℕ) :
    ∃ φ : CubeGrid.cubes (CubeGrid.twoBoxes n) ⟶ CubeGrid.cubes (CubeGrid.mainBox n),
      (CubeGrid.toCubeFamilies.{1} n ≫ (cubeFamilies n).ι).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (CubeGrid.twoBoxesHom n)) =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) ∧
        ∀ c : DeltaN.Cell (CubeGrid.twoBoxes n).shape,
          ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1),
            φ.1 (DeltaN.cellEquiv _ c) = Sum.inr ⟨CubeGrid.mainCell n, e⟩ ∧
              ∀ (p : Fin 1 × Cube n) (d : Fin n),
                ((e.map p).2 : Fin n → ℝ) d = (p.2 : Fin n → ℝ) d / 3 - 2 / 3 +
                  if (d : ℕ) = 0 then (((c d : Fin _) : ℕ) : ℝ) else 0 := by
  obtain ⟨φ, hφ, he⟩ := exists_toCubeFamilies_edge (CubeGrid.twoBoxesHom n)
  refine ⟨φ, hφ, fun c => ?_⟩
  obtain ⟨e, hs, hp⟩ := he _ _ (CubeGrid.cells_map_twoBoxesHom (DeltaN.cellEquiv _ c))
  refine ⟨e, hs, fun p d => ?_⟩
  have h := congrFun (hp p) d
  have hc0 : (d : ℕ) ≠ 0 → ((c d : Fin _) : ℕ) = 0 := fun hd => by
    have h1 : (CubeGrid.twoShape n d).len = 1 := by simp [CubeGrid.twoShape, hd]
    exact Nat.lt_one_iff.1 ((c d).isLt.trans_eq h1)
  simp only [RectMap.boxChart, Grid.cellLo, Grid.cellHi, Equiv.symm_apply_apply] at h
  change ((-3 / 4 : ℝ) + 3 / 4) / 2 + (3 / 4 - -3 / 4) / 2 * _ =
    ((-3 / 4 + 3 / 4 * (((c d : Fin _) : ℕ) : ℝ)) + (-1 / 4 + 3 / 4 * (((c d : Fin _) : ℕ) : ℝ))) / 2
      + ((-1 / 4 + 3 / 4 * (((c d : Fin _) : ℕ) : ℝ)) -
        (-3 / 4 + 3 / 4 * (((c d : Fin _) : ℕ) : ℝ))) / 2 * _ at h
  split
  · linarith
  · next hd =>
    rw [hc0 hd, Nat.cast_zero] at h
    linarith

/-- An iterated algebra is compared with the algebra over the little cubes along grids read in
increasing coordinates: every morphism of grids goes to the inclusion of each box in the box of
its covering cell, and on grids the two algebras agree along this map. -/
theorem isIteratedAlgebraOf_compare {g g' : CubeGrid.{w} n} (f : g ⟶ g') :
    (∃ φ : CubeGrid.cubes g ⟶ CubeGrid.cubes g',
      (CubeGrid.toCubeFamilies.{w} n ≫ (cubeFamilies n).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) ∧
        ∀ i i', Grid.cells.map f i = some i' → ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inl 1),
          φ.1 i = Sum.inr ⟨i', e⟩ ∧ ∀ p : Fin 1 × Cube n,
            RectMap.boxChart (g'.cellLo i') (g'.cellHi i') ((e.map p).2 : Fin n → ℝ) =
              RectMap.boxChart (g.cellLo i) (g.cellHi i) (p.2 : Fin n → ℝ)) ∧
      ∀ {V C : SSet.{w}} (q : V ⟶ NFin.{w}) (p : C ⟶ NDelta.{w} n) (t : C ⟶ V)
        (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V) (A : NDelta.{w} n ⟶ C),
        IsIteratedAlgebraOf q p t 𝔸 A →
          AreNaturallyEquivalentOver q
            (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫ A ≫ t)
            (CubeGrid.toCubeFamilies n ≫ 𝔸) :=
  ⟨exists_toCubeFamilies_edge f, fun _ _ _ _ _ h => h.2.2.2.2.2⟩

/-! ### Truth values -/

section TruthValues

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)

/-- Let `G` be a functor to the opposite of `Δⁿ` and `Φ` a functor to families of pieces.  If
the map of an invariant `P` on the values of `Φ` is equivalent, over the nerve of pointed
finite sets, to the truth value `b` as an algebra restricted along `G`, then every member of
every value of `Φ` has the property `P` exactly when `b` holds. -/
theorem iff_of_areNaturallyEquivalentOver_constAlg_ofInvariant {C : SSet.{w}}
    {t : C ⟶ nerve PropFam.{w}} {p : C ⟶ NDelta.{w} n}
    (sq : IsPullback t p PropFam.proj.{w} (NDelta.cut.{w} n))
    {J : Type w} [Category.{0} J] (G : J ⥤ (DeltaN.{w} n)ᵒᵖ) (Φ : J ⥤ FrFam.{w} n) (b : Prop)
    (h : AreNaturallyEquivalentOver PropFam.proj.{w}
      ((nerveMap G : nerve J ⟶ NDelta.{w} n) ≫ PropFam.constAlg sq b ≫ t)
      (nerveMap Φ ≫ FrOp.ofNerve n ≫ FrOp.ofInvariant P hP))
    (j : J) (i : Fin (Φ.obj j).card) : P ((Φ.obj j).piece i) ↔ b := by
  have h' := (congrArg₂ (AreNaturallyEquivalentOver PropFam.proj.{w})
    (FrOp.nerveMap_comp_constAlg_comp sq G b)
    (FrOp.nerveMap_comp_ofNerve_comp_ofInvariant P hP Φ)).mp h
  obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff
    PropFam.index).1 h'
  obtain ⟨hg, hm⟩ := he j
  have h1 : PropFam.index.map (e.inv.app j) ≫ PropFam.index.map (e.hom.app j) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact PropFam.index.map_id _
  rw [hm] at h1
  have hinv : PropFam.index.map (e.inv.app j) = eqToHom hg.symm := by
    have h2 := congrArg (· ≫ eqToHom hg.symm) h1
    simpa using h2
  have hc : ((FrOp.constFunctor G b).obj j).card = (Φ.obj j).card :=
    congrArg FinPtd.card hg
  have h3 : (e.hom.app j).1 (Fin.cast hc.symm i) = some i :=
    (congrFun hm (Fin.cast hc.symm i)).trans (FinPtd.eqToHom_apply hg _)
  have h4 : (e.inv.app j).1 i = some (Fin.cast hc.symm i) :=
    (congrFun hinv i).trans (FinPtd.eqToHom_apply hg.symm i)
  exact ⟨fun hp => (e.inv.app j).2 i _ h4 hp, fun hb => (e.hom.app j).2 _ i h3 hb⟩

/-- If, on the grids of boxes in the cube, the map of an invariant `P` is equivalent to the
truth value `a` as an algebra, then the cube has the property `P` exactly when `a` holds. -/
theorem iff_of_areNaturallyEquivalentOver_toCubes (a : Prop)
    (h : AreNaturallyEquivalentOver PropFam.proj.{w}
      (nerveMap ((Grid.toOver : CubeGrid.{w} n ⥤ _) ⋙ (Over.forget _).op) ≫
        PropFam.constAlg (PropFam.isPullback_deltaProj n) a ≫ PropFam.deltaFst n)
      (nerveMap (CubeGrid.toCubes n) ≫ FrOp.ofNerve n ≫ FrOp.ofInvariant P hP)) :
    P (Sum.inl 1) ↔ a :=
  iff_of_areNaturallyEquivalentOver_constAlg_ofInvariant P hP (PropFam.isPullback_deltaProj n)
    _ _ a h (oneBox n) (Fin.cast (Grid.numCells_single _ _ _ _ _).symm 0)

/-- The families of cubes of grids, among all families of pieces. -/
theorem toCubeFamilies_comp_ι :
    CubeGrid.toCubeFamilies.{w} n ≫ (cubeFamilies n).ι =
      nerveMap (CubeGrid.toCubes n) ≫ FrOp.ofNerve n :=
  Subcomplex.lift_ι _ _

/-- Truth values, for `n ≥ 1`: `a` is the iterated algebra of the algebra of an invariant `P`
exactly when
this algebra is symmetric monoidal and the cube has the property `P` exactly when `a` holds. -/
theorem isIteratedAlgebraOf_constAlg_iff (hn : 0 < n) (a : Prop) :
    IsIteratedAlgebraOf PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
        ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP)
        (PropFam.constAlg (PropFam.isPullback_deltaProj n) a) ↔
      IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w}
          ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) ∧ (P (Sum.inl 1) ↔ a) := by
  have e : CubeGrid.toCubeFamilies.{w} n ≫ (cubeFamilies n).ι ≫ FrOp.ofInvariant P hP =
      nerveMap (CubeGrid.toCubes n) ≫ FrOp.ofNerve n ≫ FrOp.ofInvariant P hP :=
    congrArg (fun φ => φ ≫ FrOp.ofInvariant P hP) toCubeFamilies_comp_ι
  constructor
  · rintro ⟨-, -, -, hsym, -, hgrid⟩
    exact ⟨hsym, iff_of_areNaturallyEquivalentOver_toCubes P hP a (by rw [← e]; exact hgrid)⟩
  · rintro ⟨hsym, ha⟩
    exact ⟨hn, inferInstance, PropFam.isPullback_deltaProj n, hsym,
      (PropFam.isDeltaAlg_id_iff (PropFam.isPullback_deltaProj n) _).2 ⟨a, rfl⟩,
      by rw [e]; exact CubeGrid.areNaturallyEquivalentOver_toCubes_ofInvariant _ P hP a ha⟩

/-- The iterated algebra of the algebra `True` over the little cubes is the truth value `True`,
and no other truth value. -/
theorem isIteratedAlgebraOf_trueAlgebra_iff (hn : 0 < n) (a : Prop) :
    IsIteratedAlgebraOf PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
        (trueAlgebra n) (PropFam.constAlg (PropFam.isPullback_deltaProj n) a) ↔ a := by
  rw [trueAlgebra, isIteratedAlgebraOf_constAlg_iff _ _ hn]
  refine (and_iff_right isSymMonFunctor_trueAlgebra).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact h.1 ⟨Emb1.id _⟩
  · exact iff_of_true ⟨Emb1.id _⟩ h

/-- The iterated algebra of the unit algebra over the little cubes is the unit, and no other
truth value. -/
theorem isIteratedAlgebraOf_falseAlgebra_iff (hn : 0 < n) (a : Prop) :
    IsIteratedAlgebraOf PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
        (falseAlgebra n) (PropFam.constAlg (PropFam.isPullback_deltaProj n) a) ↔ ¬ a := by
  rw [falseAlgebra, isIteratedAlgebraOf_constAlg_iff _ _ hn]
  exact (and_iff_right isSymMonFunctor_falseAlgebra).trans
    ⟨fun h ha => h.2 ha, fun h => iff_of_false id h⟩

/-- The unit algebra has the truth value `False` as its iterated algebra exactly when there is
at least one direction: with none, an algebra over the points keeps its unit and an algebra with
no multiplications has none. -/
theorem isIteratedAlgebraOf_unit_iff (n : ℕ) :
    IsIteratedAlgebraOf PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
        ((cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ hf => hf)
        (PropFam.constAlg (PropFam.isPullback_deltaProj n) False) ↔ 0 < n :=
  ⟨fun h => h.1, fun hn => (isIteratedAlgebraOf_constAlg_iff _ _ hn False).2
    ⟨isSymMonFunctor_cubeFamilies_false, Iff.rfl⟩⟩

end TruthValues

/-! ### Commutative monoids -/

section Monoids

variable (A B : Type) [AddCommMonoid A] [AddCommMonoid B]

/-- In sets with the cartesian product, for `n ≥ 1`, the monoid `B` with `n` equal
multiplications is the iterated algebra of the algebra of the monoid `A` over the little cubes
exactly when `B` and `A` are isomorphic monoids.  So the comparison is natural in the morphisms
of grids: two boxes in a box give the multiplication, the empty grid the unit. -/
theorem isIteratedAlgebraOf_monoidAlgebra_iff (hn : 0 < n) :
    IsIteratedAlgebraOf TypeProd.proj
        (Limits.pullback.snd TypeProd.proj (NDelta.cut.{1} n))
        (Limits.pullback.fst TypeProd.proj (NDelta.cut.{1} n))
        (monoidAlgebra A n) (monoidDeltaAlg B n) ↔ Nonempty (B ≃+ A) := by
  have hF : nerveMap ((Grid.toOver : CubeGrid.{1} n ⥤ _) ⋙ (Over.forget _).op) ≫
      monoidDeltaAlg B n ≫ Limits.pullback.fst _ _ = nerveMap (gridPowers B n) := by
    exact (congrArg (fun φ : NDelta.{1} n ⟶ nerve TypeProd =>
      nerveMap ((Grid.toOver : CubeGrid.{1} n ⥤ _) ⋙ (Over.forget _).op) ≫ φ)
      (monoidDeltaAlg_fst B n)).trans rfl
  have hG : CubeGrid.toCubeFamilies.{1} n ≫ monoidAlgebra A n =
      nerveMap (CubeGrid.toCubes n ⋙ monoidFunctor A n) :=
    (congrArg (fun φ => φ ≫ FrOp.toNerve (isConstantOnEdges_monoidFunctor A n))
      (toCubeFamilies_comp_ι (n := n))).trans
      (congrArg (fun φ => nerveMap (CubeGrid.toCubes.{1} n) ≫ φ)
        (FrOp.ofNerve_comp_toNerve (isConstantOnEdges_monoidFunctor A n)))
  let ρ : gridPowers A n ≅ CubeGrid.toCubes n ⋙ monoidFunctor A n :=
    Functor.isoWhiskerRight (pointFamIso n) (TypeProd.free A)
  refine ⟨fun h => ?_, fun ⟨φ⟩ => ?_⟩
  · have hgrid := h.2.2.2.2.2
    rw [hF, hG] at hgrid
    obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff
      TypeProd.index).1 hgrid
    refine nonempty_addEquiv_of_iso hn (e ≪≫ ρ.symm) fun g => ?_
    obtain ⟨ho, hm⟩ := he g
    refine funext fun i => ?_
    change ((e.hom.app g).index i).bind some = some i
    exact (Option.bind_fun_some _).trans ((congrFun hm i).trans (FinPtd.eqToHom_apply ho i))
  · refine ⟨hn, inferInstance, IsPullback.of_hasPullback _ _, isSymMonFunctor_monoidAlgebra A n,
      isDeltaAlg_monoidDeltaAlg B n, ?_⟩
    rw [hF, hG]
    obtain ⟨e, he⟩ := exists_iso_of_addEquiv (n := n) φ
    refine (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
      ⟨e ≪≫ ρ, fun g => ⟨rfl, funext fun i => ?_⟩⟩
    change ((e.hom.app g).index i).bind some = some i
    exact (Option.bind_fun_some _).trans (congrFun (he g) i)

/-- A commutative monoid is the iterated algebra of its algebra over the little cubes. -/
theorem isIteratedAlgebraOf_monoidAlgebra (hn : 0 < n) :
    IsIteratedAlgebraOf TypeProd.proj
      (Limits.pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (Limits.pullback.fst TypeProd.proj (NDelta.cut.{1} n))
      (monoidAlgebra A n) (monoidDeltaAlg A n) :=
  (isIteratedAlgebraOf_monoidAlgebra_iff A A hn).2 ⟨AddEquiv.refl A⟩

/-- The integers are not the iterated algebra of the algebra of the natural numbers, although
the two sets are in bijection: only the additions differ. -/
theorem not_isIteratedAlgebraOf_nat_int (hn : 0 < n) :
    Nonempty (ℤ ≃ ℕ) ∧ ¬ IsIteratedAlgebraOf TypeProd.proj
      (Limits.pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (Limits.pullback.fst TypeProd.proj (NDelta.cut.{1} n))
      (monoidAlgebra ℕ n) (monoidDeltaAlg ℤ n) := by
  refine ⟨⟨Equiv.intEquivNat⟩, fun h => ?_⟩
  obtain ⟨φ⟩ := (isIteratedAlgebraOf_monoidAlgebra_iff ℕ ℤ hn).1 h
  have h0 : φ (-1) + φ 1 = 0 := by
    rw [← map_add]
    simp
  have h1 : φ 1 = 0 := by omega
  exact one_ne_zero (φ.injective (h1.trans (map_zero φ).symm))

end Monoids

/-! ### A monoid that is not commutative -/

section FirstLabels

open FirstLabel

/-- For `n = 1` the monoid of first labels is the iterated algebra of its algebra over the
little intervals, and its opposite, the monoid of last labels, is not: the product of two cells
keeps the order of their intervals on the line. -/
theorem isIteratedAlgebraOf_firstLabel :
    IsIteratedAlgebraOf TypeProd.proj
        (Limits.pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
        (Limits.pullback.fst TypeProd.proj (NDelta.cut.{1} 1))
        FirstLabel.algebra (deltaAlg 1 one_ne_zero) ∧
      ¬ IsIteratedAlgebraOf TypeProd.proj
        (Limits.pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
        (Limits.pullback.fst TypeProd.proj (NDelta.cut.{1} 1))
        FirstLabel.algebra (deltaAlg (-1) (neg_ne_zero.2 one_ne_zero)) := by
  have hF : ∀ (s : ℝ) (hs : s ≠ 0),
      nerveMap ((Grid.toOver : CubeGrid.{1} 1 ⥤ _) ⋙ (Over.forget _).op) ≫
        deltaAlg s hs ≫ Limits.pullback.fst _ _ = nerveMap (gridLabels s hs) := fun s hs =>
    (congrArg (fun φ : NDelta.{1} 1 ⟶ nerve TypeProd =>
      nerveMap ((Grid.toOver : CubeGrid.{1} 1 ⥤ _) ⋙ (Over.forget _).op) ≫ φ)
      (deltaAlg_fst s hs)).trans rfl
  refine ⟨⟨one_pos, inferInstance, IsPullback.of_hasPullback _ _, isSymMonFunctor_algebra,
    isDeltaAlg_deltaAlg _ _, ?_⟩, fun h => ?_⟩
  · rw [hF, toCubeFamilies_comp_algebra]
    obtain ⟨e, he⟩ := exists_gridIso
    exact (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
      ⟨e, fun g => ⟨rfl, funext fun i => congrFun (he g) i⟩⟩
  · have hgrid := h.2.2.2.2.2
    rw [hF, toCubeFamilies_comp_algebra] at hgrid
    obtain ⟨e, he⟩ := (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff
      TypeProd.index).1 hgrid
    refine not_exists_gridIso (s := -1) (by norm_num) ⟨e, fun g => funext fun i => ?_⟩
    obtain ⟨ho, hm⟩ := he g
    exact (congrFun hm i).trans (FinPtd.eqToHom_apply ho i)

end FirstLabels

/-! ### The target is symmetric monoidal -/

/-- Two copies of the pointed finite sets have, over the pointed finite sets, a map from the
families of cubes and an algebra in the pullback that agree on grids, but the second is not the
iterated algebra of the first: the target fails the Segal condition, so it has no tensor
product. -/
theorem not_isIteratedAlgebraOf_doubled (n : ℕ) :
    ¬ IsIteratedAlgebraOf Doubled.proj.{w}
      (Limits.pullback.snd Doubled.proj.{w} (NDelta.cut.{w} n))
      (Limits.pullback.fst Doubled.proj.{w} (NDelta.cut.{w} n))
      (cubeFamilies.proj n ≫ Doubled.copy) (Doubled.algebra n) :=
  fun h => SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.2 h.2.1

/-- Non-example. The base, mapped to truth values by the section at `a`, lies over the pointed
sets of cells in the right way and its identity is an algebra with `n` compatible multiplications,
but it is not the pullback of the truth values, which has the section at `¬ a` too. So the
identity is not the iterated algebra of any algebra over the little cubes. -/
theorem not_isIteratedAlgebraOf_base (n : ℕ) (a : Prop)
    (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ nerve PropFam.{w}) :
    ¬ IsIteratedAlgebraOf PropFam.proj.{w} (𝟙 (NDelta.{w} n))
      (PropFam.constAlg (PropFam.isPullback_deltaProj n) a ≫ PropFam.deltaFst n) 𝔸
      (𝟙 (NDelta.{w} n)) := by
  rintro ⟨hn, -, hsq, -⟩
  have sq := PropFam.isPullback_deltaProj.{w} n
  have hw : ∀ b, (PropFam.constAlg sq b ≫ PropFam.deltaFst n) ≫ PropFam.proj.{w} =
      𝟙 _ ≫ NDelta.cut.{w} n := fun b => by
    rw [Category.assoc, sq.w, ← Category.assoc, PropFam.constAlg_comp]
  have h1 : PropFam.constAlg sq (¬ a) ≫ PropFam.deltaFst n =
      PropFam.constAlg sq a ≫ PropFam.deltaFst n := by
    have h := IsPullback.lift_fst hsq _ _ (hw (¬ a))
    have h' := IsPullback.lift_snd hsq _ _ (hw (¬ a))
    rw [Category.comp_id] at h'
    rw [← h, h', Category.id_comp]
  have h2 : PropFam.constAlg sq (¬ a) = PropFam.constAlg sq a :=
    sq.hom_ext h1 (by rw [PropFam.constAlg_comp, PropFam.constAlg_comp])
  have h3 := isIteratedAlgebraOf_trueAlgebra_iff.{w} hn (¬ a)
  rw [h2, isIteratedAlgebraOf_trueAlgebra_iff.{w} hn] at h3
  exact iff_not_self h3

/-- Non-example. The constant value `True` agrees with the truth value `True` on grids, but it does
not send the empty union of cubes to the unit, the truth value `False`.  So it is no algebra over the
little cubes, and `True` is not its iterated algebra. -/
theorem not_isIteratedAlgebraOf_constTrue (n : ℕ) :
    ¬ IsIteratedAlgebraOf PropFam.proj.{w} (PropFam.deltaProj n) (PropFam.deltaFst n)
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h)
      (PropFam.constAlg (PropFam.isPullback_deltaProj n) True) := by
  rintro ⟨-, -, -, hsym, -⟩
  have h := hsym.2 _ isCoCartesianEdge_unitHom
  change IsCoCartesianEdge _ ((FrOp.ofInvariant _ _).app _
    ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom n)))) at h
  rw [FrOp.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h
  obtain ⟨a, -⟩ := (h (0 : Fin 1)).1 trivial
  exact a.elim0

/-- With no direction nothing is an iterated algebra: an algebra over the points has a unit,
and an algebra with no multiplications has none. -/
theorem not_isIteratedAlgebraOf_zero {V C : SSet.{w}} (q : V ⟶ NFin.{w}) (p : C ⟶ NDelta.{w} 0)
    (t : C ⟶ V) (𝔸 : (cubeFamilies.{w} 0 : SSet.{w}) ⟶ V) (A : NDelta.{w} 0 ⟶ C) :
    ¬ IsIteratedAlgebraOf q p t 𝔸 A :=
  fun h => h.1.false

end FactorizationHomology
