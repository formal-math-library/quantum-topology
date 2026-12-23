import Canon.Lemmas.Checks.PointedMorita.Proofs.WideIntervals
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelUnions

/-!
# The values at boxes in Euclidean space with two parallel marked hyperplanes

A factorization algebra on `ℝⁿ` that is constructible for two parallel marked hyperplanes does not
change when an open box gets larger but meets the same ones of them.  If the box meets both, its
value is the colimit over the cuts by hyperplanes in between, and the boxes between the cuts meet at
most one of the two.

## Main results

* `FactorizationHomology.isInvertibleEdge_of_iUnion`: inclusions of disjoint unions.
* `FactorizationHomology.IsParallelBox.isInvertibleEdge`
* `FactorizationHomology.ParallelGrid.isInvertibleEdge_toFam`: the morphisms of grids that enlarge
  the boxes go to equivalences.
-/

open CategoryTheory SSet Simplicial TopologicalSpace Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

open LineRow Topology Checks.FactorizationUnions

/-- **Disjoint unions.**  If an algebra inverts the inclusions of finitely many open sets in
pairwise disjoint ones, it inverts the inclusion of their union. -/
theorem isInvertibleEdge_of_iUnion {X : Type} [TopologicalSpace X]
    {C : SymmetricMonoidalInfinityCategory.{0}} {A : nerve (OpenFam X) ⟶ C.total}
    (hA : IsFactorizationAlgebra C A) {n : ℕ} {U V : Fin n → Opens X} (h : ∀ i, U i ≤ V i)
    (hV : Pairwise fun i j => Disjoint (V i : Set X) (V j)) {U₁ V₁ : Opens X} (h₁ : U₁ ≤ V₁)
    (hU₁ : ∀ x, x ∈ U₁ ↔ ∃ i, x ∈ U i) (hV₁ : ∀ x, x ∈ V₁ ↔ ∃ i, x ∈ V i)
    (H : ∀ i, IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE (h i))))))) :
    IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE h₁))))) := by
  let f : (⟨n, U⟩ : OpenFam X) ⟶ ⟨n, V⟩ :=
    ⟨some, fun a b hb => Option.some_injective _ hb ▸ h a,
      fun a a' b hb hb' hne => absurd (Option.some_injective _ (hb.trans hb'.symm)) hne⟩
  let u : (⟨n, U⟩ : OpenFam X) ⟶ OpenFam.single.obj U₁ :=
    ⟨fun _ => some (0 : Fin 1), fun a _ _ x hx => (hU₁ x).2 ⟨a, hx⟩,
      fun a a' _ _ _ hne => (hV hne).mono (h a) (h a')⟩
  let v : (⟨n, V⟩ : OpenFam X) ⟶ OpenFam.single.obj V₁ :=
    ⟨fun _ => some (0 : Fin 1), fun a _ _ x hx => (hV₁ x).2 ⟨a, hx⟩, fun _ _ _ _ _ hne => hV hne⟩
  refine isInvertibleEdge_of_square (f := f) (u := u) (v := v) hA.1.1 rfl
    (isInvertibleEdge_app_of_members hA.1 f (Equiv.refl _) (fun _ => rfl) H)
    (isCoCartesianEdge_app_of_unions hA u fun b x hx => ?_)
    (isCoCartesianEdge_app_of_unions hA v fun b x hx => ?_)
  · exact ((hU₁ x).1 hx).imp fun _ ha => ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), ha⟩
  · exact ((hV₁ x).1 hx).imp fun _ ha => ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), ha⟩

variable {k i j : ℕ} {lo hi lo' hi' : Fin (k + 1) → ℝ}
  {C : SymmetricMonoidalInfinityCategory.{0}}
  {F : nerve (OpenFam (ULift.{0} (Fin (k + 1) → ℝ))) ⟶ C.total}
  {U W : Opens (ULift.{0} (Fin (k + 1) → ℝ))}

/-- `U` is the open box with the ends `lo` and `hi`, which lie in `(i - 1, i)` and `(j - 1, j)` in
the first direction. -/
structure IsParallelBox (i j : ℕ) (lo hi : Fin (k + 1) → ℝ)
    (U : Opens (ULift.{0} (Fin (k + 1) → ℝ))) : Prop where
  mem_iff : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d
  lt : ∀ d, lo d < hi d
  lo_gt : (i : ℝ) - 1 < lo 0
  lo_lt : lo 0 < i
  hi_gt : (j : ℝ) - 1 < hi 0
  hi_lt : hi 0 < j

namespace IsParallelBox

/-- A box contains another one only if its sides contain the sides of the other. -/
theorem le_and_le (hU : IsParallelBox i j lo hi U) (hW : IsParallelBox i j lo' hi' W) (h : U ≤ W)
    (d : Fin (k + 1)) : lo' d ≤ lo d ∧ hi d ≤ hi' d := by
  refine (Set.Ioo_subset_Ioo_iff (hU.lt d)).1 fun t ht => ?_
  have hx : ULift.up (Function.update (fun e => (lo e + hi e) / 2) d t) ∈ U :=
    (hU.mem_iff _).2 fun e => by
      rcases eq_or_ne e d with rfl | he
      · simpa using ht
      · have := hU.lt e
        simp only [Function.update_of_ne he]
        constructor <;> linarith
  simpa using (hW.mem_iff _).1 (h hx) d

/-- The value at a box that meets at most one of the marked hyperplanes. -/
theorem isInvertibleEdge_of_le
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    (hU : IsParallelBox i j lo hi U) (hW : IsParallelBox i j lo' hi' W) (hij : i ≤ j)
    (hj : j ≤ i + 1) (hj₂ : j ≤ 2) (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE h))))) := by
  obtain ⟨x, hx, hx'⟩ := exists_isStratifiedBasicNbhd_parallel hU.mem_iff hU.lt hij hj hj₂ hU.lo_gt
    hU.lo_lt hU.hi_gt hU.hi_lt
  obtain ⟨y, hy, hy'⟩ := exists_isStratifiedBasicNbhd_parallel hW.mem_iff hW.lt hij hj hj₂ hW.lo_gt
    hW.lo_lt hW.hi_gt hW.hi_lt
  exact hF.2.2.2.2 x y _ _ _ (hx'.trans hy'.symm) hx hy

/-! ### Boxes that meet both hyperplanes -/

/-- The hyperplanes at which boxes are cut. -/
def cutHyperplane (k : ℕ) (t : ℕ → ℝ) (i : ℕ) : Closeds (ULift.{0} (Fin (k + 1) → ℝ)) :=
  ⟨{x | x.down 0 = t i}, isClosed_eq (by fun_prop) continuous_const⟩

/-- The part of a box between two neighbouring cuts. -/
def part (lo hi : Fin (k + 1) → ℝ) (t : ℕ → ℝ) (K : CutSet) (e : Fin (K.1.card - 1 + 2)) :
    Opens (ULift.{0} (Fin (k + 1) → ℝ)) :=
  openBox (Function.update lo 0 (cutEnds (lo 0) (hi 0) t K e.castSucc))
    (Function.update hi 0 (cutEnds (lo 0) (hi 0) t K e.succ))

variable {t : ℕ → ℝ} {K : CutSet} {e : Fin (K.1.card - 1 + 2)}

/-- A point lies between two neighbouring cuts if its first coordinate does and the others lie in
the sides of the box. -/
theorem mem_part_iff {x : ULift.{0} (Fin (k + 1) → ℝ)} : x ∈ part lo hi t K e ↔
    (cutEnds (lo 0) (hi 0) t K e.castSucc < x.down 0 ∧
      x.down 0 < cutEnds (lo 0) (hi 0) t K e.succ) ∧
        ∀ d ≠ 0, lo d < x.down d ∧ x.down d < hi d := by
  refine ⟨fun h => ⟨by simpa using h 0, fun d hd => by simpa [hd] using h d⟩, fun h d => ?_⟩
  rcases eq_or_ne d 0 with rfl | hd
  · simpa using h.1
  · simpa [hd] using h.2 d hd

/-- The cuts of a box that meets both hyperplanes. -/
theorem isCut (hU : IsParallelBox 0 2 lo hi U)
    (ht : ∀ a b : ℝ, a < 0 → 1 < b → IsCut a b t) : IsCut (lo 0) (hi 0) t :=
  ht _ _ (by simpa using hU.lo_lt) (by linarith [hU.hi_gt, (Nat.cast_two : ((2 : ℕ) : ℝ) = 2)])

/-- A box without the cuts is the union of its parts between them. -/
theorem mem_sliceCut_iff (hU : IsParallelBox 0 2 lo hi U) (ht : IsCut (lo 0) (hi 0) t) (K : CutSet)
    (x : ULift.{0} (Fin (k + 1) → ℝ)) :
    x ∈ sliceCut U (cutHyperplane k t) K ↔ ∃ e, x ∈ part lo hi t K e := by
  constructor
  · rintro ⟨hx, hx'⟩
    have hx := (hU.mem_iff x).1 hx
    obtain ⟨c, hc⟩ := exists_mem_part ht K (y := x.down 0) ⟨hx 0, by
      rintro ⟨i, hi, h⟩
      exact hx' (Set.mem_iUnion₂.2 ⟨i, hi, h.symm⟩)⟩
    exact ⟨c 0, mem_part_iff.2 ⟨hc, fun d _ => hx d⟩⟩
  · rintro ⟨e, he⟩
    have he := mem_part_iff.1 he
    obtain ⟨hx, hx'⟩ := part_le_cutOpen ht K (toCell e) he.1
    refine ⟨(hU.mem_iff x).2 fun d => ?_, fun h => ?_⟩
    · rcases eq_or_ne d 0 with rfl | hd
      exacts [hx, he.2 d hd]
    · obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 h
      exact hx' ⟨i, hi, h.symm⟩

/-- The parts between the cuts are boxes that meet at most one of the hyperplanes. -/
theorem isParallelBox_part (hU : IsParallelBox 0 2 lo hi U) (ht : IsCut (lo 0) (hi 0) t)
    (K : CutSet) (e : Fin (K.1.card - 1 + 2)) :
    IsParallelBox (DeltaN.barCellFun (K.1.card - 1) e.castSucc)
      (DeltaN.barCellFun (K.1.card - 1) e.succ)
      (Function.update lo 0 (cutEnds (lo 0) (hi 0) t K e.castSucc))
      (Function.update hi 0 (cutEnds (lo 0) (hi 0) t K e.succ)) (part lo hi t K e) := by
  have h := cutEnds_mem ht (by simpa using hU.lo_gt) (by simpa using hU.hi_lt) K
  refine ⟨fun _ => Iff.rfl, fun d => ?_, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne d 0 with rfl | hd
    · simpa using (ht.isEnds K).strictMono (Fin.castSucc_lt_succ (i := e))
    · simpa [hd] using hU.lt d
  · simpa using (h e.castSucc).1
  · simpa using (h e.castSucc).2
  · simpa using (h e.succ).1
  · simpa using (h e.succ).2

/-- The value at a box that meets both marked hyperplanes. -/
theorem isInvertibleEdge_whole
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    (hU : IsParallelBox 0 2 lo hi U) (hW : IsParallelBox 0 2 lo' hi' W) (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE h))))) := by
  obtain ⟨t, ht⟩ := exists_isCut
  have ht₁ := hU.isCut ht
  have ht₂ := hW.isCut ht
  have hb := hU.le_and_le hW h
  refine isInvertibleEdge_of_sliceCut hF h (Z := cutHyperplane k t) (fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hij (ht₁.strictMono.injective (hx.symm.trans hx')))
      fun K => ?_
  have hle (e) : part lo hi t K e ≤ part lo' hi' t K e := fun x hx => by
    have hx := mem_part_iff.1 hx
    exact mem_part_iff.2 ⟨⟨(cutEnds_castSucc_le (hb 0).1 K e).trans_lt hx.1.1,
      hx.1.2.trans_le (cutEnds_succ_le (hb 0).2 K e)⟩, fun d hd =>
        ⟨(hb d).1.trans_lt (hx.2 d hd).1, (hx.2 d hd).2.trans_le (hb d).2⟩⟩
  refine isInvertibleEdge_of_iUnion ⟨hF.2.1, hF.2.2.1, hF.2.2.2.1⟩ hle ?_ _
    (hU.mem_sliceCut_iff ht₁ K) (hW.mem_sliceCut_iff ht₂ K) fun e =>
      (hU.isParallelBox_part ht₁ K e).isInvertibleEdge_of_le hF (hW.isParallelBox_part ht₂ K e)
        ((DeltaN.barCellFun _).monotone (Fin.castSucc_le_succ e))
          (DeltaN.isCellularMap_barCell ⦋K.1.card - 1⦌ e) (Fin.is_le _) (hle e)
  have key {e e' : Fin (K.1.card - 1 + 2)} (he : e < e') :
      Disjoint (part lo' hi' t K e : Set (ULift.{0} (Fin (k + 1) → ℝ))) (part lo' hi' t K e') :=
    Set.disjoint_left.2 fun x hx hx' =>
      (((mem_part_iff.1 hx').1.1.trans (mem_part_iff.1 hx).1.2).trans_le
        ((ht₂.isEnds K).strictMono.monotone (show e.succ ≤ e'.castSucc from he))).false
  exact fun e e' he => he.lt_or_gt.elim key fun he => (key he).symm

/-- **The value at an open box** does not change when the box gets larger but meets the same marked
hyperplanes. -/
theorem isInvertibleEdge
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    (hU : IsParallelBox i j lo hi U) (hW : IsParallelBox i j lo' hi' W) (hij : i ≤ j) (hj : j ≤ 2)
    (h : U ≤ W) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE h))))) := by
  by_cases hj' : j ≤ i + 1
  · exact hU.isInvertibleEdge_of_le hF hW hij hj' hj h
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 2 := by omega
    exact hU.isInvertibleEdge_whole hF hW h

end IsParallelBox

/-- The box of a cell has its ends where the morphism of the grid sends the ends of the cell. -/
theorem ParallelGrid.isParallelBox (g : ParallelGrid k) (i : Fin (DeltaN.numCells g.shape)) :
    IsParallelBox ((g.over.hom 0).toOrderHom ((DeltaN.cellEquiv g.shape).symm i 0).castSucc)
      ((g.over.hom 0).toOrderHom ((DeltaN.cellEquiv g.shape).symm i 0).succ) (g.cellLo i)
        (g.cellHi i) ((Grid.toFam.obj g).mem i) := by
  have h := g.2.1 0 ((DeltaN.cellEquiv g.shape).symm i 0)
  exact ⟨fun _ => Iff.rfl, g.cellLo_lt_cellHi i, h.1, h.2.1.trans_eq (if_pos rfl), h.2.2.1,
    h.2.2.2.1.trans_eq (if_pos rfl)⟩

/-- **A factorization algebra that is constructible for the two hyperplanes inverts the morphisms of
grids that enlarge the boxes.** -/
theorem ParallelGrid.isInvertibleEdge_toFam
    (hF : IsConstructibleFactorizationAlgebra (k + 2) (parallelStrata k) C F)
    {g g' : ParallelGrid k} (f : g ⟶ g') (hf : Grid.Enlarges f) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ (Grid.toFam.map f)))) := by
  have hg := g.isParallelBox
  have hg' := g'.isParallelBox
  obtain ⟨⟨X, U⟩, hU⟩ := g
  obtain ⟨⟨Y, U'⟩, hU'⟩ := g'
  obtain ⟨h, hf⟩ := hf
  obtain rfl : Y = X := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 Y := hf
  exact isInvertibleEdge_app_of_members hF.2.1 _ (Equiv.refl _)
    (fun a => congrFun ((DeltaN.cut (k + 1)).map_id (op Y.left)) a) fun a =>
      (hg a).isInvertibleEdge hF (hg' a) ((Y.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ _))
        (Fin.is_le _) _

end FactorizationHomology
