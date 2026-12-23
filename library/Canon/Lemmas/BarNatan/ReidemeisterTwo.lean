import Canon.Lemmas.BarNatan.CircleCube
import Canon.Lemmas.BarNatan.CurveTable
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.ReidemeisterOne

/-!
# Invariance of the Khovanov bracket under the second Reidemeister move, locally

The formal complex of two strands of which one passes over the other and back is homotopy
equivalent to the formal complex of two parallel strands (Bar-Natan, *Khovanov's homology for
tangles and cobordisms*, Section 4.3, Figure 6), for all directions of the strands
(`BarNatan.nonempty_homotopyEquiv_bracket_bigon`).

The cube of the bigon is a square.  Its smoothing `01` is that of the parallel strands, its
smoothing `10` has a loop, and the smoothings `00` and `11` are the other pair of arcs.  Tables
describe the curves of the four smoothings (`BarNatan.IsCurveTable`), and show that the cube has one
circle (`BarNatan.bigonCube_hasCircle`).  The homotopy equivalence (`BarNatan.bigonRetract`) follows
from the identities that hold for every circle.
-/

open CategoryTheory

namespace BarNatan

/-- **The data of the second Reidemeister move from a circle.**  In a commutative square, let `δ` be
a retraction of the edge from `00` to `10` and `β` a section of the edge from `10` to `11`, such
that `β ≫ δ = 0` and that they satisfy the relation behind the circle at `10`.  Then the square
retracts onto its vertex `01`. -/
def CubeRetractTwo.ofCircle {C : Type*} [Category C] [Preadditive C] {X : (Fin 2 → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} {W : C} (i : W ≅ X ![false, true])
    (δ : X ![true, false] ⟶ X ![false, false]) (β : X ![true, true] ⟶ X ![true, false])
    (hc : e ![false, false] ![false, true] ≫ e ![false, true] ![true, true] =
      e ![false, false] ![true, false] ≫ e ![true, false] ![true, true])
    (h₁ : e ![false, false] ![true, false] ≫ δ = 𝟙 _)
    (h₂ : β ≫ e ![true, false] ![true, true] = 𝟙 _) (h₃ : β ≫ δ = 0)
    (h₄ : (𝟙 _ - δ ≫ e ![false, false] ![true, false]) ≫
      (𝟙 _ - e ![true, false] ![true, true] ≫ β) = 0) : CubeRetractTwo e W where
  F₀₁ := i.hom
  F₁₀ := i.hom ≫ e ![false, true] ![true, true] ≫ β
  G₀₁ := i.inv
  G₁₀ := -δ ≫ e ![false, false] ![false, true] ≫ i.inv
  k₀₁ := 0
  k₁₀ := δ
  l₀₁ := 0
  l₁₀ := -β
  F_comp_edge := by simp [h₂]
  edge_comp_G := by rw [Preadditive.comp_neg, reassoc_of% h₁, add_neg_cancel]
  F_comp_G := by simp [reassoc_of% h₃]
  edge_comp_k := by simp [h₁]
  id₀₁ := by simp
  zero₀₁ := by simp
  zero₁₀ := by simp
  id₁₀ := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      Category.assoc] at h₄
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% hc]
    rw [← sub_eq_zero, ← neg_eq_zero, ← h₄]
    abel
  l_comp_edge := by simp [h₂]

open TangleDiagram

/-- The cobordisms along the edges of the cube of a tangle diagram are saddles. -/
theorem TangleDiagram.hasSaddles {k : ℕ} (T : TangleDiagram k) :
    (CobCube.mk (n := T.numCrossings) T.smoothing T.cubeCob).HasSaddles :=
  ⟨fun s s' _ => (Finset.sum_eq_zero fun _ _ => rfl :
      ∑ c, (crossingCob (T.oddOver c) (s c) (s' c)).closed = 0), fun s s' h => by
    refine (T.degree_cubeCob_of_isCubeEdge h).trans ?_
    rw [h.2]
    push_cast
    ring⟩

/-- The marked points of the bigon at the other ends of its arcs. -/
def bigonDarts : List ℕ := [4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3]

/-- The arcs of the bigon, in numbers. -/
theorem val_bigon_pair (x : ArcEnd (Fin 2) (fun _ => 4) 4) :
    (pointEquiv 4 2 (bigon.arcs.pair x) : ℕ) = tableEntry bigonDarts (pointEquiv 4 2 x) := by
  revert x
  decide +kernel

/-- The curves of the smoothing `00` of the bigon. -/
theorem bigonTable_00 :
    IsCurveTable (tableEntry bigonDarts) ![false, true] ![false, false] ![1, 0, 3, 2]
      (tableEntry [0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2])
      (tableEntry [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The curves of the smoothing `01` of the bigon. -/
theorem bigonTable_01 :
    IsCurveTable (tableEntry bigonDarts) ![false, true] ![false, true] ![3, 2, 1, 0]
      (tableEntry [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0])
      (tableEntry [0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The curves of the smoothing `10` of the bigon. -/
theorem bigonTable_10 :
    IsCurveTable (tableEntry bigonDarts) ![false, true] ![true, false] ![1, 0, 3, 2]
      (tableEntry [0, 0, 2, 2, 0, 0, 4, 4, 4, 4, 2, 2])
      (tableEntry [0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 1, 1]) 6 := by
  constructor <;> decide +kernel

/-- The curves of the smoothing `11` of the bigon. -/
theorem bigonTable_11 :
    IsCurveTable (tableEntry bigonDarts) ![false, true] ![true, true] ![1, 0, 3, 2]
      (tableEntry [0, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2])
      (tableEntry [0, 0, 0, 0, 1, 1, 3, 3, 2, 2, 1, 1]) 0 := by
  constructor <;> decide +kernel

/-- The arcs of the smoothing `00` of the bigon. -/
theorem bigon_pair_00 : ∀ q, (bigon.smoothing ![false, false]).pair q = ![1, 0, 3, 2] q :=
  bigonTable_00.smoothing_pair val_bigon_pair bigon.planar

/-- The arcs of the smoothing `01` of the bigon. -/
theorem bigon_pair_01 : ∀ q, (bigon.smoothing ![false, true]).pair q = ![3, 2, 1, 0] q :=
  bigonTable_01.smoothing_pair val_bigon_pair bigon.planar

/-- The arcs of the smoothing `10` of the bigon. -/
theorem bigon_pair_10 : ∀ q, (bigon.smoothing ![true, false]).pair q = ![1, 0, 3, 2] q :=
  bigonTable_10.smoothing_pair val_bigon_pair bigon.planar

/-- The arcs of the smoothing `11` of the bigon. -/
theorem bigon_pair_11 : ∀ q, (bigon.smoothing ![true, true]).pair q = ![1, 0, 3, 2] q :=
  bigonTable_11.smoothing_pair val_bigon_pair bigon.planar

/-- The smoothings of the bigon other than `10` have no loops. -/
theorem isEmpty_loop_bigon (s : Fin 2 → Bool) (hs : s ≠ ![true, false]) :
    IsEmpty (bigon.smoothing s).Loop := by
  obtain rfl | rfl | rfl : s = ![false, false] ∨ s = ![false, true] ∨ s = ![true, true] := by
    decide +revert
  all_goals refine Fintype.card_eq_zero_iff.1 ?_
  · exact bigonTable_00.card_loop_eq_zero val_bigon_pair rfl (by decide)
  · exact bigonTable_01.card_loop_eq_zero val_bigon_pair rfl (by decide)
  · exact bigonTable_11.card_loop_eq_zero val_bigon_pair rfl (by decide)

/-- The edge of the cube of the bigon from `00` to `10` joins the loop to the arc through the end
`0`. -/
theorem bigon_rel_into (l : (bigon.smoothing ![true, false]).Loop) :
    (bigon.cubeCob ![false, false] ![true, false]).rel.r (Sum.inr (Sum.inr l)) (Sum.inl 0) :=
  bigonTable_10.map_rel_top (c := 0) (p := 2) (p' := 0) val_bigon_pair (by decide) rfl (by decide)
    (by decide) l

/-- The edge of the cube of the bigon from `10` to `11` joins the loop to the arc through the end
`2`. -/
theorem bigon_rel_out (l : (bigon.smoothing ![true, false]).Loop) :
    (bigon.cubeCob ![true, false] ![true, true]).rel.r (Sum.inr (Sum.inl l)) (Sum.inl 2) :=
  bigonTable_10.map_rel_bot (c := 1) (p := 0) (p' := 2) val_bigon_pair (by decide) rfl (by decide)
    (by decide) l

/-- The cube of the bigon. -/
abbrev bigonCube : CobCube 4 2 := ⟨bigon.smoothing, bigon.cubeCob⟩

/-- **The cube of the bigon has one circle**, at the vertex `10`. -/
theorem bigonCube_hasCircle :
    bigonCube.HasCircle ![false, false] ![true, false] ![true, true] 2 0 where
  toHasSaddles := bigon.hasSaddles
  edge_bot := by decide
  edge_top := by decide
  isEmpty := isEmpty_loop_bigon
  card_loop := bigonTable_10.card_loop_eq_one (c := 0) (p := 2) val_bigon_pair (by decide) rfl
  pair_bot q := (bigon_pair_00 q).trans (bigon_pair_10 q).symm
  pair_top q := (bigon_pair_11 q).trans (bigon_pair_10 q).symm
  joined_bot := bigon_rel_into
  joined_top := bigon_rel_out
  ne_arc := by
    rw [bigon_pair_10]
    decide
  joined_into s hs l := by
    obtain rfl : s = ![false, false] := by decide +revert
    exact ⟨0, bigon_rel_into l⟩
  joined_out s hs l := by
    obtain rfl : s = ![true, true] := by decide +revert
    exact ⟨2, bigon_rel_out l⟩

/-- The arcs of the parallel strands. -/
theorem parallel_pair : ∀ q, (parallel.smoothing ![]).pair q = ![3, 2, 1, 0] q := by
  decide +kernel

/-- The smoothing of the parallel strands has no loops. -/
instance isEmpty_loop_parallel (s : Fin 0 → Bool) : IsEmpty (parallel.smoothing s).Loop := by
  obtain rfl : s = ![] := Subsingleton.elim _ _
  exact Fintype.card_eq_zero_iff.1 (by decide +kernel)

/-- The product cobordisms between the parallel strands and the smoothing `01` of the bigon. -/
noncomputable def parallelIso :
    Cob3l.of (parallel.smoothing ![]) ≅ Cob3l.of (bigon.smoothing ![false, true]) :=
  have := isEmpty_loop_bigon ![false, true] (by decide)
  have h : ∀ q, (parallel.smoothing ![]).pair q = (bigon.smoothing ![false, true]).pair q :=
    fun q => (parallel_pair q).trans (bigon_pair_01 q).symm
  ⟨Cob3l.homMk (Cobordism.disks _ _), Cob3l.homMk (Cobordism.disks _ _), by
    rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch, (CobCube.disks_compSearch_disks h).2,
      Cob3l.homMk_id], by
    rw [Cob3l.homMk_comp, Cobordism.comp_eq_compSearch,
      (CobCube.disks_compSearch_disks fun q => (h q).symm).2, Cob3l.homMk_id]⟩

/-- The square of the bigon commutes: the diagram lies in the disk. -/
theorem bigon_cubeCob_comp (s : Fin 2 → Bool) :
    (bigon.cubeCob ![false, false] s).comp (bigon.cubeCob s ![true, true]) =
      bigon.cubeCob ![false, false] ![true, true] :=
  bigon.cubeCob_comp_of_chain _ _ _ ((by decide : ∀ (s : Fin 2 → Bool) (c : Fin 2),
    s c = ![false, false] c ∨ s c = ![true, true] c) s)

/-- The cube of the bigon is commutative. -/
theorem isCommCube_bigon : IsCommCube bigon.cubeEdgeMap := by
  obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard bigon.planar fun _ => ⟨2, rfl⟩
  exact bigon.isCommCube_cubeEdgeMap ht bigon.hasComposedArcs

/-- **The data of invariance under the second Reidemeister move for the bigon.** -/
noncomputable def bigonRetract :
    CubeRetractTwo (X := fun s => Cob3l.of (bigon.smoothing s)) bigon.cubeEdgeMap
      (Cob3l.of (parallel.smoothing ![])) :=
  have h := bigonCube_hasCircle.sideCheck.2.2.hom
  .ofCircle parallelIso _ _ (by
    unfold cubeEdgeMap
    rw [Cob3l.homMk_comp, Cob3l.homMk_comp, bigon_cubeCob_comp, bigon_cubeCob_comp])
    h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The cobordism along the edge of the cube of the bigon from the smoothing `00` to the
smoothing `01`, by labels: a saddle between the two arcs. -/
def bigonA01 : Cobordism (bigon.smoothing ![false, false]) (bigon.smoothing ![false, true]) :=
  .ofLabel (portLabel ![0, 0, 0, 0] 0 0) (portLabel_inl_pair _ _ bigon_pair_00 _ _ _ (by decide))
    (portLabel_inl_pair _ _ bigon_pair_01 _ _ _ (by decide))

/-- The cobordism along the edge of the cube of the bigon from the smoothing `00` to the
smoothing `10`, by labels: a saddle that splits the loop off the arc between the ends `0` and
`1`. -/
def bigonA10 : Cobordism (bigon.smoothing ![false, false]) (bigon.smoothing ![true, false]) :=
  .ofLabel (portLabel ![0, 0, 1, 1] 0 0) (portLabel_inl_pair _ _ bigon_pair_00 _ _ _ (by decide))
    (portLabel_inl_pair _ _ bigon_pair_10 _ _ _ (by decide))

/-- The cobordism along the edge of the cube of the bigon from the smoothing `01` to the
smoothing `11`, by labels: a saddle between the two arcs. -/
def bigonD01 : Cobordism (bigon.smoothing ![false, true]) (bigon.smoothing ![true, true]) :=
  .ofLabel (portLabel ![0, 0, 0, 0] 0 0) (portLabel_inl_pair _ _ bigon_pair_01 _ _ _ (by decide))
    (portLabel_inl_pair _ _ bigon_pair_11 _ _ _ (by decide))

/-- The cobordism along the edge of the cube of the bigon from the smoothing `10` to the
smoothing `11`, by labels: a saddle that merges the loop into the arc between the ends `2` and
`3`. -/
def bigonD10 : Cobordism (bigon.smoothing ![true, false]) (bigon.smoothing ![true, true]) :=
  .ofLabel (portLabel ![0, 0, 1, 1] 1 0) (portLabel_inl_pair _ _ bigon_pair_10 _ _ _ (by decide))
    (portLabel_inl_pair _ _ bigon_pair_11 _ _ _ (by decide))

/-- The cobordism of the bigon along the edge from `00` to `01`. -/
theorem bigonA01_cubeCob : bigon.cubeCob ![false, false] ![false, true] = bigonA01 := by
  have := isEmpty_loop_bigon ![false, false] (by decide)
  have := isEmpty_loop_bigon ![false, true] (by decide)
  exact Cobordism.eq_ofLabel_of_degree _
    (bigonCube_hasCircle.closed ![false, false] ![false, true] (by decide))
    (bigonCube_hasCircle.degree ![false, false] ![false, true] (by decide)) (by simp) _ _ _
    (by decide)

/-- The cobordism of the bigon along the edge from `00` to `10`. -/
theorem bigonA10_cubeCob : bigon.cubeCob ![false, false] ![true, false] = bigonA10 := by
  have := isEmpty_loop_bigon ![false, false] (by decide)
  obtain ⟨l, -⟩ := Fintype.card_eq_one_iff.1 bigonCube_hasCircle.card_loop
  exact Cobordism.eq_ofLabel_of_rel _
    (bigonCube_hasCircle.closed ![false, false] ![true, false] (by decide))
    (bigonCube_hasCircle.degree ![false, false] ![true, false] (by decide))
    (congrArg₂ (· + ·) Fintype.card_eq_zero bigonCube_hasCircle.card_loop) _ _ _
    (by decide) (bigon_rel_into l) rfl

/-- The cobordism of the bigon along the edge from `01` to `11`. -/
theorem bigonD01_cubeCob : bigon.cubeCob ![false, true] ![true, true] = bigonD01 := by
  have := isEmpty_loop_bigon ![false, true] (by decide)
  have := isEmpty_loop_bigon ![true, true] (by decide)
  exact Cobordism.eq_ofLabel_of_degree _
    (bigonCube_hasCircle.closed ![false, true] ![true, true] (by decide))
    (bigonCube_hasCircle.degree ![false, true] ![true, true] (by decide)) (by simp) _ _ _
    (by decide)

/-- The cobordism of the bigon along the edge from `10` to `11`. -/
theorem bigonD10_cubeCob : bigon.cubeCob ![true, false] ![true, true] = bigonD10 := by
  have := isEmpty_loop_bigon ![true, true] (by decide)
  obtain ⟨l, -⟩ := Fintype.card_eq_one_iff.1 bigonCube_hasCircle.card_loop
  exact Cobordism.eq_ofLabel_of_rel _
    (bigonCube_hasCircle.closed ![true, false] ![true, true] (by decide))
    (bigonCube_hasCircle.degree ![true, false] ![true, true] (by decide))
    (congrArg₂ (· + ·) bigonCube_hasCircle.card_loop Fintype.card_eq_zero) _ _ _
    (by decide) (bigon_rel_out l) rfl

/-- The square of the bigon commutes, with its edges given by labels: both composites are the
cobordism between the smoothings `00` and `11`. -/
theorem bigon_comp : bigonA01.comp bigonD01 = bigonA10.comp bigonD10 ∧
    bigonA10.comp bigonD10 = bigon.cubeCob ![false, false] ![true, true] := by
  rw [← bigonA01_cubeCob, ← bigonA10_cubeCob, ← bigonD01_cubeCob, ← bigonD10_cubeCob,
    bigon_cubeCob_comp, bigon_cubeCob_comp]
  exact ⟨rfl, rfl⟩

/-- In the bigon, the darts `2` and `3` of the first crossing are joined to the darts `1` and `0`
of the second crossing. -/
theorem bigon_pair_darts :
    bigon.arcs.pair (Sum.inr ⟨(0 : Fin 2), 2⟩) = Sum.inr ⟨(1 : Fin 2), 1⟩ ∧
    bigon.arcs.pair (Sum.inr ⟨(0 : Fin 2), 3⟩) = Sum.inr ⟨(1 : Fin 2), 0⟩ := by
  decide +kernel

/-- A function on two points with opposite values `1` and `-1` takes the value `-1` exactly
once. -/
theorem card_filter_eq_neg_one_of_neg (f : Fin 2 → ℤ) (h : f 1 = -f 0)
    (h0 : f 0 = 1 ∨ f 0 = -1) : (Finset.univ.filter fun x => f x = -1).card = 1 := by
  rw [Finset.card_eq_one]
  rcases h0 with h0 | h0
  · refine ⟨1, ?_⟩
    ext x
    fin_cases x <;> simp [h, h0]
  · refine ⟨0, ?_⟩
    ext x
    fin_cases x <;> simp [h, h0]

/-- However the two strands of a bigon are directed, exactly one of its two crossings is
negative. -/
theorem OrientedTangleDiagram.numNegative_of_bigon {a b c d : Bool}
    (L : OrientedTangleDiagram [a, b, c, d]) (hL : L.toTangleDiagram = TangleDiagram.bigon) :
    L.numNegative = 1 := by
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  subst hL
  have e1 : st (Sum.inr ⟨(1 : Fin 2), 1⟩) = st (Sum.inr ⟨(0 : Fin 2), 0⟩) := by
    rw [← bigon_pair_darts.1, h1 (Sum.inr ⟨(0 : Fin 2), 2⟩)]
    exact (congrArg (!·) (h2 (0 : Fin 2) 0)).trans (Bool.not_not _)
  have e2 : st (Sum.inr ⟨(1 : Fin 2), 0⟩) = st (Sum.inr ⟨(0 : Fin 2), 1⟩) := by
    rw [← bigon_pair_darts.2, h1 (Sum.inr ⟨(0 : Fin 2), 3⟩)]
    exact (congrArg (!·) (h2 (0 : Fin 2) 1)).trans (Bool.not_not _)
  refine card_filter_eq_neg_one_of_neg
    (fun x => OrientedTangleDiagram.sign
      (⟨TangleDiagram.bigon, st, h1, h2, h3, lf, hlf⟩ : OrientedTangleDiagram [a, b, c, d]) x) ?_ ?_
  · change (if (st (Sum.inr ⟨(1 : Fin 2), 0⟩) == st (Sum.inr ⟨(1 : Fin 2), 1⟩)) != true
        then (1 : ℤ) else -1) =
      -(if (st (Sum.inr ⟨(0 : Fin 2), 0⟩) == st (Sum.inr ⟨(0 : Fin 2), 1⟩)) != false
        then (1 : ℤ) else -1)
    rw [e1, e2]
    cases st (Sum.inr ⟨(0 : Fin 2), 0⟩) <;> cases st (Sum.inr ⟨(0 : Fin 2), 1⟩) <;> rfl
  · change (if _ then (1 : ℤ) else -1) = 1 ∨ (if _ then (1 : ℤ) else -1) = -1
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Invariance under the second Reidemeister move, locally.**  The formal complex of two
oriented strands of which one passes over the other and back is homotopy equivalent to the formal
complex of the two strands apart, for all orders of the crossings and of the states. -/
theorem nonempty_homotopyEquiv_bracket_bigon {a b c d : Bool}
    (L L' : OrientedTangleDiagram [a, b, c, d]) (hL : L.toTangleDiagram = bigon)
    (hL' : L'.toTangleDiagram = parallel) (lo : LinearOrder L.Crossing)
    (so : LinearOrder L.State) (lo' : LinearOrder L'.Crossing) (so' : LinearOrder L'.State) :
    Nonempty (HomotopyEquiv (bracket L' lo' so').obj (bracket L lo so).obj) := by
  have hn := OrientedTangleDiagram.numNegative_of_bigon L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero L' (congrArg TangleDiagram.numCrossings hL')
  have hc : IsCommCube L.cubeEdgeMap := by
    rw [hL]
    exact isCommCube_bigon
  have hc' : IsCommCube L'.cubeEdgeMap :=
    TangleDiagram.isCommCube_cubeEdgeMap_of_numCrossings_le_one _
      ((congrArg TangleDiagram.numCrossings hL').le.trans zero_le_one)
  rw [bracket_obj_of_isCommCube L hc, bracket_obj_of_isCommCube L' hc', hn, hn']
  obtain ⟨T, st, h1, h2, h3⟩ := L
  obtain ⟨T', st', h1', h2', h3'⟩ := L'
  subst hL hL'
  rw [show ((1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 1 from rfl]
  obtain ⟨φ⟩ := nonempty_cubeComplex_iso bigon.cubeEdgeMap hc
    (inferInstance : LinearOrder (Fin 2)) lo so so (((0 : ℕ) : ℤ) + 1)
  exact ⟨(bigonRetract.homotopyEquiv (ι₀ := Fin 0)
    (X₀ := fun s => Cob3l.of (parallel.smoothing s)) (e₀ := parallel.cubeEdgeMap) hc' hc lo' so'
    ((0 : ℕ) : ℤ) so ![]).trans (HomotopyEquiv.ofIso φ)⟩

end BarNatan
