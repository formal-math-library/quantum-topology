import Canon.InfinityCat.LittleCubesAlgebras
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.PointedSetFamilies

/-!
# Monoids as algebras over the little cubes in sets

In sets with the cartesian product a commutative monoid is an algebra over `E_n` for every `n`:
the values in one cube are multiplied.  A monoid, commutative or not, is an algebra over `E_1`:
the values in one interval are multiplied from left to right, in the order of the intervals,
which does not change along a path.  The pointed sets themselves, as families of types, lie over
pointed finite sets and form no algebra over `E_0`.

## Main definitions and results

* `InfinityCat.TypeProd.commMonoidFunctor`, `InfinityCat.TypeProd.isOperadMap_commMonoid`: the
  algebra of a commutative monoid.
* `InfinityCat.TypeProd.monoidFunctor`, `InfinityCat.TypeProd.monoidAlgebra`: the algebra of a
  monoid over the little intervals.
* `InfinityCat.LittleCubesOperad.zeroIso`: `E_0` is the part of `N(Fin_*)` of the maps with at
  most one preimage at each point.
* `InfinityCat.TypeFam.not_isOperadMap_pointedSet`: a map over `N(Fin_*)` that is no algebra.
-/

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.TypeProd

/-! ### Commutative monoids -/

section Comm

variable (M : Type) [CommMonoid M]

/-- The product of the values over a fibre of a pointed map. -/
def fibreProd {m k : ℕ} (α : Fin m → Option (Fin k)) (j : Fin k)
    (x : ∀ i, α i = some j → M) : M :=
  ∏ i, if h : α i = some j then x i h else 1

/-- A commutative monoid as a functor from pointed finite sets: a pointed map multiplies over
its fibres. -/
def commMonoidFunctor : FinPtd.{1} ⥤ TypeProd where
  obj a := ⟨a.card, fun _ => M⟩
  map f := ⟨f, fibreProd M f⟩
  map_id a := hom_ext rfl fun j x => by
    refine (Finset.prod_eq_single j (fun i _ hne => dif_neg fun h => hne ?_)
      fun h => absurd (Finset.mem_univ j) h).trans (dif_pos rfl)
    exact Option.some.inj h
  map_comp {a b c} f g := hom_ext rfl fun k x => by
    change fibreProd M _ k _ = fibreProd M g k fun j hj => fibreProd M f j _
    simp only [fibreProd]
    refine Eq.trans ?_ (Eq.symm (Finset.prod_congr rfl (g := fun j => ∏ i,
      if h : f i = some j ∧ g j = some k then x i (by
        change (f i).bind g = some k
        rw [h.1]
        exact h.2) else 1) fun j _ => ?_))
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : (f i).bind g = some k
      · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 h
        refine (dif_pos h).trans (Eq.symm ((Finset.prod_eq_single j (fun j' _ hne => dif_neg
          fun h' => hne (Option.some.inj (h'.1.symm.trans hj))) fun h' =>
            absurd (Finset.mem_univ j) h').trans (dif_pos ⟨hj, hjk⟩)))
      · refine (dif_neg h).trans (Eq.symm (Finset.prod_eq_one fun j _ => dif_neg ?_))
        rintro ⟨hj, hjk⟩
        exact h (by rw [hj]; exact hjk)
    · by_cases hj : g j = some k
      · rw [dif_pos hj]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : f i = some j
        · rw [dif_pos hi, dif_pos ⟨hi, hj⟩]
        · rw [dif_neg hi, dif_neg fun h => hi h.1]
      · rw [dif_neg hj]
        exact (Finset.prod_eq_one fun i _ => dif_neg fun h => hj h.2).symm

/-- A commutative monoid is an algebra over `E_n`. -/
theorem isOperadMap_commMonoid (n : ℕ) :
    IsOperadMap (LittleCubesOperad.liftProj.{1} n) proj
      (LittleCubesOperad.liftProj.{1} n ≫ nerveMap (commMonoidFunctor M)) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨a, b, α, hα⟩ := ComposableArrows.mk₁_surjective
    ((LittleCubesOperad.liftProj.{1} n).app _ e)
  have hu : FinPtd.IsInert α := by
    have := he.1
    rw [hα] at this
    exact this
  change IsCoCartesianEdge proj
    ((nerveMap (commMonoidFunctor M)).app _ ((LittleCubesOperad.liftProj.{1} n).app _ e))
  rw [hα, nerveMap_app_mk₁]
  refine (isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin b.card) => ?_
  obtain ⟨i, hi, hu'⟩ := hu j
  have key : ∀ x : ∀ i', α i' = some j → M, fibreProd M α j x = x i hi := fun x =>
    (Finset.prod_eq_single i (fun i' _ hne => dif_neg fun h => hne (hu' i' h))
      fun h => absurd (Finset.mem_univ i) h).trans (dif_pos hi)
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ⟨fun _ _ => a, key _⟩⟩
  obtain rfl := hu' i' hi'
  exact (key x).symm.trans (hxy.trans (key y))

end Comm

/-! ### Monoids and the little intervals -/

section Intervals

variable {m l k : ℕ}

/-- The centre of the interval in which a slot embeds, and `2` for the base point. -/
def centre : CubeFam.Slot 1 k → ℝ :=
  Sum.elim (fun _ => 2) fun s => s.2.shift 0

/-- The centre depends continuously on the slot. -/
theorem continuous_centre : Continuous (centre : CubeFam.Slot 1 k → ℝ) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ =>
    (continuous_apply 0).comp RectEmb.continuous_shift⟩

/-- A cube over an index embeds in the cube of that index. -/
theorem exists_of_index_eq_some {f : CubeFam.Hom 1 m k} {i : Fin m} {j : Fin k}
    (h : f.index i = some j) :
    ∃ c, f.1 i = Sum.inr ⟨j, c⟩ ∧ centre (f.1 i) = c.shift 0 := by
  unfold CubeFam.Hom.index at h
  rcases hf : f.1 i with u | ⟨j', c⟩
  · rw [hf] at h
    exact absurd h (by simp [CubeFam.Slot.index])
  · rw [hf] at h
    obtain rfl : j' = j := Option.some.inj h
    exact ⟨c, rfl, rfl⟩

/-- Two intervals in one have different centres. -/
theorem centre_ne (f : CubeFam.Hom 1 m k) {i i' : Fin m} {j : Fin k}
    (h : f.index i = some j) (h' : f.index i' = some j) (hne : i ≠ i') :
    centre (f.1 i) ≠ centre (f.1 i') := by
  obtain ⟨c, hc, e⟩ := exists_of_index_eq_some h
  obtain ⟨c', hc', e'⟩ := exists_of_index_eq_some h'
  rw [e, e']
  exact fun hh => RectEmb.shift_ne_of_disjoint (f.2 i i' j c c' hne hc hc')
    (funext fun a => by rw [Subsingleton.elim a 0, hh])

/-- The intervals over an index, from left to right. -/
def fibreList (f : CubeFam.Hom 1 m k) (j : Fin k) : List (Fin m) :=
  ((List.finRange m).filter fun i => decide (f.index i = some j)).mergeSort
    fun i i' => decide (centre (f.1 i) ≤ centre (f.1 i'))

theorem mem_fibreList {f : CubeFam.Hom 1 m k} {j : Fin k} {i : Fin m} :
    i ∈ fibreList f j ↔ f.index i = some j := by
  simp [fibreList]

/-- The list of the intervals over an index increases strictly. -/
theorem pairwise_fibreList (f : CubeFam.Hom 1 m k) (j : Fin k) :
    (fibreList f j).Pairwise fun i i' => centre (f.1 i) < centre (f.1 i') := by
  have h : (fibreList f j).Pairwise fun i i' => centre (f.1 i) ≤ centre (f.1 i') :=
    (List.pairwise_mergeSort (le := fun i i' => decide (centre (f.1 i) ≤ centre (f.1 i')))
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b => by simpa using le_total (centre (f.1 a)) (centre (f.1 b))) _).imp
      fun h => of_decide_eq_true h
  have hn : (fibreList f j).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange m).filter _)
  refine ((List.pairwise_and_iff.2 ⟨h, hn⟩).imp_of_mem ?_)
  intro a b ha hb hab
  exact lt_of_le_of_ne hab.1 (centre_ne f (mem_fibreList.1 ha) (mem_fibreList.1 hb) hab.2)

/-- A strictly increasing list of all intervals over an index is the list of these intervals. -/
theorem fibreList_eq (f : CubeFam.Hom 1 m k) (j : Fin k) (L : List (Fin m))
    (hmem : ∀ i, i ∈ L ↔ f.index i = some j)
    (hL : L.Pairwise fun i i' => centre (f.1 i) < centre (f.1 i')) : fibreList f j = L := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba (lt_asymm hab))
    (pairwise_fibreList f j) hL ?_
  refine (List.perm_ext_iff_of_nodup ((pairwise_fibreList f j).imp fun h => ?_)
    (hL.imp fun h => ?_)).2 fun i => mem_fibreList.trans (hmem i).symm
  · exact fun e => h.ne (by rw [e])
  · exact fun e => h.ne (by rw [e])

variable (M : Type) [Monoid M]

/-- The product of values over an index, from left to right. -/
def orderedProd (f : CubeFam.Hom 1 m k) (j : Fin k) (x : ∀ i, f.index i = some j → M) : M :=
  ((fibreList f j).map fun i => if h : f.index i = some j then x i h else 1).prod

/-- The intervals of a composite over an index are those over the intervals over it. -/
theorem fibreList_comp (f : CubeFam.Hom 1 l m) (g : CubeFam.Hom 1 m k) (j : Fin k) :
    fibreList (f.comp g) j = (fibreList g j).flatMap (fibreList f) := by
  have hidx : ∀ i, (f.comp g).index i = (f.index i).bind g.index := fun i =>
    CubeFam.Slot.index_comp g.1 (f.1 i)
  refine fibreList_eq _ _ _ (fun i => ?_) ?_
  · rw [hidx, List.mem_flatMap, Option.bind_eq_some_iff]
    exact ⟨fun ⟨b, hb, hi⟩ => ⟨b, mem_fibreList.1 hi, mem_fibreList.1 hb⟩,
      fun ⟨b, hi, hb⟩ => ⟨b, mem_fibreList.2 hb, mem_fibreList.2 hi⟩⟩
  have hcomp : ∀ {i b} (hi : f.index i = some b) (hb : g.index b = some j),
      ∃ (c c' : RectEmb 1), centre (f.1 i) = c.shift 0 ∧ centre (g.1 b) = c'.shift 0 ∧
        centre ((f.comp g).1 i) = c'.scale 0 * c.shift 0 + c'.shift 0 ∧
        g.1 b = Sum.inr ⟨j, c'⟩ := by
    intro i b hi hb
    obtain ⟨c, hc, e⟩ := exists_of_index_eq_some hi
    obtain ⟨c', hc', e'⟩ := exists_of_index_eq_some hb
    refine ⟨c, c', e, e', ?_, hc'⟩
    change centre (CubeFam.Slot.comp g.1 (f.1 i)) = _
    rw [hc, CubeFam.Slot.comp_inr_inr g.1 b c hc']
    rfl
  refine List.pairwise_flatMap.2 ⟨fun b hb => ?_, (pairwise_fibreList g j).imp_of_mem ?_⟩
  · refine (pairwise_fibreList f b).imp_of_mem fun {i i'} hi hi' hii' => ?_
    obtain ⟨c, d, e, -, ec, hd⟩ := hcomp (mem_fibreList.1 hi) (mem_fibreList.1 hb)
    obtain ⟨c', d', e', -, ec', hd'⟩ := hcomp (mem_fibreList.1 hi') (mem_fibreList.1 hb)
    obtain rfl : d = d' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hd.symm.trans hd'))).2
    rw [e, e'] at hii'
    rw [ec, ec']
    gcongr
    exact d.scale_pos 0
  · intro b b' hb hb' hbb' i hi i' hi'
    obtain ⟨c, d, -, ed, ec, hd⟩ := hcomp (mem_fibreList.1 hi) (mem_fibreList.1 hb)
    obtain ⟨c', d', -, ed', ec', hd'⟩ := hcomp (mem_fibreList.1 hi') (mem_fibreList.1 hb')
    have hdisj := g.2 b b' j d d' (fun e => hbb'.ne (by rw [e])) hd hd'
    rw [RectEmb.image_eq, RectEmb.image_eq] at hdisj
    have hsep : d.shift 0 + d.scale 0 ≤ d'.shift 0 - d'.scale 0 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy1, hy2⟩ := exists_between (show max (d.shift 0 - d.scale 0)
          (d'.shift 0 - d'.scale 0) < min (d.shift 0 + d.scale 0) (d'.shift 0 + d'.scale 0) from by
        rw [ed, ed'] at hbb'
        have := d.scale_pos 0
        have := d'.scale_pos 0
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      simp only [max_lt_iff, lt_min_iff] at hy1 hy2
      rw [Set.disjoint_left] at hdisj
      refine hdisj (a := fun _ => y) ?_ ?_
      · intro a _
        rw [Subsingleton.elim a 0]
        exact ⟨hy1.1, hy2.1⟩
      · intro a _
        rw [Subsingleton.elim a 0]
        exact ⟨hy1.2, hy2.2⟩
    rw [ec, ec']
    have h1 : c.shift 0 < 1 := by linarith [(c.shift_bounds 0).2, c.scale_pos 0]
    have h2 : -1 < c'.shift 0 := by linarith [(c'.shift_bounds 0).1, c'.scale_pos 0]
    nlinarith [d.scale_pos 0, d'.scale_pos 0]

/-- The product from left to right over the identity is the one value. -/
theorem orderedProd_id {a : ℕ} (j : Fin a)
    (x : ∀ i, (CubeFam.Hom.id 1 a).index i = some j → M) :
    orderedProd M (CubeFam.Hom.id 1 a) j x = x j rfl := by
  have hmem : ∀ i, i ∈ [j] ↔ (CubeFam.Hom.id 1 a).index i = some j := fun i => by
    change i ∈ [j] ↔ some i = some j
    simp
  unfold orderedProd
  rw [fibreList_eq _ j [j] hmem (List.pairwise_singleton _ _), List.map_singleton,
    List.prod_singleton]
  exact dif_pos rfl

/-- The product from left to right over a composite is the product of the products. -/
theorem orderedProd_comp (f : CubeFam.Hom 1 l m) (g : CubeFam.Hom 1 m k) (j : Fin k)
    (x : ∀ i, (f.comp g).index i = some j → M) :
    orderedProd M (f.comp g) j x =
      orderedProd M g j fun b hb => orderedProd M f b fun i hi => x i
        ((CubeFam.Slot.index_comp g.1 (f.1 i)).trans (by
          change (f.index i).bind _ = _
          rw [hi]
          exact hb)) := by
  unfold orderedProd
  rw [fibreList_comp, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
  simp only [Function.comp_apply]
  rw [dif_pos (mem_fibreList.1 hb)]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  rw [dif_pos (mem_fibreList.1 hi)]
  exact dif_pos ((CubeFam.Slot.index_comp g.1 (f.1 i)).trans (by
    change (f.index i).bind _ = _
    rw [mem_fibreList.1 hi]
    exact mem_fibreList.1 hb))

/-- A monoid as a functor on the little intervals: an operation multiplies from left to right. -/
def monoidFunctor : CubeFam 1 ⥤ TypeProd where
  obj a := ⟨a, fun _ => M⟩
  map f := ⟨CubeFam.Hom.index f, orderedProd M f⟩
  map_id _ := hom_ext rfl fun j x => orderedProd_id M j x
  map_comp f g := hom_ext (funext fun i => CubeFam.Slot.index_comp g.1 (f.1 i))
    fun j x => orderedProd_comp M f g j x

/-- Operations with the same intervals over an index in the same order have the same product. -/
theorem orderedProd_congr {f g : CubeFam.Hom 1 m k} (j : Fin k)
    (hl : fibreList g j = fibreList f j) (x : ∀ i, f.index i = some j → M)
    (y : ∀ i, g.index i = some j → M) (hxy : ∀ i h h', x i h = y i h') :
    orderedProd M f j x = orderedProd M g j y := by
  unfold orderedProd
  rw [hl]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  rw [dif_pos (mem_fibreList.1 hi), dif_pos (mem_fibreList.1 (hl.symm ▸ hi))]
  exact hxy i _ _

/-- The operation from left to right is the same at the two ends of an edge of operations. -/
theorem monoidFunctor_map_eq_of_edge {a b : ℕ}
    (e : (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 a b))) _⦋1⦌) :
    (monoidFunctor M).map (X := a) (Y := b)
        (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 a b))).δ 1 e)) =
      (monoidFunctor M).map (X := a) (Y := b)
        (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 a b))).δ 0 e)) := by
  let E := (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 1 a b)))
  let p : CubeFam.Hom 1 a b := TopCat.toSSetObj₀Equiv (E.δ 1 e)
  let q : CubeFam.Hom 1 a b := TopCat.toSSetObj₀Equiv (E.δ 0 e)
  have hj : Joined p q := by
    refine (FactorizationHomology.exists_edge_toSSet_iff_joined
      (TopCat.of (CubeFam.Hom 1 a b)) p q).1 ⟨e, ?_, ?_⟩
    all_goals exact (Equiv.symm_apply_apply _ _).symm
  obtain ⟨γ⟩ := hj
  have hidx : ∀ t, (γ t).index = p.index := fun t => by
    have := ((CubeFam.isLocallyConstant_hom_index (k := 1) a b).comp_continuous
      γ.continuous).apply_eq_of_preconnectedSpace t 0
    simp only [Function.comp_apply, γ.source] at this
    exact this
  have hpq : q.index = p.index := by
    have := hidx 1
    rwa [γ.target] at this
  have hlist : ∀ j, fibreList q j = fibreList p j := by
    intro j
    refine fibreList_eq q j _ (fun i => by rw [mem_fibreList, hpq]) ?_
    refine (pairwise_fibreList p j).imp_of_mem fun {i i'} hi hi' hlt => ?_
    rw [mem_fibreList] at hi hi'
    let D : unitInterval → ℝ := fun t => centre ((γ t).1 i') - centre ((γ t).1 i)
    have hc : ∀ i : Fin a, Continuous fun f : CubeFam.Hom 1 a b => centre (f.1 i) := fun i =>
      continuous_centre.comp ((continuous_apply i).comp continuous_subtype_val)
    have hD : Continuous D := ((hc i').comp γ.continuous).sub ((hc i).comp γ.continuous)
    have hne : ∀ t, D t ≠ 0 := fun t h0 =>
      centre_ne (γ t) (j := j) (by rw [hidx t]; exact hi') (by rw [hidx t]; exact hi)
        (fun e => hlt.ne (by rw [e])) (sub_eq_zero.1 h0)
    by_contra hge
    rw [not_lt] at hge
    have h0 : 0 ≤ D 0 := by
      change 0 ≤ centre ((γ 0).1 i') - centre ((γ 0).1 i)
      rw [γ.source]
      linarith
    have h1 : D 1 ≤ 0 := by
      change centre ((γ 1).1 i') - centre ((γ 1).1 i) ≤ 0
      rw [γ.target]
      linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hD ⟨h1, h0⟩
    exact hne t ht
  change (monoidFunctor M).map (X := a) (Y := b) p = (monoidFunctor M).map (X := a) (Y := b) q
  exact hom_ext hpq.symm fun j x => orderedProd_congr M j (hlist j) _ _ fun _ _ _ => rfl

/-- The product from left to right does not change along a path of operations. -/
theorem isConstantOnEdges_monoidFunctor :
    CoherentNerve.IsConstantOnEdges (monoidFunctor M) := by
  intro a b e
  rw [CubeFam.homEquiv'_symm_eq, CubeFam.homEquiv'_symm_eq]
  exact monoidFunctor_map_eq_of_edge M (a := a) (b := b) e

/-- A monoid as a map from `E_1` to sets with the cartesian product. -/
def monoidAlgebra : LittleCubesOperad.lift.{1} 1 ⟶ nerve TypeProd where
  app d := ↾fun x => CoherentNerve.toNerveApp (isConstantOnEdges_monoidFunctor M) d.unop.len x.down
  naturality d d' g := by
    ext x
    exact CoherentNerve.toNerveApp_naturality (isConstantOnEdges_monoidFunctor M) g.unop x.down

/-- The value of the monoid algebra at the edge of an operation. -/
theorem monoidAlgebra_edge (f : CubeFam.Hom 1 m k) :
    (monoidAlgebra M).app (op ⦋1⦌) (ULift.up (LittleCubesOperad.edge f)) =
      ComposableArrows.mk₁ ((monoidFunctor M).map (X := m) (Y := k) f) :=
  (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_monoidFunctor M) 1
    (ComposableArrows.mk₁ (X₀ := (m : CubeFam 1)) (X₁ := (k : CubeFam 1)) f)).trans
    (CoherentNerve.mk₁_comp (C := CubeFam 1) (X := m) (Y := k) f (monoidFunctor M))

/-- A monoid is an algebra over `E_1`. -/
theorem isOperadMap_monoidAlgebra :
    IsOperadMap (LittleCubesOperad.liftProj.{1} 1) proj (monoidAlgebra M) := by
  have hover : monoidAlgebra M ≫ proj = LittleCubesOperad.liftProj.{1} 1 := by
    ext d x
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl
  refine ⟨hover, fun e he => ?_⟩
  have hpr : proj.app _ ((monoidAlgebra M).app _ e) =
      (LittleCubesOperad.liftProj.{1} 1).app _ e :=
    congrArg (fun F : LittleCubesOperad.lift.{1} 1 ⟶ NFin.{1} => F.app _ e) hover
  refine ⟨by rw [hpr]; exact he.1, ?_⟩
  obtain ⟨x⟩ := e
  obtain ⟨a, b, f, rfl⟩ := LittleCubesOperad.exists_eq_edge x
  have hin := he.1
  rw [← hpr, monoidAlgebra_edge] at hin
  change NFin.IsInertEdge ((nerveMap index).app _ _) at hin
  rw [nerveMap_app_mk₁] at hin
  have hu : ∀ j : Fin b, ∃! i, f.index i = some j := hin
  rw [monoidAlgebra_edge]
  refine (isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin b) => ?_
  obtain ⟨i, hi, hu'⟩ := hu j
  have hL : fibreList f j = [i] := by
    refine fibreList_eq f j [i] (fun i' => ?_) (List.pairwise_singleton _ _)
    exact ⟨fun h => by obtain rfl := List.mem_singleton.1 h; exact hi,
      fun h => List.mem_singleton.2 (hu' i' h)⟩
  have key : ∀ y : ∀ i', f.index i' = some j → M, orderedProd M f j y = y i hi := fun y => by
    rw [orderedProd, hL, List.map_singleton, List.prod_singleton, dif_pos hi]
  refine ⟨fun y z hyz => funext fun i' => funext fun hi' => ?_, fun a => ⟨fun _ _ => a, key _⟩⟩
  obtain rfl := hu' i' hi'
  exact (key y).symm.trans (hyz.trans (key z))

end Intervals

end InfinityCat.TypeProd

namespace InfinityCat.LittleCubesOperad

/-- The maps of pointed finite sets with at most one preimage at each point. -/
def atMostOne : MorphismProperty FinPtd.{1} :=
  fun _ b α => ∀ a a' (j : Fin b.card), α a = some j → α a' = some j → a = a'

/-- Every morphism of `E_0` has at most one preimage at each point. -/
theorem index_atMostOne {m k : ℕ} (f : CubeFam.Hom 0 m k) :
    atMostOne (show FinPtd.of.{1} m ⟶ FinPtd.of k from f.index) := by
  intro (a : Fin m) (a' : Fin m) (j : Fin k) h h'
  by_contra hne
  have key : ∀ a, f.index a = some j → ∃ c, f.1 a = Sum.inr ⟨j, c⟩ := fun a h => by
    unfold CubeFam.Hom.index at h
    rcases hf : f.1 a with u | ⟨j', c⟩
    · rw [hf] at h
      exact absurd h (by simp [CubeFam.Slot.index])
    · rw [hf] at h
      obtain rfl : j' = j := Option.some.inj h
      exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := key a h
  obtain ⟨c', hc'⟩ := key a' h'
  exact RectEmb.shift_ne_of_disjoint (f.2 a a' j c c' hne hc hc') (Subsingleton.elim _ _)

/-- A morphism of `E_0` is its map of pointed sets. -/
theorem index_injective_zero {m k : ℕ} :
    Function.Injective (CubeFam.Hom.index : CubeFam.Hom 0 m k → _) := fun f g h =>
  Subtype.ext (funext fun i => by
    have hi : (f.1 i).index = (g.1 i).index := congrFun h i
    rcases hf : f.1 i with u | ⟨j, c⟩ <;> rcases hg : g.1 i with u' | ⟨j', c'⟩ <;>
      rw [hf, hg] at hi
    · exact (Option.some_ne_none j' hi.symm).elim
    · exact (Option.some_ne_none j hi).elim
    · obtain rfl : j = j' := Option.some.inj hi
      rw [RectEmb.ext (c := c) (c' := c') (Subsingleton.elim _ _) (Subsingleton.elim _ _)])

/-- The morphism of `E_0` over a map with at most one preimage at each point. -/
def ofAtMostOne {m k : ℕ} (α : Fin m → Option (Fin k))
    (h : ∀ a a' j, α a = some j → α a' = some j → a = a') : CubeFam.Hom 0 m k :=
  ⟨fun i => (α i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, RectEmb.id 0⟩,
    fun a a' j c c' hne ha ha' => by
      cases hα : α a with
      | none => simp [hα] at ha
      | some b =>
        cases hα' : α a' with
        | none => simp [hα'] at ha'
        | some b' =>
          simp only [hα, hα', Option.elim] at ha ha'
          obtain rfl : b = j := congrArg Sigma.fst (Sum.inr.inj ha)
          obtain rfl : b' = b := congrArg Sigma.fst (Sum.inr.inj ha')
          exact absurd (h a a' _ hα hα') hne⟩

/-- The map of pointed sets of `ofAtMostOne`. -/
theorem index_ofAtMostOne {m k : ℕ} (α : Fin m → Option (Fin k))
    (h : ∀ a a' j, α a = some j → α a' = some j → a = a') :
    (ofAtMostOne α h).index = α := by
  funext i
  change ((α i).elim (Sum.inl PUnit.unit) fun j => Sum.inr ⟨j, RectEmb.id 0⟩ :
    CubeFam.Slot 0 k).index = α i
  cases α i <;> rfl

instance discreteTopology_rectEmb_zero : DiscreteTopology (RectEmb 0) :=
  haveI : Subsingleton (RectEmb 0) :=
    ⟨fun _ _ => RectEmb.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  Subsingleton.discreteTopology

/-- The spaces of morphisms of `E_0` are discrete. -/
theorem discreteTopology_hom_zero (m k : ℕ) : DiscreteTopology (CubeFam.Hom 0 m k) :=
  inferInstanceAs (DiscreteTopology {f : Fin m → CubeFam.Slot 0 k // CubeFam.Slot.IsDisjoint f})

/-- A singular simplex of a space of morphisms of `E_0` is constant. -/
theorem exists_eq_const_zero (m k : ℕ) (d : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 0 m k))).obj d) :
    ∃ f : CubeFam.Hom 0 m k, s = (TopCat.toSSet.obj (TopCat.of (CubeFam.Hom 0 m k))).map
      (d.unop.const ⦋0⦌ 0).op (TopCat.toSSetObj₀Equiv.symm f) :=
  haveI : DiscreteTopology (TopCat.of (CubeFam.Hom 0 m k)) := discreteTopology_hom_zero m k
  TopCat.toSSet_simplex_eq_const (TopCat.of (CubeFam.Hom 0 m k)) d s

/-- The simplices of `E_0` are the chains of its morphisms. -/
theorem ofNerve_bijective_zero (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((ofNerve 0).app d) := by
  refine CoherentNerve.ofNerve_app_bijective_of_discrete (CubeFam 0) (fun P Q d' s => ?_) d
  obtain ⟨f, hf⟩ := exists_eq_const_zero P Q d' s
  refine ⟨f, hf.trans ?_⟩
  rw [CoherentNerve.constSimplex, CubeFam.homEquiv'_eq]
  rfl

/-- The structure map on a chain of morphisms. -/
theorem liftProj_ofNerve_zero {d : SimplexCategoryᵒᵖ} (x : ComposableArrows (CubeFam 0) d.unop.len) :
    (liftProj.{1} 0).app d (ULift.up ((ofNerve 0).app d x)) =
      (x ⋙ CubeFam.indexFunctor 0 ⋙ liftFinPtd : ComposableArrows FinPtd.{1} _) :=
  congrArg (fun y => (y ⋙ liftFinPtd : ComposableArrows FinPtd.{1} _))
    (CoherentNerve.toNerveApp_ofOrderFunctor (CubeFam.isConstantOnEdges_indexFunctor 0)
      d.unop.len x)

/-- `E_0` lies in the part of `N(Fin_*)` of the maps with at most one preimage at each point. -/
theorem range_liftProj_zero_le :
    Subcomplex.range (liftProj.{1} 0) ≤ NFin.arrows atMostOne := by
  rintro d _ ⟨⟨S⟩, rfl⟩
  obtain ⟨x, rfl⟩ := (ofNerve_bijective_zero d).surjective S
  exact Set.mem_of_eq_of_mem (liftProj_ofNerve_zero x)
    fun i j h => index_atMostOne (x.map (homOfLE h))

/-- `E_0` is the part of `N(Fin_*)` of the maps with at most one preimage at each point. -/
def zeroIso : lift.{1} 0 ≅ (NFin.arrows atMostOne : SSet.{1}) :=
  haveI : ∀ d, IsIso ((Subcomplex.lift (liftProj.{1} 0) range_liftProj_zero_le).app d) := by
    intro d
    refine (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · rintro ⟨S⟩ ⟨S'⟩ h
      obtain ⟨x, rfl⟩ := (ofNerve_bijective_zero d).surjective S
      obtain ⟨y, rfl⟩ := (ofNerve_bijective_zero d).surjective S'
      have h' := congrArg Subtype.val h
      change (liftProj.{1} 0).app d _ = (liftProj.{1} 0).app d _ at h'
      replace h' := (liftProj_ofNerve_zero x).symm.trans (h'.trans (liftProj_ofNerve_zero y))
      obtain rfl : x = y := by
        have hobj : ∀ i, x.obj i = y.obj i := fun i =>
          congrArg (fun F : ComposableArrows FinPtd.{1} _ => (F.obj i).card) h'
        obtain ⟨xo, xm, xi, xc⟩ := x
        obtain ⟨yo, ym, yi, yc⟩ := y
        obtain rfl : xo = yo := funext hobj
        obtain rfl : @xm = @ym := by
          funext i j f
          exact index_injective_zero (eq_of_heq (CategoryTheory.Functor.hcongr_hom h' f))
        rfl
      rfl
    · rintro ⟨s, hs⟩
      let x : ComposableArrows (CubeFam 0) d.unop.len :=
        { obj := fun i => (s.obj i).card
          map := fun {i j} f => ofAtMostOne (s.map f) (hs i j (leOfHom f))
          map_id := fun i => index_injective_zero ((index_ofAtMostOne _ _).trans (s.map_id i))
          map_comp := fun f g => index_injective_zero ((index_ofAtMostOne _ _).trans
            ((s.map_comp f g).trans (funext fun a => Eq.symm
              ((CubeFam.Slot.index_comp (ofAtMostOne (s.map g) _).1
                ((ofAtMostOne (s.map f) _).1 a)).trans
                (congrArg₂ Option.bind (congrFun (index_ofAtMostOne (s.map f) _) a)
                  (index_ofAtMostOne (s.map g) _)))))) }
      refine ⟨ULift.up ((ofNerve 0).app d x), Subtype.ext ?_⟩
      change (liftProj.{1} 0).app d _ = s
      refine (liftProj_ofNerve_zero x).trans ?_
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f =>
        heq_of_eq (index_ofAtMostOne (s.map f) (hs i j (leOfHom f)))
  haveI : IsIso (Subcomplex.lift (liftProj.{1} 0) range_liftProj_zero_le) :=
    NatIso.isIso_of_isIso_app _
  asIso (Subcomplex.lift (liftProj.{1} 0) range_liftProj_zero_le)

/-- In `E_0` the inert map to the first of two points has an inert edge over it. -/
theorem exists_isInertEdgeOver_rho_zero :
    ∃ e : (lift.{1} 0) _⦋1⦌, IsInertEdgeOver (liftProj.{1} 0) e ∧
      (liftProj.{1} 0).app _ e = ComposableArrows.mk₁ (FinPtd.rho.{1} 2 0) := by
  have hinert : FinPtd.IsInert (FinPtd.rho.{1} 2 0) := by
    intro (j : Fin 1)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨(0 : Fin 2), if_pos rfl, fun i hi => ?_⟩
    by_contra hi'
    exact absurd ((if_neg hi').symm.trans hi) (by simp)
  have hid : ∀ a : FinPtd.{1}, atMostOne (𝟙 a) := fun a i i' j h h' =>
    (Option.some.inj h).trans (Option.some.inj h').symm
  have hW : atMostOne (FinPtd.rho.{1} 2 0) := fun a a' j h h' =>
    (hinert j).unique h h'
  let t : (NFin.arrows atMostOne : SSet.{1}) _⦋1⦌ :=
    ⟨ComposableArrows.mk₁ (FinPtd.rho.{1} 2 0), (NFin.arrows.mem_one_iff hid _).2 hW⟩
  have ht : IsCoCartesianEdge (NFin.arrows atMostOne).ι t :=
    NFin.arrows.isCoCartesianEdge_ι hid t fun {c} h _ => fun (a : Fin 1) (a' : Fin 1) _ _ _ =>
      Subsingleton.elim a a'
  have hhom : zeroIso.hom ≫ (NFin.arrows atMostOne).ι = liftProj.{1} 0 :=
    Subcomplex.lift_ι _ range_liftProj_zero_le
  have hp : (liftProj.{1} 0).app _ (zeroIso.inv.app _ t) =
      ComposableArrows.mk₁ (FinPtd.rho.{1} 2 0) := by
    rw [← hhom]
    exact congrArg Subtype.val (hom_inv_app zeroIso t)
  refine ⟨zeroIso.inv.app _ t, ⟨by rw [hp]; exact hinert, ?_⟩, hp⟩
  refine isCoCartesianEdge_of_iso zeroIso (Iso.refl _) (q := liftProj.{1} 0)
    (p := (NFin.arrows atMostOne).ι) (hhom.trans (Category.comp_id _).symm) ?_
  rw [hom_inv_app zeroIso t]
  exact isCocartesianEdge_of_iso (Iso.refl _) (Iso.refl _)
    (by simp) ht

end InfinityCat.LittleCubesOperad

namespace InfinityCat.TypeFam

/-- Over `E_0` the pointed finite sets, as families of types, are no map of ∞-operads: the inert
map to the first of two points forgets a point. -/
theorem not_isOperadMap_pointedSet :
    ¬ IsOperadMap (LittleCubesOperad.liftProj.{1} 0) proj
      (LittleCubesOperad.liftProj.{1} 0 ≫ nerveMap pointedSetFunctor) := by
  intro h
  obtain ⟨e, he, hρ⟩ := LittleCubesOperad.exists_isInertEdgeOver_rho_zero
  have hc := (h.2 e he).2
  change IsCoCartesianEdge proj
    ((nerveMap pointedSetFunctor).app _ ((LittleCubesOperad.liftProj.{1} 0).app _ e)) at hc
  rw [hρ, nerveMap_app_mk₁] at hc
  exact not_isCoCartesianEdge_pointedSet_rho hc

end InfinityCat.TypeFam
