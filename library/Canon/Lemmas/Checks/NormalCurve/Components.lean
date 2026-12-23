/-
Normal multicurves as disjoint unions of closed curves.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Fitted

/-!
# The closed curves of a normal multicurve

An oriented multicurve on the cusp tori is a disjoint union of oriented simple closed normal
curves.  Each arc of a normal multicurve lies on one of them, which is a normal multicurve itself
and runs through all of its arcs.  The class and the turning numbers of a multicurve are the sums
of those of its closed curves, and it is essential exactly when none of them is trivial in the
homology of the cusps.

## Main results

* `Checks.NormalCurve.component`, `Checks.NormalCurve.sameComponent_component`: the closed curves.
* `Checks.NormalCurve.homologyClass_eq_sum`, `Checks.NormalCurve.turningNumber_eq_sum`.
* `Checks.NormalCurve.isEssential_iff`, `Checks.NormalCurve.isEssential_iff_homologyClass_ne_zero`.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace Checks.NormalCurve

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (h : T.IsOrientedIdeal)
  (γ : T.NormalMulticurve)

/-- The arcs of a multicurve: a corner of a truncation triangle and a position there. -/
abbrev Arc : Type :=
  Σ x : T.Tet × Fin 4 × Fin 4, Fin (γ.arcs x.1 x.2.1 x.2.2).length

variable {γ} in
/-- An arc as a triangle, a corner and a position. -/
def Arc.place (x : Arc γ) : T.Tet × Fin 4 × Fin 4 × ℕ :=
  (x.1.1, x.1.2.1, x.1.2.2, x.2)

open Classical in
/-- The positions at a corner of the arcs that lie on the closed curve through `x`. -/
def positions (x : Arc γ) (t : T.Tet) (a c : Fin 4) : List ℕ :=
  (List.range (γ.arcs t a c).length).filter fun i => γ.SameComponent x.place (t, a, c, i)

/-- The directions of these arcs. -/
def componentArcs (x : Arc γ) (t : T.Tet) (a c : Fin 4) : List Bool :=
  (positions γ x t a c).map fun i => (γ.arcs t a c).getD i true

/-- A sublist cut out by a condition, by its positions. -/
theorem filter_eq_map_range {α : Type*} (l : List α) (p : α → Bool) (d : α) : l.filter p =
    ((List.range l.length).filter fun i => p (l.getD i d)).map fun i => l.getD i d := by
  have hl : (List.range l.length).map (fun i => l.getD i d) = l :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]
  conv_lhs => rw [← hl, List.filter_map]
  rfl

include h in
/-- The arcs of one closed curve fit along the glued sides. -/
theorem isFitted_componentArcs (x : Arc γ) : IsFitted not (componentArcs γ x) := by
  classical
  obtain ⟨W, hW, hfst, -, hsupp⟩ := γ.exists_componentList h x.2.2
  let z : Bool × ℤ → Bool := fun p => decide (p.2 ≠ 0)
  have hz : z ∘ DartSurface.negItem = z := funext fun p => by simp [z, DartSurface.negItem]
  have hlist : ∀ t a c, componentArcs γ x t a c = ((W t a c).filter z).map Prod.fst := by
    intro t a c
    have hl : (W t a c).length = (γ.arcs t a c).length := by rw [← hfst, List.length_map]
    rw [filter_eq_map_range _ _ (true, 0), List.map_map, componentArcs, positions, hl]
    refine (List.map_congr_left fun i hi => ?_).trans
      (congrArg _ (List.filter_congr fun i hi => ?_))
    · have hi' : i < (γ.arcs t a c).length := List.mem_range.1 (List.mem_filter.1 hi).1
      have hw : i < (W t a c).length := hl ▸ hi'
      rw [Function.comp_apply, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hw]
      simp [← hfst]
    · have hi' : i < (γ.arcs t a c).length := List.mem_range.1 hi
      have hw : i < (W t a c).length := hl ▸ hi'
      have := hsupp t a c i hi'
      rw [List.getD_eq_getElem _ _ hw]
      simp only [weightAt, List.getElem?_eq_getElem hw, Option.elim_some] at this
      exact decide_eq_decide.2 this.symm
  intro t b a c d hab hcb hdb hac had hcd
  have key : ∀ t a c d, fromCorner not (componentArcs γ x) t a c d =
      ((fromCorner DartSurface.negItem W t a c d).filter z).map Prod.fst := fun t a c d => by
    rw [fromCorner, fromCorner, hlist, hlist, List.filter_append, List.map_append,
      List.filter_map, hz, List.map_map, List.filter_reverse, ← List.map_reverse, List.map_map]
    rfl
  rw [key, key, hW t b a c d hab hcb hdb hac had hcd]

/-- The closed curve through an arc. -/
def component (x : Arc γ) : T.NormalMulticurve :=
  (isFitted_componentArcs h γ x).toMulticurve h fun t a => by
    simp [componentArcs, positions, γ.arcs_self]

include h in
/-- An arc linked to an arc of a multicurve is one too. -/
theorem exists_arc_of_sameComponent (x : Arc γ) {y : T.Tet × Fin 4 × Fin 4 × ℕ}
    (hy : γ.SameComponent x.place y) : ∃ y' : Arc γ, y'.place = y := by
  obtain ⟨W, hW, hfst, -, hsupp⟩ := γ.exists_componentList h x.2.2
  have h0 : weightAt W x.place ≠ 0 := (hsupp _ _ _ _ x.2.2).2 (.refl _)
  have h1 : weightAt W y ≠ 0 := fun e => h0 ((hW.weightAt_eq_zero_iff hfst hy).2 e)
  obtain ⟨t, a, c, i⟩ := y
  have hi : i < (γ.arcs t a c).length := by
    by_contra hn
    refine h1 ?_
    rw [← hfst, List.length_map, not_lt] at hn
    simp [weightAt, List.getElem?_eq_none hn]
  exact ⟨⟨(t, a, c), ⟨i, hi⟩⟩, rfl⟩

/-- The place in the whole multicurve of an arc of the closed curve through `x`. -/
def wholePlace (x : Arc γ) (y : T.Tet × Fin 4 × Fin 4 × ℕ) : T.Tet × Fin 4 × Fin 4 × ℕ :=
  (y.1, y.2.1, y.2.2.1, (positions γ x y.1 y.2.1 y.2.2.1).getD y.2.2.2 0)

open Classical in
/-- The crossings of the closed curve with a side are those of the multicurve that lie on it. -/
theorem map_crossingArcs (x : Arc γ) (t : T.Tet) (π : Perm (Fin 4)) :
    ((component h γ x).crossingArcs t π).map
        (fun p => (p.1, (positions γ x t (π 0) p.1).getD p.2 0)) =
      (γ.crossingArcs t π).filter fun p => γ.SameComponent x.place (t, π 0, p) := by
  have hpos : ∀ c, (List.range ((component h γ x).arcs t (π 0) c).length).map
      (fun i => (c, (positions γ x t (π 0) c).getD i 0)) =
        (positions γ x t (π 0) c).map fun i => (c, i) := fun c => by
    have hl : ((component h γ x).arcs t (π 0) c).length = (positions γ x t (π 0) c).length := by
      simp [component, IsFitted.toMulticurve, componentArcs]
    rw [hl]
    exact List.ext_getElem (by simp) fun i h1 h2 => by
      rw [List.length_map] at h2
      simp [List.getElem?_eq_getElem h2]
  have hfil : ∀ c, ((List.range (γ.arcs t (π 0) c).length).map fun i => (c, i)).filter
      (fun p => decide (γ.SameComponent x.place (t, π 0, p))) =
        (positions γ x t (π 0) c).map fun i => (c, i) := fun c => by
    rw [List.filter_map]
    rfl
  rw [NormalMulticurve.crossingArcs, NormalMulticurve.crossingArcs, List.map_append,
    List.filter_append, List.filter_reverse, hfil, hfil, List.map_reverse, List.map_map,
    List.map_map]
  exact congrArg₂ (· ++ ·) (hpos _) (congrArg List.reverse (hpos _))

/-- Pairs of two lists at which two conditions agree stay paired when the lists are cut down. -/
theorem mem_zip_filter {α β : Type*} {p : α → Bool} {q : β → Bool} :
    ∀ {l : List α} {l' : List β}, (∀ x ∈ List.zip l l', p x.1 = q x.2) →
      ∀ {x : α × β}, x ∈ List.zip l l' → p x.1 → x ∈ List.zip (l.filter p) (l'.filter q)
  | [], _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, hx, _ => by simp at hx
  | a :: l, b :: l', hpq, x, hx, hp => by
    have hab : p a = q b := hpq (a, b) (by simp)
    have ih := fun hx' => mem_zip_filter (l := l) (l' := l')
      (fun y hy => hpq y (by simp [hy])) (x := x) hx' hp
    rw [List.zip_cons_cons, List.mem_cons] at hx
    by_cases ha : p a = true
    · rw [List.filter_cons_of_pos ha, List.filter_cons_of_pos (hab ▸ ha), List.zip_cons_cons,
        List.mem_cons]
      exact hx.imp id ih
    · rw [List.filter_cons_of_neg ha, List.filter_cons_of_neg (hab ▸ ha)]
      refine ih (hx.resolve_left fun e => ha ?_)
      rw [e] at hp
      exact hp

/-- As many arcs as positions. -/
theorem length_arcs_component (x : Arc γ) (t : T.Tet) (a c : Fin 4) :
    ((component h γ x).arcs t a c).length = (positions γ x t a c).length := by
  simp [component, IsFitted.toMulticurve, componentArcs]

/-- The place of an arc of the closed curve lies on the curve. -/
theorem sameComponent_wholePlace (x : Arc γ) (u : Arc (component h γ x)) :
    γ.SameComponent x.place (wholePlace γ x u.place) := by
  classical
  have hu : u.2.1 < (positions γ x u.1.1 u.1.2.1 u.1.2.2).length :=
    length_arcs_component h γ x _ _ _ ▸ u.2.2
  have hmem := List.getElem_mem hu
  simp only [wholePlace, Arc.place, List.getD_eq_getElem _ _ hu]
  exact of_decide_eq_true (List.mem_filter.1 hmem).2

/-- Arcs of the closed curve at one place are equal. -/
theorem wholePlace_injective (x : Arc γ) :
    Function.Injective fun u : Arc (component h γ x) => wholePlace γ x u.place := by
  classical
  rintro ⟨⟨t, a, c⟩, i, hi⟩ ⟨⟨t', a', c'⟩, j, hj⟩ huv
  simp only [wholePlace, Arc.place, Prod.mk.injEq] at huv
  obtain ⟨rfl, rfl, rfl, hij⟩ := huv
  rw [length_arcs_component] at hi hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
  have hnd : (positions γ x t a c).Nodup := List.nodup_range.filter _
  obtain rfl := (hnd.getElem_inj_iff).1 hij
  rfl

/-- Every arc on the closed curve through `x` is the place of one of its arcs. -/
theorem exists_wholePlace_eq (x : Arc γ) {y : T.Tet × Fin 4 × Fin 4 × ℕ}
    (hy : γ.SameComponent x.place y) :
    ∃ u : Arc (component h γ x), wholePlace γ x u.place = y := by
  classical
  obtain ⟨⟨⟨t, a, c⟩, i, hi⟩, rfl⟩ := exists_arc_of_sameComponent h γ x hy
  have hmem : i ∈ positions γ x t a c :=
    List.mem_filter.2 ⟨List.mem_range.2 hi, decide_eq_true hy⟩
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hmem
  refine ⟨⟨(t, a, c), ⟨j, by rwa [length_arcs_component]⟩⟩, ?_⟩
  simp [wholePlace, Arc.place, List.getElem?_eq_getElem hj, he]

/-- Arcs that are linked in the multicurve are linked on their closed curve. -/
theorem arcLink_component (x : Arc γ) {u v : Arc (component h γ x)}
    (huv : γ.ArcLink (wholePlace γ x u.place) (wholePlace γ x v.place)) :
    (component h γ x).ArcLink u.place v.place := by
  classical
  obtain ⟨f, π, hπ, hb, hu0, hu1, hv0, hv1, hmem⟩ := huv
  refine ⟨f, π, hπ, hb, hu0, hu1, hv0, hv1, ?_⟩
  set t := (T.side (f, false)).1
  set t' := (T.side (f, true)).1
  set π' := T.perm f * π * swap 2 3 with hπ'
  have h0 : π' 0 = T.perm f (π 0) := by
    simp [hπ', Perm.mul_apply, show (swap (2 : Fin 4) 3) 0 = 0 by decide]
  have hagree : ∀ y ∈ List.zip (γ.crossingArcs t π) (γ.crossingArcs t' π').reverse,
      decide (γ.SameComponent x.place (t, π 0, y.1)) =
        decide (γ.SameComponent x.place (t', π' 0, y.2)) := fun y hy => by
    have hl : γ.SameComponent (t, π 0, y.1) (t', π' 0, y.2) :=
      .rel _ _ ⟨f, π, hπ, hb, rfl, rfl, rfl, h0, hy⟩
    exact decide_eq_decide.2 ⟨fun e => .trans _ _ _ e hl, fun e => .trans _ _ _ e (.symm _ _ hl)⟩
  have hu : decide (γ.SameComponent x.place (t, π 0, (wholePlace γ x u.place).2.2)) = true := by
    rw [← hu0, ← hu1]
    exact decide_eq_true (sameComponent_wholePlace h γ x u)
  have hfil := mem_zip_filter (p := fun r => decide (γ.SameComponent x.place (t, π 0, r)))
    (q := fun r => decide (γ.SameComponent x.place (t', π' 0, r))) hagree hmem hu
  rw [List.filter_reverse, ← map_crossingArcs h, ← map_crossingArcs h, ← List.map_reverse,
    List.zip_map, List.mem_map] at hfil
  obtain ⟨⟨p, q⟩, hpq, he⟩ := hfil
  have hlt : ∀ (s : T.Tet) (σ : Perm (Fin 4)) (r : Fin 4 × ℕ),
      r ∈ (component h γ x).crossingArcs s σ →
        r.2 < ((component h γ x).arcs s (σ 0) r.1).length := by
    intro s σ r hr
    simp only [NormalMulticurve.crossingArcs, List.mem_append, List.mem_map, List.mem_range,
      List.mem_reverse] at hr
    rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> exact hi
  obtain ⟨hp, hq⟩ := List.of_mem_zip hpq
  simp only [Prod.map_apply, Prod.mk.injEq] at he
  have eu : (⟨(t, π 0, p.1), ⟨p.2, hlt _ _ _ hp⟩⟩ : Arc (component h γ x)) = u :=
    wholePlace_injective h γ x (Prod.ext hu0.symm (Prod.ext hu1.symm he.1))
  have ev : (⟨(t', π' 0, q.1), ⟨q.2, hlt _ _ _ (List.mem_reverse.1 hq)⟩⟩ :
      Arc (component h γ x)) = v :=
    wholePlace_injective h γ x (Prod.ext hv0.symm (Prod.ext (h0.trans hv1.symm) he.2))
  rw [← eu, ← ev]
  exact hpq

/-- **Each closed curve is one curve:** it runs through all of its arcs. -/
theorem sameComponent_component (x : Arc γ) (u v : Arc (component h γ x)) :
    (component h γ x).SameComponent u.place v.place := by
  have key : ∀ y z, γ.SameComponent y z → γ.SameComponent x.place y →
      ∀ u v : Arc (component h γ x), wholePlace γ x u.place = y → wholePlace γ x v.place = z →
        (component h γ x).SameComponent u.place v.place := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      rintro - u v rfl rfl
      exact .rel _ _ (arcLink_component h γ x hyz)
    | refl y =>
      rintro - u v hu hv
      obtain rfl := wholePlace_injective h γ x (hu.trans hv.symm)
      exact .refl _
    | symm y z hyz ih =>
      intro hz u v hu hv
      exact .symm _ _ (ih (hz.trans _ _ _ (.symm _ _ hyz)) v u hv hu)
    | trans y z w hyz hzw ih ih' =>
      intro hy u v hu hv
      have hz : γ.SameComponent x.place z := hy.trans _ _ _ hyz
      obtain ⟨m, hm⟩ := exists_wholePlace_eq h γ x hz
      exact .trans _ _ _ (ih hy u m hu hm) (ih' hz m v hm hv)
  have hu := sameComponent_wholePlace h γ x u
  exact key _ _ (.trans _ _ _ (.symm _ _ hu) (sameComponent_wholePlace h γ x v)) hu u v rfl rfl

/-! ### The sums over the closed curves -/

/-- The sum over the members of a list with a property. -/
theorem sum_map_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → ℤ) :
    ((l.filter p).map f).sum = (l.map fun i => if p i then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases ha : p a <;> simp [ha, ih]

/-- The signed numbers of arcs of a closed curve. -/
theorem cornerTurning_component (x : Arc γ) :
    (component h γ x).cornerTurning = γ.componentTurning x.place := by
  classical
  funext t a c
  show signedCount (componentArcs γ x t a c) = _
  rw [signedCount, componentArcs, List.map_map, positions, sum_map_filter,
    NormalMulticurve.componentTurning, ← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  rw [List.length_ofFn] at h2
  simp [List.getElem?_eq_getElem h2]

/-- Arcs on one closed curve. -/
def componentSetoid : Setoid (Arc γ) where
  r x y := γ.SameComponent x.place y.place
  iseqv := ⟨fun _ => .refl _, fun h => .symm _ _ h, fun h h' => .trans _ _ _ h h'⟩

/-- The closed curves of a multicurve. -/
abbrev Component : Type :=
  Quotient (componentSetoid γ)

instance : Fintype (Component γ) :=
  Fintype.ofFinite _

/-- The signed numbers of arcs of a multicurve are the sums of those of its closed curves. -/
theorem cornerTurning_eq_sum (t : T.Tet) (a c : Fin 4) :
    γ.cornerTurning t a c = ∑ κ : Component γ, (component h γ κ.out).cornerTurning t a c := by
  classical
  simp only [cornerTurning_component, NormalMulticurve.componentTurning]
  rw [sum_comm, NormalMulticurve.cornerTurning, signedCount]
  have hl : (γ.arcs t a c).map (fun s => if s then (1 : ℤ) else -1) =
      List.ofFn fun i : Fin (γ.arcs t a c).length => if (γ.arcs t a c)[i] then (1 : ℤ) else -1 :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [hl, List.sum_ofFn]
  refine sum_congr rfl fun i _ => ?_
  have hκ : ∀ κ : Component γ, γ.SameComponent κ.out.place (t, a, c, i) ↔
      κ = Quotient.mk _ (⟨(t, a, c), i⟩ : Arc γ) := fun κ =>
    ⟨fun e => κ.out_eq.symm.trans (Quotient.sound e), fun e => Quotient.exact (κ.out_eq.trans e)⟩
  simp only [hκ, sum_ite_eq', mem_univ, if_true]

/-- The turning numbers of a multicurve are the sums of those of its closed curves. -/
theorem turningNumber_eq_sum (t : T.Tet) (j : Fin 3) :
    γ.turningNumber t j = ∑ κ : Component γ, (component h γ κ.out).turningNumber t j := by
  simp only [NormalMulticurve.turningNumber]
  rw [sum_comm]
  exact sum_congr rfl fun π _ => cornerTurning_eq_sum h γ _ _ _

/-- **The class of a multicurve** is the sum of the classes of its closed curves. -/
theorem homologyClass_eq_sum :
    γ.homologyClass = ∑ κ : Component γ, (component h γ κ.out).homologyClass := by
  simp only [NormalMulticurve.homologyClass]
  rw [← QuotientAddGroup.mk_sum]
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  rw [AddSubgroup.val_finsetSum]
  funext t a b
  simp only [Finset.sum_apply, sideFlux]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  rw [sum_sub_distrib, ← cornerTurning_eq_sum, ← cornerTurning_eq_sum]

/-! ### Essential multicurves -/

/-- **Essential multicurves:** no closed curve of the multicurve is trivial in the homology of the
cusp tori. -/
theorem isEssential_iff :
    γ.IsEssential ↔ ∀ x : Arc γ, (component h γ x).homologyClass ≠ 0 := by
  have key : ∀ x : Arc γ, (component h γ x).homologyClass ≠ 0 ↔
      T.sideFlux (γ.componentTurning x.place) ∉ T.peripheralBoundaries := fun x => by
    rw [← cornerTurning_component h, NormalMulticurve.homologyClass, Ne,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  simp only [key]
  exact ⟨fun H x => H _ _ _ _ x.2.2, fun H t a c i hi => H ⟨(t, a, c), ⟨i, hi⟩⟩⟩

/-- A multicurve that runs through all of its arcs in one curve is that closed curve. -/
theorem component_eq_self (x : Arc γ) (hγ : ∀ u v : Arc γ, γ.SameComponent u.place v.place) :
    component h γ x = γ := by
  classical
  refine NormalMulticurve.ext (funext fun t => funext fun a => funext fun c => ?_)
  have hpos : positions γ x t a c = List.range (γ.arcs t a c).length :=
    List.filter_eq_self.2 fun i hi =>
      decide_eq_true (hγ x ⟨(t, a, c), ⟨i, List.mem_range.1 hi⟩⟩)
  show componentArcs γ x t a c = _
  rw [componentArcs, hpos]
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem?_eq_getElem h2]

include h in
/-- **The curves of the source:** a single closed curve is essential exactly when it is non-trivial
in the homology of the cusp tori. -/
theorem isEssential_iff_homologyClass_ne_zero (x : Arc γ)
    (hγ : ∀ u v : Arc γ, γ.SameComponent u.place v.place) :
    γ.IsEssential ↔ γ.homologyClass ≠ 0 := by
  rw [isEssential_iff h]
  simp only [component_eq_self h γ _ hγ]
  exact ⟨fun H => H x, fun H _ => H⟩

end Checks.NormalCurve

end
