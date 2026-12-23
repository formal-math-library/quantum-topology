import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcFamily
import Canon.CobordismLow.DimensionOne.Proofs.Open.ToLists
import Canon.CobordismLow.DimensionOne.Proofs.Open.WalkHeight

/-!
# A bordism with given lists

Every family of lists is, up to renaming, the family of crossings of an open bordism over the
intervals of radius `1 / 4` about the integers: the arc of a component runs with its first
coordinate through the positive integers, at the height of its walk, and its second coordinate
is its number.

## Main definitions

* `CobordismLow.DimensionOne.walkArcs`: the arcs with the heights of given components.
* `CobordismLow.DimensionOne.walkCrossing`: the crossings of these arcs.

## Main results

* `CobordismLow.DimensionOne.exists_vertex_crossingFamily_iso`: every family of lists is isomorphic
  to the family of an open bordism.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

/-- The intervals of radius `1 / 4` about the levels, as numbers. -/
noncomputable def levelIntervals (k : ℕ) : IntervalData Unit k where
  centre j := ContinuousMap.const Unit ((j : ℕ) : ℝ)
  radius := ContinuousMap.const Unit (1 / 4)
  monotone_centre _ _ _ h := Nat.cast_le.2 h
  radius_pos _ := by simp

/-- The arcs of given components: the parameter and the number of the arc are the position, the
height of the walk is the time. -/
noncomputable def walkArcs {m k n : ℕ} (label : Fin n → Fin m)
    (l : Fin n → List (Lists.Pt k)) : Arcs Unit m where
  num := n
  coords := 2
  label := label
  stop i := ((l i).length : ℝ) + 1
  curve i q := (![q.1, (i : ℕ)], fun _ ↦ walkHeight ((l i).map Prod.fst) q.1)
  smooth i := by
    refine IsSmoothAlongFibres.of_contDiff
      (g := fun u ↦ ((![u, ((i : ℕ) : ℝ)] : Fin 2 → ℝ),
        fun _ : Fin 1 ↦ walkHeight ((l i).map Prod.fst) u)) ?_
    refine (contDiff_pi.2 fun j ↦ ?_).prodMk (contDiff_pi.2 fun _ ↦ contDiff_walkHeight _)
    fin_cases j
    · exact contDiff_id
    · exact contDiff_const
  speed _ := ContinuousMap.const _ 1
  speed_pos _ _ := zero_lt_one

section Model

variable {m n : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} (label : Fin n → Fin m)
  (l : Fin n → List (Lists.Pt (k 0)))

/-- The velocity of an arc of a component. -/
theorem velocity_walkArcs (i : Fin n) (u : ℝ) :
    (walkArcs label l).velocity i (u, ()) =
      (![1, 0], fun _ ↦ deriv (walkHeight ((l i).map Prod.fst)) u) := by
  refine ((walkArcs label l).hasDerivAt_curve i u ()).unique (HasDerivAt.prodMk ?_ ?_)
  · refine hasDerivAt_pi.2 fun j ↦ ?_
    fin_cases j
    · exact hasDerivAt_id' u
    · exact hasDerivAt_const u _
  · exact hasDerivAt_pi.2 fun _ ↦
      ((contDiff_walkHeight _).differentiable (by simp) u).hasDerivAt

/-- The position of a point of an arc: its parameter and the number of the arc. -/
theorem point_walkArcs (i : Fin n) (u : ℝ) :
    ((walkArcs label l).point i (u, ())).1 0 = u ∧
      ((walkArcs label l).point i (u, ())).1 1 = ((i : ℕ) : ℝ) :=
  ⟨rfl, rfl⟩

variable (hl : ∀ i, Lists.IsList (l i))

include hl in
/-- The walk of a component goes by steps inside. -/
theorem isChain_marks (i : Fin n) : ((l i).map Prod.fst).IsChain IsStep := by
  obtain ⟨a, b, -, -, hw⟩ := (hl i).1
  obtain ⟨u, e, he, -, hu⟩ := (hl i).exists_last
  exact isChain_of_walk hw fun x hx ↦ hu x (by simpa [he] using hx)

include hl in
/-- The components have crossings. -/
theorem marks_ne_nil (i : Fin n) : (l i).map Prod.fst ≠ [] := by
  simpa using (hl i).ne_nil

include hl in
/-- The arcs of components are cut by the intervals about the levels. -/
theorem isCut_walkArcs : (walkArcs label l).IsCut (levelIntervals (k 0)) where
  inj {s i i' u u'} _ _ e := by
    have e₀ : u = u' := congrFun (congrArg Prod.fst e) (0 : Fin 2)
    have e₁ : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := congrFun (congrArg Prod.fst e) (1 : Fin 2)
    exact ⟨Fin.ext (Nat.cast_inj.1 e₁), e₀⟩
  velocity_ne_zero {i u s} _ := by
    rw [velocity_walkArcs label l i u]
    intro h
    exact one_ne_zero (congrFun (congrArg Prod.fst h) (0 : Fin 2))
  start_notMem i s := by
    change walkHeight ((l i).map Prod.fst) 0 ∉
      Icc (((0 : Fin (k 0 + 1)) : ℕ) - (1 / 4 : ℝ)) ((Fin.last (k 0) : ℕ) + (1 / 4 : ℝ))
    obtain ⟨p, w, hp⟩ := List.exists_cons_of_ne_nil (hl i).ne_nil
    have hend := Lists.IsList.isEnd_inn_head (hp ▸ hl i)
    rw [hp, List.map_cons, walkHeight_zero]
    rintro ⟨h₁, h₂⟩
    rcases hend with e | e <;> cases hb : p.1.2 <;>
      simp only [markDir, Lists.Mark.inn, hb, if_true, Bool.false_eq_true, if_false,
        Fin.val_last, Fin.val_zero, Nat.cast_zero] at e h₁ h₂
    · omega
    · rw [e, Nat.cast_zero] at h₁
      linarith
    · rw [show (p.1.1 : ℕ) = k 0 by omega] at h₂
      linarith
    · omega
  stop_notMem i s := by
    change walkHeight ((l i).map Prod.fst) (((l i).length : ℝ) + 1) ∉
      Icc (((0 : Fin (k 0 + 1)) : ℕ) - (1 / 4 : ℝ)) ((Fin.last (k 0) : ℕ) + (1 / 4 : ℝ))
    obtain ⟨w, p, hp, hend, -⟩ := (hl i).exists_last
    have h := walkHeight_length_add_one (w.map Prod.fst) p.1
    have hlen : (w.map Prod.fst ++ [p.1]).length = (l i).length := by simp [hp]
    rw [hlen, show w.map Prod.fst ++ [p.1] = (l i).map Prod.fst by simp [hp]] at h
    rw [h]
    rintro ⟨h₁, h₂⟩
    rcases hend with e | e <;> cases hb : p.1.2 <;>
      simp only [markDir, Lists.Mark.out, hb, if_true, Bool.false_eq_true, if_false,
        Fin.val_last, Fin.val_zero, Nat.cast_zero] at e h₁ h₂
    · rw [e, Nat.cast_zero] at h₁
      linarith
    · omega
    · omega
    · rw [show (p.1.1 : ℕ) = k 0 by omega] at h₂
      linarith
  regular {i u s} _ j hj := by
    rw [velocity_walkArcs label l i u]
    exact deriv_walkHeight_ne_zero (isChain_marks l hl i) (marks_ne_nil l hl i) j hj

/-- The crossing of the arc of a component at the place of one of its crossings. -/
noncomputable def walkCrossing (x : Σ i, Fin (l i).length) : Lists.Pt (k 0) :=
  ((l x.1)[(x.2 : ℕ)].1, ((walkArcs label l).point x.1 ((x.2 : ℕ) + 1, ())).1)

/-- Crossings of the arcs are distinct. -/
theorem walkCrossing_injective : Function.Injective (walkCrossing label l) := by
  rintro ⟨i, r⟩ ⟨i', r'⟩ h
  have h₀ := congrFun (congrArg Prod.snd h) 0
  have h₁ := congrFun (congrArg Prod.snd h) 1
  simp only [walkCrossing, point_walkArcs, Nat.cast_inj, add_left_inj] at h₀ h₁
  obtain rfl : i = i' := Fin.ext h₁
  obtain rfl : r = r' := Fin.ext h₀
  rfl

/-- The simplex of parameters over the point. -/
abbrev constUnit (a : SimplexCategory) : C(Canon.TopologicalSimplex a.len, Unit) :=
  ContinuousMap.const _ ()

/-- The family of the arcs of components. -/
noncomputable abbrev walkSimplex (a : SimplexCategory) :
    StructuredFamily (framingStructure 1) m k a :=
  (isCut_walkArcs label l hl).simplex (constUnit a)

variable (s : Canon.TopologicalSimplex a.len)

/-- A time between the extreme levels is in the box. -/
theorem mem_box_of_mem_Icc {p : Point 1 a.len} (h : p.1.2 0 ∈ Icc 0 ((k 0 : ℕ) : ℝ)) :
    timeParam p ∈ ((levelIntervals (k 0)).grid (k := k) (constUnit a)).box := by
  refine (IntervalData.mem_box_grid _ _).2 ?_
  change p.1.2 0 ∈ Ioo (((0 : Fin (k 0 + 1)) : ℕ) - (1 / 4 : ℝ))
    ((Fin.last (k 0) : ℕ) + (1 / 4 : ℝ))
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_last]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A point of an arc from the first crossing to the last is a point of the family, with the
velocity as its vector. -/
theorem mem_total_walkSimplex {i : Fin n} {u : ℝ} (hu : u ∈ Icc (1 : ℝ) (l i).length) :
    ∃ _h : ((walkArcs label l).point i (u, ()), s) ∈ (walkSimplex label l hl a).family.total,
      framingVec (walkSimplex label l hl a).str ((walkArcs label l).point i (u, ()), s) =
        inclLinear 1 2 ((walkArcs label l).velocity i (u, ())) := by
  have hu' : u ∈ Icc (0 : ℝ) ((walkArcs label l).stop i) :=
    ⟨zero_le_one.trans hu.1, hu.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have h : ((walkArcs label l).point i (u, ()), s) ∈ (walkSimplex label l hl a).family.total :=
    ((isCut_walkArcs label l hl).mem_total_family_iff (constUnit a) _).2
      ⟨mem_box_of_mem_Icc (k := k) (walkHeight_mem_Icc (isChain_marks l hl i) (by simpa using hu)),
        i, u, hu', rfl⟩
  refine ⟨h, (framingVec_of_mem _ h).trans ?_⟩
  exact ((isCut_walkArcs label l hl).vec_simplex (constUnit a) ⟨_, h⟩ hu' rfl).trans (one_smul ℝ _)

/-- Paths of the framing stay on their arcs. -/
theorem position_one_eq_of_flows {e e' : Canon.Bordism.Ambient 1}
    (h : Flows (walkSimplex label l hl a).str s e e') : e.1 1 = e'.1 1 := by
  obtain ⟨γ, c, d, hcd, hγ, rfl, rfl⟩ := h
  let L : Canon.Bordism.Ambient 1 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin 1 → ℝ))
  have hder : ∀ x ∈ Icc c d, HasDerivWithinAt (fun y ↦ L (γ y)) 0 (Icc c d) x := fun x hx ↦ by
    refine ((hγ x hx).2 L).congr_deriv ?_
    have hm := hγ.mem hx
    obtain ⟨-, i, u, hu, he⟩ :=
      ((isCut_walkArcs label l hl).mem_total_family_iff (constUnit a) _).1 hm
    have hvec : framingVec (walkSimplex label l hl a).str (γ x, s) =
        inclLinear 1 2 ((walkArcs label l).velocity i (u, ())) :=
      (framingVec_of_mem _ hm).trans <| ((isCut_walkArcs label l hl).vec_simplex (constUnit a)
        ⟨_, hm⟩ hu he).trans (one_smul ℝ _)
    rw [hvec, velocity_walkArcs label l i u]
    rfl
  exact (constant_of_has_deriv_right_zero (fun x hx ↦ (hder x hx).continuousWithinAt)
    (fun x hx ↦ (hder x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) d (right_mem_Icc.2 hcd.le)).symm

/-- The point of a crossing of the arcs. -/
theorem crossingPos_walkCrossing (x : Σ i, Fin (l i).length) :
    crossingPos (walkSimplex label l hl a).family s (walkCrossing label l x) =
      ((walkArcs label l).point x.1 ((x.2 : ℕ) + 1, ()), s) := by
  refine Prod.ext (Prod.ext rfl (time_ext ?_)) rfl
  change ((walkSimplex label l hl a).family.intervals 0).midTime (l x.1)[(x.2 : ℕ)].1.1 s =
    walkHeight ((l x.1).map Prod.fst) ((x.2 : ℕ) + 1)
  rw [(walkHeight_natCast _ _ (by simp)).1]
  exact (IntervalData.mid_grid _ _ _ _).trans (by simp [levelIntervals])

/-- The sign at a crossing of an arc. -/
theorem isPositive_walk {p : (walkSimplex label l hl a).family.total}
    (x : Σ i, Fin (l i).length)
    (he : (walkArcs label l).point x.1 ((x.2 : ℕ) + 1, ()) = p.1.1) :
    isPositive (walkSimplex label l hl a).str p = (l x.1)[(x.2 : ℕ)].1.2 := by
  have hu : ((x.2 : ℕ) : ℝ) + 1 ∈ Icc (0 : ℝ) ((walkArcs label l).stop x.1) :=
    ⟨by positivity, add_le_add (Nat.cast_le.2 x.2.2.le) le_rfl⟩
  unfold isPositive
  rw [(isCut_walkArcs label l hl).vec_simplex (constUnit a) p hu he,
    velocity_walkArcs label l x.1]
  change decide (0 < 1 * deriv (walkHeight ((l x.1).map Prod.fst)) ((x.2 : ℕ) + 1)) = _
  rw [(walkHeight_natCast _ _ (by simp)).2, one_mul]
  cases hb : (l x.1)[(x.2 : ℕ)].1.2 <;> norm_num [markDir, hb]

/-- The named crossings of the family are the crossings of the arcs. -/
theorem isCrossing_walkSimplex_iff {p : Lists.Pt (k 0)} :
    IsCrossing (walkSimplex label l hl a).family (walkSimplex label l hl a).str s p ↔
      ∃ x, p = walkCrossing label l x := by
  constructor
  · rintro ⟨hm, hsign⟩
    obtain ⟨-, i, u, hu, he⟩ :=
      ((isCut_walkArcs label l hl).mem_total_family_iff (constUnit a) _).1 hm
    have ht : walkHeight ((l i).map Prod.fst) u = (p.1.1 : ℕ) :=
      (congrArg (fun z ↦ z.2 0) he).trans (IntervalData.mid_grid _ _ _ _)
    obtain ⟨r, hr, rfl, hlev⟩ := exists_of_walkHeight_eq (isChain_marks l hl i)
      (marks_ne_nil l hl i) (by simpa [walkArcs] using hu) p.1.1 ht
    rw [List.length_map] at hr
    refine ⟨⟨i, r, hr⟩, Prod.ext (Prod.ext (by simpa [walkCrossing] using hlev.symm) ?_)
      (congrArg Prod.fst he).symm⟩
    exact hsign.trans (isPositive_walk label l hl ⟨i, r, hr⟩ he)
  · rintro ⟨x, rfl⟩
    have hu : ((x.2 : ℕ) : ℝ) + 1 ∈ Icc (1 : ℝ) (l x.1).length :=
      ⟨by simp, by exact_mod_cast x.2.2⟩
    have hpos := crossingPos_walkCrossing label l hl s x
    refine ⟨hpos.symm ▸ (mem_total_walkSimplex label l hl s hu).1, ?_⟩
    exact (isPositive_walk label l hl x (congrArg Prod.fst hpos).symm).symm

/-- Along an arc the crossings come in their order. -/
theorem before_walkCrossing {i : Fin n} {r r' : Fin (l i).length} (h : r < r') :
    Before (walkSimplex label l hl a).family (walkSimplex label l hl a).str s
      (walkCrossing label l ⟨i, r⟩) (walkCrossing label l ⟨i, r'⟩) := by
  refine ⟨(isCrossing_walkSimplex_iff label l hl s).2 ⟨_, rfl⟩,
    (isCrossing_walkSimplex_iff label l hl s).2 ⟨_, rfl⟩, Or.inl ?_⟩
  rw [crossingPos_walkCrossing, crossingPos_walkCrossing]
  refine ⟨fun u ↦ (walkArcs label l).point i (u, ()), (r : ℕ) + 1, (r' : ℕ) + 1,
    by simpa using h, fun u hu ↦ ?_, rfl, rfl⟩
  have hr' : (((r' : ℕ) : ℝ) + 1) ≤ (l i).length := by exact_mod_cast r'.2
  obtain ⟨hm, hv⟩ := mem_total_walkSimplex label l hl s
    (show u ∈ Icc (1 : ℝ) (l i).length from
      ⟨le_trans (by simp) hu.1, hu.2.trans hr'⟩)
  refine ⟨hm, fun L ↦ ?_⟩
  rw [hv]
  exact ((L.comp (inclLinear 1 2)).hasFDerivAt.comp_hasDerivAt u
    ((walkArcs label l).hasDerivAt_curve i u ())).hasDerivWithinAt

/-- Comparable crossings lie on one arc. -/
theorem eq_of_before {x y : Σ i, Fin (l i).length}
    (h : Before (walkSimplex label l hl a).family (walkSimplex label l hl a).str s
      (walkCrossing label l x) (walkCrossing label l y)) : x.1 = y.1 := by
  have hy : ∀ z : Σ i, Fin (l i).length,
      ((crossingPos (walkSimplex label l hl a).family s (walkCrossing label l z)).1).1 1 =
        ((z.1 : ℕ) : ℝ) := fun z ↦ by
    rw [crossingPos_walkCrossing]
    exact (point_walkArcs label l z.1 _).2
  refine Fin.ext (Nat.cast_inj (R := ℝ).1 ?_)
  rw [← hy x, ← hy y]
  rcases h.2.2 with h | ⟨h, -⟩
  · exact position_one_eq_of_flows label l hl s h
  · rw [h]

/-- The crossings of an arc form a component with its label. -/
theorem mem_lists_walkSimplex (hσ : HasNoCompactPiece (walkSimplex label l hl a).family)
    (i : Fin n) :
    List.ofFn (fun r ↦ walkCrossing label l ⟨i, r⟩) ∈
      (crossingFamily hσ (walkSimplex label l hl a).str s).lists (label i) := by
  refine (mem_lists_crossingFamily hσ _ s).2 ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using (hl i).ne_nil
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    exact (mem_crossingPts _ _ _).2 ((isCrossing_walkSimplex_iff label l hl s).2 ⟨_, rfl⟩)
  · exact List.pairwise_ofFn.2 fun r r' h ↦ before_walkCrossing label l hl s h
  · intro p hp q hq
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    obtain ⟨⟨i', r'⟩, rfl⟩ := (isCrossing_walkSimplex_iff label l hl s).1
      (hq.elim (fun h ↦ h.2.1) fun h ↦ h.1)
    obtain rfl : i' = i := hq.elim (fun h ↦ (eq_of_before label l hl s h).symm)
      (eq_of_before label l hl s)
    exact List.mem_ofFn.2 ⟨r', rfl⟩
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    have hc : IsCrossing (walkSimplex label l hl a).family (walkSimplex label l hl a).str s
        (walkCrossing label l ⟨i, r⟩) := (isCrossing_walkSimplex_iff label l hl s).2 ⟨_, rfl⟩
    rw [hc.crossingLab_eq]
    refine congrArg some (crossingLabel_eq _ ?_)
    refine ⟨(walkSimplex label l hl a).family.isBordismFamily_total.mem_box _ hc.1, i,
      (r : ℕ) + 1, rfl, ⟨by positivity, add_le_add (Nat.cast_le.2 r.2.le) le_rfl⟩, ?_⟩
    exact (congrArg Prod.fst (crossingPos_walkCrossing label l hl s ⟨i, r⟩)).symm

/-- The components of the family are the crossings of the arcs. -/
theorem mem_lists_walkSimplex_iff (hσ : HasNoCompactPiece (walkSimplex label l hl a).family)
    {β : Fin m} {c : List (Lists.Pt (k 0))} :
    c ∈ (crossingFamily hσ (walkSimplex label l hl a).str s).lists β ↔
      ∃ i, label i = β ∧ List.ofFn (fun r ↦ walkCrossing label l ⟨i, r⟩) = c := by
  refine ⟨fun hc ↦ ?_, fun ⟨i, hi, e⟩ ↦ hi ▸ e ▸ mem_lists_walkSimplex label l hl s hσ i⟩
  set G := crossingFamily hσ (walkSimplex label l hl a).str s
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil c (G.isList _ _ hc).ne_nil
  obtain ⟨⟨i, r⟩, rfl⟩ := (isCrossing_walkSimplex_iff label l hl s).1
    ((mem_points_crossingFamily hσ _ s).1 (Lists.Family.mem_points hc hp))
  obtain ⟨h₁, h₂⟩ := G.eq_of_site _ _ _ (mem_lists_walkSimplex label l hl s hσ i) _ hc _
    (List.mem_ofFn.2 ⟨r, rfl⟩) _ hp rfl
  exact ⟨i, h₁, h₂⟩

/-- A family of lists is isomorphic to that of the crossings of arcs. -/
theorem exists_structuredFamily_iso (F : Lists.Family m (k 0)) :
    ∃ (σ : StructuredFamily (framingStructure 1) m k ⦋0⦌) (hσ : HasNoCompactPiece σ.1),
      Nonempty (F ≅ crossingFamily hσ σ.str (stdSimplex.vertex 0)) := by
  classical
  set C := Finset.univ.sigma F.lists
  set comp := C.equivFin.symm
  set label : Fin C.card → Fin _ := fun i ↦ (comp i).1.1
  set l : Fin C.card → List (Lists.Pt (k 0)) := fun i ↦ (comp i).1.2
  have hmem : ∀ i, l i ∈ F.lists (label i) := fun i ↦ (Finset.mem_sigma.1 (comp i).2).2
  have hl : ∀ i, Lists.IsList (l i) := fun i ↦ F.isList _ _ (hmem i)
  have hcomp : ∀ {β c}, c ∈ F.lists β → ∃ i, label i = β ∧ l i = c := fun {β c} hc ↦
    ⟨comp.symm ⟨⟨β, c⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hc⟩⟩, by simp [label],
      by simp [l]⟩
  let old : (Σ i, Fin (l i).length) → Lists.Pt (k 0) := fun x ↦ (l x.1)[(x.2 : ℕ)]
  have hold : Function.Injective old := by
    rintro ⟨i, r⟩ ⟨i', r'⟩ e
    obtain ⟨e₁, e₂⟩ := F.eq_of_site _ _ _ (hmem i) _ (hmem i') _ (List.getElem_mem r.2) _
      (List.getElem_mem r'.2) (congrArg Lists.site e)
    obtain rfl : i = i' :=
      comp.injective (Subtype.ext (Sigma.ext_iff.2 ⟨e₁, heq_of_eq e₂⟩))
    obtain rfl : r = r' :=
      Fin.ext ((List.Nodup.getElem_inj_iff (List.Nodup.of_map _ (F.nodup _ _ (hmem i)))).1 e)
    rfl
  have hold' : ∀ {p}, p ∈ F.points → ∃ x, old x = p := by
    rintro p ⟨β, c, hc, hp⟩
    obtain ⟨i, -, rfl⟩ := hcomp hc
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨⟨i, r, hr⟩, rfl⟩
  have hpts : ∀ x, old x ∈ F.points := fun x ↦
    Lists.Family.mem_points (hmem x.1) (List.getElem_mem x.2.2)
  let f : Lists.Pt (k 0) → Lists.Pt (k 0) :=
    Function.extend old (walkCrossing label l) id
  have hf : ∀ x, f (old x) = walkCrossing label l x := hold.extend_apply _ _
  have hmap : ∀ i, (l i).map f = List.ofFn fun r ↦ walkCrossing label l ⟨i, r⟩ := fun i ↦ by
    refine List.ext_getElem (by simp) fun r h₁ h₂ ↦ ?_
    rw [List.getElem_map, List.getElem_ofFn]
    exact hf ⟨i, r, by simpa using h₁⟩
  refine ⟨walkSimplex label l hl ⦋0⦌,
    (isCut_walkArcs label l hl).hasNoCompactPiece_simplex _, ⟨(Groupoid.isoEquivHom _ _).symm
    (Lists.Family.Hom.mk f (fun p ↦ ?_) (fun p hp ↦ ?_) (fun β ↦ Set.ext fun c ↦ ?_) ?_)⟩⟩
  · by_cases h : ∃ z, old z = p
    · obtain ⟨z, rfl⟩ := h
      rw [hf]
      rfl
    · rw [show f p = p from Function.extend_apply' _ _ _ h]
  · exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hp (hz ▸ hpts z)
  · rw [Finset.mem_coe]
    refine Iff.trans ?_ (mem_lists_walkSimplex_iff label l hl _ _).symm
    refine ⟨?_, fun ⟨i, hi, e⟩ ↦ ⟨l i, hi ▸ Finset.mem_coe.2 (hmem i), (hmap i).trans e⟩⟩
    rintro ⟨c', hc', rfl⟩
    obtain ⟨i, hi, rfl⟩ := hcomp (Finset.mem_coe.1 hc')
    exact ⟨i, hi, (hmap i).symm⟩
  · intro p hp q hq e
    obtain ⟨z, rfl⟩ := hold' hp
    obtain ⟨z', rfl⟩ := hold' hq
    rw [hf, hf] at e
    exact congrArg old (walkCrossing_injective label l e)

end Model

/-- Every family of lists is isomorphic to the family of the crossings of an open bordism. -/
theorem exists_vertex_crossingFamily_iso (d : Index) (F : Lists.Family d.1 (d.2.unop 0).len) :
    ∃ x : (openBord.obj d) _⦋0⦌, Nonempty (F ≅ ((toListBord.app d).app _ x).obj 0) :=
  let ⟨σ, hσ, h⟩ := exists_structuredFamily_iso (k := fun i ↦ (d.2.unop i).len) F
  ⟨⟨σ, hσ⟩, h⟩

end CobordismLow.DimensionOne
