/-
The relative value of a split union.
-/
import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeSplit
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnionSeries
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestPairing
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRelations
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.One

/-!
# The relative value of a split union

For series of chord diagrams on the replaced circles and on the kept circle, the map `ι_n` with one
circle kept sends the union to the value of the kept series, times the coefficient of the empty
graph in `ι_n` of the other.

## Main results

* `SkeinStructure.NullType.relativeIota_union`: the value of a union of diagrams.
* `SkeinStructure.NullType.relativeIota_unionSeries`: the value of a union of series.
* `SkeinStructure.NullType.emptyCoefficient_ofTrivalent`: the coefficient of the empty graph is
  the weight of the part of degree zero.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R]

/-- The coefficient of the empty graph is the weight of the part of degree zero. -/
theorem emptyCoefficient_ofTrivalent (t : TrivalentSpace R) :
    emptyCoefficient R (TrivalentSpace.ofTrivalent t) =
      trivalentWeight R (TrivalentSpace.degreeProj R 0 t) := by
  rw [← TrivalentSpace.ofLegged_ofTrivalent t, TrivalentSpace.ofTrivalent_ofLegged]
  refine LinearMap.congr_fun (f := emptyCoefficient R)
    (g := trivalentWeight R ∘ₗ TrivalentSpace.degreeProj R 0 ∘ₗ TrivalentSpace.ofLegged)
    (LeggedGraph.hom_ext fun k G => ?_) (TrivalentSpace.ofTrivalent t)
  have h2 := TrivalentSpace.two_mul_degree_toDiagram G
  rw [emptyCoefficient_cls, LinearMap.comp_apply, LinearMap.comp_apply, TrivalentSpace.ofLegged,
    LeggedGraph.cls, weaken_mk, TrivalentSpace.degreeProj_mk, TrivalentSpace.degree_toDiagram]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : TrivalentSpace.ofLegged (LeggedGraph.cls R emptyLegged) = 1 := rfl
    rw [← cls_eq_cls_emptyLegged G, TrivalentSpace.ofLegged, LeggedGraph.cls, weaken_mk] at h1
    rw [if_pos (Fintype.card_fin 0), if_pos (by simp), h1, trivalentWeight_one]
  · simp only [Fintype.card_fin] at h2 ⊢
    rw [if_neg (by omega), if_neg (by omega), map_zero]

section Words

variable {k i : ℕ}

/-- The chord at a point of a word on circles. -/
def placeChord (w : ChordWord (Skeleton.circles k) (Fin i))
    (z : Σ s, Fin (w.toJacobiDiagram.numPoints (.inl s))) : Fin i :=
  w.pointName ⟨.inl z.1, z.2⟩

/-- The points of a word on circles, circle by circle. -/
def placeList (w : ChordWord (Skeleton.circles k) (Fin i)) (s : Fin k) :
    List (Σ s, Fin (w.toJacobiDiagram.numPoints (.inl s))) :=
  (List.finRange _).map fun p => ⟨s, p⟩

/-- The chords met along a circle. -/
theorem map_placeChord_placeList (w : ChordWord (Skeleton.circles k) (Fin i)) (s : Fin k) :
    (placeList w s).map (placeChord w) = w.word (.inl s) := by
  rw [placeList, List.map_map]
  exact (List.ofFn_eq_map.symm.trans (List.ofFn_get (w.word (.inl s))) :)

/-- The points of a circle are listed once. -/
theorem nodup_placeList (w : ChordWord (Skeleton.circles k) (Fin i)) (s : Fin k) :
    (placeList w s).Nodup :=
  (List.nodup_finRange _).map fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- A listed point is on its circle. -/
theorem fst_eq_of_mem_placeList (w : ChordWord (Skeleton.circles k) (Fin i)) {s : Fin k}
    {z : Σ s, Fin (w.toJacobiDiagram.numPoints (.inl s))} (h : z ∈ placeList w s) : z.1 = s := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
  rfl

/-- Two points are joined when they lie on one chord. -/
theorem skeletonGraph_mate_iff (w : ChordWord (Skeleton.circles k) (Fin i))
    {z z' : Σ s, Fin (w.toJacobiDiagram.numPoints (.inl s))} (h : z ≠ z') :
    w.toJacobiDiagram.skeletonGraph.mate (.inr z) = .inr z' ↔
      placeChord w z = placeChord w z' := by
  set a : w.toJacobiDiagram.Ends := .inr (.inl ⟨.inl z.1, z.2⟩)
  set b : w.toJacobiDiagram.Ends := .inr (.inl ⟨.inl z'.1, z'.2⟩)
  have hne : b ≠ a := fun e => h.symm (by
    have := congrArg w.toJacobiDiagram.skeletonPorts e
    exact Sum.inr_injective (this : (Sum.inr z' : LeggedPort _ _) = Sum.inr z))
  have hlab := w.isEdgeLabelling_toJacobiDiagram
  have ha : ChordWord.wordLabel w.word a = some (placeChord w z) :=
    w.wordLabel_point ⟨.inl z.1, z.2⟩
  have hb : ChordWord.wordLabel w.word b = some (placeChord w z') :=
    w.wordLabel_point ⟨.inl z'.1, z'.2⟩
  rw [show (Sum.inr z : LeggedPort _ _) = w.toJacobiDiagram.skeletonPorts a from rfl,
    JacobiDiagram.skeletonGraph_mate,
    show (Sum.inr z' : LeggedPort _ _) = w.toJacobiDiagram.skeletonPorts b from rfl,
    w.toJacobiDiagram.skeletonPorts.injective.eq_iff]
  refine ⟨fun e => Option.some_injective _ ?_, fun e => hlab.2 a b hne ?_⟩
  · rw [← ha, ← hb, ← e, hlab.1]
  · rw [ha, hb, e]

/-- A placed graph of chords is the class of the word it carries. -/
theorem circleClass_ofFramed_mk_eq_classOn {L V : Type} [Fintype L] [DecidableEq L]
    [Fintype V] [IsEmpty V] (q : Placing (Fin k) L) (G : LeggedGraph V L) (c : L → Fin i)
    (hc : ∀ l l', l ≠ l' → (G.mate (.inr l) = .inr l' ↔ c l = c l'))
    (U : ChordWord (Skeleton.circles k) (Fin i)) (hU : ∀ s, U.word (.inl s) = (q.legs s).map c) :
    LoopExpansion.circleClass R k (ChordDiagram.Space.ofFramed k i R
        (FramedChordSpace.ofDiagram R (Canon.FiniteType.ChordDiagram.mk U))) =
      q.classOn R (fun _ => SiteKind.circle)
        ((Space.legged R L).symm (LeggedGraph.cls R G)) := by
  classical
  rw [ChordDiagram.Space.ofFramed_ofDiagram, ChordDiagram.OnCircles.ofOther_mk,
    ← ChordDiagram.Space.ofWords_of_isCode, Space.legged_symm_cls, Placing.classOn_cls, dif_pos
      (show ∀ v, ∃ l, (Diagram.ofLegged G).Linked (Sum.inl v) (Sum.inr l) from isEmptyElim)]
  set D := q.diagram (Diagram.ofLegged G) (fun v => isEmptyElim v)
  have : IsEmpty D.V := inferInstanceAs (IsEmpty V)
  have hw : ChordDiagram.otherWords U = fun s => (D.legs s).map fun l => (c l : ℕ) := by
    funext s
    rw [ChordDiagram.otherWords, hU s, List.map_map]
    rfl
  rw [hw]
  exact LoopExpansion.circleClass_ofWords_map_legs R D (fun l => (c l : ℕ))
    (fun l l' hl => Fin.val_inj.trans (hc l l' hl).symm)
    (hw ▸ ChordDiagram.isCode_otherWords U)

end Words

variable [Algebra ℚ R]

/-- The points of two words, placed on the circles of their union. -/
def unionPlacing {a b c i j : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c)
    (w : ChordWord (Skeleton.circles a) (Fin i)) (v : ChordWord (Skeleton.circles b) (Fin j)) :
    Placing (Fin c) ((Σ s, Fin (w.toJacobiDiagram.numPoints (.inl s))) ⊕
      Σ t, Fin (v.toJacobiDiagram.numPoints (.inl t))) where
  legs x := (e.symm x).elim (fun s => (placeList w s).map .inl) fun t => (placeList v t).map .inr
  legs_nodup x := by
    rcases e.symm x with s | t
    · exact (nodup_placeList w s).map Sum.inl_injective
    · exact (nodup_placeList v t).map Sum.inr_injective
  legs_disjoint x y h l hx hy := by
    refine h (e.symm.injective ?_)
    generalize e.symm x = X at hx ⊢
    generalize e.symm y = Y at hy ⊢
    rcases X with s | s <;> rcases Y with t | t <;>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx <;> obtain ⟨q, hq, hpq⟩ := List.mem_map.1 hy
    · cases hpq
      rw [← fst_eq_of_mem_placeList w hp, ← fst_eq_of_mem_placeList w hq]
    · cases hpq
    · cases hpq
    · cases hpq
      rw [← fst_eq_of_mem_placeList v hp, ← fst_eq_of_mem_placeList v hq]
  legs_cover := by
    rintro (⟨s, p⟩ | ⟨t, p⟩)
    · exact ⟨e (.inl s), by simp [placeList]⟩
    · exact ⟨e (.inr t), by simp [placeList]⟩

/-- The points of a word on one circle, kept. -/
def onePlacing {j : ℕ} (v : ChordWord (Skeleton.circles 1) (Fin j)) :
    Placing Unit (Σ t, Fin (v.toJacobiDiagram.numPoints (.inl t))) where
  legs _ := placeList v 0
  legs_nodup _ := nodup_placeList v 0
  legs_disjoint _ _ h := absurd (Subsingleton.elim _ _) h
  legs_cover := fun ⟨t, p⟩ => ⟨(), by
    obtain rfl := Subsingleton.elim t 0
    simp [placeList]⟩

variable {m n i j d : ℕ} (x : Fin (m + 1))

/-- The value of a diagram on one circle alone. -/
theorem relativeIota_one_eq_classOn (v : ChordWord (Skeleton.circles 1) (Fin j)) :
    relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 (-(2 * n : R)) n (fun _ => Or.inr rfl)
        (LoopExpansion.circleClass R 1 (ChordDiagram.Space.ofFramed 1 j R
          (FramedChordSpace.ofDiagram R (Canon.FiniteType.ChordDiagram.mk v)))) =
      (onePlacing v).classOn R (fun _ => SiteKind.circle)
        ((Space.legged R _).symm (LeggedGraph.cls R v.toJacobiDiagram.skeletonGraph)) := by
  classical
  set A := Σ s : Fin 0, Fin (0 : ℕ)
  set B := Σ t, Fin (v.toJacobiDiagram.numPoints (.inl t))
  set G := v.toJacobiDiagram.skeletonGraph
  let q : Placing (Fin 1) B := { (onePlacing v) with
    legs := placeList v
    legs_nodup := nodup_placeList v
    legs_disjoint := fun _ _ h => absurd (Subsingleton.elim _ _) h
    legs_cover := fun ⟨t, p⟩ => ⟨t, by simp [placeList]⟩ }
  have : IsEmpty (Fin v.toJacobiDiagram.numVertices) := Fin.isEmpty'
  rw [circleClass_ofFramed_mk_eq_classOn q G (placeChord v)
      (fun l l' hl => skeletonGraph_mate_iff v hl) v fun s => (map_placeChord_placeList v s).symm,
    relativeIota_classOn (0 : Fin 1) (-(2 * n : R)) n (fun _ => Or.inr rfl) q
      (Equiv.emptySum A B).symm (a := fun _ => 0) (Equiv.refl A) (onePlacing v) (fun s => s.elim0)
      (SiteKind.SameLegs.of_eq _ (by simp [q, onePlacing]))]
  have hu : mapLegsCls R (Equiv.emptySum A B).symm (LeggedGraph.cls R G) =
      unionCls R (mapLegsCls R (Equiv.equivEmpty A).symm (LeggedGraph.cls R emptyLegged))
        (LeggedGraph.cls R G) := by
    rw [unionCls_mapLegsCls_left,
      unionCls_comm (LeggedGraph.cls R G) (LeggedGraph.cls R emptyLegged),
      LeggedGraph.unionCls_emptyLegged, mapLegsCls_trans, mapLegsCls_trans]
    exact congrArg (fun π => mapLegsCls R π _) (Equiv.ext fun _ => rfl)
  simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hu, mapLegsCls_refl, partialPairCls_unionCls, classOn_unionCls_eq_smul]
  refine (congrArg (· • _) ?_).trans (one_smul R _)
  rw [Canon.FiniteType.LMO.circleForests, familyCls]
  simp only [pairCls, LinearMap.compr₂_apply, mapLegsCls_cls, unionCls_cls, joinLegsCls_cls,
    joinValue, map_smul, smul_eq_mul]
  rw [emptyCoefficient_cls, if_pos (by simp), mul_one, numJoinCircles, numCircles,
    Nat.card_eq_zero.2 (Or.inl ⟨fun c => ?_⟩), pow_zero]
  obtain ⟨⟨p⟩, -⟩ := c
  rcases p with ⟨(e | e), _⟩ | ((⟨s, _⟩ | ⟨s, _⟩) | e)
  exacts [e.elim, e.elim, s.elim0, s.elim0, e.elim]

/-- **The relative value of a union.** Only the coefficient of the empty graph of the removed
part remains. -/
theorem relativeIota_union (e : Fin m ⊕ Fin 1 ≃ Fin (m + 1))
    (he : ∀ s, e (.inl s) = x.succAbove s) (hij : i + j = d)
    (X : FramedChordSpace R (Skeleton.circles m) i)
    (Y : FramedChordSpace R (Skeleton.circles 1) j) :
    relativeIota R (fun _ : Fin (m + 1) => SiteKind.circle) x (-(2 * n : R)) n
        (fun _ => Or.inr rfl) (LoopExpansion.circleClass R (m + 1)
          (ChordDiagram.Space.ofFramed (m + 1) d R (FramedChordSpace.union e hij X Y))) =
      emptyCoefficient R (TrivalentSpace.ofTrivalent (LMO.iotaChord R n m i X)) •
        relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 (-(2 * n : R)) n (fun _ => Or.inr rfl)
          (LoopExpansion.circleClass R 1 (ChordDiagram.Space.ofFramed 1 j R Y)) := by
  classical
  induction X using FramedChordSpace.induction_on with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX', add_smul]
  | smul r X hX => simp only [map_smul, LinearMap.smul_apply, hX, smul_smul, smul_eq_mul]
  | diagram D =>
  induction Y using FramedChordSpace.induction_on with
  | zero => simp
  | add Y Y' hY hY' => simp only [map_add, hY, hY', smul_add]
  | smul r Y hY => simp only [map_smul, hY, smul_comm r]
  | diagram E =>
  obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
  obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
  have hx : e (.inr 0) = x := by
    rcases Fin.eq_self_or_eq_succAbove x (e (.inr 0)) with h | ⟨s, h⟩
    · exact h
    · exact absurd (e.injective (h.trans (he s).symm)) Sum.inr_ne_inl
  let u : ChordWord (Skeleton.circles (m + 1)) (Fin i ⊕ Fin j) :=
    ⟨ChordWord.unionWord e w.word v.word, ChordWord.count_unionWord w.count_eq_two v.count_eq_two⟩
  have hd : Fintype.card (Fin i ⊕ Fin j) = d := by simp [hij]
  set E₀ := Fintype.equivFinOfCardEq hd
  set GA := w.toJacobiDiagram.skeletonGraph
  set GB := v.toJacobiDiagram.skeletonGraph
  have : IsEmpty (Fin w.toJacobiDiagram.numVertices) := Fin.isEmpty'
  have : IsEmpty (Fin v.toJacobiDiagram.numVertices) := Fin.isEmpty'
  let c := fun z => E₀ (Sum.map (placeChord w) (placeChord v) z)
  have hc : ∀ l l', l ≠ l' → ((GA.union GB).mate (.inr l) = .inr l' ↔ c l = c l') := by
    intro l l' hl
    rw [show c l = c l' ↔ _ from E₀.injective.eq_iff]
    rcases l with z | z
    · rw [show (Sum.inr (Sum.inl z) : LeggedPort _ _) = unionPorts (.inl (.inr z)) from rfl,
        union_mate_inl]
      rcases l' with z' | z'
      · rw [show (Sum.inr (Sum.inl z') : LeggedPort _ _) = unionPorts (.inl (.inr z')) from rfl,
          unionPorts.injective.eq_iff, Sum.inl.injEq,
          skeletonGraph_mate_iff w fun e => hl (congrArg _ e)]
        simp
      · rw [show (Sum.inr (Sum.inr z') : LeggedPort _ _) = unionPorts (.inr (.inr z')) from rfl,
          unionPorts.injective.eq_iff]
        simp
    · rw [show (Sum.inr (Sum.inr z) : LeggedPort _ _) = unionPorts (.inr (.inr z)) from rfl,
        union_mate_inr]
      rcases l' with z' | z'
      · rw [show (Sum.inr (Sum.inl z') : LeggedPort _ _) = unionPorts (.inl (.inr z')) from rfl,
          unionPorts.injective.eq_iff]
        simp
      · rw [show (Sum.inr (Sum.inr z') : LeggedPort _ _) = unionPorts (.inr (.inr z')) from rfl,
          unionPorts.injective.eq_iff, Sum.inr.injEq,
          skeletonGraph_mate_iff v fun e => hl (congrArg _ e)]
        simp
  have hwords : ∀ s, (u.relabel E₀).word (.inl s) = ((unionPlacing e w v).legs s).map c := by
    intro s
    change (ChordWord.unionWord e w.word v.word (.inl s)).map E₀ = _
    simp only [ChordWord.unionWord, unionPlacing, Sum.elim_inl]
    rcases e.symm s with t | t
    · simp only [Sum.elim_inl, ← map_placeChord_placeList w t, List.map_map]
      rfl
    · simp only [Sum.elim_inr, ← map_placeChord_placeList v t, List.map_map]
      rfl
  rw [FramedChordSpace.union_ofDiagram, ChordDiagram.unionClass_mk,
    show ChordWord.classOf R d (ChordWord.unionWord e w.word v.word) =
      ChordWord.classOf R d u.word from rfl, ChordWord.classOf_word u hd, ChordWord.diagram,
    circleClass_ofFramed_mk_eq_classOn (unionPlacing e w v) (GA.union GB) c hc (u.relabel E₀)
      hwords,
    ← unionCls_cls, relativeIota_classOn_union x (-(2 * n : R)) n (fun _ => Or.inr rfl)
      (unionPlacing e w v) (Equiv.refl _) (onePlacing v) (fun s => ?_) ?_,
    relativeIota_one_eq_classOn]
  · rw [mapLegsCls_refl, LMO.iotaChord_ofDiagram, LMO.iotaDiagram,
      TrivalentSpace.ofTrivalent_ofLegged, pairCls_comm]
  · refine SiteKind.SameLegs.of_eq _ ?_
    simp only [unionPlacing, ← hx, Equiv.symm_apply_apply, Sum.elim_inr, onePlacing]
  · rw [List.ofFn_eq_map]
    simp only [unionPlacing, ← he, Equiv.symm_apply_apply, Sum.elim_inl, placeList, List.map_map]
    exact List.IsRotated.refl _

/-- The forests vanish when a circle has fewer than `2 n` points. -/
theorem circleForests_eq_zero : ∀ {m : ℕ} (a : Fin m → ℕ) (s : Fin m), a s < 2 * n →
    Canon.FiniteType.LMO.circleForests R n a = 0
  | 0, _, s, _ => s.elim0
  | m + 1, a, s, h => by
    rw [Canon.FiniteType.LMO.circleForests, familyCls_succ]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨t, rfl⟩
    · simp [Canon.FiniteType.LMO.forest_eq_zero (R := R) h]
    · have ih := circleForests_eq_zero (fun i => a i.succ) t h
      rw [Canon.FiniteType.LMO.circleForests] at ih
      simp [ih]

/-- The coefficient of the empty graph sees only `n` chords for each replaced circle. -/
theorem emptyCoefficient_iotaChord_eq_zero (h : i ≠ n * m)
    (X : FramedChordSpace R (Skeleton.circles m) i) :
    emptyCoefficient R (TrivalentSpace.ofTrivalent (LMO.iotaChord R n m i X)) = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · induction X using FramedChordSpace.induction_on with
    | diagram D =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨s, hs⟩ : ∃ s : Fin m, w.toJacobiDiagram.numPoints (.inl s) < 2 * n := by
        by_contra hn
        push Not at hn
        have h2 := Canon.FiniteType.LMO.two_mul_degree_circles w.toJacobiDiagram
        have hle : ∑ _s : Fin m, 2 * n ≤ ∑ s : Fin m, w.toJacobiDiagram.numPoints (.inl s) :=
          Finset.sum_le_sum fun s _ => hn s
        rw [w.degree_toJacobiDiagram, Fintype.card_fin,
          show w.toJacobiDiagram.numVertices = 0 from rfl] at h2
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        nlinarith
      rw [LMO.iotaChord_ofDiagram, LMO.iotaDiagram, circleForests_eq_zero _ s hs, map_zero,
        map_zero, map_zero, map_zero]
    | zero => simp
    | add X Y hX hY => simp [map_add, hX, hY]
    | smul r X hX => simp [map_smul, hX]
  · rw [emptyCoefficient_ofTrivalent, degreeProj_eq_zero_of_mem le_rfl
      (LMO.iotaChord_mem_degreeGTIdeal (j := 0) (by omega) X), map_zero]

/-- **The relative value of a split union of series.** -/
theorem relativeIota_unionSeries (e : Fin m ⊕ Fin 1 ≃ Fin (m + 1))
    (he : ∀ s, e (.inl s) = x.succAbove s) (X : ∀ d, FramedChordSpace R (Skeleton.circles m) d)
    (Y : ∀ d, FramedChordSpace R (Skeleton.circles 1) d) (d : ℕ) :
    relativeIota R (fun _ : Fin (m + 1) => SiteKind.circle) x (-(2 * n : R)) n
        (fun _ => Or.inr rfl) (LoopExpansion.circleClass R (m + 1)
          (ChordDiagram.Space.ofFramed (m + 1) d R (FramedChordSpace.unionSeries e X Y d))) =
      ∑ p ∈ Finset.antidiagonal d,
        emptyCoefficient R (TrivalentSpace.ofTrivalent (LMO.iotaChord R n m p.1 (X p.1))) •
        relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 (-(2 * n : R)) n (fun _ => Or.inr rfl)
          (LoopExpansion.circleClass R 1 (ChordDiagram.Space.ofFramed 1 p.2 R (Y p.2))) := by
  rw [FramedChordSpace.unionSeries, map_sum, map_sum, map_sum]
  simp only [relativeIota_union x e he]
  exact Finset.sum_attach (Finset.antidiagonal d) fun p =>
    emptyCoefficient R (TrivalentSpace.ofTrivalent (LMO.iotaChord R n m p.1 (X p.1))) •
      relativeIota R (fun _ : Fin 1 => SiteKind.circle) 0 (-(2 * n : R)) n (fun _ => Or.inr rfl)
        (LoopExpansion.circleClass R 1 (ChordDiagram.Space.ofFramed 1 p.2 R (Y p.2)))

end SkeinStructure.NullType

end
