import Canon.Lemmas.BarNatan.DegreeRigid
import Canon.Lemmas.BarNatan.ReductionCheck

/-!
# The identities around a circle hold for every circle

The homotopies that contract a circle in the cube of a diagram rest on the identities
`BarNatan.CircleIds` between composites of cobordisms: the cap and the cup of the circle, the two
saddles that create and merge it, and the four terms of the `4Tu` relation.  The cobordisms
involved are determined by their degrees and by one connection between their ports
(`Canon/Lemmas/BarNatan/DegreeRigid.lean`), so the identities hold for every circle that the two
saddles join to different arcs (`BarNatan.CircleIds.of_rel`).

A cobordism made of disks is determined by its degree alone (`BarNatan.Cobordism.eq_disks`).
-/

namespace BarNatan

open Finset

variable {k : ℕ}

/-- Two boundary points have the same first point of their circle exactly when they lie on the same
circle. -/
theorem Smoothing.circleStart_eq_iff (O O' : Smoothing k) (i j : Fin k) :
    O.circleStart O' i = O.circleStart O' j ↔ O.SameCircle O' i j := by
  have heq := Smoothing.sameCircle_equivalence O O'
  refine ⟨fun e => ?_, fun e => congrArg (List.find? · (List.finRange k)) (funext fun _ =>
    decide_eq_decide.2 ⟨heq.trans (heq.symm e), heq.trans e⟩)⟩
  obtain ⟨x, hx⟩ : ∃ x, O.circleStart O' i = some x := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨i, List.mem_finRange i, decide_eq_true (heq.refl i)⟩)
  have h1 := List.find?_some hx
  have h2 := List.find?_some (e.symm.trans hx)
  exact heq.trans (of_decide_eq_true h1) (heq.symm (of_decide_eq_true h2))

namespace Cobordism

variable {O O' O'' : Smoothing k}

/-- Two ports lie on one disk exactly when they lie on one circle. -/
theorem disks_rel_iff (x y : Port O O') :
    (disks O O').rel.r x y ↔ circlePort O O' x = circlePort O O' y := by
  change O.circleLabel O' x = O.circleLabel O' y ↔ _
  rcases x with i | l <;> rcases y with j | m
  · rw [circlePort_inl_eq_iff, ← O.circleStart_eq_iff]
    exact Sum.inl_injective.eq_iff
  all_goals simp [Smoothing.circleLabel, circlePort]

/-- The degree of the cobordism made of disks. -/
theorem degree_disks (O O' : Smoothing k) :
    (disks O O').degree = circleNum O O' + (Fintype.card O.Loop + Fintype.card O'.Loop) -
      (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
  rw [(disks O O').degree_eq_card_labels (circlePort O O') disks_rel_iff
    (fun x => by rcases x with i | l <;> rfl) rfl, card_image_circlePort]
  unfold boundaryNum
  push_cast
  ring

/-- The disks between smoothings with the same arcs: one unit of degree for every loop. -/
theorem degree_disks_of_pair_eq (h : ∀ q, O.pair q = O'.pair q) :
    (disks O O').degree = Fintype.card O.Loop + Fintype.card O'.Loop := by
  rw [degree_disks, circleNum_eq_of_pair_eq h]
  ring

/-- The disks between smoothings whose arcs are those of the two ends of a saddle. -/
theorem degree_disks_of_saddle {P P' : Smoothing k} [IsEmpty P.Loop] [IsEmpty P'.Loop]
    {C : Cobordism P P'} (hC : C.closed = 0) (hd : C.degree = -1) (h : ∀ q, O.pair q = P.pair q)
    (h' : ∀ q, O'.pair q = P'.pair q) :
    (disks O O').degree = Fintype.card O.Loop + Fintype.card O'.Loop - 1 := by
  rw [degree_disks, circleNum_congr h h', ← C.circleNum_add_one_eq hC hd]
  push_cast
  ring

/-- A cobordism without closed components is made of disks as soon as its degree is theirs. -/
theorem eq_disks (C : Cobordism O O') (hC : C.closed = 0) (hd : (disks O O').degree ≤ C.degree) :
    C = disks O O' := by
  have h := degree_disks O O'
  exact C.eq_of_circleNum_le _ hC rfl (by omega) (by omega)

/-- The first ends of the arcs of a smoothing are half of the boundary points. -/
theorem card_image_min_pair (O : Smoothing k) :
    (univ.image fun q : Fin k => min q (O.pair q)).card =
      (univ.filter fun i : Fin k => Even (i : ℕ)).card := by
  rw [← circleNum_eq_of_pair_eq (O := O) (O' := O) fun _ => rfl, circleNum_eq,
    ← card_image_filter_eq_card_image]
  refine congrArg (fun u : Fin k → Finset (Fin k) => (univ.image u).card)
    (funext fun i => filter_congr fun j _ => ?_)
  rw [O.sameCircle_self_iff]
  exact min_apply_eq_iff O.pair_pair i j

/-- The surface behind the `4Tu` relation of a smoothing with one loop has degree at least `-2`. -/
theorem neg_two_le_degree_punctured (O : Smoothing k) (hO : Fintype.card O.Loop = 1)
    (x y : Fin k) : -2 ≤ (punctured O x y).degree := by
  set f : Port (O.addLoops 4) O → ℕ := puncturedLabel (fun q => min (q : ℕ) (O.pair q)) k (k + 1)
    (min (x : ℕ) (O.pair x)) (min (y : ℕ) (O.pair y))
  have h1 : (punctured O x y).degree = 2 * ((univ.image f).card : ℤ) -
      boundaryNum (O.addLoops 4) O :=
    degree_eq_card_labels _ f (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  have h2 : ((univ.image fun q : Fin k => min q (O.pair q)).map Fin.valEmbedding) ∪ {k, k + 1} ⊆
      univ.image f := by
    obtain ⟨l⟩ : Nonempty O.Loop := Fintype.card_pos_iff.1 (by omega)
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨w, hw, rfl⟩ := mem_map.1 hv
      obtain ⟨q, -, rfl⟩ := mem_image.1 hw
      exact mem_image.2 ⟨Sum.inl q, mem_univ _, (Fin.coe_min q (O.pair q)).symm⟩
    · rcases mem_insert.1 hv with rfl | hv
      · exact mem_image.2 ⟨Sum.inr (Sum.inl (Sum.inl l)), mem_univ _, rfl⟩
      · exact mem_image.2 ⟨Sum.inr (Sum.inr l), mem_univ _, (mem_singleton.1 hv).symm⟩
  have h3 := card_le_card h2
  rw [card_union_of_disjoint, card_map, card_image_min_pair, card_pair (by omega)] at h3
  · have h5 : circleNum (O.addLoops 4) O = _ := circleNum_eq_of_pair_eq fun _ => rfl
    have h7 : Fintype.card (O.addLoops 4).Loop = Fintype.card O.Loop + 4 :=
      (Fintype.card_sum (α := O.Loop) (β := Fin 4)).trans (by rw [Fintype.card_fin])
    unfold boundaryNum at h1
    omega
  · refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨w, -, rfl⟩ := mem_map.1 hv
    have := w.isLt
    simp at hv'
    omega

/-- The cobordism with a tube between two of four new loops and disks on the two others has degree
at least `2`, for a smoothing with one loop. -/
theorem two_le_degree_tube (O : Smoothing k) (hO : Fintype.card O.Loop = 1) (a b : Fin 4) :
    2 ≤ (tube O a b).degree := by
  have h1 : (tube O a b).degree = 2 * ((univ.image (tubeLabel O a b)).card : ℤ) -
      boundaryNum O (O.addLoops 4) :=
    degree_eq_card_labels _ _ (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
  have h2 : (univ.image fun q : Fin k => min q (O.pair q)).disjSum
      ((univ : Finset O.Loop).disjSum (univ.erase b)) ⊆ univ.image (tubeLabel O a b) := by
    intro v hv
    rcases mem_disjSum.1 hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨q, -, rfl⟩ := mem_image.1 hw
      exact mem_image.2 ⟨Sum.inl q, mem_univ _, rfl⟩
    · rcases mem_disjSum.1 hw with ⟨l, -, rfl⟩ | ⟨j, hj, rfl⟩
      · exact mem_image.2 ⟨Sum.inr (Sum.inl l), mem_univ _, rfl⟩
      · exact mem_image.2 ⟨Sum.inr (Sum.inr (Sum.inr j)), mem_univ _,
          congrArg (fun i => Sum.inr (Sum.inr i)) (if_neg (ne_of_mem_erase hj))⟩
  have h3 := card_le_card h2
  rw [card_disjSum, card_disjSum, card_image_min_pair, card_univ, card_erase_of_mem (mem_univ b),
    card_univ, Fintype.card_fin] at h3
  have h5 : circleNum O (O.addLoops 4) = _ := circleNum_eq_of_pair_eq fun _ => rfl
  have h7 : Fintype.card (O.addLoops 4).Loop = Fintype.card O.Loop + 4 :=
    (Fintype.card_sum (α := O.Loop) (β := Fin 4)).trans (by rw [Fintype.card_fin])
  unfold boundaryNum at h1
  omega

/-- The ports that the four holes of the surface behind the `4Tu` relation lie next to: the loop at
the bottom, the loop at the top, and the boundary points `x` and `y`. -/
def holePortOf {O : Smoothing k} (l : O.Loop) (x y : Fin k) : Fin 4 → Port O O :=
  ![Sum.inr (Sum.inl l), Sum.inr (Sum.inr l), Sum.inl x, Sum.inl y]

/-- In the stack of a cobordism of the `4Tu` relation and the surface behind it, a hole is joined
to the port that it lies next to. -/
theorem glue_tube_punctured {O : Smoothing k} (l : O.Loop) (x y : Fin k) (a b j : Fin 4) :
    ((tube O a b).glue (punctured O x y)).r (Sum.inr (Sum.inr (Sum.inl (Sum.inr j))))
      (keepPort (O.addLoops 4) (holePortOf l x y j)) := by
  have h0 : ((tube O a b).glue (punctured O x y)).r (Sum.inr (Sum.inr (Sum.inl (Sum.inl l))))
      (Sum.inr (Sum.inl l)) :=
    ((tube O a b).glue (punctured O x y)).symm ((tube O a b).glue_lowPort (punctured O x y)
      (p := Sum.inr (Sum.inl l)) (q := Sum.inr (Sum.inr (Sum.inl l))) rfl)
  have h1 : ∀ p q, (punctured O x y).rel.r p q → ((tube O a b).glue (punctured O x y)).r
      (upPort O p) (upPort O q) := fun p q h => (tube O a b).glue_upPort (punctured O x y) h
  fin_cases j
  · exact ((tube O a b).glue (punctured O x y)).trans
      (h1 (Sum.inr (Sum.inl (Sum.inr 0))) (Sum.inr (Sum.inl (Sum.inl l))) rfl) h0
  · exact h1 (Sum.inr (Sum.inl (Sum.inr 1))) (Sum.inr (Sum.inr l)) rfl
  · exact h1 (Sum.inr (Sum.inl (Sum.inr 2))) (Sum.inl x) rfl
  · exact h1 (Sum.inr (Sum.inl (Sum.inr 3))) (Sum.inl y) rfl

/-- **The terms of the `4Tu` relation of a smoothing with one loop.**  The surface behind the
relation, with a tube between two of its holes and disks on the two others, is the only cobordism of
degree at least `0` without closed components that joins the ports next to these two holes. -/
theorem tube_comp_punctured_eq {O : Smoothing k} {l : O.Loop} (hl : ∀ m, m = l) {x y : Fin k}
    (a b : Fin 4) (hab : circlePort O O (holePortOf l x y a) ≠ circlePort O O (holePortOf l x y b))
    (E : Cobordism O O) (hE : E.closed = 0) (hd : 0 ≤ E.degree)
    (h : E.rel.r (holePortOf l x y a) (holePortOf l x y b)) :
    (tube O a b).comp (punctured O x y) = E := by
  have hcard : Fintype.card O.Loop = 1 := Fintype.card_eq_one_iff.2 ⟨l, hl⟩
  have hc := circleNum_eq_of_pair_eq (O := O) (O' := O) fun _ => rfl
  have h1 := neg_two_le_degree_punctured O hcard x y
  have h2 := two_le_degree_tube O hcard a b
  have h3 := (tube O a b).degree_comp (punctured O x y)
  refine eq_of_rel_of_circleNum_le _ _ (closed_comp_eq_zero _ _ rfl rfl fun m => ?_) hE hab ?_ h
    (by omega) (by omega)
  · rcases m with m | j
    · exact ⟨Sum.inr (Sum.inl m), ((tube O a b).glue _).symm ((tube O a b).glue_lowPort _
        (p := Sum.inr (Sum.inl m)) (q := Sum.inr (Sum.inr (Sum.inl m))) rfl)⟩
    · exact ⟨_, glue_tube_punctured l x y a b j⟩
  · have h4 : ((tube O a b).glue (punctured O x y)).r (Sum.inr (Sum.inr (Sum.inl (Sum.inr a))))
        (Sum.inr (Sum.inr (Sum.inl (Sum.inr b)))) :=
      (tube O a b).glue_lowPort _ (p := Sum.inr (Sum.inr (Sum.inr a)))
        (q := Sum.inr (Sum.inr (Sum.inr b)))
        (congrArg (fun i => Sum.inr (Sum.inr i)) ((by split_ifs <;> rfl :
          (if a = b then a else a) = a).trans (if_pos rfl).symm))
    exact ((tube O a b).glue _).trans (((tube O a b).glue _).symm (glue_tube_punctured l x y a b a))
      (((tube O a b).glue _).trans h4 (glue_tube_punctured l x y a b b))

/-- A composite along a smoothing without loops is made of disks as soon as its degree is theirs. -/
theorem compSearch_eq_disks [IsEmpty O'.Loop] (C : Cobordism O O') (C' : Cobordism O' O'')
    (hC : C.closed = 0) (hC' : C'.closed = 0) (hd : (disks O O'').degree ≤ C.degree + C'.degree) :
    C.compSearch C' = disks O O'' := by
  rw [← comp_eq_compSearch]
  exact eq_disks _ (closed_comp_eq_zero _ _ hC hC' fun m => isEmptyElim m)
    (hd.trans (C.degree_comp C').ge)

end Cobordism

open Cobordism in
/-- **The identities behind the homotopy that contracts a circle hold for every circle.**  Let the
smoothing `Cc` have one loop `l`, and `A₀` and `A₁` the same arcs and no loop.  Let `aC` and `dC`
be cobordisms of degree `-1` without closed components that join the loop to the arcs through `y`
and through `x`, and let these arcs be different.  Then the identities `BarNatan.CircleIds` hold. -/
theorem CircleIds.of_rel {A₀ Cc A₁ : Smoothing k} [IsEmpty A₀.Loop] [IsEmpty A₁.Loop]
    {l : Cc.Loop} (hl : ∀ m, m = l) (h₀ : ∀ q, A₀.pair q = Cc.pair q)
    (h₁ : ∀ q, A₁.pair q = Cc.pair q) {aC : Cobordism A₀ Cc} {dC : Cobordism Cc A₁}
    (ha : aC.closed = 0) (hd : dC.closed = 0) (hda : aC.degree = -1) (hdd : dC.degree = -1)
    {x y : Fin k} (hy : aC.rel.r (Sum.inr (Sum.inr l)) (Sum.inl y))
    (hx : dC.rel.r (Sum.inr (Sum.inl l)) (Sum.inl x)) (hxy : ¬ (y = x ∨ y = Cc.pair x)) :
    CircleIds aC dC (disks Cc A₀) (disks A₁ Cc) (punctured Cc x y) := by
  have hcard : Fintype.card Cc.Loop = 1 := Fintype.card_eq_one_iff.2 ⟨l, hl⟩
  have hδ : (disks Cc A₀).degree = 1 := by
    rw [degree_disks_of_pair_eq fun q => (h₀ q).symm, hcard, Fintype.card_eq_zero]
    rfl
  have hβ : (disks A₁ Cc).degree = 1 := by
    rw [degree_disks_of_pair_eq h₁, hcard, Fintype.card_eq_zero]
    rfl
  have hcδ : ((disks Cc A₀).comp aC).closed = 0 :=
    closed_comp_eq_zero _ _ rfl ha fun m => isEmptyElim m
  have hcβ : (dC.comp (disks A₁ Cc)).closed = 0 :=
    closed_comp_eq_zero _ _ hd rfl fun m => isEmptyElim m
  have hdδ : ((disks Cc A₀).comp aC).degree = 0 := by
    rw [degree_comp, hδ, hda]
    rfl
  have hdβ : (dC.comp (disks A₁ Cc)).degree = 0 := by
    rw [degree_comp, hβ, hdd]
    rfl
  have hrδ : ((disks Cc A₀).comp aC).rel.r (Sum.inr (Sum.inr l)) (Sum.inl y) :=
    (disks Cc A₀).glue_upPort aC hy
  have hrβ : (dC.comp (disks A₁ Cc)).rel.r (Sum.inr (Sum.inl l)) (Sum.inl x) :=
    dC.glue_lowPort (disks A₁ Cc) hx
  have hne : ∀ (m : Cc.Loop ⊕ Cc.Loop) (i : Fin k),
      circlePort Cc Cc (Sum.inr m) ≠ circlePort Cc Cc (Sum.inl i) := fun _ _ h => nomatch h
  unfold CircleIds
  simp only [← comp_eq_compSearch]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine eq_of_neg_one_le_degree _ _ (closed_comp_eq_zero _ _ ha rfl fun m => ?_) rfl ?_ ?_
    · exact ⟨Sum.inl y, hl m ▸ aC.glue_lowPort _ hy⟩
    · rw [degree_comp, hda, hδ]
      decide
    · rw [degree_id]
      decide
  · refine eq_of_neg_one_le_degree _ _ (closed_comp_eq_zero _ _ rfl hd fun m => ?_) rfl ?_ ?_
    · exact ⟨Sum.inl x, hl m ▸ (disks A₁ Cc).glue_upPort _ hx⟩
    · rw [degree_comp, hdd, hβ]
      decide
    · rw [degree_id]
      decide
  · refine zero_mem_closed_of_degree_pos _ ?_
    rw [degree_comp, hδ, hβ]
    decide
  · exact tube_comp_punctured_eq hl 0 1 (fun h => nomatch h) _ rfl (degree_id Cc).ge rfl
  · refine tube_comp_punctured_eq hl 2 3 (fun h => hxy ((Cc.sameCircle_self_iff x y).1
      ((circlePort_inl_eq_iff Cc Cc x y).1 h))) _ (closed_comp_eq_zero _ _ hcδ hcβ fun m =>
        ⟨Sum.inl y, hl m ▸ ((disks Cc A₀).comp aC).glue_lowPort _ hrδ⟩) ?_ ?_
    · rw [degree_comp, hdδ, hdβ]
      exact le_rfl
    · exact (((disks Cc A₀).comp aC).glue _).trans
        (((disks Cc A₀).comp aC).glue_upPort _ ((dC.comp (disks A₁ Cc)).rel.symm hrβ))
        (((disks Cc A₀).comp aC).glue_lowPort _ hrδ)
  · exact tube_comp_punctured_eq hl 0 2 (hne _ _) _ hcβ hdβ.ge hrβ
  · exact tube_comp_punctured_eq hl 1 3 (hne _ _) _ hcδ hdδ.ge hrδ

end BarNatan
