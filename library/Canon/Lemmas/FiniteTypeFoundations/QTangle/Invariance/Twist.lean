/-
Values of q-tangle diagrams with series on single components summed on.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Singles

/-!
# Values up to series on single components

A diagram has the value of another twisted by series on the components when a matching carries
the integral of that one, with the series summed on, to its integral. For stacks the series of
the pieces multiply along each component.

## Main definitions

* `FiniteTypeFoundations.singles`: series on single components.
* `FiniteTypeFoundations.QTangleDecomposition.TwistValue`: the same value up to these series.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.TwistValue.stack`: stacks.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue)

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] {R : Type*} [CommRing R]

/-- The product of the series `a x`, each on the component `x`. -/
def singles (a : X → CompletedChordAlgebra R (Fin 1)) : CompletedChordAlgebra R X :=
  (Finset.univ.toList.map fun x => pull R (singleStrand x) (a x)).prod

theorem singles_one : singles (1 : X → CompletedChordAlgebra R (Fin 1)) = 1 := by
  simp [singles]

/-- Series on the strands of two families, moved to their union. -/
theorem pull_singles_mul (a : Y → CompletedChordAlgebra R (Fin 1))
    (b : Z → CompletedChordAlgebra R (Fin 1)) (u : CompletedChordAlgebra R Y)
    (v : CompletedChordAlgebra R Z) :
    pull R (Sum.elim some fun _ => none) (singles a * u) *
        pull R (Sum.elim (fun _ => none) some) (singles b * v) =
      (((Finset.univ.toList.map Sum.inl ++ Finset.univ.toList.map Sum.inr).map fun t : Y ⊕ Z =>
        pull R (singleStrand t) (Sum.elim a b t)).prod) *
        (pull R (Sum.elim some fun _ => none) u * pull R (Sum.elim (fun _ => none) some) v) := by
  have h1 : pull R (Sum.elim some fun _ : Z => none) (singles a) =
      (Finset.univ.toList.map fun y => pull R (singleStrand (Sum.inl y : Y ⊕ Z)) (a y)).prod := by
    rw [singles, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
    rw [Function.comp_apply, CompletedChordAlgebra.pull_pull]
    refine congrArg (fun f => pull R f (a y)) (funext fun t => ?_)
    rcases t with y' | z <;> simp [singleStrand]
  have h2 : pull R (Sum.elim (fun _ : Y => none) some) (singles b) =
      (Finset.univ.toList.map fun z => pull R (singleStrand (Sum.inr z : Y ⊕ Z)) (b z)).prod := by
    rw [singles, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
    rw [Function.comp_apply, CompletedChordAlgebra.pull_pull]
    refine congrArg (fun f => pull R f (b z)) (funext fun t => ?_)
    rcases t with y | z' <;> simp [singleStrand]
  rw [map_mul, map_mul, h1, h2, List.map_append, List.prod_append, List.map_map, List.map_map]
  refine Commute.mul_mul_mul_comm ?_ _ _
  refine Commute.list_prod_right _ _ fun w hw => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.mp hw
  exact (QTangleDecomposition.commute_completed_pull_single _ _ _).symm

namespace QTangleDecomposition

variable [Algebra ℚ R]

/-- The integral with series on single components summed on. -/
def twisted (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))
    (a : X → CompletedChordAlgebra R (Fin 1)) :
    GradedCompletion.space (TangleSpace.degreePart R (skeletonKinds D.closed)) :=
  completedChordsToJacobi R D.closed (singles a * D.withNu Φ D.numMinima)

variable {D : QTangleDecomposition X} {D' : QTangleDecomposition Y} {D'' : QTangleDecomposition Z}
  {Φ : CompletedChordAlgebra R (Fin 3)} {a : X → CompletedChordAlgebra R (Fin 1)}

theorem twisted_one : D.twisted Φ 1 = D.integral Φ := by
  rw [twisted, singles_one, one_mul]
  rfl

/-- The diagram `D'` **has the value of `D` twisted by** the series `a`: they share their boundary
words and a matching carries the twisted integral of `D` to the integral of `D'`. -/
structure TwistValue (Φ : CompletedChordAlgebra R (Fin 3))
    (a : X → CompletedChordAlgebra R (Fin 1)) (D : QTangleDecomposition X) (D' : QTangleDecomposition Y) :
    Prop where
  /-- The top words agree. -/
  top : D.top = D'.top
  /-- The bottom words agree. -/
  bottom : D.bottom = D'.bottom
  /-- A matching carries the twisted integral to the integral. -/
  exists_matching : ∃ (π : Y ≃ X) (h : D.IsMatching D' π), ∀ d,
    (D'.integral Φ).1 d = TangleSpace.join R _ _ _ h.isJoining ((D.twisted Φ a).1 d)

theorem SameValue.twistValue (h : SameValue Φ D D') : TwistValue Φ 1 D D' :=
  ⟨h.top, h.bottom, by simpa only [twisted_one] using h.exists_matching⟩

theorem TwistValue.sameValue (h : TwistValue Φ 1 D D') : SameValue Φ D D' :=
  ⟨h.top, h.bottom, by simpa only [twisted_one] using h.exists_matching⟩

theorem TwistValue.trans_sameValue (h : TwistValue Φ a D D') (h' : SameValue Φ D' D'') :
    TwistValue Φ a D D'' := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  obtain ⟨ρ, hρ, e'⟩ := h'.exists_matching
  refine ⟨h.top.trans h'.top, h.bottom.trans h'.bottom, ρ.trans π, hπ.trans hρ, fun d => ?_⟩
  rw [e' d, e d, TangleSpace.join_join R hπ.isJoining hρ.isJoining (hπ.trans hρ).isJoining
    fun x => by simp]

omit [Fintype X] [Fintype Y] [Algebra ℚ R] in
/-- A matching carries the series of Jacobi diagrams of a chord series to that of the renamed
one. -/
theorem IsMatching.completedChordsToJacobi_glue {π : Y ≃ X} (hπ : D.IsMatching D' π)
    (w : CompletedChordAlgebra R X) (d : ℕ) :
    (completedChordsToJacobi R D'.closed
      (glue R (fun x => (π.symm x, 0)) (fun _ => false) w)).1 d =
        TangleSpace.join R _ _ _ hπ.isJoining ((completedChordsToJacobi R D.closed w).1 d) := by
  have hi : IsJoining (skeletonKinds fun _ : X => false) (skeletonKinds D'.closed)
      fun y => [π y] :=
    ⟨hπ.isJoining.toIsCutting, fun y => Or.inr ⟨fun _ _ => rfl,
      skeletonKinds_interval_or_circle D'.closed y⟩⟩
  rw [FiniteTypeFoundations.completedChordsToJacobi_glue
    (fun x x' hx => π.symm.injective (Prod.mk.inj hx).1) hi
    (fun y x hx => by simp_all) (fun y => ⟨[π y], SiteKind.SameLegs.refl _ _,
      List.pairwise_singleton _ _⟩), completedChordsToJacobi_apply,
    completedChordsToJacobi_apply, joinSpace_closeStrands hi hπ.isJoining,
    closeStrands_chordsToJacobi]

/-- A twisted value may start from any diagram with the same value, the series going with the
components. -/
theorem SameValue.trans_twistValue {a : Y → CompletedChordAlgebra R (Fin 1)}
    (h : SameValue Φ D D') (h' : TwistValue Φ a D' D'') :
    ∃ π : Y ≃ X, D.IsMatching D' π ∧ TwistValue Φ (a ∘ π.symm) D D'' := by
  obtain ⟨π, hπ, e⟩ := h.exists_matching
  obtain ⟨ρ, hρ, e'⟩ := h'.exists_matching
  refine ⟨π, hπ, h.top.trans h'.top, h.bottom.trans h'.bottom, ρ.trans π, hπ.trans hρ,
    fun d => ?_⟩
  rw [e' d]
  have hbase : completedChordsToJacobi R D'.closed (D'.withNu Φ D'.numMinima) =
      completedChordsToJacobi R D'.closed
        (glue R (fun x => (π.symm x, 0)) (fun _ => false) (D.withNu Φ D.numMinima)) :=
    Subtype.ext (funext fun e' => (e e').trans (hπ.completedChordsToJacobi_glue _ e').symm)
  have hs : glue R (fun x => (π.symm x, 0)) (fun _ => false)
      (singles (a ∘ π.symm) * D.withNu Φ D.numMinima) =
        singles a * glue R (fun x => (π.symm x, 0)) (fun _ => false)
          (D.withNu Φ D.numMinima) := by
    have h1 := glue_prod_single_mul (R := R) (p := fun x : X => (π.symm x, 0))
      (fun x x' hx => π.symm.injective (Prod.mk.inj hx).1) Finset.univ.toList id
      (a ∘ π.symm) (D.withNu Φ D.numMinima)
    refine h1.trans (congrArg (· * _) ?_)
    have hperm : (Finset.univ.toList.map π.symm).Perm Finset.univ.toList :=
      (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map π.symm.injective)
        (Finset.nodup_toList _)).mpr fun y => by simpa using π.symm.surjective y
    rw [singles, ← (hperm.map _).prod_eq' (List.pairwise_of_forall_mem_list fun u hu w _ => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hu
      exact commute_completed_pull_single _ _ _), List.map_map]
    rfl
  have hd : (D'.twisted Φ a).1 d =
      TangleSpace.join R _ _ _ hπ.isJoining ((D.twisted Φ (a ∘ π.symm)).1 d) := by
    simp only [twisted]
    rw [← hπ.completedChordsToJacobi_glue, hs]
    exact congrFun (congrArg Subtype.val
      (completedChordsToJacobi_singles_congr _ id a hbase)) d
  rw [hd, TangleSpace.join_join R hπ.isJoining hρ.isJoining (hπ.trans hρ).isJoining
    fun x => by simp]

variable {A : QTangleDecomposition Y} {B : QTangleDecomposition Z} {c : X → List (Y ⊕ Z)}

/-- **The twisted integral of a stack**: the series of the pieces multiply along a component. -/
theorem IsStack.twisted_eq (h : D.IsStack A B c) (a : Y → CompletedChordAlgebra R (Fin 1))
    (b : Z → CompletedChordAlgebra R (Fin 1)) (d : ℕ) :
    (D.twisted Φ fun x => ((c x).map (Sum.elim a b)).prod).1 d =
      joinSpace R h.joining (∑ q ∈ Finset.antidiagonal d,
        besideClosed A.closed B.closed ((A.twisted Φ a).1 q.1) ((B.twisted Φ b).1 q.2)) := by
  classical
  let : BEq (Y ⊕ Z) := instBEqOfDecidableEq
  choose site hsite using h.joining.toIsCutting.cover
  have hsite' : ∀ {x t}, t ∈ c x → site t = x := fun {x t} ht => by
    by_contra hne
    exact h.joining.toIsCutting.disjoint _ _ hne (hsite t) ht
  let p : Y ⊕ Z → X × ℕ := fun t => (site t, (c (site t)).idxOf t)
  have hp : Function.Injective p := by
    intro s t hst
    simp only [p, Prod.mk.injEq] at hst
    rw [← hst.1] at hst
    exact (List.idxOf_inj (hsite s)).mp hst.2
  have hsp : ∀ x, ∀ t ∈ c x, (p t).1 = x := fun x t ht => hsite' ht
  have hord : ∀ x, ∃ l, (skeletonKinds D.closed x).SameLegs (c x) l ∧
      l.Pairwise fun s t => (p s).2 < (p t).2 := fun x => by
    refine ⟨c x, SiteKind.SameLegs.refl _ _, List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
    simp only [p, hsite' (List.getElem_mem hi), hsite' (List.getElem_mem hj),
      (h.joining.toIsCutting.nodup x).idxOf_getElem]
    exact hij
  set v := pull R (Sum.elim some fun _ => none) (A.withNu Φ A.numMinima) *
    pull R (Sum.elim (fun _ => none) some) (B.withNu Φ B.numMinima) with hv
  have hbase : completedChordsToJacobi R D.closed (glue R p (fun _ => false) v) =
      completedChordsToJacobi R D.closed (D.withNu Φ D.numMinima) := Subtype.ext (funext fun e => by
    rw [completedChordsToJacobi_glue hp h.isJoining hsp hord,
      h.completedChordsToJacobi_withNu Φ A.numMinima B.numMinima D.numMinima h.numMinima_eq e])
  set el := Sum.elim a b with hel
  set T : List (Y ⊕ Z) := Finset.univ.toList.map Sum.inl ++ Finset.univ.toList.map Sum.inr with hT
  have hprod : singles (fun x => ((c x).map el).prod) =
      (T.map fun t => pull R (singleStrand (site t)) (el t)).prod := by
    have hperm : (Finset.univ.toList.flatMap c).Perm T := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun t => ?_
      · exact List.nodup_flatMap.mpr ⟨fun x _ => h.joining.toIsCutting.nodup x,
          (Finset.nodup_toList _).pairwise_of_forall_ne fun x _ y _ hne =>
            h.joining.toIsCutting.disjoint x y hne⟩
      · refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
          (Finset.nodup_toList _).map Sum.inr_injective, ?_⟩
        intro u hu w hw
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hu
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hw
        simp
      · refine iff_of_true (List.mem_flatMap.mpr ⟨site t, by simp, hsite t⟩) ?_
        rcases t with y | z <;> simp [hT]
    have hcomm : ((Finset.univ.toList.flatMap c).map fun t =>
        pull R (singleStrand (site t)) (el t)).Pairwise Commute :=
      List.pairwise_of_forall_mem_list fun u hu w _ => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hu
        exact commute_completed_pull_single _ _ _
    rw [← (hperm.map _).prod_eq' hcomm, singles]
    induction Finset.univ.toList (α := X) with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append, ih,
        map_list_prod, List.map_map]
      congr 2
      exact List.map_congr_left fun t ht => by rw [Function.comp_apply, hsite' ht]
  have hslide : glue R p (fun _ => false)
      ((T.map fun t => pull R (singleStrand t) (el t)).prod * v) =
        singles (fun x => ((c x).map el).prod) * glue R p (fun _ => false) v := by
    rw [hprod]
    exact glue_prod_single_mul hp T id el v
  unfold twisted
  rw [← h.joinSpace_besideClosed (singles a * A.withNu Φ A.numMinima)
      (singles b * B.withNu Φ B.numMinima) d, pull_singles_mul, ← hv, ← hel, ← hT,
    ← completedChordsToJacobi_glue hp h.isJoining hsp hord, hslide]
  exact (congrFun (congrArg Subtype.val
    (completedChordsToJacobi_singles_congr _ id _ hbase)) d).symm

/-- **Stacks of twisted values.** -/
theorem TwistValue.stack {X' Y' Z' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    [DecidableEq Y'] [Fintype Z'] [DecidableEq Z'] {E : QTangleDecomposition X'}
    {A' : QTangleDecomposition Y'} {B' : QTangleDecomposition Z'} {c' : X' → List (Y' ⊕ Z')}
    {a : Y → CompletedChordAlgebra R (Fin 1)} {b : Z → CompletedChordAlgebra R (Fin 1)}
    (h : D.IsLinkedStack A B c) (h' : E.IsLinkedStack A' B' c') (hA : TwistValue Φ a A A')
    (hB : TwistValue Φ b B B') :
    TwistValue Φ (fun x => ((c x).map (Sum.elim a b)).prod) D E := by
  obtain ⟨πA, mA, eA⟩ := hA.exists_matching
  obtain ⟨πB, mB, eB⟩ := hB.exists_matching
  obtain ⟨π, hm, key⟩ := h.exists_isMatching (R := R) h' mA mB
  refine ⟨h.top.trans (hA.top.trans h'.top.symm), h.bottom.trans (hB.bottom.trans h'.bottom.symm),
    π, hm, fun d => ?_⟩
  rw [h.toIsStack.twisted_eq, h'.toIsStack.integral_eq, map_sum, map_sum, map_sum]
  simp only [eA, eB, key]

end QTangleDecomposition

end FiniteTypeFoundations

end
