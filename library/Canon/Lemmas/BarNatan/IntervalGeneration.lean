/-
Every cobordism between intervals with circles is a composite of building blocks.
-/
import Canon.Topology.Knot.Khovanov.TangleOneOne.BuildingBlock
import Canon.Lemmas.BarNatan.DisjointUnion
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Generation of the cobordisms with one interval

Every cobordism between two smoothings with two boundary points is a composite of building
blocks (`Khovanov.isGenerated`).  A component without the interval is a connected surface between
circles, which is a tree of merges, a chain of handles and a tree of splits; the component of the
interval absorbs such a surface through the two saddles.

## Main results

* `BarNatan.Cobordism.comp_eq_connected`: when a stack has one glued component, the composite is
  connected and its genus is read off from the weights.
* `Khovanov.isGenerated`: every cobordism with one interval is generated.
-/

namespace BarNatan

namespace Cobordism

open Finset

variable {k : ℕ} {O O' O'' : Smoothing k}

/-- The weight of a cobordism: the sum of the weights of its components with boundary. -/
def totalWeight (C : Cobordism O O') : ℤ :=
  ∑ r ∈ univ.image C.cls, partWeight O O' (r.sup C.genus) r

theorem totalWeight_id (O : Smoothing k) : (Cobordism.id O).totalWeight = 0 :=
  sum_partWeight_id O _

theorem connected_cls (g : ℕ) (x : Port O O') : (connected O O' g).cls x = univ :=
  filter_true_of_mem fun _ _ => trivial

/-- The weight of a connected cobordism with boundary. -/
theorem totalWeight_connected (g : ℕ) (x : Port O O') :
    (connected O O' g).totalWeight = partWeight O O' g univ := by
  have h : univ.image (connected O O' g).cls = {univ} := by
    ext r
    simp only [mem_image, mem_univ, true_and, connected_cls, mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨x, h.symm⟩⟩
  rw [totalWeight, h, sum_singleton]
  congr 1
  exact sup_const ⟨x, mem_univ x⟩ g

/-- The weight of a disjoint union is the sum of the weights. -/
theorem totalWeight_disjointUnion {A A' : Smoothing 0} {B B' : Smoothing k} (C : Cobordism A A')
    (D : Cobordism B B') :
    (C.disjointUnion D).totalWeight = C.totalWeight + D.totalWeight := by
  have huniv : (univ : Finset (Port (A.union B) (A'.union B'))) =
      univ.map (leftPort A A' B B') ∪ univ.map (rightPort A A' B B') := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact mem_union_left _ (mem_map_of_mem _ (mem_univ p))
    · exact mem_union_right _ (mem_map_of_mem _ (mem_univ p))
  have hdisj : Disjoint ((univ.map (leftPort A A' B B')).image (C.disjointUnion D).cls)
      ((univ.map (rightPort A A' B B')).image (C.disjointUnion D).cls) := by
    rw [disjoint_left]
    intro r hr hr'
    obtain ⟨_, hp, rfl⟩ := mem_image.1 hr
    obtain ⟨p, -, rfl⟩ := mem_map.1 hp
    obtain ⟨_, hq, he⟩ := mem_image.1 hr'
    obtain ⟨q, -, rfl⟩ := mem_map.1 hq
    rw [cls_leftPort, cls_rightPort] at he
    have h : rightPort A A' B B' q ∈ (C.cls p).map (leftPort A A' B B') := by
      rw [← he]
      exact mem_map_of_mem _ ((mem_cls D).2 (D.rel.refl q))
    obtain ⟨u, -, hu⟩ := mem_map.1 h
    simpa [unionSide_leftPort, unionSide_rightPort] using congrArg (unionSide A A' B B') hu
  unfold totalWeight
  rw [huniv, image_union, sum_union hdisj, sum_partWeight_leftPort, sum_partWeight_rightPort]

/-- A stack with one glued component composes to a connected cobordism, whose genus is given by
the weights. -/
theorem comp_eq_connected (C : Cobordism O O') (C' : Cobordism O' O'')
    (hglue : ∀ z w, (C.glue C').r z w) (hC : C.closed = 0) (hC' : C'.closed = 0)
    (x₀ : Port O O'') (g : ℕ)
    (hw : C.totalWeight + C'.totalWeight = partWeight O O'' g univ) :
    C.comp C' = connected O O'' g := by
  have hK : ∀ z, C.glueCls C' z = univ := fun z =>
    eq_univ_of_forall fun w => (mem_glueCls C C').2 (hglue z w)
  refine ext_of_weight (fun x y => iff_of_true (hglue _ _) trivial) (fun x => ?_) ?_
  · rw [weight_comp, hK]
    unfold glueWeight weight
    rw [connected_cls]
    simp only [mem_univ, filter_true]
    exact hw
  · have h : (univ.image (C.glueCls C')).filter (fun K => ∀ x, keepPort O' x ∉ K) = ∅ := by
      refine filter_eq_empty_iff.2 fun K hK' hx => ?_
      obtain ⟨z, -, rfl⟩ := mem_image.1 hK'
      exact hx x₀ (by rw [hK]; exact mem_univ _)
    change C.closed + C'.closed + _ = 0
    rw [h, hC, hC']
    rfl

/-- A stack whose upper cobordism is connected has one glued component when every bottom loop
lies on the component of a middle loop or of a boundary point. -/
theorem glue_connected_right (C : Cobordism O O') (g : ℕ)
    (h : ∀ l, ∃ p : Fin k ⊕ O'.Loop,
      C.rel.r (Sum.inr (Sum.inl l)) (Sum.elim Sum.inl (fun m => Sum.inr (Sum.inr m)) p))
    (z w : Mid O O' O'') : (C.glue (connected O' O'' g)).r z w := by
  have key : ∀ z, ∃ q, (C.glue (connected O' O'' g)).r z (upPort O q) := by
    intro z
    rcases z with i | l | l | l
    · exact ⟨Sum.inl i, (C.glue _).refl _⟩
    · obtain ⟨p, hp⟩ := h l
      rcases p with i | m
      · exact ⟨Sum.inl i, C.glue_lowPort _ hp⟩
      · exact ⟨Sum.inr (Sum.inl m), C.glue_lowPort _ hp⟩
    · exact ⟨Sum.inr (Sum.inl l), (C.glue _).refl _⟩
    · exact ⟨Sum.inr (Sum.inr l), (C.glue _).refl _⟩
  obtain ⟨p, hp⟩ := key z
  obtain ⟨q, hq⟩ := key w
  exact (C.glue _).trans hp ((C.glue _).trans (C.glue_upPort _ trivial) ((C.glue _).symm hq))

/-- A stack whose lower cobordism is connected has one glued component when every top loop lies
on the component of a middle loop or of a boundary point. -/
theorem glue_connected_left (C' : Cobordism O' O'') (g : ℕ)
    (h : ∀ l, ∃ p : Fin k ⊕ O'.Loop,
      C'.rel.r (Sum.inr (Sum.inr l)) (Sum.elim Sum.inl (fun m => Sum.inr (Sum.inl m)) p))
    (z w : Mid O O' O'') : ((connected O O' g).glue C').r z w := by
  have key : ∀ z, ∃ q, ((connected O O' g).glue C').r z (lowPort O'' q) := by
    intro z
    rcases z with i | l | l | l
    · exact ⟨Sum.inl i, ((connected O O' g).glue C').refl _⟩
    · exact ⟨Sum.inr (Sum.inl l), ((connected O O' g).glue C').refl _⟩
    · exact ⟨Sum.inr (Sum.inr l), ((connected O O' g).glue C').refl _⟩
    · obtain ⟨p, hp⟩ := h l
      rcases p with i | m
      · exact ⟨Sum.inl i, (connected O O' g).glue_upPort C' hp⟩
      · exact ⟨Sum.inr (Sum.inr m), (connected O O' g).glue_upPort C' hp⟩
  obtain ⟨p, hp⟩ := key z
  obtain ⟨q, hq⟩ := key w
  exact ((connected O O' g).glue C').trans hp (((connected O O' g).glue C').trans
    ((connected O O' g).glue_lowPort C' trivial) (((connected O O' g).glue C').symm hq))

theorem transport_connected {P P' : Smoothing k} (a : O.Iso P) (b : O'.Iso P') (g : ℕ) :
    (connected O O' g).transport a b = connected P P' g :=
  ext' (fun _ _ => Iff.rfl) (fun _ => rfl) rfl

end Cobordism

open Finset in
/-- The weight of a connected surface between circles. -/
theorem partWeight_univ_circles (A A' : Smoothing 0) (g : ℕ) :
    partWeight A A' g univ =
      2 - 2 * (g : ℤ) - (Fintype.card A.Loop : ℤ) - (Fintype.card A'.Loop : ℤ) := by
  simp [partWeight, circleCount, pointCount]
  ring

/-- A smoothing with two boundary points joins the two. -/
theorem Smoothing.pair_eq_rev (O : Smoothing 2) (i : Fin 2) : O.pair i = 1 - i := by
  have h := O.pair_ne i
  revert h
  generalize O.pair i = j
  revert i j
  decide

open Finset in
/-- The weight of a connected surface with one interval. -/
theorem partWeight_univ_interval (O O' : Smoothing 2) (g : ℕ) :
    partWeight O O' g univ =
      -2 * (g : ℤ) - (Fintype.card O.Loop : ℤ) - (Fintype.card O'.Loop : ℤ) := by
  have hs : ∀ i j : Fin 2, O.SameCircle O' i j := by
    intro i j
    refine ⟨0, ?_⟩
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Smoothing.pair_eq_rev]
    revert i j
    decide
  have h1 : ((univ : Finset (Fin 2)).image fun i => univ.filter (O.SameCircle O' i)).card = 1 := by
    have : (fun i : Fin 2 => univ.filter (O.SameCircle O' i)) = fun _ => univ :=
      funext fun i => filter_true_of_mem fun j _ => hs i j
    rw [this, image_const ⟨0, mem_univ _⟩, card_singleton]
  simp [partWeight, circleCount, pointCount, h1]
  ring

/-- Smoothings with two boundary points and equally many loops differ by a renaming. -/
def Smoothing.intervalIso {O O' : Smoothing 2} (e : O.Loop ≃ O'.Loop) : O.Iso O' :=
  ⟨fun i => (O.pair_eq_rev i).trans (O'.pair_eq_rev i).symm, e⟩

/-- Collections of circles with equally many circles differ by a renaming. -/
def Smoothing.circlesIso {A A' : Smoothing 0} (e : A.Loop ≃ A'.Loop) : A.Iso A' :=
  ⟨fun i => i.elim0, e⟩

end BarNatan

namespace Khovanov

open BarNatan BarNatan.Cobordism

theorem IsGenerated.rename {O O' : Smoothing 2} {C : Cobordism O O'} (hC : IsGenerated C) :
    ∀ {Q Q' : Smoothing 2} (a : O.Iso Q) (b : O'.Iso Q'), IsGenerated (C.transport a b) := by
  induction hC with
  | block hB => exact fun a b => .block (hB.rename a b)
  | @comp O O' O'' C C' _ _ ih ih' =>
    intro Q Q' a b
    rw [transport_comp a (Smoothing.Iso.refl O') b]
    exact .comp (ih a _) (ih' _ b)

/-- A building block beside cylinders is a building block. -/
theorem IsBuildingBlock.cylinders {O O' : Smoothing 2} {B : Cobordism O O'}
    (hB : IsBuildingBlock B) (A : Smoothing 0) :
    IsBuildingBlock ((Cobordism.id A).disjointUnion B) := by
  have key : ∀ n, IsBuildingBlock ((Cobordism.id (Smoothing.circles n)).disjointUnion B) := by
    intro n
    induction n with
    | zero =>
      have h := hB.rename (Smoothing.emptyUnion O).symm (Smoothing.emptyUnion O').symm
      have e := congrArg (fun C => C.transport (Smoothing.emptyUnion O).symm
        (Smoothing.emptyUnion O').symm) (transport_emptyUnion B)
      simp only [transport_transport, Smoothing.Iso.trans_symm, transport_refl] at e
      rwa [← e] at h
    | succ n ih =>
      have h := (IsBuildingBlock.disjointUnion .cylinder ih).rename
        (Smoothing.unionAssoc _ _ O).symm (Smoothing.unionAssoc _ _ O').symm
      rw [← transport_unionAssoc, transport_transport, Smoothing.Iso.trans_symm,
        Smoothing.Iso.trans_symm, transport_refl, disjointUnion_id] at h
      let e : ((Smoothing.circles 1).union (Smoothing.circles n)).Iso (Smoothing.circles (n + 1)) :=
        Smoothing.circlesIso (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
      have h' := h.rename (e.union (Smoothing.Iso.refl O)) (e.union (Smoothing.Iso.refl O'))
      rwa [transport_disjointUnion, transport_id, transport_refl] at h'
  let e : (Smoothing.circles (Fintype.card A.Loop)).Iso A :=
    Smoothing.circlesIso (Fintype.equivFin A.Loop).symm
  have h := (key (Fintype.card A.Loop)).rename (e.union (Smoothing.Iso.refl O))
    (e.union (Smoothing.Iso.refl O'))
  rwa [transport_disjointUnion, transport_id, transport_refl] at h

/-- The renaming that regards a smoothing with two boundary points as circles beside the
interval. -/
noncomputable def splitInterval (O : Smoothing 2) :
    ((Smoothing.circles (Fintype.card O.Loop)).union interval).Iso O :=
  Smoothing.intervalIso
    ((@Equiv.sumEmpty (Fin (Fintype.card O.Loop)) (Fin 0) inferInstance).trans
      (Fintype.equivFin O.Loop).symm)

/-- A product is a building block. -/
theorem isBuildingBlock_id (O : Smoothing 2) : IsBuildingBlock (Cobordism.id O) := by
  have h := (IsBuildingBlock.idInterval.cylinders (Smoothing.circles (Fintype.card O.Loop))).rename
    (splitInterval O) (splitInterval O)
  rwa [disjointUnion_id, transport_id] at h

/-- A generated cobordism beside cylinders is generated. -/
theorem IsGenerated.cylinders {O O' : Smoothing 2} {C : Cobordism O O'} (hC : IsGenerated C) :
    ∀ A : Smoothing 0, IsGenerated ((Cobordism.id A).disjointUnion C) := by
  induction hC with
  | block hB => exact fun A => .block (hB.cylinders A)
  | comp _ _ ih ih' =>
    intro A
    have h := IsGenerated.comp (ih A) (ih' A)
    rwa [disjointUnion_comp, Cobordism.id_comp] at h

/-- A surface between circles is circle-generated when, beside any product, it is generated. -/
def IsCircleGenerated {A A' : Smoothing 0} (P : Cobordism A A') : Prop :=
  ∀ O : Smoothing 2, IsGenerated (P.disjointUnion (Cobordism.id O))

theorem IsCirclePiece.isCircleGenerated {A A' : Smoothing 0} {P : Cobordism A A'}
    (hP : IsCirclePiece P) : IsCircleGenerated P := fun O =>
  .block (.disjointUnion hP (isBuildingBlock_id O))

theorem IsCircleGenerated.comp {A A' A'' : Smoothing 0} {P : Cobordism A A'}
    {Q : Cobordism A' A''} (hP : IsCircleGenerated P) (hQ : IsCircleGenerated Q) :
    IsCircleGenerated (P.comp Q) := fun O => by
  have h := IsGenerated.comp (hP O) (hQ O)
  rwa [disjointUnion_comp, Cobordism.comp_id] at h

theorem IsCircleGenerated.rename {A A' B B' : Smoothing 0} {P : Cobordism A A'}
    (hP : IsCircleGenerated P) (a : A.Iso B) (b : A'.Iso B') :
    IsCircleGenerated (P.transport a b) := fun O => by
  have h := (hP O).rename (a.union (Smoothing.Iso.refl O)) (b.union (Smoothing.Iso.refl O))
  rwa [transport_disjointUnion, transport_refl] at h

/-- A circle-generated surface beside a generated one is generated. -/
theorem IsCircleGenerated.union {A A' : Smoothing 0} {O O' : Smoothing 2} {P : Cobordism A A'}
    {C : Cobordism O O'} (hP : IsCircleGenerated P) (hC : IsGenerated C) :
    IsGenerated (P.disjointUnion C) := by
  have h := IsGenerated.comp (hP O) (hC.cylinders A')
  rwa [disjointUnion_comp, Cobordism.comp_id, Cobordism.id_comp] at h

theorem IsCircleGenerated.disjointUnion {A A' B B' : Smoothing 0} {P : Cobordism A A'}
    {Q : Cobordism B B'} (hP : IsCircleGenerated P) (hQ : IsCircleGenerated Q) :
    IsCircleGenerated (P.disjointUnion Q) := fun O => by
  have h := (hP.union (hQ O)).rename (Smoothing.unionAssoc A B O).symm
    (Smoothing.unionAssoc A' B' O).symm
  rwa [← transport_unionAssoc, transport_transport, Smoothing.Iso.trans_symm,
    Smoothing.Iso.trans_symm, transport_refl] at h

theorem elementary_eq_connected {i j : ℕ} (h : i + j ≠ 0) :
    Cobordism.elementary i j = connected (Smoothing.circles j) (Smoothing.circles i) 0 :=
  Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (if_neg h)

theorem isCircleGenerated_connected_congr {A A' B B' : Smoothing 0} {g : ℕ}
    (h : IsCircleGenerated (connected A A' g)) (a : A.Loop ≃ B.Loop) (b : A'.Loop ≃ B'.Loop) :
    IsCircleGenerated (connected B B' g) := by
  have := h.rename (Smoothing.circlesIso a) (Smoothing.circlesIso b)
  rwa [transport_connected] at this

theorem weight_connected_circles {A A' : Smoothing 0} (g : ℕ) (x : Port A A') :
    (connected A A' g).totalWeight =
      2 - 2 * (g : ℤ) - (Fintype.card A.Loop : ℤ) - (Fintype.card A'.Loop : ℤ) := by
  rw [totalWeight_connected g x, partWeight_univ_circles]

theorem card_circles (n : ℕ) : Fintype.card (Smoothing.circles n).Loop = n := Fintype.card_fin n

theorem card_union {k : ℕ} (A : Smoothing 0) (B : Smoothing k) :
    Fintype.card (A.union B).Loop = Fintype.card A.Loop + Fintype.card B.Loop := Fintype.card_sum

/-- Merging any number of circles into one. -/
theorem isCircleGenerated_toOne (n : ℕ) :
    IsCircleGenerated (connected (Smoothing.circles n) (Smoothing.circles 1) 0) := by
  induction n with
  | zero =>
    rw [← elementary_eq_connected (by omega)]
    exact IsCirclePiece.cup.isCircleGenerated
  | succ n ih =>
    have hm := IsCirclePiece.merge.isCircleGenerated
    rw [elementary_eq_connected (by omega)] at hm
    have hm' : IsCircleGenerated
        (connected ((Smoothing.circles 1).union (Smoothing.circles 1)) (Smoothing.circles 1) 0) :=
      isCircleGenerated_connected_congr hm (finSumFinEquiv (m := 1) (n := 1)).symm (Equiv.refl _)
    have h := (IsCirclePiece.cylinder.isCircleGenerated.disjointUnion ih).comp hm'
    rw [comp_eq_connected _ _ ?_ rfl rfl (Sum.inr (Sum.inr (0 : Fin 1))) 0 ?_] at h
    · exact isCircleGenerated_connected_congr h
        ((finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n))) (Equiv.refl _)
    · refine glue_connected_right _ 0 fun l => ?_
      rcases l with l | l
      · refine ⟨Sum.inr (Sum.inl l), ?_⟩
        change idLabel (Smoothing.circles 1) _ = idLabel (Smoothing.circles 1) _
        rfl
      · exact ⟨Sum.inr (Sum.inr (0 : Fin 1)), trivial⟩
    · rw [totalWeight_disjointUnion, totalWeight_id, weight_connected_circles 0
        (Sum.inr (Sum.inr (0 : Fin 1))), weight_connected_circles 0 (Sum.inr (Sum.inr (0 : Fin 1))),
        partWeight_univ_circles, card_union, card_union, card_circles, card_circles]
      push_cast
      ring

/-- Splitting one circle into any number of circles. -/
theorem isCircleGenerated_ofOne (n : ℕ) :
    IsCircleGenerated (connected (Smoothing.circles 1) (Smoothing.circles n) 0) := by
  induction n with
  | zero =>
    rw [← elementary_eq_connected (by omega)]
    exact IsCirclePiece.cap.isCircleGenerated
  | succ n ih =>
    have hm := IsCirclePiece.split.isCircleGenerated
    rw [elementary_eq_connected (by omega)] at hm
    have hm' : IsCircleGenerated
        (connected (Smoothing.circles 1) ((Smoothing.circles 1).union (Smoothing.circles 1)) 0) :=
      isCircleGenerated_connected_congr hm (Equiv.refl _) (finSumFinEquiv (m := 1) (n := 1)).symm
    have h := hm'.comp (IsCirclePiece.cylinder.isCircleGenerated.disjointUnion ih)
    rw [comp_eq_connected _ _ ?_ rfl rfl (Sum.inr (Sum.inl (0 : Fin 1))) 0 ?_] at h
    · exact isCircleGenerated_connected_congr h (Equiv.refl _)
        ((finSumFinEquiv (m := 1) (n := n)).trans (finCongr (Nat.add_comm 1 n)))
    · refine glue_connected_left _ 0 fun l => ?_
      rcases l with l | l
      · refine ⟨Sum.inr (Sum.inl l), ?_⟩
        change idLabel (Smoothing.circles 1) _ = idLabel (Smoothing.circles 1) _
        rfl
      · exact ⟨Sum.inr (Sum.inr (0 : Fin 1)), trivial⟩
    · rw [totalWeight_disjointUnion, totalWeight_id, weight_connected_circles 0
        (Sum.inr (Sum.inl (0 : Fin 1))), weight_connected_circles 0 (Sum.inr (Sum.inl (0 : Fin 1))),
        partWeight_univ_circles, card_union, card_union, card_circles, card_circles]
      push_cast
      ring

/-- A cylinder with handles. -/
theorem isCircleGenerated_oneOne (g : ℕ) :
    IsCircleGenerated (connected (Smoothing.circles 1) (Smoothing.circles 1) g) := by
  induction g with
  | zero => exact isCircleGenerated_toOne 1
  | succ g ih =>
    have h := (ih.comp (isCircleGenerated_ofOne 2)).comp (isCircleGenerated_toOne 2)
    rw [comp_eq_connected (connected _ (Smoothing.circles 1) g) (connected _ _ 0)
        (glue_connected_right _ 0 fun l => ⟨Sum.inr (0 : Fin 1), trivial⟩) rfl rfl
        (Sum.inr (Sum.inl (0 : Fin 1))) g ?_,
      comp_eq_connected (connected _ (Smoothing.circles 2) g) (connected _ _ 0)
        (glue_connected_right _ 0 fun l => ⟨Sum.inr (0 : Fin 2), trivial⟩) rfl rfl
        (Sum.inr (Sum.inl (0 : Fin 1))) (g + 1) ?_] at h
    · exact h
    all_goals
      rw [weight_connected_circles _ (Sum.inr (Sum.inl (0 : Fin _))),
        weight_connected_circles _ (Sum.inr (Sum.inl (0 : Fin _))), partWeight_univ_circles,
        card_circles, card_circles]
      push_cast
      ring

/-- Every connected surface between circles, with at least one circle. -/
theorem isCircleGenerated_connected (A A' : Smoothing 0) (g : ℕ) (x : Port A A') :
    IsCircleGenerated (connected A A' g) := by
  have key : ∀ a b, (Port (Smoothing.circles a) (Smoothing.circles b)) →
      IsCircleGenerated (connected (Smoothing.circles a) (Smoothing.circles b) g) := by
    intro a b y
    have h := ((isCircleGenerated_toOne a).comp (isCircleGenerated_oneOne g)).comp
      (isCircleGenerated_ofOne b)
    rw [comp_eq_connected (connected _ (Smoothing.circles 1) 0) (connected _ _ g)
        (glue_connected_right _ g fun l => ⟨Sum.inr (0 : Fin 1), trivial⟩) rfl rfl
        (Sum.inr (Sum.inr (0 : Fin 1))) g ?_,
      comp_eq_connected (connected _ (Smoothing.circles 1) g) (connected _ _ 0)
        (glue_connected_right _ 0 fun l => ⟨Sum.inr (0 : Fin 1), trivial⟩) rfl rfl y g ?_] at h
    · exact h
    all_goals
      rw [weight_connected_circles _ (Sum.inr (Sum.inr (0 : Fin 1))),
        weight_connected_circles _ (Sum.inr (Sum.inl (0 : Fin 1))), partWeight_univ_circles]
      simp only [card_circles]
      push_cast
      ring
  exact isCircleGenerated_connected_congr
    (key _ _ ((portEquiv (Smoothing.circlesIso (Fintype.equivFin A.Loop))
      (Smoothing.circlesIso (Fintype.equivFin A'.Loop))) x))
    (Fintype.equivFin A.Loop).symm (Fintype.equivFin A'.Loop).symm

/-- The surface without boundary of genus `g`, as a cobordism between empty collections. -/
def closedSurface (g : ℕ) : Cobordism (Smoothing.circles 0) (Smoothing.circles 0) :=
  { connected (Smoothing.circles 0) (Smoothing.circles 0) 0 with closed := {g} }

/-- A connected surface with one boundary circle, closed by a disc. -/
theorem connected_comp_disc (g : ℕ) :
    (connected (Smoothing.circles 0) (Smoothing.circles 1) g).comp
      (connected (Smoothing.circles 1) (Smoothing.circles 0) 0) = closedSurface g := by
  symm
  set C := connected (Smoothing.circles 0) (Smoothing.circles 1) g with hC
  set C' := connected (Smoothing.circles 1) (Smoothing.circles 0) 0 with hC'
  have hglue : ∀ z w, (C.glue C').r z w :=
    glue_connected_right _ 0 fun l => l.elim0
  have hK : ∀ z, C.glueCls C' z = Finset.univ := fun z =>
    Finset.eq_univ_of_forall fun w => (mem_glueCls C C').2 (hglue z w)
  have no : ∀ x : Port (Smoothing.circles 0) (Smoothing.circles 0), False := by
    rintro (i | l | l)
    exacts [i.elim0, (l : Fin 0).elim0, (l : Fin 0).elim0]
  refine Cobordism.ext' (fun x => (no x).elim) (fun x => (no x).elim) ?_
  have himg : (Finset.univ.image (C.glueCls C')).filter
      (fun K => ∀ x, keepPort (Smoothing.circles 1) x ∉ K) = {Finset.univ} := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, hK]
    exact ⟨fun h => h.1.choose_spec.symm,
      fun h => ⟨⟨Sum.inr (Sum.inr (Sum.inl (0 : Fin 1))), h.symm⟩, fun x => (no x).elim⟩⟩
  have hz := C.two_mul_glueGenus C' (Sum.inr (Sum.inr (Sum.inl (0 : Fin 1))))
  rw [hK] at hz
  have hw : C.glueWeight C' Finset.univ = C.totalWeight + C'.totalWeight := by
    unfold glueWeight totalWeight
    simp only [Finset.mem_univ, Finset.filter_true]
  rw [hw, hC, hC', weight_connected_circles _ (Sum.inr (Sum.inr (0 : Fin 1))),
    weight_connected_circles _ (Sum.inr (Sum.inl (0 : Fin 1))), ← hC, ← hC', card_circles,
    card_circles] at hz
  have he : (Finset.univ.filter fun x => keepPort (Smoothing.circles 1) x ∈
      (Finset.univ : Finset (Mid (Smoothing.circles 0) (Smoothing.circles 1)
        (Smoothing.circles 0)))) = ∅ := Finset.filter_eq_empty_iff.2 fun x _ => (no x).elim
  rw [he] at hz
  simp [circleCount, pointCount] at hz
  change {g} = C.closed + C'.closed + _
  rw [himg, Finset.singleton_val, Multiset.map_singleton,
    show C.glueGenus C' Finset.univ = g by omega]
  rfl

/-- Surfaces without boundary are circle-generated. -/
theorem isCircleGenerated_closedSurface (g : ℕ) : IsCircleGenerated (closedSurface g) := by
  rw [← connected_comp_disc]
  exact (isCircleGenerated_connected (Smoothing.circles 0) (Smoothing.circles 1) g
    (Sum.inr (Sum.inr (0 : Fin 1)))).comp (isCircleGenerated_ofOne 0)

/-- A connected surface with one interval. -/
theorem isGenerated_connected (O O' : Smoothing 2) (g : ℕ) :
    IsGenerated (connected O O' g) := by
  set A := Smoothing.circles (Fintype.card O.Loop) with hA
  set A' := Smoothing.circles (Fintype.card O'.Loop) with hA'
  have h₁ := (isCircleGenerated_connected A (Smoothing.circles 1) g
    (Sum.inr (Sum.inr (0 : Fin 1)))).union (IsGenerated.block .idInterval)
  have h₂ := (isCircleGenerated_connected (Smoothing.circles 1) A' 0
    (Sum.inr (Sum.inl (0 : Fin 1)))).union (IsGenerated.block .idInterval)
  have h := ((h₁.comp (.block .merge)).comp (.block .split)).comp h₂
  have hI : ∀ l : interval.Loop, False := fun l => Fin.elim0 l
  have hcI : Fintype.card interval.Loop = 0 := Fintype.card_fin 0
  have hcC : Fintype.card circleInterval.Loop = 1 :=
    (card_union (Smoothing.circles 1) interval).trans (by rw [hcI, card_circles])
  have e1 : ((connected A (Smoothing.circles 1) g).disjointUnion (Cobordism.id interval)).comp
      saddleMerge = connected (A.union interval) interval g := by
    refine comp_eq_connected _ _ (glue_connected_right _ 0 fun l => ?_) rfl rfl (Sum.inl 0) g ?_
    · rcases l with l | l
      · exact ⟨Sum.inr (Sum.inl (0 : Fin 1)), trivial⟩
      · exact (hI l).elim
    · rw [totalWeight_disjointUnion (connected A (Smoothing.circles 1) g) (Cobordism.id interval),
        totalWeight_id,
        totalWeight_connected 0 (Sum.inl 0),
        weight_connected_circles g (Sum.inr (Sum.inr (0 : Fin 1))),
        partWeight_univ_interval, partWeight_univ_interval]
      simp only [card_union, hcI, card_circles, A]
      push_cast
      ring
  have e2 : (connected (A.union interval) interval g).comp saddleSplit =
      connected (A.union interval) circleInterval g := by
    refine comp_eq_connected _ _ (glue_connected_right _ 0 fun l => ⟨Sum.inl 0, trivial⟩) rfl rfl
      (Sum.inl 0) g ?_
    rw [totalWeight_connected g (Sum.inl 0), totalWeight_connected 0 (Sum.inl 0),
      partWeight_univ_interval, partWeight_univ_interval, partWeight_univ_interval]
    simp only [hcC, card_union, hcI, card_circles, A]
    push_cast
    ring
  have e3 : (connected (A.union interval) circleInterval g).comp
      ((connected (Smoothing.circles 1) A' 0).disjointUnion (Cobordism.id interval)) =
        connected (A.union interval) (A'.union interval) g := by
    refine comp_eq_connected _ _ (glue_connected_left _ g fun l => ?_) rfl rfl (Sum.inl 0) g ?_
    · rcases l with l | l
      · exact ⟨Sum.inr (Sum.inl (0 : Fin 1)), trivial⟩
      · exact (hI l).elim
    · have hu : ((connected (Smoothing.circles 1) A' 0).disjointUnion
          (Cobordism.id interval)).totalWeight =
          (connected (Smoothing.circles 1) A' 0).totalWeight + 0 := by
        rw [totalWeight_disjointUnion, totalWeight_id]
      erw [hu]
      rw [totalWeight_connected g (Sum.inl 0),
        weight_connected_circles 0 (Sum.inr (Sum.inl (0 : Fin 1))),
        partWeight_univ_interval, partWeight_univ_interval]
      simp only [hcC, card_union, hcI, card_circles, A, A']
      push_cast
      ring
  rw [e1, e2, e3] at h
  have h' := h.rename (splitInterval O) (splitInterval O')
  rwa [transport_connected] at h'

/-- The loops that satisfy a condition, as circles. -/
def loopsWhere {k : ℕ} (O : Smoothing k) (p : O.Loop → Prop) [DecidablePred p] : Smoothing 0 :=
  ⟨fun i => i, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, {l // p l}⟩

/-- The smoothing without the loops that satisfy a condition. -/
def loopsElse {k : ℕ} (O : Smoothing k) (p : O.Loop → Prop) [DecidablePred p] : Smoothing k :=
  ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing, {l // ¬ p l}⟩

/-- The renaming that separates the loops that satisfy a condition. -/
def loopsSplit {k : ℕ} (O : Smoothing k) (p : O.Loop → Prop) [DecidablePred p] :
    ((loopsWhere O p).union (loopsElse O p)).Iso O :=
  ⟨fun _ => rfl, Equiv.sumCompl p⟩

/-- **Generation**: every cobordism with one interval is a composite of building blocks. -/
theorem isGenerated {O O' : Smoothing 2} (C : Cobordism O O') : IsGenerated C := by
  suffices key : ∀ n, ∀ {O O' : Smoothing 2} (C : Cobordism O O'),
      Fintype.card O.Loop + Fintype.card O'.Loop + C.closed.card = n → IsGenerated C from
    key _ C rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro O O' C hn
    by_cases hc : C.closed = 0
    swap
    · obtain ⟨g, hg⟩ := Multiset.exists_mem_of_ne_zero hc
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hg
      let C₀ : Cobordism O O' := { C with closed := rest }
      have hlt : Fintype.card O.Loop + Fintype.card O'.Loop + C₀.closed.card < n := by
        rw [← hn, hrest, Multiset.card_cons]
        change _ + rest.card < _
        omega
      have h := ((isCircleGenerated_closedSurface g).union (ih _ hlt C₀ rfl)).rename
        (Smoothing.emptyUnion O) (Smoothing.emptyUnion O')
      convert h using 1
      refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) ?_
      · rcases x with i | l | l <;> rcases y with j | m | m <;> exact Iff.rfl
      · rcases x with i | l | l <;> rfl
      · change C.closed = {g} + rest
        rw [hrest, Multiset.singleton_add]
    by_cases hall : ∀ x, C.rel.r (Sum.inl 0) x
    · have he : C = connected O O' (C.genus (Sum.inl 0)) :=
        Cobordism.ext' (fun x y => iff_of_true (C.rel.trans (C.rel.symm (hall x)) (hall y)) trivial)
          (fun x => (C.genus_congr _ _ (hall x)).symm) hc
      rw [he]
      exact isGenerated_connected O O' _
    obtain ⟨x, hx⟩ := not_forall.1 hall
    have hpt : ∀ i, ¬ C.rel.r x (Sum.inl i) := by
      intro i hi
      refine hx (C.rel.trans ?_ (C.rel.symm hi))
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact C.rel.refl _
      · have := C.rel_pair (0 : Fin 2)
        rwa [O.pair_eq_rev] at this
    let p : O.Loop → Prop := fun l => C.rel.r x (Sum.inr (Sum.inl l))
    let q : O'.Loop → Prop := fun l => C.rel.r x (Sum.inr (Sum.inr l))
    let back : Port (loopsElse O p) (loopsElse O' q) → Port O O' :=
      Sum.map id (Sum.map Subtype.val Subtype.val)
    let D : Cobordism (loopsElse O p) (loopsElse O' q) :=
      { rel := Setoid.comap back C.rel
        decRel := fun a b => C.decRel (back a) (back b)
        rel_pair := fun i => C.rel_pair i
        rel_pair' := fun i => C.rel_pair' i
        genus := fun a => C.genus (back a)
        genus_congr := fun a b h => C.genus_congr _ _ h
        closed := C.closed }
    have hport : Nonempty (Port (loopsWhere O p) (loopsWhere O' q)) := by
      rcases x with i | l | l
      · exact (hpt i (C.rel.refl _)).elim
      · exact ⟨Sum.inr (Sum.inl ⟨l, C.rel.refl _⟩)⟩
      · exact ⟨Sum.inr (Sum.inr ⟨l, C.rel.refl _⟩)⟩
    obtain ⟨y₀⟩ := hport
    have hlt : Fintype.card (loopsElse O p).Loop + Fintype.card (loopsElse O' q).Loop +
        D.closed.card < n := by
      have h1 := Fintype.card_congr (loopsSplit O p).loop
      have h2 := Fintype.card_congr (loopsSplit O' q).loop
      rw [card_union] at h1 h2
      have h3 : 0 < Fintype.card (loopsWhere O p).Loop + Fintype.card (loopsWhere O' q).Loop := by
        rcases y₀ with i | l | l
        · exact i.elim0
        · exact Nat.add_pos_left (Fintype.card_pos_iff.2 ⟨l⟩) _
        · exact Nat.add_pos_right _ (Fintype.card_pos_iff.2 ⟨l⟩)
      change _ + _ + C.closed.card < n
      omega
    have h := ((isCircleGenerated_connected _ _ (C.genus x) y₀).union (ih _ hlt D rfl)).rename
      (loopsSplit O p) (loopsSplit O' q)
    convert h using 1
    refine (eq_transport_iff _ _ _ C).2 ⟨fun a b => ?_, fun a => ?_, (zero_add _).symm⟩
    · obtain ⟨a, rfl⟩ := (portEquiv (loopsSplit O p) (loopsSplit O' q)).surjective a
      obtain ⟨b, rfl⟩ := (portEquiv (loopsSplit O p) (loopsSplit O' q)).surjective b
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases a with i | (⟨l, hl⟩ | ⟨l, hl⟩) | (⟨l, hl⟩ | ⟨l, hl⟩) <;>
        rcases b with j | (⟨m, hm⟩ | ⟨m, hm⟩) | (⟨m, hm⟩ | ⟨m, hm⟩) <;>
        first
        | exact Iff.rfl
        | exact iff_of_true (C.rel.trans (C.rel.symm hl) hm) trivial
        | exact iff_of_false (fun h => hpt _ (C.rel.trans hl h)) id
        | exact iff_of_false (fun h => hpt _ (C.rel.trans hm (C.rel.symm h))) id
        | exact iff_of_false (fun h => hm (C.rel.trans hl h)) id
        | exact iff_of_false (fun h => hl (C.rel.trans hm (C.rel.symm h))) id
    · obtain ⟨a, rfl⟩ := (portEquiv (loopsSplit O p) (loopsSplit O' q)).surjective a
      rw [Equiv.symm_apply_apply]
      rcases a with i | (⟨l, hl⟩ | ⟨l, hl⟩) | (⟨l, hl⟩ | ⟨l, hl⟩) <;>
        first
        | rfl
        | exact (C.genus_congr _ _ hl).symm

end Khovanov
