/-
Common refinements of the compactified hypercoverings of a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Cover
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Equalizer
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.NormalCrossing

/-!
# Common refinements of compactified hypercoverings

The compactified hypercoverings of a complex variety have maps: regular maps of the levels that
commute with the faces and with the maps to the one-point compactification.  Finitely many
compactified hypercoverings have a common refinement, that is, one that maps to all of them.  It is
built level by level: a level covers the families of points of the given hypercoverings and of the
level before that fit together, outside of infinity.

## Main definitions

* `FurtherNotions.DeligneWeight.HypercoveringHom E H`: the maps of compactified hypercoverings.

## Main results

* `FurtherNotions.DeligneWeight.exists_common_refinement`: finitely many compactified hypercoverings
  have a common refinement.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions.WeightFiltration Set Topology

namespace FurtherNotions.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-- A **map of compactified hypercoverings** of a variety: regular maps of the levels that commute
with the faces and with the maps to the one-point compactification. -/
structure HypercoveringHom (E H : CompactifiedHypercovering X r) where
  /-- The maps of the levels. -/
  toFun : ∀ (p : ℕ) (hp : p < r + 1), (E.levels.obj ⟨p, hp⟩).points → (H.levels.obj ⟨p, hp⟩).points
  isRegular : ∀ p hp, IsRegularPairMap _ _ (toFun p hp)
  face_toFun : ∀ p hp i x, H.levels.face p hp i (toFun (p + 1) hp x) =
    toFun p (Nat.lt_of_succ_lt hp) (E.levels.face p hp i x)
  toBase_toFun : ∀ p hp x, H.toBase ⟨p, hp⟩ (toFun p hp x) = E.toBase ⟨p, hp⟩ x

/-- The points `y 0, …, y (p + 1)` of the level `p` of the hypercovering `H` fit together like the
faces of a point of the level `p + 1`. -/
def IsMatching (H : CompactifiedHypercovering X r) :
    ∀ (p : ℕ) (hp : p < r + 1), (Fin (p + 2) → (H.levels.obj ⟨p, hp⟩).points) → Prop
  | 0, hp, y => H.toBase ⟨0, hp⟩ (y 0) = H.toBase ⟨0, hp⟩ (y 1)
  | p + 1, hp, y => ∀ i j : Fin (p + 2), i ≤ j →
      H.levels.face p hp i (y j.succ) = H.levels.face p hp j (y i.castSucc)

/-- Points over the variety that fit together are the faces of a point. -/
theorem IsMatching.exists_face_eq {H : CompactifiedHypercovering X r} {p : ℕ} (hp : p + 1 < r + 1)
    {y : Fin (p + 2) → (H.levels.obj ⟨p, Nat.lt_of_succ_lt hp⟩).points}
    (hy : IsMatching H p (Nat.lt_of_succ_lt hp) y)
    (h : H.toBase ⟨p, Nat.lt_of_succ_lt hp⟩ (y 0) ≠ OnePoint.infty) :
    ∃ x, ∀ i, H.levels.face p hp i x = y i := by
  cases p with
  | zero => exact H.exists_face_zero_eq hp y hy h
  | succ p => exact H.exists_face_succ_eq p hp y hy h

variable {κ : Type} (H : κ → CompactifiedHypercovering X r)

/-- One level of a refinement of the compactified hypercoverings `H k`, with the set of the families
of its points that are to be the faces of a point of the next level. -/
structure RefinedLevel (p : ℕ) where
  /-- The variety. -/
  obj : SmoothProjectiveVariety
  /-- The map to the one-point compactification. -/
  toBase : C(obj.points, OnePoint M)
  isRegularOver_toBase : X.IsRegularOver toBase
  isNormalCrossing : IsNormalCrossing (toBase ⁻¹' {OnePoint.infty})
  /-- The families that are to be the faces of a point. -/
  matching : Set (Fin (p + 2) → obj.points)
  isClosedLocus : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Y : ι → SmoothProjectiveVariety)
    (e : Fin (p + 2) → ι) (q : ∀ i, (Y (e i)).points → obj.points),
      (∀ i, IsRegularPairMap _ _ (q i)) → IsClosedLocus Y {z | (fun i => q i (z (e i))) ∈ matching}
  toBase_eq : ∀ y ∈ matching, ∀ i, toBase (y i) = toBase (y 0)
  /-- The maps to the given hypercoverings. -/
  proj : ∀ (k : κ) (hp : p < r + 1), obj.points → ((H k).levels.obj ⟨p, hp⟩).points
  isRegular_proj : ∀ k hp, IsRegularPairMap _ _ (proj k hp)
  toBase_proj : ∀ k hp x, (H k).toBase ⟨p, hp⟩ (proj k hp x) = toBase x
  isMatching_proj : ∀ k hp, ∀ y ∈ matching, IsMatching (H k) p hp fun i => proj k hp (y i)

variable {H}

/-- A level over the level `s`, with its face maps. -/
structure RefinedLevel.Next {p : ℕ} (s : RefinedLevel H p) where
  /-- The next level. -/
  next : RefinedLevel H (p + 1)
  /-- The face maps. -/
  face : Fin (p + 2) → next.obj.points → s.obj.points
  isRegular_face : ∀ i, IsRegularPairMap _ _ (face i)
  toBase_face : ∀ i x, s.toBase (face i x) = next.toBase x
  mem_matching : ∀ y, y ∈ next.matching ↔
    ∀ i j : Fin (p + 2), i ≤ j → face i (y j.succ) = face j (y i.castSucc)
  face_mem : ∀ x, (fun i => face i x) ∈ s.matching
  exists_face_eq : ∀ y ∈ s.matching, s.toBase (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, face i x = y i
  face_proj : ∀ k hp i x, (H k).levels.face p hp i (next.proj k hp x) =
    s.proj k (Nat.lt_of_succ_lt hp) (face i x)

/-- The points of the given hypercoverings whose faces are a given family of points have a smooth
cover outside of infinity. -/
theorem RefinedLevel.exists_cover [Finite κ] {p : ℕ} (s : RefinedLevel H p) :
    ∃ (S : SmoothProjectiveVariety)
      (q : ∀ (k : κ) (hp : p + 1 < r + 1), S.points → ((H k).levels.obj ⟨p + 1, hp⟩).points)
      (d : Fin (p + 2) → S.points → s.obj.points),
      (∀ k hp, IsRegularPairMap _ _ (q k hp)) ∧ (∀ i, IsRegularPairMap _ _ (d i)) ∧
      (∀ i, Continuous (d i)) ∧ (∀ x, (fun i => d i x) ∈ s.matching) ∧
      (∀ y ∈ s.matching, s.toBase (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, d i x = y i) ∧
      (∀ k hp i x, (H k).levels.face p hp i (q k hp x) =
        s.proj k (Nat.lt_of_succ_lt hp) (d i x)) ∧
      IsNormalCrossing {x | s.toBase (d 0 x) = OnePoint.infty} := by
  classical
  have := Fintype.ofFinite κ
  let Y : (κ × PLift (p + 1 < r + 1)) ⊕ Fin (p + 2) → SmoothProjectiveVariety :=
    Sum.elim (fun k => (H k.1).levels.obj ⟨p + 1, k.2.down⟩) fun _ => s.obj
  let R : Set (∀ i, (Y i).points) := {z | (fun j => z (Sum.inr j)) ∈ s.matching} ∩
    ⋂ (k : κ × PLift (p + 1 < r + 1)) (j : Fin (p + 2)),
      {z | (H k.1).levels.face p k.2.down j (z (Sum.inl k)) =
        s.proj k.1 (Nat.lt_of_succ_lt k.2.down) (z (Sum.inr j))}
  have hR : IsClosedLocus Y R :=
    (s.isClosedLocus Y Sum.inr (fun _ => id) fun _ => isRegularPairMap_inclusion subset_rfl).inter
      (isClosedLocus_iInter fun k => isClosedLocus_iInter fun j =>
        isClosedLocus_eq (X := Y) (Sum.inl k) (Sum.inr j)
          ((H k.1).levels.isRegular_face p k.2.down j) (s.isRegular_proj k.1 _))
  obtain ⟨S, π, hπ, hc, hmem, hsurj, hcross⟩ := hR.exists_cover_crossing
    (isClosedLocus_preimage (Y := Y) (Sum.inr 0)
      (s.isRegularOver_toBase.isZariskiClosedPair_infty s.obj.isZariskiClosed))
  refine ⟨S, fun k hp => π (Sum.inl (k, ⟨hp⟩)), fun j => π (Sum.inr j),
    fun k hp => hπ (Sum.inl (k, ⟨hp⟩)), fun j => hπ (Sum.inr j), fun j => hc (Sum.inr j),
    fun x => (hmem x).1, fun y hy h => ?_, fun k hp j x => mem_iInter₂.1 (hmem x).2 (k, ⟨hp⟩) j,
    isNormalCrossing_of_isCrossingAt hcross⟩
  choose x hx using fun k : κ × PLift (p + 1 < r + 1) =>
    (s.isMatching_proj k.1 (Nat.lt_of_succ_lt k.2.down) y hy).exists_face_eq k.2.down
      (by rwa [s.toBase_proj])
  obtain ⟨z, hz⟩ := hsurj (a := fun i => match i with
    | Sum.inl k => x k
    | Sum.inr j => y j) ⟨⟨hy, mem_iInter₂.2 fun k j => hx k j⟩, h⟩
  exact ⟨z, fun i => congrFun hz (Sum.inr i)⟩

/-- There is a level over every level. -/
theorem RefinedLevel.nonempty_next [Finite κ] {p : ℕ} (s : RefinedLevel H p) : Nonempty s.Next := by
  obtain ⟨S, q, d, hq, hd, hc, hmatch, hsurj, hface, hcross⟩ := s.exists_cover
  have hbase : ∀ i x, s.toBase (d i x) = s.toBase (d 0 x) := fun i x => s.toBase_eq _ (hmatch x) i
  let t : RefinedLevel H (p + 1) :=
    { obj := S
      toBase := s.toBase.comp ⟨d 0, hc 0⟩
      isRegularOver_toBase := s.isRegularOver_toBase.comp (hd 0)
      isNormalCrossing := hcross
      matching := {y | ∀ i j : Fin (p + 2), i ≤ j → d i (y j.succ) = d j (y i.castSucc)}
      isClosedLocus := fun Y e g hg => by
        convert isClosedLocus_iInter fun i : Fin (p + 2) => isClosedLocus_iInter
          fun j : Fin (p + 2) => isClosedLocus_iInter
            fun _ : i ≤ j => isClosedLocus_eq (e j.succ) (e i.castSucc)
              (isRegularPairMap_comp (hd i) (hg j.succ))
              (isRegularPairMap_comp (hd j) (hg i.castSucc)) using 1
        ext z
        simp only [mem_iInter]
        rfl
      toBase_eq := fun y hy i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rfl
        · exact (congrArg s.toBase (hy 0 i (Fin.zero_le _))).trans (hbase _ _)
      proj := q
      isRegular_proj := hq
      toBase_proj := fun k hp x => by
        rw [← (H k).toBase_face p hp 0, hface, s.toBase_proj]
        rfl
      isMatching_proj := fun k hp y hy i j hij => by
        rw [hface, hface, hy i j hij] }
  exact ⟨t, d, hd, hbase, fun y => Iff.rfl, hmatch, hsurj, hface⟩

/-- There is a level `0` that maps onto the variety such that all pairs of points over the same
point are to be the faces of a point. -/
theorem RefinedLevel.exists_zero [Finite κ] [Nonempty κ] : ∃ s : RefinedLevel H 0,
    (∀ x : M, ∃ y, s.toBase y = x) ∧ s.matching = {y | s.toBase (y 0) = s.toBase (y 1)} := by
  classical
  have := Fintype.ofFinite κ
  let k₀ := Classical.arbitrary κ
  let Y (k : κ) : SmoothProjectiveVariety := (H k).levels.obj 0
  have hreg : ∀ k, X.IsRegularOver ((H k).toBase 0) := fun k =>
    (isRegularMap_ofPair_iff _).1 ((H k).isRegularMap_toBase 0)
  have hcont : ∀ k, Continuous ((H k).toBase 0) := fun k => (H k).continuous_toBase 0
  obtain ⟨S, π, hπ, hc, hmem, hsurj, hcross⟩ := (isClosedLocus_iInter fun k =>
    isClosedLocus_iInter fun l => X.isClosedLocus_eq (Y := Y) k l (hreg k) (hcont k) (hreg l)
      (hcont l)).exists_cover_crossing (isClosedLocus_preimage (Y := Y) k₀
        ((hreg k₀).isZariskiClosedPair_infty (Y k₀).isZariskiClosed))
  have hbase : ∀ k l x, (H k).toBase 0 (π k x) = (H l).toBase 0 (π l x) := fun k l x =>
    mem_iInter₂.1 (hmem x) k l
  let δ : C(S.points, OnePoint M) := ⟨(H k₀).toBase 0 ∘ π k₀, (hcont k₀).comp (hc k₀)⟩
  have hδ : X.IsRegularOver δ := (hreg k₀).comp (hπ k₀)
  let s : RefinedLevel H 0 :=
    { obj := S
      toBase := δ
      isRegularOver_toBase := hδ
      isNormalCrossing := isNormalCrossing_of_isCrossingAt hcross
      matching := {y | δ (y 0) = δ (y 1)}
      isClosedLocus := fun Z e q hq => X.isClosedLocus_eq (Y := Z) (e 0) (e 1) (hδ.comp (hq 0))
        (δ.continuous.comp (continuous_of_isRegularPairMap (hq 0))) (hδ.comp (hq 1))
        (δ.continuous.comp (continuous_of_isRegularPairMap (hq 1)))
      toBase_eq := fun y hy => Fin.forall_fin_two.2 ⟨rfl, hy.symm⟩
      proj := fun k _ => π k
      isRegular_proj := fun k _ => hπ k
      toBase_proj := fun k _ => hbase k k₀
      isMatching_proj := fun k _ y hy => (hbase k k₀ _).trans (Eq.trans hy (hbase k k₀ _).symm) }
  refine ⟨s, fun x => ?_, rfl⟩
  choose y hy using fun k => (H k).exists_toBase_eq x
  obtain ⟨z, hz⟩ := hsurj (a := y) ⟨mem_iInter₂.2 fun k l => (hy k).trans (hy l).symm, fun h =>
    OnePoint.coe_ne_infty x ((hy k₀).symm.trans h)⟩
  exact ⟨z, (congrArg ((H k₀).toBase 0) (congrFun hz k₀)).trans (hy k₀)⟩

/-- **Common refinements**: finitely many compactified hypercoverings of a variety have a common
refinement. -/
theorem exists_common_refinement [Finite κ] [Nonempty κ] (H : κ → CompactifiedHypercovering X r) :
    ∃ E : CompactifiedHypercovering X r, ∀ k, Nonempty (HypercoveringHom E (H k)) := by
  obtain ⟨s₀, hs₀, hmatch⟩ := RefinedLevel.exists_zero (H := H)
  let s : ∀ p, RefinedLevel H p := Nat.rec s₀ fun _ t => (Classical.choice t.nonempty_next).next
  let n : ∀ p, (s p).Next := fun p => Classical.choice (s p).nonempty_next
  refine ⟨{
    levels :=
      { obj := fun p => (s p).obj
        face := fun p _ => (n p).face
        isRegular_face := fun p _ => (n p).isRegular_face
        continuous_face := fun p _ i => continuous_of_isRegularPairMap ((n p).isRegular_face i)
        face_face := fun p _ i j hij x =>
          ((n p).mem_matching _).1 ((n (p + 1)).face_mem x) i j hij
        toBase := fun _ _ => point
        isRegular_toBase := fun _ => isRegularPairMap_pointPair _
        continuous_toBase := fun _ => continuous_const
        toBase_face := fun _ _ _ _ => rfl }
    toBase := fun p => (s p).toBase
    isRegularMap_toBase := fun p => (isRegularMap_ofPair_iff _).2 (s p).isRegularOver_toBase
    continuous_toBase := fun p => (s p).toBase.continuous
    toBase_face := fun p _ => (n p).toBase_face
    isNormalCrossing := fun p => (s p).isNormalCrossing
    exists_toBase_eq := hs₀
    exists_face_zero_eq := fun _ y hy => (n 0).exists_face_eq y (hmatch ▸ hy)
    exists_face_succ_eq := fun p _ y hy =>
      (n (p + 1)).exists_face_eq y (((n p).mem_matching y).2 hy) }, fun k => ⟨?_⟩⟩
  exact
    { toFun := fun p => (s p).proj k
      isRegular := fun p => (s p).isRegular_proj k
      face_toFun := fun p => (n p).face_proj k
      toBase_toFun := fun p => (s p).toBase_proj k }

end FurtherNotions.DeligneWeight
