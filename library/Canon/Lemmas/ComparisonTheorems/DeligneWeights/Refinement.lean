/-
Common refinements of hypercoverings with normal crossings at infinity.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Compact
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Cover
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Equalizer
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.NormalCrossing
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap

/-!
# Common refinements of compactified hypercoverings

A compactified hypercovering of a complex variety is built level by level, over finitely many given
ones.  The families of points of a level that are to be the faces of a point of the next one,
together with the points of the given hypercoverings that have the images of the family as their
faces, form a projective variety.  Weak resolution of singularities covers its part over the variety
by a smooth projective variety, in which the points over infinity form a normal crossings divisor.

## Main definitions

* `ComparisonTheorems.DeligneWeights.HypercoveringHom E H`: the maps of compactified hypercoverings.

## Main results

* `ComparisonTheorems.DeligneWeights.exists_hypercoveringHom`: finitely many compactified hypercoverings
  have a common refinement.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions FurtherNotions.WeightFiltration Set Topology

namespace ComparisonTheorems.DeligneWeights

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}

/-- The **maps of compactified hypercoverings** of `X`: regular maps of the compactifications of the
levels over the one-point compactification of `X` that commute with the faces. -/
structure HypercoveringHom (E H : CompactifiedHypercovering X r) where
  /-- The maps of the levels. -/
  toFun : ∀ p, (E.levels.obj p).points → (H.levels.obj p).points
  isRegular : ∀ p, IsRegularPairMap _ _ (toFun p)
  toBase_toFun : ∀ p x, H.toBase p (toFun p x) = E.toBase p x
  face_toFun : ∀ p hp i x, H.levels.face p hp i (toFun ⟨p + 1, hp⟩ x) =
    toFun ⟨p, Nat.lt_of_succ_lt hp⟩ (E.levels.face p hp i x)

variable {κ : Type} (H : κ → CompactifiedHypercovering X r)

/-- One level of a compactified hypercovering of `X` over the hypercoverings `H k`, with the set of
the families of its points that are to be the faces of a point of the next level. -/
structure RefinementLevel (p : ℕ) where
  /-- The variety. -/
  obj : SmoothProjectiveVariety
  /-- The map to the one-point compactification of `X`. -/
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
  exists_face_eq_proj : ∀ k (hp : p + 1 < r + 1), ∀ y ∈ matching, toBase (y 0) ≠ OnePoint.infty →
    ∃ x, ∀ i, (H k).levels.face p hp i x = proj k (Nat.lt_of_succ_lt hp) (y i)

namespace RefinementLevel

variable {H}

/-- A level over the level `s`, with its face maps. -/
structure Next {p : ℕ} (s : RefinementLevel H p) where
  /-- The next level. -/
  next : RefinementLevel H (p + 1)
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

/-- The families of points that are to be faces, with points of the given hypercoverings that have
their images as faces, are covered by a smooth projective variety. -/
theorem exists_cover [Finite κ] {p : ℕ} (s : RefinementLevel H p) :
    ∃ (S : SmoothProjectiveVariety)
      (q : ∀ (k : κ) (hp : p + 1 < r + 1), S.points → ((H k).levels.obj ⟨p + 1, hp⟩).points)
      (d : Fin (p + 2) → S.points → s.obj.points),
      (∀ k hp, IsRegularPairMap _ _ (q k hp)) ∧ (∀ i, IsRegularPairMap _ _ (d i)) ∧
      (∀ x, (fun i => d i x) ∈ s.matching) ∧
      (∀ y ∈ s.matching, s.toBase (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, d i x = y i) ∧
      (∀ k hp i x, (H k).levels.face p hp i (q k hp x) =
        s.proj k (Nat.lt_of_succ_lt hp) (d i x)) ∧
      IsNormalCrossing ((fun x => s.toBase (d 0 x)) ⁻¹' {OnePoint.infty}) := by
  classical
  have := Fintype.ofFinite κ
  let Y : (κ × PLift (p + 1 < r + 1)) ⊕ Fin (p + 2) → SmoothProjectiveVariety :=
    Sum.elim (fun k => (H k.1).levels.obj ⟨p + 1, k.2.down⟩) fun _ => s.obj
  have hR := (s.isClosedLocus Y Sum.inr (fun _ => id) fun _ =>
      isRegularPairMap_inclusion subset_rfl).inter
    (isClosedLocus_iInter fun k : κ × PLift (p + 1 < r + 1) => isClosedLocus_iInter fun j =>
      isClosedLocus_eq (X := Y) (Sum.inl k) (Sum.inr j) ((H k.1).levels.isRegular_face p k.2.down j)
        (s.isRegular_proj k.1 (Nat.lt_of_succ_lt k.2.down)))
  obtain ⟨S, π, hπ, -, hπR, hsurj, hcross⟩ := hR.exists_cover_crossing
    (isClosedLocus_preimage (Y := Y) (Sum.inr 0)
      (s.isRegularOver_toBase.isZariskiClosedPair_infty s.obj.isZariskiClosed))
  refine ⟨S, fun k hp => π (Sum.inl (k, ⟨hp⟩)), fun j => π (Sum.inr j),
    fun k hp => hπ (Sum.inl (k, ⟨hp⟩)), fun j => hπ (Sum.inr j), fun x => (hπR x).1,
    fun y hy h0 => ?_, fun k hp j x => mem_iInter₂.1 (hπR x).2 (k, ⟨hp⟩) j,
    isNormalCrossing_of_isCrossingAt hcross⟩
  choose x hx using fun k : κ × PLift (p + 1 < r + 1) =>
    s.exists_face_eq_proj k.1 k.2.down y hy h0
  obtain ⟨z, hz⟩ := hsurj (a := fun i => match i with
    | Sum.inl k => x k
    | Sum.inr j => y j) ⟨⟨hy, mem_iInter₂.2 fun k j => hx k j⟩, h0⟩
  exact ⟨z, fun i => congrFun hz (Sum.inr i)⟩

/-- There is a level over every level. -/
theorem nonempty_next [Finite κ] {p : ℕ} (s : RefinementLevel H p) : Nonempty s.Next := by
  obtain ⟨S, q, d, hq, hd, hmem, hsurj, hface, hcross⟩ := s.exists_cover
  have hbase : ∀ i x, s.toBase (d i x) = s.toBase (d 0 x) := fun i x => s.toBase_eq _ (hmem x) i
  let t : RefinementLevel H (p + 1) :=
    { obj := S
      toBase := s.toBase.comp ⟨d 0, continuous_of_isRegularPairMap (hd 0)⟩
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
      exists_face_eq_proj := fun k hp y hy h0 =>
        (H k).exists_face_succ_eq p hp (fun i => q k (Nat.lt_of_succ_lt hp) (y i))
          (fun i j hij => by rw [hface, hface, hy i j hij]) <| by
            rw [← (H k).toBase_face p _ 0, hface, s.toBase_proj]
            exact h0 }
  exact ⟨t, d, hd, hbase, fun y => Iff.rfl, hmem, hsurj, hface⟩

variable (H)

/-- There is a level `0` that maps onto `X` such that all pairs of points over the same point of `X`
are to be the faces of a point. -/
theorem exists_zero [Finite κ] : ∃ s : RefinementLevel H 0,
    (∀ x : M, ∃ y, s.toBase y = x) ∧ s.matching = {y | s.toBase (y 0) = s.toBase (y 1)} := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨S₀, ε, hε, hεc, hε₀⟩ := X.exists_smoothCover
  let Y : Option κ → SmoothProjectiveVariety := fun k => k.elim S₀ fun k => (H k).levels.obj 0
  obtain ⟨S, π, hπ, hc, hπR, hsurj, hcross⟩ := (isClosedLocus_iInter fun k : κ =>
    X.isClosedLocus_eq (Y := Y) (some k) none
      ((isRegularMap_ofPair_iff _).1 ((H k).isRegularMap_toBase 0)) ((H k).continuous_toBase 0)
      hε hεc).exists_cover_crossing
    (isClosedLocus_preimage (Y := Y) none (hε.isZariskiClosedPair_infty S₀.isZariskiClosed))
  let δ : C(S.points, OnePoint M) := ⟨ε ∘ π none, hεc.comp (hc none)⟩
  have hδ : X.IsRegularOver δ := hε.comp (hπ none)
  have hbase : ∀ k x, (H k).toBase 0 (π (some k) x) = δ x := fun k x => mem_iInter.1 (hπR x) k
  let s : RefinementLevel H 0 :=
    { obj := S
      toBase := δ
      isRegularOver_toBase := hδ
      isNormalCrossing := isNormalCrossing_of_isCrossingAt hcross
      matching := {y | δ (y 0) = δ (y 1)}
      isClosedLocus := fun Y e q hq => X.isClosedLocus_eq (e 0) (e 1) (hδ.comp (hq 0))
        (δ.continuous.comp (continuous_of_isRegularPairMap (hq 0))) (hδ.comp (hq 1))
        (δ.continuous.comp (continuous_of_isRegularPairMap (hq 1)))
      toBase_eq := fun y hy => Fin.forall_fin_two.2 ⟨rfl, hy.symm⟩
      proj := fun k _ => π (some k)
      isRegular_proj := fun k _ => hπ (some k)
      toBase_proj := fun k _ => hbase k
      exists_face_eq_proj := fun k hp y hy h0 => (H k).exists_face_zero_eq hp _
        ((hbase k _).trans (Eq.trans hy (hbase k _).symm)) fun h => h0 ((hbase k _).symm.trans h) }
  refine ⟨s, fun x => ?_, rfl⟩
  obtain ⟨y, hy⟩ := hε₀ x
  choose z hz using fun k => (H k).exists_toBase_eq x
  obtain ⟨w, hw⟩ := hsurj (a := fun k => match k with
    | none => y
    | some k => z k) ⟨mem_iInter.2 fun k => (hz k).trans hy.symm, fun h =>
    OnePoint.coe_ne_infty x (hy.symm.trans h)⟩
  exact ⟨w, (congrArg ε (congrFun hw none)).trans hy⟩

end RefinementLevel

/-- **Finitely many compactified hypercoverings have a common refinement.** -/
theorem exists_hypercoveringHom [Finite κ] :
    ∃ E : CompactifiedHypercovering X r, ∀ k, Nonempty (HypercoveringHom E (H k)) := by
  obtain ⟨s₀, hs₀, hmatch⟩ := RefinementLevel.exists_zero H
  let s : ∀ p, RefinementLevel H p := Nat.rec s₀ fun _ t =>
    (Classical.choice t.nonempty_next).next
  let n : ∀ p, (s p).Next := fun p => Classical.choice (s p).nonempty_next
  exact ⟨{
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
    toBase_face := fun p _ i x => (n p).toBase_face i x
    isNormalCrossing := fun p => (s p).isNormalCrossing
    exists_toBase_eq := hs₀
    exists_face_zero_eq := fun _ y hy => (n 0).exists_face_eq y (hmatch ▸ hy)
    exists_face_succ_eq := fun p _ y hy =>
      (n (p + 1)).exists_face_eq y (((n p).mem_matching y).2 hy) }, fun k => ⟨
    { toFun := fun p => (s p).proj k p.2
      isRegular := fun p => (s p).isRegular_proj k p.2
      toBase_toFun := fun p => (s p).toBase_proj k p.2
      face_toFun := fun p => (n p).face_proj k }⟩⟩

end ComparisonTheorems.DeligneWeights
