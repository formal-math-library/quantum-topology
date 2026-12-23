/-
Complex varieties have smooth hypercoverings.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Existence
import Canon.FurtherNotions.DeligneWeight.Hypercovering

/-!
# Existence and truncation of smooth hypercoverings

The levels of a smooth hypercovering are built one after the other, as for the truncated ones.

## Main definitions

* `FurtherNotions.CompactifiedLevel X p`: one level, with the families that are to be faces of a point.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.truncate S r`: the levels `0, …, r` of `S`.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.ofLevel s₀`: a hypercovering with the level `s₀`.

## Main results

* `ComparisonTheorems.DeligneWeight.nonempty_smoothHypercovering`.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions FurtherNotions.WeightFiltration

noncomputable section

namespace FurtherNotions

open WeightFiltration Set

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

/-- One level of a compactified hypercovering of `X`, with the set of the families of its points
that are to be the faces of a point of the next level. -/
structure CompactifiedLevel (X : ComplexVariety M) (p : ℕ) where
  /-- The variety. -/
  obj : SmoothProjectiveVariety
  /-- The map to the one-point compactification of `X`. -/
  toBase : C(obj.points, OnePoint M)
  isRegularOver_toBase : X.IsRegularOver toBase
  isNormalCrossing : IsNormalCrossing (toBase ⁻¹' {OnePoint.infty})
  /-- The families that are to be the faces of a point. -/
  matching : Set (Fin (p + 2) → obj.points)
  isClosedLocus : IsClosedLocus (fun _ => obj) matching
  toBase_eq : ∀ y ∈ matching, ∀ i, toBase (y i) = toBase (y 0)

namespace CompactifiedLevel

/-- A level over the level `s`, with its face maps. -/
structure Next {p : ℕ} (s : CompactifiedLevel X p) where
  /-- The next level. -/
  next : CompactifiedLevel X (p + 1)
  /-- The face maps. -/
  face : Fin (p + 2) → next.obj.points → s.obj.points
  isRegular_face : ∀ i, IsRegularPairMap _ _ (face i)
  toBase_face : ∀ i x, s.toBase (face i x) = next.toBase x
  mem_matching : ∀ y, y ∈ next.matching ↔
    ∀ i j : Fin (p + 2), i ≤ j → face i (y j.succ) = face j (y i.castSucc)
  face_mem : ∀ x, (fun i => face i x) ∈ s.matching
  exists_face_eq : ∀ y ∈ s.matching, s.toBase (y 0) ≠ OnePoint.infty → ∃ x, ∀ i, face i x = y i

/-- There is a level over every level. -/
private theorem nonempty_next {p : ℕ} (s : CompactifiedLevel X p) : Nonempty s.Next := by
  obtain ⟨S, d, hd, hc, hmem, hsurj, hcross⟩ := s.isClosedLocus.exists_cover_crossing
    (isClosedLocus_preimage (Y := fun _ => s.obj) 0
      (s.isRegularOver_toBase.isZariskiClosedPair_infty s.obj.isZariskiClosed))
  have hbase : ∀ i x, s.toBase (d i x) = s.toBase (d 0 x) := fun i x => s.toBase_eq _ (hmem x) i
  let t : CompactifiedLevel X (p + 1) :=
    { obj := S
      toBase := s.toBase.comp ⟨d 0, hc 0⟩
      isRegularOver_toBase := s.isRegularOver_toBase.comp (hd 0)
      isNormalCrossing := isNormalCrossing_of_isCrossingAt hcross
      matching := {y | ∀ i j : Fin (p + 2), i ≤ j → d i (y j.succ) = d j (y i.castSucc)}
      isClosedLocus := by
        convert isClosedLocus_iInter fun i : Fin (p + 2) => isClosedLocus_iInter
          fun j : Fin (p + 2) => isClosedLocus_iInter fun _ : i ≤ j =>
            isClosedLocus_eq (X := fun _ => S) j.succ i.castSucc (hd i) (hd j) using 1
        ext y
        simp only [mem_iInter]
        rfl
      toBase_eq := fun y hy i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rfl
        · exact (congrArg s.toBase (hy 0 i (Fin.zero_le _))).trans (hbase _ _) }
  refine ⟨t, d, hd, hbase, fun y => Iff.rfl, hmem, fun y hy h0 => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj ⟨hy, h0⟩
  exact ⟨x, fun i => rfl⟩

/-- There is a level `0` that maps onto `X` such that all pairs of points over the same point of `X`
are to be the faces of a point. -/
private theorem exists_zero (X : ComplexVariety M) : ∃ s : CompactifiedLevel X 0,
    (∀ x : M, ∃ y, s.toBase y = x) ∧ s.matching = {y | s.toBase (y 0) = s.toBase (y 1)} := by
  obtain ⟨S₀, ε, hε, hεc, hε₀⟩ := X.exists_smoothCover
  obtain ⟨S, d, hd, hc, -, hsurj, hcross⟩ :=
    (isClosedLocus_univ (X := fun _ : Unit => S₀)).exists_cover_crossing
      (isClosedLocus_preimage (Y := fun _ => S₀) ()
        (hε.isZariskiClosedPair_infty S₀.isZariskiClosed))
  have hd₀ : ∀ y : Unit → S₀.points, ε (y ()) ≠ OnePoint.infty → ∃ z, d () z = y () := by
    intro y h0
    obtain ⟨z, rfl⟩ := hsurj ⟨mem_univ y, h0⟩
    exact ⟨z, rfl⟩
  let δ : C(S.points, OnePoint M) := ⟨ε ∘ d (), hεc.comp (hc ())⟩
  have hδ : X.IsRegularOver δ := hε.comp (hd ())
  let s : CompactifiedLevel X 0 :=
    { obj := S
      toBase := δ
      isRegularOver_toBase := hδ
      isNormalCrossing := isNormalCrossing_of_isCrossingAt hcross
      matching := {y | δ (y 0) = δ (y 1)}
      isClosedLocus :=
        X.isClosedLocus_eq (Y := fun _ => S) 0 1 hδ δ.continuous hδ δ.continuous
      toBase_eq := fun y hy => Fin.forall_fin_two.2 ⟨rfl, Eq.symm hy⟩ }
  refine ⟨s, fun x => ?_, rfl⟩
  obtain ⟨y, hy⟩ := hε₀ x
  have h0 : ε y ≠ OnePoint.infty := by
    rw [hy]
    exact OnePoint.coe_ne_infty x
  obtain ⟨z, hz⟩ := hd₀ (fun _ => y) h0
  exact ⟨z, (congrArg ε hz).trans hy⟩

end CompactifiedLevel

end FurtherNotions

namespace ComparisonTheorems.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M}

/-- The levels `0, …, r` of a smooth hypercovering. -/
def SmoothHypercovering.truncate (S : SmoothHypercovering X) (r : ℕ) :
    CompactifiedHypercovering X r where
  levels :=
    { obj := fun p => S.level p
      face := fun p _ i => S.face p i
      isRegular_face := fun p _ => S.isRegular_face p
      continuous_face := fun p _ i => (S.face p i).continuous
      face_face := fun p _ => S.face_face p
      toBase := fun _ _ => point
      isRegular_toBase := fun _ => isRegularPairMap_pointPair _
      continuous_toBase := fun _ => continuous_const
      toBase_face := fun _ _ _ _ => rfl }
  toBase p := S.toBase p
  isRegularMap_toBase p := S.isRegularMap_toBase p
  continuous_toBase p := (S.toBase p).continuous
  toBase_face p _ := S.toBase_face p
  isNormalCrossing p := S.isNormalCrossing p
  exists_toBase_eq := S.exists_toBase_eq
  exists_face_zero_eq _ := S.exists_face_zero_eq
  exists_face_succ_eq p _ := S.exists_face_succ_eq p

/-- A smooth hypercovering with the given level `0`, which must map onto `X` and match all pairs of
points over the same point of `X`. -/
def SmoothHypercovering.ofLevel (s₀ : CompactifiedLevel X 0) (hs₀ : ∀ x : M, ∃ y, s₀.toBase y = x)
    (hmatch : s₀.matching = {y | s₀.toBase (y 0) = s₀.toBase (y 1)}) : SmoothHypercovering X :=
  let s : ∀ p, CompactifiedLevel X p := Nat.rec s₀ fun _ t =>
    (Classical.choice t.nonempty_next).next
  let n : ∀ p, (s p).Next := fun p => Classical.choice (s p).nonempty_next
  { level := fun p => (s p).obj
    face := fun p i => ⟨(n p).face i, continuous_of_isRegularPairMap ((n p).isRegular_face i)⟩
    isRegular_face := fun p => (n p).isRegular_face
    face_face := fun p i j hij x => ((n p).mem_matching _).1 ((n (p + 1)).face_mem x) i j hij
    toBase := fun p => (s p).toBase
    isRegularMap_toBase := fun p => (isRegularMap_ofPair_iff _).2 (s p).isRegularOver_toBase
    toBase_face := fun p => (n p).toBase_face
    isNormalCrossing := fun p => (s p).isNormalCrossing
    exists_toBase_eq := hs₀
    exists_face_zero_eq := fun y hy => (n 0).exists_face_eq y (hmatch.ge hy)
    exists_face_succ_eq := fun p y hy =>
      (n (p + 1)).exists_face_eq y (((n p).mem_matching y).2 hy) }

variable (X) in
/-- **Every complex variety has a smooth hypercovering.** -/
theorem nonempty_smoothHypercovering : Nonempty (SmoothHypercovering X) := by
  obtain ⟨s₀, hs₀, hmatch⟩ := CompactifiedLevel.exists_zero X
  exact ⟨.ofLevel s₀ hs₀ hmatch⟩

end ComparisonTheorems.DeligneWeight
