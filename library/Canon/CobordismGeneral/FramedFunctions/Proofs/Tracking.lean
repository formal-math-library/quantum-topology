import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation

/-!
# Deformations tracked by moves

A deformation of families of bordisms with fields is tracked when the points of all its members
are carried by one move of finitely many first coordinates and of the times, over the parameters
and the time of the deformation, and none of them leaves a given set.  Deformations of values,
deformations by moves and their concatenations are tracked.  So a family in a Euclidean space,
away from some walls, stays there along such a deformation.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsTrack`, `IsTracked`: tracked deformations.

## Main results

* `CobordismGeneral.FramedFunctions.IsTracked.of_family`, `IsTracked.of_move`: the two kinds.
* `CobordismGeneral.FramedFunctions.exists_concatenation_tracked`: concatenation.
* `CobordismGeneral.FramedFunctions.exists_deformation_refl_tracked`: the constant deformation.
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism
open CobordismLow.DimensionOne (pullFamily pullField sameFieldMember_pullField)
open CobordismLow.Generic (atParam IsChartBound Move)
open CobordismLow.Tower (Deformation firstHalf secondHalf continuous_firstHalf
  continuous_secondHalf joinedMember)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}
  {x y z : StructuredFamily (fieldStructure D) m k b}

/-- The position of a point at a parameter and a time of a move over both. -/
def trackMap (Φ : Move n N (TopologicalSimplex b.len × I)) (s : TopologicalSimplex b.len) (r : I)
    (e : Canon.Bordism.Ambient n) : Canon.Bordism.Ambient n :=
  (Φ.apply (e, (s, r))).1

/-- The members of the deformation are carried by the move, inside the set `U`. -/
structure IsTrack (G : Deformation x y) (Φ : Move n N (TopologicalSimplex b.len × I))
    (U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)) : Prop where
  /-- The move does nothing at time zero. -/
  change_zero : ∀ e s, Φ.change (e, (s, 0)) = 0
  /-- The parts of the members are the moved parts of the family. -/
  fibre_part : ∀ s r β, fibre ((G.member s r).family.part β) (stdSimplex.vertex 0) =
    trackMap Φ s r '' fibre (x.family.part β) s
  /-- The points stay in the set. -/
  mem : ∀ s r, ∀ e ∈ fibre x.family.total s, (projLinear n N (trackMap Φ s r e), s) ∈ U

/-- The deformation is tracked by some move inside the set. -/
def IsTracked (G : Deformation x y) (N : ℕ)
    (U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)) : Prop :=
  ∃ Φ : Move n N (TopologicalSimplex b.len × I), IsTrack G Φ U

variable {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)}

/-- The fibres of a part of a pullback. -/
theorem fibre_part_pullFamily {a : SimplexCategory} {l : ℕ}
    (u : C(TopologicalSimplex a.len, TopologicalSimplex l)) (θ : BordismFamily n m k l)
    (β : Fin m) (t : TopologicalSimplex a.len) :
    fibre ((pullFamily u θ).part β) t = fibre (θ.part β) (u t) :=
  rfl

/-- The fibre of the total space is the union of those of the parts. -/
theorem fibre_total_eq_iUnion {l : ℕ} (θ : BordismFamily n m k l) (t : TopologicalSimplex l) :
    fibre θ.total t = ⋃ β, fibre (θ.part β) t := by
  ext e
  simp [fibre, BordismFamily.total]

/-- The move which does nothing. -/
def zeroMove (n N : ℕ) (P : Type) [TopologicalSpace P] : Move n N P :=
  Move.ofContracting (fun _ ↦ 0)
    (IsSmoothAlongFibres.of_contDiff (g := fun _ : (Fin N → ℝ) × (Fin n → ℝ) ↦
      (0 : (Fin N → ℝ) × (Fin n → ℝ))) contDiff_const)
    (fun _ x x' ↦ by rw [sub_self, norm_zero]; positivity) ⟨0, fun _ ↦ by simp⟩

/-- The positions under a move which does nothing there. -/
theorem trackMap_eq_self {Φ : Move n N (TopologicalSimplex b.len × I)}
    {s : TopologicalSimplex b.len} {r : I} (h : ∀ e, Φ.change (e, (s, r)) = 0)
    (e : Canon.Bordism.Ambient n) : trackMap Φ s r e = e := by
  simp [trackMap, Move.apply, h]

/-- Deformations which move no point are tracked. -/
theorem IsTracked.of_family {G : Deformation x y}
    (h : ∀ s r, (G.member s r).family = (atParam x s).family)
    (hU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U) (hN : IsChartBound x.family N) :
    IsTracked G N U := by
  refine ⟨zeroMove n N _, fun _ _ ↦ rfl, fun s r β ↦ ?_, fun s r e he ↦ ?_⟩
  · rw [h s r, funext (trackMap_eq_self (Φ := zeroMove n N _) (s := s) (r := r) fun _ ↦ rfl),
      image_id']
    exact fibre_part_pullFamily (ContinuousMap.const _ s) x.family β _
  · rw [trackMap_eq_self fun _ ↦ rfl]
    refine hU _ ?_
    rw [inclPoint_projLinear (p := (e, s)) (hN.zero _ he)]
    exact he

/-- Deformations by one move over the parameters and the time are tracked by it. -/
theorem IsTracked.of_move {G : Deformation x y} (Φ : Move n N (TopologicalSimplex b.len × I))
    (h0 : ∀ e s, Φ.change (e, (s, 0)) = 0)
    (hG : ∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (r : C(TopologicalSimplex a.len, I)),
      ∃ h : (Φ.pull (u.prodMk r)).Fits (pullFamily u x.family),
        G.family a u r = Move.moveField (pullField u x) h)
    (hU : ∀ q, inclPoint N q ∈ x.family.total → ∀ r,
      (q.1 + Φ.change (q.1, (q.2, r)), q.2) ∈ U) (hN : IsChartBound x.family N) :
    IsTracked G N U := by
  refine ⟨Φ, h0, fun s r β ↦ ?_, fun s r e he ↦ ?_⟩
  · obtain ⟨h, hm⟩ := hG (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
    rw [show G.member s r = Move.moveField _ h from hm]
    ext e
    constructor
    · rintro ⟨p, hp, hpe⟩
      refine ⟨p.1, hp, ?_⟩
      exact congrArg Prod.fst hpe
    · rintro ⟨e₀, he₀, rfl⟩
      exact ⟨(e₀, stdSimplex.vertex 0), he₀, rfl⟩
  · have hq : inclPoint N (projLinear n N e, s) ∈ x.family.total := by
      rw [inclPoint_projLinear (p := (e, s)) (hN.zero _ he)]
      exact he
    have hproj : projLinear n N (trackMap Φ s r e) =
        projLinear n N e + Φ.change (projLinear n N e, (s, r)) :=
      Φ.projLinear_apply (e, (s, r))
    rw [hproj]
    exact hU _ hq r

/-- The track of a point stays in the first coordinates. -/
theorem zero_trackMap (Φ : Move n N (TopologicalSimplex b.len × I))
    (hN : IsChartBound x.family N) {s : TopologicalSimplex b.len} (r : I)
    {e : Canon.Bordism.Ambient n} (he : e ∈ fibre x.family.total s) (j : ℕ) (hj : N ≤ j) :
    (trackMap Φ s r e).1 j = 0 := by
  simpa [trackMap, Move.apply, inclLinear, Nat.not_lt.2 hj] using hN.zero (e, s) he j hj

/-- A part of the last family of a tracked deformation is the moved part. -/
theorem IsTrack.part_eq {G : Deformation x y} {Φ : Move n N (TopologicalSimplex b.len × I)}
    (hΦ : IsTrack G Φ U) (β : Fin m) :
    y.family.part β =
      (Φ.pull ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))).apply ''
        x.family.part β := by
  ext ⟨e, s⟩
  have h := hΦ.fibre_part s 1 β
  rw [G.member_one] at h
  constructor
  · intro he
    obtain ⟨e₀, he₀, rfl⟩ := h.subset (show e ∈ fibre ((atParam y s).family.part β) _ from he)
    exact ⟨(e₀, s), he₀, rfl⟩
  · rintro ⟨⟨e₀, s₀⟩, he₀, hp⟩
    obtain rfl : s₀ = s := congrArg Prod.snd hp
    obtain rfl : trackMap Φ s₀ 1 e₀ = e := congrArg Prod.fst hp
    exact h.superset ⟨e₀, he₀, rfl⟩

/-- The last family of a tracked deformation lies in the same first coordinates. -/
theorem IsTrack.chartBound {G : Deformation x y} {Φ : Move n N (TopologicalSimplex b.len × I)}
    (hΦ : IsTrack G Φ U) (hN : IsChartBound x.family N) : IsChartBound y.family N := by
  have htot : y.family.total =
      (Φ.pull ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))).apply ''
        x.family.total := by
    simp only [BordismFamily.total, image_iUnion, hΦ.part_eq]
  refine ⟨fun p hp j hj ↦ Move.zero_image _ hN.zero p (htot ▸ hp) j hj, fun β ↦ ?_, ?_⟩
  · rw [hΦ.part_eq]
    exact Move.isFibrewiseSubmanifold_image _ (fun p hp ↦ hN.zero p (mem_iUnion.2 ⟨β, hp⟩))
      (hN.part β)
  · rw [htot]
    exact Move.isFibrewiseSubmanifold_image _ hN.zero hN.total

/-- The points of the last family of a tracked deformation lie in the set. -/
theorem IsTrack.mem_last {G : Deformation x y} {Φ : Move n N (TopologicalSimplex b.len × I)}
    (hΦ : IsTrack G Φ U) (q : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)
    (hq : inclPoint N q ∈ y.family.total) : q ∈ U := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  rw [hΦ.part_eq] at hβ
  obtain ⟨⟨e, s⟩, he, hp⟩ := hβ
  have h := hΦ.mem s 1 e (mem_iUnion.2 ⟨β, he⟩)
  rw [show trackMap Φ s 1 e = (inclPoint N q).1 from congrArg Prod.fst hp,
    show s = (inclPoint N q).2 from congrArg Prod.snd hp] at h
  simpa [inclPoint_eq, projLinear_inclLinear] using h

/-- Concatenation of moves: the first move in the first half of the time, then the second. -/
def joinMove (Φ Ψ : Move n N (TopologicalSimplex b.len × I)) :
    Move n N (TopologicalSimplex b.len × I) where
  change q := Φ.change (q.1, (q.2.1, firstHalf q.2.2)) +
    Ψ.change (Φ.chartMap (q.1, (q.2.1, firstHalf q.2.2)), (q.2.1, secondHalf q.2.2))
  isSmoothAlongFibres := by
    have h1 : Continuous fun z : TopologicalSimplex b.len × I ↦ (z.1, firstHalf z.2) :=
      continuous_fst.prodMk (continuous_firstHalf.comp continuous_snd)
    have h2 : Continuous fun z : TopologicalSimplex b.len × I ↦ (z.1, secondHalf z.2) :=
      continuous_fst.prodMk (continuous_secondHalf.comp continuous_snd)
    refine ((Φ.isSmoothAlongFibres.pullback h1).mono (by simp)).add ?_
    exact ((Ψ.isSmoothAlongFibres.pullback h2).mono (V := univ) (by simp)).comp
      ((Φ.isSmoothAlongFibres_chartMap.pullback h1).mono (by simp)) isOpen_univ isOpen_univ
      (mapsTo_univ _ _)
  injective w x₁ x₂ h := by
    simp only [← add_assoc] at h
    exact Φ.injective (w.1, firstHalf w.2) (Ψ.injective (w.1, secondHalf w.2) h)
  injective_fibreDeriv q v v' h := by
    set q₁ : _ × (TopologicalSimplex b.len × I) := (q.1, (q.2.1, firstHalf q.2.2))
    set q₂ : _ × (TopologicalSimplex b.len × I) := (Φ.chartMap q₁, (q.2.1, secondHalf q.2.2))
    have hd : HasFDerivAt (fun e ↦ Φ.change (e, q₁.2) + Ψ.change (Φ.chartMap (e, q₁.2), q₂.2))
        (fibreDeriv Φ.change q₁ + (fibreDeriv Ψ.change q₂).comp
          (ContinuousLinearMap.id ℝ _ + fibreDeriv Φ.change q₁)) q.1 :=
      ((Φ.isSmoothAlongFibres.hasFDerivAt (q := q₁) trivial).add
        ((Ψ.isSmoothAlongFibres.hasFDerivAt (q := q₂) trivial).comp q.1
          (Φ.hasFDerivAt_chartMap q₁)) :)
    simp only [fibreDeriv, q₁, q₂] at h hd ⊢
    rw [hd.fderiv] at h
    refine Φ.injective_fibreDeriv q₁ (Ψ.injective_fibreDeriv q₂ ?_)
    simpa [add_assoc, fibreDeriv, q₁, q₂] using h
  bounded := by
    obtain ⟨C, hC⟩ := Φ.bounded
    obtain ⟨C', hC'⟩ := Ψ.bounded
    exact ⟨C + C', fun q ↦ (norm_add_le _ _).trans (add_le_add (hC _) (hC' _))⟩

/-- The positions under a concatenation of moves. -/
theorem trackMap_joinMove (Φ Ψ : Move n N (TopologicalSimplex b.len × I))
    (s : TopologicalSimplex b.len) (r : I) (e : Canon.Bordism.Ambient n) :
    trackMap (joinMove Φ Ψ) s r e =
      trackMap Ψ s (secondHalf r) (trackMap Φ s (firstHalf r) e) := by
  simp [trackMap, joinMove, Move.apply, Move.chartMap, map_add, projLinear_inclLinear, add_assoc]

/-- A concatenation whose members are the joined members. -/
theorem exists_concatenation_member (G : Deformation x y) (H : Deformation y z) :
    ∃ K : Deformation x z, ∀ s r, K.member s r = joinedMember G H s r := by
  have hglue : ∀ (a : SimplexCategory) (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
      (r : C(TopologicalSimplex a.len, I)), ∃ θ : StructuredFamily (fieldStructure D) m k a,
      ∀ t, θ.SameFieldMember t (joinedMember G H (u t) (r t)) (stdSimplex.vertex 0) := by
    intro a u r
    let C : Bool → Set (TopologicalSimplex a.len) := fun j ↦
      if j then {t | (r t : ℝ) ≤ 1 / 2} else {t | 1 / 2 ≤ (r t : ℝ)}
    let X : Bool → StructuredFamily (fieldStructure D) m k a := fun j ↦
      if j then G.family a u ((⟨firstHalf, continuous_firstHalf⟩ : C(I, I)).comp r)
      else H.family a u ((⟨secondHalf, continuous_secondHalf⟩ : C(I, I)).comp r)
    have hX : ∀ j t, t ∈ C j →
        (X j).SameFieldMember t (joinedMember G H (u t) (r t)) (stdSimplex.vertex 0) := by
      intro j t ht
      cases j
      · refine (H.sameFieldMember_member u _ t).trans ?_
        replace ht : 1 / 2 ≤ (r t : ℝ) := ht
        unfold joinedMember
        split_ifs with h
        · have e₁ : firstHalf (r t) = 1 :=
            Subtype.ext (min_eq_left (show (1 : ℝ) ≤ 2 * r t by linarith))
          have e₂ : secondHalf (r t) = 0 :=
            Subtype.ext (max_eq_left (show 2 * (r t : ℝ) - 1 ≤ 0 by linarith))
          change (H.member (u t) (secondHalf (r t))).SameFieldMember _ _ _
          rw [e₁, e₂, H.member_zero, G.member_one]
          exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
        · exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
      · refine (G.sameFieldMember_member u _ t).trans ?_
        unfold joinedMember
        rw [if_pos (show (r t : ℝ) ≤ 1 / 2 from ht)]
        exact ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
    have hC : ∀ j, IsClosed (C j) := by
      intro j
      cases j
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_le (by fun_prop) continuous_const
    have hcov : ∀ t, ∃ j, t ∈ C j := fun t ↦
      (le_total (r t : ℝ) (1 / 2)).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
    let incl : ∀ j, C(C j, TopologicalSimplex a.len) := fun j ↦
      ⟨Subtype.val, continuous_subtype_val⟩
    have hag : ∀ j j' t (h : t ∈ C j) (h' : t ∈ C j'), (X j).SameFieldMember t (X j') t :=
      fun j j' t h h' ↦ (hX j t h).trans (hX j' t h').symm
    obtain ⟨θ, hθ⟩ := BordismFamily.exists_glue hC hcov incl (fun j ↦ (X j).family)
      fun j j' t h h' ↦ (hag j j' t h h').1
    obtain ⟨φ, hφ⟩ := StructuredFamily.exists_glue (b := a) hC hcov incl X θ hθ
      fun j j' t h h' e ↦ (hag j j' t h h').2 e
    refine ⟨⟨θ, φ⟩, fun t ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcov t
    have hmem : StructuredFamily.SameFieldMember
        (⟨θ, φ⟩ : StructuredFamily (fieldStructure D) m k a) t (X j) t :=
      ⟨hθ j ⟨t, hj⟩, fun e he he' ↦ hφ j ⟨t, hj⟩ e he he'⟩
    exact hmem.trans (hX j t hj)
  choose fam hfam using hglue
  have hpoint : ∀ (s : TopologicalSimplex b.len) (r : I),
      fam ⦋0⦌ (ContinuousMap.const _ s) (ContinuousMap.const _ r) = joinedMember G H s r :=
    fun s r ↦ StructuredFamily.eq_of_sameFieldMember fun t ↦ by
      obtain rfl : t = stdSimplex.vertex 0 :=
        Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t _
      exact hfam _ _ _ _
  refine ⟨⟨fam, fun {a c} u r v ↦ ?_, fun {a} u r hr ↦ ?_, fun {a} u r hr ↦ ?_⟩, hpoint⟩
  · exact StructuredFamily.eq_of_sameFieldMember fun t ↦
      ((sameFieldMember_pullField v _ t).trans (hfam a u r (v t))).trans
        (hfam c (u.comp v) (r.comp v) t).symm
  · refine StructuredFamily.eq_of_sameFieldMember fun t ↦ (hfam a u r t).trans ?_
    rw [show joinedMember G H (u t) (r t) = atParam x (u t) by
      rw [joinedMember, hr t, if_pos (by norm_num),
        show firstHalf 0 = 0 from Subtype.ext (by simp [firstHalf]), G.member_zero]]
    exact (sameFieldMember_pullField _ x _).trans (sameFieldMember_pullField u x t).symm
  · refine StructuredFamily.eq_of_sameFieldMember fun t ↦ (hfam a u r t).trans ?_
    rw [show joinedMember G H (u t) (r t) = atParam z (u t) by
      rw [joinedMember, hr t, if_neg (by norm_num),
        show secondHalf 1 = 1 from Subtype.ext (by norm_num [secondHalf]), H.member_one]]
    exact (sameFieldMember_pullField _ z _).trans (sameFieldMember_pullField u z t).symm

/-- The constant deformation is tracked. -/
theorem exists_deformation_refl_tracked
    (hU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U) (hN : IsChartBound x.family N) :
    ∃ G : Deformation x x, G.FixesOver univ ∧ IsTracked G N U := by
  obtain ⟨G, hG⟩ := CobordismLow.Tower.exists_deformation_refl x
  exact ⟨G, hG, IsTracked.of_family
    (fun s r ↦ hG s trivial (fun w ↦ w.family = (atParam x s).family) rfl s rfl r) hU hN⟩

/-- **Tracked deformations concatenate.** The result keeps what both keep, and with it fixes
what both fix. -/
theorem exists_concatenation_tracked (G : Deformation x y) (H : Deformation y z)
    (hG : IsTracked G N U) (hH : IsTracked H N U) :
    ∃ K : Deformation x z, IsTracked K N U ∧
      (∀ Q S, G.KeepsOver Q S → H.KeepsOver Q S → K.KeepsOver Q S) ∧
      ∀ S, G.FixesOver S → H.FixesOver S → K.FixesOver S := by
  obtain ⟨Φ, hΦ⟩ := hG
  obtain ⟨Ψ, hΨ⟩ := hH
  obtain ⟨K, hK⟩ := exists_concatenation_member G H
  have hkeep : ∀ Q S, G.KeepsOver Q S → H.KeepsOver Q S → K.KeepsOver Q S := by
    intro Q S hQG hQH s hs r
    rw [hK, joinedMember]
    split_ifs
    exacts [hQG s hs _, hQH s hs _]
  -- the middle family is the first one moved
  have hmid : ∀ s β, fibre (y.family.part β) s = trackMap Φ s 1 '' fibre (x.family.part β) s :=
    fun s β ↦ by rw [← hΦ.fibre_part s 1 β, G.member_one]; rfl
  refine ⟨K, ⟨joinMove Φ Ψ, fun e s ↦ ?_, fun s r β ↦ ?_, fun s r e he ↦ ?_⟩, hkeep,
    fun S hGS hHS s hs Q hQ ↦ hkeep Q {s} (hGS s hs Q hQ) (hHS s hs Q (hGS.atParam_eq hs ▸ hQ))⟩
  · show Φ.change (e, (s, firstHalf 0)) + Ψ.change (_, (s, secondHalf 0)) = 0
    rw [show firstHalf 0 = 0 from Subtype.ext (by simp [firstHalf]),
      show secondHalf 0 = 0 from Subtype.ext (by simp [secondHalf]), hΦ.change_zero,
      hΨ.change_zero, add_zero]
  · rw [hK, joinedMember, funext (trackMap_joinMove Φ Ψ s r)]
    split_ifs with h
    · rw [show secondHalf r = 0 from
          Subtype.ext (max_eq_left (show 2 * (r : ℝ) - 1 ≤ 0 by linarith)),
        funext fun e ↦ trackMap_eq_self (fun e ↦ hΨ.change_zero e s) (trackMap Φ s _ e)]
      exact hΦ.fibre_part s _ β
    · rw [show firstHalf r = 1 from
          Subtype.ext (min_eq_left (show (1 : ℝ) ≤ 2 * r by linarith)),
        hΨ.fibre_part, hmid, image_image]
  · rw [trackMap_joinMove]
    rcases le_total (r : ℝ) (1 / 2) with h | h
    · rw [show secondHalf r = 0 from
          Subtype.ext (max_eq_left (show 2 * (r : ℝ) - 1 ≤ 0 by linarith)),
        trackMap_eq_self fun e ↦ hΨ.change_zero e s]
      exact hΦ.mem s _ e he
    · rw [show firstHalf r = 1 from
          Subtype.ext (min_eq_left (show (1 : ℝ) ≤ 2 * r by linarith))]
      refine hΨ.mem s _ _ ?_
      rw [fibre_total_eq_iUnion] at he ⊢
      obtain ⟨β, hβ⟩ := mem_iUnion.1 he
      exact mem_iUnion.2 ⟨β, (hmid s β).superset ⟨e, hβ, rfl⟩⟩

end CobordismGeneral.FramedFunctions
