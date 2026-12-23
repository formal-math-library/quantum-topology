/-
Walks of the target of a straightened map of surfaces lift to its source.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling
import Mathlib.Analysis.Convex.Topology

/-!
# Lifts along a straightened map

A straightened map of surfaces has a corner near each point, a corner near its image and a track
between the value of the first and the second, with null squares over small sets.  A chain of small
sets gives a walk of the source, and a segment between two corners of the target is covered by the
images of small sets.  So every walk of the target between two tracks is the image of a walk.

## Main results

* `LowDimensionalTopology.Tower.exists_lift_of_straightened`: walks lift and every corner is reached.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Points of a preconnected set covered by finitely many closed sets are linked by these sets. -/
private theorem linked_of_isPreconnected {X ι : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsPreconnected C) {s : Finset ι} {A : ι → Set X} (hA : ∀ i ∈ s, IsClosed (A i))
    (hcov : C ⊆ ⋃ i ∈ s, A i) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    Relation.ReflTransGen (fun u v => v ∈ C ∧ ∃ i ∈ s, u ∈ A i ∧ v ∈ A i) x y := by
  classical
  set R := fun u v => v ∈ C ∧ ∃ i ∈ s, u ∈ A i ∧ v ∈ A i
  let P : ι → Prop := fun i => ∃ u, u ∈ A i ∧ Relation.ReflTransGen R x u
  have hP : ∀ {z}, z ∈ C → ∀ {i}, i ∈ s → P i → z ∈ A i → Relation.ReflTransGen R x z :=
    fun hz _ hi ⟨u, hu, hxu⟩ hzi => hxu.tail ⟨hz, _, hi, hu, hzi⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (hcov hx)
  by_contra hxy
  obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.1 (hcov hy)
  obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hC
    (⋃ j ∈ s.filter P, A j) (⋃ j ∈ s.filter fun j => ¬ P j, A j)
    (isClosed_biUnion_finset fun j hj => hA j (Finset.mem_filter.1 hj).1)
    (isClosed_biUnion_finset fun j hj => hA j (Finset.mem_filter.1 hj).1)
    (fun u hu => by
      obtain ⟨j, hj, huj⟩ := Set.mem_iUnion₂.1 (hcov hu)
      by_cases hPj : P j
      · exact .inl (Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, hPj⟩, huj⟩)
      · exact .inr (Set.mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, hPj⟩, huj⟩))
    ⟨x, hx, Set.mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, x, hxi, .refl⟩, hxi⟩⟩
    ⟨y, hy, Set.mem_iUnion₂.2
      ⟨k, Finset.mem_filter.2 ⟨hk, fun h => hxy (hP hy hk h hyk)⟩, hyk⟩⟩
  obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.1 hz₁
  obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.1 hz₂
  obtain ⟨hj, hPj⟩ := Finset.mem_filter.1 hj
  exact (Finset.mem_filter.1 hl).2 ⟨z, hzl, hP hz hj hPj hzj⟩

variable {V W : Type*} {F : W → W → W → Prop} {B B' : ℕ}

/-- A walk between two tracks, with both of them undone. -/
private theorem moves_cancel {σ ρ I : List W} {p p' q q' : W} (hσ : IsTrack F B σ p p')
    (hρ : IsTrack F B' ρ q q') (h₀ : I.head? = some p') (h₁ : I.getLast? = some q') :
    ∃ n, MovesWithin F n (σ.reverse ++ ((σ ++ (I ++ ρ.reverse)) ++ ρ)) I := by
  have e₁ := hσ.moves_reverse_append.append_right (I ++ (ρ.reverse ++ ρ))
  have e₂ := hρ.moves_reverse_append.append_left ([p'] ++ I)
  have e₃ : MovesWithin F 1 ([p'] ++ I ++ [q']) ([p'] ++ I) :=
    (MovesWithin.repeat_last (by rw [List.getLast?_append, h₁]; rfl)).symm
  have e₄ : MovesWithin F 1 ([p'] ++ I) I := by
    obtain ⟨l, rfl⟩ := exists_eq_cons h₀
    exact .of_move (.repeated [] l p')
  simp only [List.append_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact ⟨_, ((e₁.trans e₂).trans e₃).trans e₄⟩

/-- A walk of the source from the corner of `z` to that of `z'` whose image between the tracks
moves to `c`. -/
private def Lifts (G : V → V → V → Prop) (F : W → W → W → Prop) (f : V → W)
    (π : V → V → List W) (a : V → V) (τ : V → List W) (z z' : V) (c : List W) : Prop :=
  ∃ v : List V, v.head? = some (a z) ∧ v.getLast? = some (a z') ∧
    v.IsChain (fun p q => G p p q) ∧
    ∃ n, MovesWithin F n (τ z ++ (walkImage f π v ++ (τ z').reverse)) c

variable {G : V → V → V → Prop} {f : V → W} {π : V → V → List W} {a : V → V} {b : V → W}
  {τ : V → List W} {z z' z'' : V} {c c' : List W} {L A : ℕ}

/-- Moving the walk below keeps the lift. -/
private theorem Lifts.congr (h : Lifts G F f π a τ z z' c) (hc : ∃ n, MovesWithin F n c c') :
    Lifts G F f π a τ z z' c' :=
  let ⟨v, h₀, h₁, h₂, hm⟩ := h
  ⟨v, h₀, h₁, h₂, MovesWithin.exists_trans hm hc⟩

/-- A point is lifted by its corner. -/
private theorem lifts_self (hτ : IsTrack F B (τ z) (b z) (f (a z))) :
    Lifts G F f π a τ z z [b z] :=
  ⟨[a z], rfl, rfl, List.isChain_singleton _, _,
    ((MovesWithin.repeat_join hτ.last (τ z).reverse).symm.trans hτ.moves_append_reverse)⟩

/-- Lifts in a row. -/
private theorem Lifts.trans (hπ : IsWalkMap G F L A f π) (h : Lifts G F f π a τ z z' c)
    (h' : Lifts G F f π a τ z' z'' c') (hτ : IsTrack F B (τ z') (b z') (f (a z')))
    (hself : G (a z') (a z') (a z')) : Lifts G F f π a τ z z'' (c ++ c') := by
  obtain ⟨v, h₀, h₁, h₂, n, hn⟩ := h
  obtain ⟨w, k₀, k₁, k₂, m, hm⟩ := h'
  obtain ⟨u, hu⟩ := exists_eq_concat h₁
  obtain ⟨t, ht⟩ := exists_eq_cons k₀
  obtain ⟨l, hl⟩ := exists_eq_cons (hπ.head?_walkImage (a z') t)
  have hlast : (walkImage f π v).getLast? = some (f (a z')) := hu ▸ hπ.getLast?_walkImage u _
  refine ⟨v ++ w, ?_, ?_, h₂.append k₂ fun x hx y hy => ?_, ?_⟩
  · rw [List.head?_append, h₀]; rfl
  · rw [List.getLast?_append, k₁]; rfl
  · rw [h₁, Option.mem_def, Option.some.injEq] at hx
    rw [k₀, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    exact hself
  · rw [hπ.walkImage_join h₁ k₀, hπ.self, List.tail_cons, List.nil_append, ht, hl, List.tail_cons]
    rw [ht, hl] at hm
    have e₁ := ((MovesWithin.repeat_join (F := F) hlast l).congr (τ z) (τ z'').reverse)
    have e₂ := ((MovesWithin.repeat_join (F := F) hlast (f (a z') :: l)).congr (τ z)
      (τ z'').reverse)
    have e₃ := hτ.moves_reverse_append.symm.congr (τ z ++ walkImage f π v)
      (f (a z') :: l ++ (τ z'').reverse)
    have e₄ := (hn.append_right (τ z' ++ (f (a z') :: l ++ (τ z'').reverse))).trans
      (hm.append_left c)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ e₄ ⊢
    exact ⟨_, ((e₁.trans e₂).trans e₃).trans e₄⟩

/-- A small set lifts the edge below it. -/
private theorem lifts_step (hG : G (a z) (a z) (a z'))
    (hτ' : IsTrack F B (τ z') (b z') (f (a z')))
    (hback : F (b z') (b z) (b z'))
    (hsq : ∃ n, MovesWithin F n (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z]) :
    Lifts G F f π a τ z z' [b z, b z'] := by
  obtain ⟨n, hn⟩ := hsq
  refine ⟨[a z, a z'], rfl, rfl, List.isChain_pair.2 hG, ?_⟩
  have hX : (τ z ++ (π (a z) (a z') ++ (τ z').reverse)).getLast? = some (b z') := by
    rw [List.getLast?_append, List.getLast?_append, hτ'.reverse.last]
    rfl
  obtain ⟨u, hu⟩ := exists_eq_concat hX
  simp only [walkImage, List.tail_cons, List.append_nil]
  have e₁ := MovesWithin.repeat_last (F := F) hX
  have e₂ : MovesWithin F 1 (u ++ [b z', b z, b z']) (u ++ [b z', b z']) :=
    .of_move (.face u [] _ _ _ hback)
  have e₃ := hn.append_right [b z']
  rw [hu] at e₁ ⊢
  have hu' : u ++ [b z', b z] = τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z])) := by
    have := congrArg (fun l => l ++ [b z]) hu.symm
    simpa [List.append_assoc] using this
  rw [← hu'] at e₃
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ ⊢
  exact ⟨_, (e₁.trans e₂.symm).trans e₃⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DecidableEq W] {T T₂ : Finset (Finset V)} {R : Finset (Finset W)}
  {g : V → W}

omit [DecidableEq V] in
/-- A corner is near itself only. -/
private theorem eq_of_pos_weight (hTP : HasUniqueWeights T) {s t : Finset V} {u : V → ℝ}
    {x y : V} (hs : s ∈ T) (hx : x ∈ s) (ht : t ∈ T) (hu : IsWeight t u)
    (hsum : ∑ i ∈ t, u i • i = x) (hy : 0 < u y) : y = x := by
  classical
  obtain ⟨hw, hw'⟩ := isWeight_single hx
  have h := congrFun (hTP ht hs hu hw (hsum.trans hw'.symm)) y
  by_contra hne
  rw [if_neg hne] at h
  exact hy.ne' h

/-- **Walks lift along a straightened map**, and every corner below is joined to an image. -/
theorem exists_lift_of_straightened {L A B : ℕ}
    (hTc : TriangleSurface.IsConnected T)
    (hTP : HasUniqueWeights T) (hRP : HasUniqueWeights R)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hg : ContinuousOn g (⋃ t ∈ T, convexHull ℝ (t : Set V)))
    (hbij : BijOn g (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ r ∈ R, convexHull ℝ (r : Set W)))
    (hcover : (⋃ s ∈ T₂, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V))
    (ha : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ t ∈ T, ∃ u, IsWeight t u ∧
      ∑ x ∈ t, u x • x = z ∧ 0 < u (a z))
    (hb : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ r ∈ R, ∃ v, IsWeight r v ∧
      ∑ x ∈ r, v x • x = g z ∧ 0 < v (b z))
    (hτ : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V),
      IsTrack (triangleFill R) B (τ z) (b z) (f (a z)))
    (hsq : ∀ s ∈ T₂, ∀ z ∈ convexHull ℝ (s : Set V), ∀ z' ∈ convexHull ℝ (s : Set V),
      (∃ t ∈ T, a z ∈ t ∧ a z' ∈ t) ∧ (∃ r ∈ R, b z ∈ r ∧ b z' ∈ r) ∧
      ∃ n, MovesWithin (triangleFill R) n
        (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z]) :
    (∀ x ∈ TriangleSurface.vertices T, ∀ y ∈ TriangleSurface.vertices T, ∀ w : List W,
      w.head? = some (f x) → w.getLast? = some (f y) →
      w.IsChain (fun p q => triangleFill R p p q) →
      ∃ v : List V, v.head? = some x ∧ v.getLast? = some y ∧
        v.IsChain (fun p q => triangleFill T p p q) ∧
        ∃ n, MovesWithin (triangleFill R) n (walkImage f π v) w) ∧
    ∀ r ∈ TriangleSurface.vertices R, ∃ x ∈ TriangleSurface.vertices T, ∃ w : List W,
      w.head? = some (f x) ∧ w.getLast? = some r ∧
      w.IsChain (fun p q => triangleFill R p p q) := by
  classical
  set S := ⋃ t ∈ T, convexHull ℝ (t : Set V)
  have hF : IsFaceRel (triangleFill R) := isFaceRel_triangleFill R
  have hclosed : ∀ t : Finset V, IsCompact (convexHull ℝ (t : Set V)) := fun t =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hsub : ∀ s ∈ T₂, convexHull ℝ (s : Set V) ⊆ S := fun s hs =>
    hcover ▸ Set.subset_biUnion_of_mem (u := fun s : Finset V => convexHull ℝ (s : Set V)) hs
  have hvert : ∀ x ∈ TriangleSurface.vertices T, x ∈ S ∧ a x = x := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := TriangleSurface.mem_vertices.1 hx
    have hxS : x ∈ S := Set.mem_iUnion₂.2 ⟨s, hs, subset_convexHull ℝ _ hxs⟩
    obtain ⟨t, ht, u, hu, hsum, hpos⟩ := ha x hxS
    exact ⟨hxS, eq_of_pos_weight hTP hs hxs ht hu hsum hpos⟩
  have hamem : ∀ z ∈ S, ∃ t ∈ T, a z ∈ t := fun z hz => by
    obtain ⟨t, ht, u, hu, -, hpos⟩ := ha z hz
    exact ⟨t, ht, by_contra fun h => hpos.ne' (hu.support _ h)⟩
  have hbmem : ∀ z ∈ S, ∀ r ∈ R, ∀ P : Finset W, P ⊆ r → g z ∈ convexHull ℝ (P : Set W) →
      b z ∈ P := fun z hz r hr P hP hgz => by
    obtain ⟨r', hr', v, hv, hsum, hpos⟩ := hb z hz
    obtain ⟨u, hu, hu'⟩ := mem_convexHull_iff_exists_weight.1 hgz
    obtain ⟨hu₀, hu₁⟩ := hu.mono hP
    rw [hRP hr' hr hv hu₀ (by rw [hsum, hu₁, hu'])] at hpos
    exact by_contra fun h => hpos.ne' (hu.support _ h)
  -- lifts over chains of small sets
  let K := Lifts (triangleFill T) (triangleFill R) f π a τ
  have hchain : ∀ {Z : Set V}, Z ⊆ S → ∀ {z z' : V}, z ∈ Z →
      Relation.ReflTransGen (fun p q => q ∈ Z ∧ ∃ s ∈ T₂,
        p ∈ convexHull ℝ (s : Set V) ∧ q ∈ convexHull ℝ (s : Set V)) z z' →
      z' ∈ Z ∧ ∃ c : List W, c.head? = some (b z) ∧ c.getLast? = some (b z') ∧
        c.IsChain (fun p q => triangleFill R p p q) ∧ (∀ p ∈ c, ∃ u ∈ Z, b u = p) ∧
        K z z' c := by
    intro Z hZ z z' hz hzz
    induction hzz with
    | refl =>
      exact ⟨hz, [b z], rfl, rfl, List.isChain_singleton _,
        fun p hp => ⟨z, hz, (List.mem_singleton.1 hp).symm⟩, lifts_self (hτ z (hZ hz))⟩
    | @tail p q _ hpq ih =>
      obtain ⟨hp, c, h₀, h₁, h₂, h₃, hK⟩ := ih
      obtain ⟨hq, s, hs, hps, hqs⟩ := hpq
      obtain ⟨⟨t, ht, hat, hat'⟩, ⟨r, hr, hbr, hbr'⟩, hm⟩ := hsq s hs p hps q hqs
      refine ⟨hq, c ++ [b p, b q], by rw [List.head?_append, h₀]; rfl, by simp,
        h₂.append (List.isChain_pair.2 ⟨r, hr, hbr, hbr, hbr'⟩) fun u hu v hv => ?_,
        fun u hu => ?_, hK.trans hπ (lifts_step ⟨t, ht, hat, hat, hat'⟩
          (hτ q (hZ hq)) ⟨r, hr, hbr', hbr, hbr'⟩ hm) (hτ p (hZ hp)) ⟨t, ht, hat, hat, hat⟩⟩
      · rw [h₁, Option.mem_def, Option.some.injEq] at hu
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
        subst hu hv
        exact ⟨r, hr, hbr, hbr, hbr⟩
      · rcases List.mem_append.1 hu with h | h
        · exact h₃ u h
        · rcases List.mem_cons.1 h with rfl | h
          exacts [⟨p, hp, rfl⟩, ⟨q, hq, (List.mem_singleton.1 h).symm⟩]
  -- two corners of one triangle below
  have hcorner : ∀ p q : W, triangleFill R p p q → ∀ z ∈ S, ∀ z' ∈ S, g z = p → g z' = q →
      K z z' [p, q] := by
    rintro p q ⟨r, hr, hp, -, hq⟩ z hz z' hz' rfl rfl
    set E : Finset W := {g z, g z'}
    have hE : E ⊆ r := by simp [E, Finset.insert_subset_iff, hp, hq]
    set Z := {u ∈ S | g u ∈ segment ℝ (g z) (g z')}
    have hEseg : convexHull ℝ (E : Set W) = segment ℝ (g z) (g z') := by
      simp [E, convexHull_pair]
    have hlink := linked_of_isPreconnected (convex_segment (g z) (g z')).isPreconnected
      (A := fun s : Finset V => g '' convexHull ℝ (s : Set V)) (s := T₂)
      (fun s hs => ((hclosed s).image_of_continuousOn (hg.mono (hsub s hs))).isClosed)
      (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := hbij.surjOn (Set.mem_iUnion₂.2
          ⟨r, hr, convexHull_mono (Finset.coe_subset.2 hE) (hEseg ▸ hv)⟩)
        rw [← hcover] at hu
        obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.1 hu
        exact Set.mem_iUnion₂.2 ⟨s, hs, u, hus, rfl⟩)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    obtain ⟨u, ⟨hu, hgu⟩, hzu⟩ : ∃ u, (u ∈ S ∧ g u = g z') ∧
        Relation.ReflTransGen (fun p q => q ∈ Z ∧ ∃ s ∈ T₂,
          p ∈ convexHull ℝ (s : Set V) ∧ q ∈ convexHull ℝ (s : Set V)) z u := by
      suffices ∀ v, Relation.ReflTransGen (fun p q => q ∈ segment ℝ (g z) (g z') ∧ ∃ s ∈ T₂,
          p ∈ g '' convexHull ℝ (s : Set V) ∧ q ∈ g '' convexHull ℝ (s : Set V)) (g z) v →
          ∃ u, (u ∈ S ∧ g u = v) ∧ Relation.ReflTransGen (fun p q => q ∈ Z ∧ ∃ s ∈ T₂,
            p ∈ convexHull ℝ (s : Set V) ∧ q ∈ convexHull ℝ (s : Set V)) z u from this _ hlink
      intro v hv
      induction hv with
      | refl => exact ⟨z, ⟨hz, rfl⟩, .refl⟩
      | @tail v v' _ hstep ih =>
        obtain ⟨u, ⟨hu, hgu⟩, hzu⟩ := ih
        obtain ⟨hv', s, hs, ⟨w, hw, hgw⟩, ⟨w', hw', hgw'⟩⟩ := hstep
        obtain rfl : w = u := hbij.injOn (hsub s hs hw) hu (hgw.trans hgu.symm)
        exact ⟨w', ⟨hsub s hs hw', hgw'⟩,
          hzu.tail ⟨⟨hsub s hs hw', hgw'.symm ▸ hv'⟩, s, hs, hw, hw'⟩⟩
    obtain rfl := hbij.injOn hu hz' hgu
    have hzZ : z ∈ Z := ⟨hz, left_mem_segment ℝ _ _⟩
    obtain ⟨huZ, c, h₀, h₁, -, h₃, hK⟩ := hchain (fun v hv => hv.1) hzZ hzu
    have hbz : b z = g z := Finset.mem_singleton.1
      (hbmem z hz r hr {g z} (by simpa using hp) (by simp))
    have hbu : b u = g u := Finset.mem_singleton.1
      (hbmem u hu r hr {g u} (by simpa using hq) (by simp))
    rw [hbz] at h₀
    rw [hbu] at h₁
    refine hK.congr ⟨_, MovesWithin.of_filled (S := (r : Set W))
      (fun x hx y hy w hw => ⟨r, hr, hx, hy, hw⟩) (fun x hx => ?_) h₀ h₁⟩
    obtain ⟨v, hv, rfl⟩ := h₃ x hx
    exact hE (hbmem v hv.1 r hr E hE (hEseg.symm ▸ hv.2))
  -- walks between corners
  have hpt : ∀ p ∈ TriangleSurface.vertices R, ∃ z ∈ S, g z = p ∧ b z = p := fun p hp => by
    obtain ⟨r, hr, hpr⟩ := TriangleSurface.mem_vertices.1 hp
    obtain ⟨z, hz, hgz⟩ := hbij.surjOn (Set.mem_iUnion₂.2 ⟨r, hr, subset_convexHull ℝ _ hpr⟩)
    exact ⟨z, hz, hgz, Finset.mem_singleton.1
      (hbmem z hz r hr {p} (by simpa using hpr) (by simp [hgz]))⟩
  have hwalk : ∀ (c : List W) (z z' : V), z ∈ S → z' ∈ S → b z = g z → b z' = g z' →
      c.head? = some (g z) → c.getLast? = some (g z') →
      c.IsChain (fun p q => triangleFill R p p q) → K z z' c := by
    intro c
    induction c with
    | nil => simp
    | cons p c ih =>
      intro z z' hz hz' hbz hbz' h₀ h₁ hc
      obtain rfl : p = g z := by simpa using h₀
      cases c with
      | nil =>
        obtain rfl : z = z' := hbij.injOn hz hz' (by simpa using h₁)
        exact hbz ▸ lifts_self (hτ z hz)
      | cons q c =>
        obtain ⟨hzq, hc'⟩ := List.isChain_cons_cons.1 hc
        obtain ⟨r, hr, -, -, hqr⟩ := hzq
        obtain ⟨u, hu, rfl, hbu⟩ := hpt q (TriangleSurface.mem_vertices.2 ⟨r, hr, hqr⟩)
        obtain ⟨t, ht, hat⟩ := hamem u hu
        have := ((hcorner _ _ (List.isChain_cons_cons.1 hc).1 z hz u hu rfl rfl).trans hπ
          (ih u z' hu hz' hbu hbz' rfl (by simpa [List.getLast?_cons_cons] using h₁) hc')
          (hτ u hu) ⟨t, ht, hat, hat, hat⟩)
        exact this.congr ⟨_, MovesWithin.of_move (.repeated [g z] c (g u))⟩
  have hSconn : IsPreconnected S := by
    refine IsPreconnected.biUnion_of_reflTransGen
      (fun t _ => (convex_convexHull ℝ _).isPreconnected) fun t ht t' ht' => ?_
    refine Relation.ReflTransGen.mono (fun s s' hss => ?_) t t' (hTc.2 t ht t' ht')
    obtain ⟨hs, -, e, he, -, hes, hes'⟩ := hss
    obtain ⟨hcard, -⟩ := TriangleSurface.mem_edges.1 he
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
    exact ⟨⟨x, subset_convexHull ℝ _ (hes hx), subset_convexHull ℝ _ (hes' hx)⟩, hs⟩
  have hjoin : ∀ z ∈ S, ∀ z' ∈ S, ∃ c : List W, c.head? = some (b z) ∧
      c.getLast? = some (b z') ∧ c.IsChain (fun p q => triangleFill R p p q) ∧ K z z' c := by
    intro z hz z' hz'
    obtain ⟨-, c, h₀, h₁, h₂, -, hK⟩ := hchain subset_rfl hz (linked_of_isPreconnected hSconn
      (fun s _ => (hclosed s).isClosed) hcover.ge hz hz')
    exact ⟨c, h₀, h₁, h₂, hK⟩
  have hbfill : ∀ z ∈ S, triangleFill R (b z) (b z) (b z) := fun z hz => by
    obtain ⟨r, hr, v, hv, -, hpos⟩ := hb z hz
    have : b z ∈ r := by_contra fun h => hpos.ne' (hv.support _ h)
    exact ⟨r, hr, this, this, this⟩
  have htrack : ∀ {c : List W} {p q : W}, c.head? = some p → c.getLast? = some q →
      c.IsChain (fun p q => triangleFill R p p q) →
      IsTrack (triangleFill R) c.length c p q := fun h₀ h₁ hc =>
    ⟨h₀, h₁, hc.imp fun _ _ h => IsWalkMap.track_step hF h, le_rfl⟩
  have hrev : ∀ {c : List W}, c.IsChain (fun p q => triangleFill R p p q) →
      c.reverse.IsChain (fun p q => triangleFill R p p q) := fun hc =>
    List.isChain_reverse.2 (hc.imp fun _ _ ⟨s, hs, h₁, _, h₃⟩ => ⟨s, hs, h₃, h₃, h₁⟩)
  -- every walk between two tracks is lifted
  have hlift : ∀ z ∈ S, ∀ z' ∈ S, ∀ c : List W, c.head? = some (b z) →
      c.getLast? = some (b z') → c.IsChain (fun p q => triangleFill R p p q) → K z z' c := by
    intro z hz z' hz' c h₀ h₁ hc
    have hv : ∀ u ∈ S, b u ∈ TriangleSurface.vertices R := fun u hu => by
      obtain ⟨r, hr, h, -⟩ := hbfill u hu
      exact TriangleSurface.mem_vertices.2 ⟨r, hr, h⟩
    obtain ⟨u, hu, hgu, hbu⟩ := hpt _ (hv z hz)
    obtain ⟨u', hu', hgu', hbu'⟩ := hpt _ (hv z' hz')
    obtain ⟨e, he₀, he₁, he₂, hKe⟩ := hjoin z hz u hu
    obtain ⟨e', he₀', he₁', he₂', hKe'⟩ := hjoin u' hu' z' hz'
    rw [hbu] at he₁
    rw [hbu'] at he₀'
    have hj : ∀ {l l' : List W} {p : W}, triangleFill R p p p → l.getLast? = some p →
        l'.head? = some p → ∀ x ∈ l.getLast?, ∀ y ∈ l'.head?, triangleFill R x x y := by
      intro l l' p hp hl hl' x hx y hy
      rw [hl, Option.mem_def, Option.some.injEq] at hx
      rw [hl', Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hp
    have hm := hwalk (e.reverse ++ (c ++ e'.reverse)) u u' hu hu' (hbu.trans hgu.symm)
      (hbu'.trans hgu'.symm) (by simp [List.head?_reverse, he₁, hgu])
      (by simp [List.getLast?_reverse, he₀', hgu'])
      ((hrev he₂).append ((hc).append (hrev he₂')
        (hj (hbfill z' hz') h₁ (by rw [List.head?_reverse, he₁'])))
        (hj (hbfill z hz) (by rw [List.getLast?_reverse, he₀])
          (by rw [List.head?_append, h₀]; rfl)))
    obtain ⟨t, ht, hat⟩ := hamem u hu
    obtain ⟨t', ht', hat'⟩ := hamem u' hu'
    refine ((hKe.trans hπ hm (hτ u hu) ⟨t, ht, hat, hat, hat⟩).trans hπ hKe' (hτ u' hu')
      ⟨t', ht', hat', hat', hat'⟩).congr ?_
    have h := moves_cancel (htrack he₀ he₁ he₂).reverse (htrack he₀' he₁' he₂') h₀ h₁
    simpa [List.append_assoc] using h
  refine ⟨fun x hx y hy w h₀ h₁ hw => ?_, fun r hr => ?_⟩
  · obtain ⟨hxS, hax⟩ := hvert x hx
    obtain ⟨hyS, hay⟩ := hvert y hy
    have tx := hτ x hxS
    have ty := hτ y hyS
    rw [hax] at tx
    rw [hay] at ty
    have hcx : (τ x).IsChain fun p q => triangleFill R p p q :=
      tx.chain.imp fun _ _ h => hF.rot h.1
    have hcy : (τ y).IsChain fun p q => triangleFill R p p q :=
      ty.chain.imp fun _ _ h => hF.rot h.1
    have hfill : ∀ {p}, p ∈ TriangleSurface.vertices T → triangleFill R (f p) (f p) (f p) := by
      intro p hp
      obtain ⟨t, ht, hpt⟩ := TriangleSurface.mem_vertices.1 hp
      obtain ⟨hpS, hap⟩ := hvert p hp
      obtain ⟨q, hq⟩ := exists_eq_concat (hτ p hpS).last
      rw [hap] at hq
      cases q using List.reverseRecOn with
      | nil =>
        have := (hτ p hpS).head
        rw [hq] at this
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at this
        exact this ▸ hbfill p hpS
      | append_singleton q u =>
        have := (hτ p hpS).chain
        rw [hq, List.append_assoc, List.singleton_append] at this
        exact hF.dup (hF.dup (List.isChain_pair.1 (List.isChain_append.1 this).2.1).2)
    obtain ⟨v, hv₀, hv₁, hv₂, n, hn⟩ := hlift x hxS y hyS (τ x ++ (w ++ (τ y).reverse))
      (by rw [List.head?_append, tx.head]; rfl)
      (by rw [List.getLast?_append, List.getLast?_append, ty.reverse.last]; rfl)
      (hcx.append (hw.append (hrev hcy) fun p hp q hq => by
          rw [h₁, Option.mem_def, Option.some.injEq] at hp
          rw [ty.reverse.head, Option.mem_def, Option.some.injEq] at hq
          exact hp ▸ hq ▸ hfill hy) fun p hp q hq => by
        rw [tx.last, Option.mem_def, Option.some.injEq] at hp
        rw [List.head?_append, h₀] at hq
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hq
        exact hp ▸ hq ▸ hfill hx)
    rw [hax] at hv₀
    rw [hay] at hv₁
    obtain ⟨s, rfl⟩ := exists_eq_cons hv₀
    obtain ⟨s', hs'⟩ := exists_eq_concat hv₁
    obtain ⟨m₁, e₁⟩ := moves_cancel tx ty (hπ.head?_walkImage x s)
      (hs' ▸ hπ.getLast?_walkImage s' y)
    obtain ⟨m₂, e₂⟩ := moves_cancel tx ty h₀ h₁
    have e₃ := hn.congr (τ x).reverse (τ y)
    simp only [List.append_assoc] at e₁ e₂ e₃
    exact ⟨_, hv₀, hv₁, hv₂, _, e₁.symm.trans (e₃.trans e₂)⟩
  · obtain ⟨z, hz, -, hbz⟩ := hpt r hr
    obtain ⟨t, ht, hat⟩ := hamem z hz
    have := (hτ z hz).reverse
    exact ⟨a z, TriangleSurface.mem_vertices.2 ⟨t, ht, hat⟩, _, this.head, hbz ▸ this.last,
      this.chain.imp fun _ _ h => hF.rot h.1⟩

end LowDimensionalTopology.Tower
