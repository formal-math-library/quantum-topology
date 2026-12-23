/-
Bounded homeomorphisms of unsplit sublinks give one of the link.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.Targets
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# From the unsplit parts to the whole link

Both links have their classes in tiny balls round common points, and in each ball the given
homeomorphism of a class is copied with support in a simplex round it.

## Main results

* `LowDimensionalTopology.Tower.exists_isPLWithin_of_splitting`: the reduction of a bounded homeomorphism to
  the unsplit sublinks, from a bounded splitting of every split link.
-/

open Set Bornology Reidemeister Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m m' : ℕ}

/-- Moves of clusters have at least one piece. -/
theorem clusterMovePieces_pos : 0 < clusterMovePieces := by
  rw [clusterMovePieces]
  positivity

/-- Copies have at least one piece. -/
theorem copyPieces_pos : 0 < copyPieces :=
  Nat.add_pos_right _ (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num)))

/-- All classes move to common points. -/
theorem exists_common_balls (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))
    {P : ℕ} {rep : Fin k → Fin k} {c : Fin k → EuclideanSpace ℝ (Fin 3)}
    (hrep : ∀ i, rep (rep i) = rep i)
    (hh : ∀ r > 0, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces P h ∧ IsBounded {x | h x ≠ x} ∧
      ∀ i, ∀ t, h (polyCurve v i t) ∈ Metric.closedBall (c (rep i)) r)
    (p : {i // rep i = i} → EuclideanSpace ℝ (Fin 3))
    (hp : ∀ a b : {i // rep i = i}, b ≠ a →
      c b.1 ∉ segment ℝ (c a.1) (p a) ∧ p b ∉ segment ℝ (c a.1) (p a))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (clusterMovePieces ^ k * P) h ∧ IsBounded {x | h x ≠ x} ∧
      ∀ i, ∀ t, h (polyCurve v i t) ∈ Metric.closedBall (p ⟨rep i, hrep i⟩) ρ := by
  obtain ⟨η, hη, g, hg, hgb, hgin, -⟩ :=
    exists_move_clusters (fun a : {i // rep i = i} => c a.1) p Finset.univ fun a _ b hb => hp a b hb
  obtain ⟨h, hh1, hh2, hh3⟩ := hh (min η ρ) (lt_min hη hρ)
  refine ⟨h.trans g, (hg.comp hh1).mono (Nat.mul_le_mul_right _ ?_),
    isBounded_moved_trans hh2 hgb, fun i t => ?_⟩
  · refine Nat.pow_le_pow_right clusterMovePieces_pos ?_
    simpa using Fintype.card_subtype_le fun i => rep i = i
  · rw [Homeomorph.trans_apply, hgin ⟨rep i, hrep i⟩ (Finset.mem_univ _) _
      (Metric.closedBall_subset_closedBall (min_le_left _ _) (hh3 i t)), mem_closedBall_iff_norm,
      show ∀ x : EuclideanSpace ℝ (Fin 3), x + (p ⟨rep i, hrep i⟩ - c (rep i)) -
        p ⟨rep i, hrep i⟩ = x - c (rep i) from fun x => by abel]
    exact (mem_closedBall_iff_norm.1 (hh3 i t)).trans (min_le_right _ _)

/-- The bound of the construction. -/
theorem splitBudget_le {k n N : ℕ} (hk : k ≤ n) (hN : N ≤ n) {M : ℕ}
    (hM : M ≤ iteratedExp 41 (n + 200)) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) *
      (clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k *
          ((6 ^ 6 * (clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k * 2 ^ N *
            (clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k))) ^ k *
            (clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k))) ^ 2 ≤
      iteratedExp (10 ^ 4) n := by
  set X := n + 200 with hX
  have hX0 : 0 < X := by omega
  have hs : ∀ {a x : ℕ}, a ≤ iteratedExp x X → ∀ {y : ℕ}, x ≤ y → a ≤ iteratedExp y X :=
    fun h _ hxy => h.trans (iteratedExp_le_iteratedExp hxy le_rfl)
  have hnum : ∀ a : ℕ, a ≤ 2 ^ 200 → a ≤ iteratedExp 41 X := fun a ha => by
    refine hs (x := 1) ?_ (by norm_num)
    rw [iteratedExp_succ, iteratedExp_zero]
    exact ha.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsmall : ∀ a : ℕ, a ≤ n → a ≤ iteratedExp 41 X := fun a ha =>
    (show a ≤ X by omega).trans (self_le_iteratedExp _ _)
  have c₁ : clusterMovePieces ≤ iteratedExp 41 X :=
    hnum _ (by norm_num [clusterMovePieces])
  have c₂ : copyPieces ≤ iteratedExp 41 X :=
    hnum _ (by unfold copyPieces separationPieces clusterMovePieces; norm_num)
  have c₃ : (6 : ℕ) ^ 6 ≤ iteratedExp 41 X := hnum _ (by norm_num)
  have a₁ : copyPieces * M ≤ iteratedExp 43 X := iteratedExp_mul_le hX0 c₂ hM
  have a₂ : (8 : ℕ) ^ k ≤ iteratedExp 44 X :=
    iteratedExp_pow_le hX0 (hnum 8 (by norm_num)) (hsmall k hk)
  have a₃ : clusterMovePieces ^ k ≤ iteratedExp 44 X :=
    iteratedExp_pow_le hX0 c₁ (hsmall k hk)
  have a₄ : (2 : ℕ) ^ N ≤ iteratedExp 44 X :=
    iteratedExp_pow_le hX0 (hnum 2 (by norm_num)) (hsmall N hN)
  have a₅ : (copyPieces * M) ^ 8 ^ k ≤ iteratedExp 47 X :=
    iteratedExp_pow_le hX0 (hs a₁ (by norm_num)) a₂
  set G := clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k
  have a₆ : G ≤ iteratedExp 49 X := iteratedExp_mul_le hX0 (hs a₃ (by norm_num)) a₅
  have a₇ : G * 2 ^ N * G ≤ iteratedExp 53 X :=
    iteratedExp_mul_le hX0 (iteratedExp_mul_le hX0 a₆ (hs a₄ (by norm_num)))
      (hs a₆ (by norm_num))
  set Q := 6 ^ 6 * (G * 2 ^ N * G)
  have a₈ : Q ≤ iteratedExp 55 X := iteratedExp_mul_le hX0 (hs c₃ (by norm_num)) a₇
  have a₉ : G * (Q ^ k * G) ≤ iteratedExp 62 X :=
    iteratedExp_mul_le hX0 (hs a₆ (by norm_num)) (iteratedExp_mul_le hX0
      (iteratedExp_pow_le hX0 a₈ (hs (hsmall k hk) (by norm_num))) (hs a₆ (by norm_num)))
  have a₁₀ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) * (G * (Q ^ k * G)) ^ 2 ≤
      iteratedExp 67 X := by
    rw [finrank_euclideanSpace_fin]
    exact iteratedExp_mul_le hX0 (hs (hnum 3 (by norm_num)) (by norm_num))
      (iteratedExp_pow_le hX0 a₉ (hs (hnum 2 (by norm_num)) (by norm_num)))
  refine a₁₀.trans ?_
  -- a constant is absorbed by a numeral height
  have hlow : ∀ j x, j ≤ iteratedExp (j + 1) x := fun j x => by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [iteratedExp_succ (j + 1)]
      exact le_trans (Nat.succ_le_succ ih) Nat.lt_two_pow_self
  have hX' : X ≤ iteratedExp 202 n := by
    have h1 : 200 ≤ iteratedExp 201 n := hlow 200 n
    have h2 : n ≤ iteratedExp 201 n := self_le_iteratedExp 201 n
    obtain ⟨z, hz⟩ : ∃ z, iteratedExp 201 n = z + 1 := ⟨iteratedExp 201 n - 1, by omega⟩
    rw [iteratedExp_succ 201, hz, pow_succ]
    have h3 : z + 1 ≤ 2 ^ z := Nat.lt_two_pow_self (n := z)
    omega
  refine (iteratedExp_mono_right 67 hX').trans ?_
  rw [← iteratedExp_add]
  exact iteratedExp_le_iteratedExp (by norm_num) le_rfl

/-- **Bounded homeomorphisms of the unsplit sublinks give one of the link**, if split links have
bounded splittings. -/
theorem exists_isPLWithin_of_splitting [NeZero m] [NeZero m']
    (hkey : ∀ (l μ : ℕ) [NeZero μ] (u : Fin l × ZMod μ → EuclideanSpace ℝ (Fin 3)),
      IsEmbedded (cyclicNext (Fin l) μ) u → ¬ IsUnsplit u →
      ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (S : Finset (Fin l))
        (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces (iteratedExp 40 (l * μ + 40)) h ∧ IsBounded {x | h x ≠ x} ∧ S.Nonempty ∧
        S ≠ Finset.univ ∧
        (∀ i ∈ S, ∀ t, h (polyCurve u i t) ∈ interior (convexHull ℝ (range b))) ∧
        ∀ i ∉ S, ∀ t, h (polyCurve u i t) ∉ convexHull ℝ (range b))
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} {N : ℕ}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hw : IsEmbedded (cyclicNext (Fin k) m') w)
    (hi : IsImage H v w)
    (hparts : ∀ (l : ℕ) (σ : Fin l ↪ Fin k), 0 < l →
      IsUnsplit (fun a : Fin l × ZMod m => v (σ a.1, a.2)) →
      ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3), IsPLWithin N h ∧
        IsImage h (fun a : Fin l × ZMod m => v (σ a.1, a.2))
          (fun a : Fin l × ZMod m' => w (σ a.1, a.2))) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLWithin (iteratedExp ((k * m + k * m' + 10) ^ 8) (k * m + k * m' + N)) h ∧
        IsImage h v w := by
  classical
  set n := k * m + k * m' + N with hn
  set M := iteratedExp 40 (n + 40) with hM
  have hkn : k ≤ n := by
    have : k * 1 ≤ k * m := Nat.mul_le_mul_left k (NeZero.pos m)
    omega
  have hM1 : 1 ≤ M := le_trans (by omega) (self_le_iteratedExp 40 (n + 40))
  -- splittings of the split sublinks
  have hstep : ∀ {μ : ℕ} [NeZero μ] (u : Fin k × ZMod μ → EuclideanSpace ℝ (Fin 3)),
      IsEmbedded (cyclicNext (Fin k) μ) u → k * μ ≤ n → ∀ S : Finset (Fin k),
      ¬ IsUnsplit (subPolygons u S) →
      ∃ (h₀ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (A : Finset (Fin k))
        (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces M h₀ ∧ IsBounded {x | h₀ x ≠ x} ∧ A ⊆ S ∧ A.Nonempty ∧ A ≠ S ∧
        (∀ i ∈ A, ∀ t, h₀ (polyCurve u i t) ∈ interior (convexHull ℝ (range b))) ∧
        ∀ i ∈ S \ A, ∀ t, h₀ (polyCurve u i t) ∉ convexHull ℝ (range b) := by
    intro μ _ u hu hμ S hS
    obtain ⟨h, T, b, h1, h2, h3, h4, h5, h6⟩ := hkey S.card μ (subPolygons u S)
      (isEmbedded_sublink hu (S.orderEmbOfFin rfl).injective) hS
    refine ⟨h, T.map (S.orderEmbOfFin rfl).toEmbedding, b, h1.mono ?_, h2, fun i hi => ?_,
      h3.map, fun e => h4 ?_, fun i hi t => ?_, fun i hi t => ?_⟩
    · refine iteratedExp_mono_right 40 (Nat.add_le_add_right (le_trans ?_ hμ) 40)
      exact Nat.mul_le_mul_right μ (le_trans (Finset.card_le_univ S) (Fintype.card_fin k).le)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hi
      exact S.orderEmbOfFin_mem rfl a
    · refine Finset.eq_univ_of_card _ ?_
      rw [← Finset.card_map (S.orderEmbOfFin rfl).toEmbedding, e, Fintype.card_fin]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      exact h5 a ha t
    · rw [Finset.mem_sdiff] at hi
      obtain ⟨a, rfl⟩ := (S.range_orderEmbOfFin rfl).symm.le hi.1
      exact h6 a (fun ha => hi.2 (Finset.mem_map_of_mem _ ha)) t
  obtain ⟨rep, c, hr1, hr2, hr3, hr4⟩ :=
    exists_classes v hM1 (hstep v hv (by omega)) Finset.univ
  obtain ⟨rep', c', hs1, hs2, hs3, hs4⟩ :=
    exists_classes w hM1 (hstep w hw (by omega)) Finset.univ
  simp only [Finset.mem_univ, forall_const, true_and] at hr1 hr2 hr3 hr4 hs1 hs2 hs3 hs4
  rw [Finset.card_univ, Fintype.card_fin] at hr4 hs4
  -- the classes agree
  have hrange := hi.range_eq
  have hiff : ∀ i j, rep i = rep j ↔ rep' i = rep' j := fun i j => by
    rw [rep_eq_iff hr2 hr3 hr4, rep_eq_iff hs2 hs3 hs4]
    exact not_congr ⟨IsApart.image H hrange,
      IsApart.image H.symm fun l => by rw [hrange l, H.symm.image_eq_preimage_symm]; simp⟩
  have hrep : rep' = rep := funext fun i => le_antisymm
    ((((hiff (rep i) i).1 (hr1 i).1).symm.le).trans (hs1 (rep i)).2)
    ((((hiff (rep' i) i).2 (hs1 i).1).symm.le).trans (hr1 (rep' i)).2)
  subst hrep
  -- common targets and simplices round them
  obtain ⟨p, hp⟩ := exists_targets (fun a : {i // rep' i = i} => c a.1)
    (fun a : {i // rep' i = i} => c' a.1)
    (fun a b e => Subtype.ext (by simpa [a.2, b.2] using hr2 a.1 b.1 (by simpa [a.2, b.2] using e)))
    (fun a b e => Subtype.ext (by simpa [a.2, b.2] using hs2 a.1 b.1 (by simpa [a.2, b.2] using e)))
  obtain ⟨κ, hκ, hball⟩ := exists_simplex_ball
  obtain ⟨ρ, hρd, hρ⟩ : ∃ ρ : ℝ, (∀ a b : {i // rep' i = i}, b ≠ a →
      2 * (κ * ρ) < dist (p a) (p b)) ∧ 0 < ρ := by
    have : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Ioi 0), ∀ a b : {i // rep' i = i}, b ≠ a →
        2 * (κ * ρ) < dist (p a) (p b) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => by
        by_cases hab : b = a
        · exact Filter.Eventually.of_forall fun _ h => absurd hab h
        have hd : 0 < dist (p a) (p b) :=
          dist_pos.2 fun e => ((hp a b hab).1).2 (e ▸ right_mem_segment ℝ _ _)
        filter_upwards [Ioo_mem_nhdsGT (show 0 < dist (p a) (p b) / (2 * κ) by positivity)]
          with ρ hρ _
        have := (lt_div_iff₀ (by positivity)).1 hρ.2
        linarith
    exact (this.and self_mem_nhdsWithin).exists
  choose bs hbs hbsh using fun a : {i // rep' i = i} => hball (p a) ρ hρ
  have hidem : ∀ i, rep' (rep' i) = rep' i := fun i => (hr1 i).1
  obtain ⟨av, hav, havb, havc⟩ :=
    exists_common_balls v hidem hr4 p (fun a b hb => (hp a b hb).1) hρ
  obtain ⟨aw, haw, hawb, hawc⟩ :=
    exists_common_balls w hidem hs4 p (fun a b hb => (hp a b hb).2) hρ
  -- a copy for each class
  set G := clusterMovePieces ^ k * (copyPieces * M) ^ 8 ^ k with hG
  have hG0 : 0 < G :=
    Nat.mul_pos (Nat.pow_pos clusterMovePieces_pos) (Nat.pow_pos (Nat.mul_pos copyPieces_pos hM1))
  let cls : {i // rep' i = i} → Finset (Fin k) := fun a =>
    Finset.univ.filter fun j => rep' j = a.1
  have hcls : ∀ a, ∀ j ∈ cls a, (⟨rep' j, hidem j⟩ : {i // rep' i = i}) = a := fun a j hj =>
    Subtype.ext (Finset.mem_filter.1 hj).2
  have hcopy : ∀ a : {i // rep' i = i}, ∃ g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (6 ^ 6 * (G * 2 ^ N * G)) g ∧
      (∀ x, (∃ l, (bs a).coord l x ≤ 0) → g x = x) ∧
      ∀ j ∈ cls a, ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, φ (t + m') = φ t + m) ∧
        ∀ t, aw (polyCurve w j t) = g (av (polyCurve v j (φ t))) ∧
          ∀ l, 0 < (bs a).coord l (g (av (polyCurve v j (φ t)))) := by
    intro a
    have hu := hr3 a.1
    rw [a.2] at hu
    have hmem : a.1 ∈ cls a := Finset.mem_filter.2 ⟨Finset.mem_univ _, a.2⟩
    obtain ⟨hC, hC1, hC2⟩ := hparts (cls a).card ((cls a).orderEmbOfFin rfl).toEmbedding
      (Finset.card_pos.2 ⟨_, hmem⟩) hu
    have hin : ∀ j ∈ cls a, ∀ x, x ∈ Metric.closedBall (p ⟨rep' j, hidem j⟩) ρ →
        x ∈ Metric.closedBall (p a) ρ := fun j hj x hx => by rwa [hcls a j hj] at hx
    have hsub : ∀ (j : Fin k), j ∈ cls a → ∃ b, (cls a).orderEmbOfFin rfl b = j := fun j hj =>
      ((cls a).range_orderEmbOfFin rfl).symm.le hj
    set F := av.symm.trans (hC.trans aw) with hF
    have hrangeC : ∀ j ∈ cls a, ∀ t, ∃ s, hC (polyCurve v j t) = polyCurve w j s := fun j hj t => by
      obtain ⟨b, rfl⟩ := hsub j hj
      obtain ⟨s, hs⟩ := (hC2.range_eq b).symm.le (mem_image_of_mem hC (mem_range_self t))
      exact ⟨s, hs.symm⟩
    have hFb : IsBounded {x | F x ≠ x} := isBounded_moved_trans
      (havb.subset fun x hx h => hx ((Homeomorph.symm_apply_eq av).2 h.symm))
      (isBounded_moved_trans hC1.isBounded_moved hawb)
    have hK : IsCompact (av '' ⋃ j ∈ cls a, range (polyCurve v j)) :=
      ((cls a).isCompact_biUnion fun j _ => isCompact_range_polyCurve v j).image av.continuous
    obtain ⟨g, hg, hgfix, hgK⟩ := exists_eqOn_supported (bs a) F
      ((haw.comp (hasPieces_of_isPLWithin hC1)).comp hav.symm) hFb hK
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨j, hj, t, rfl⟩ := mem_iUnion₂.1 hy
        exact hbs a _ (hin j hj _ (havc j t)))
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨j, hj, t, rfl⟩ := mem_iUnion₂.1 hy
        obtain ⟨s, hs⟩ := hrangeC j hj t
        simp only [hF, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hs]
        exact hbs a _ (hin j hj _ (hawc j s)))
    refine ⟨g, hg.mono (le_of_eq ?_), hgfix, fun j hj => ?_⟩
    · rw [hG]
    · obtain ⟨b, rfl⟩ := hsub j hj
      obtain ⟨φ, h1, h2, h3, h4⟩ := hC2 b
      refine ⟨φ, h1, h2, h3, fun t => ?_⟩
      have he : g (av (polyCurve v ((cls a).orderEmbOfFin rfl b) (φ t))) =
          aw (polyCurve w ((cls a).orderEmbOfFin rfl b) t) := by
        rw [hgK (mem_image_of_mem _ (mem_iUnion₂.2 ⟨_, hj, mem_range_self _⟩))]
        simp only [hF, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
        exact congrArg aw (h4 t).symm
      refine ⟨he.symm, fun l => ?_⟩
      rw [he]
      exact hbs a _ (hin _ hj _ (hawc _ t)) l
  choose g hg hgfix hgφ using hcopy
  have hdisj : ∀ a b : {i // rep' i = i}, b ≠ a → ∀ x, (∀ l, 0 < (bs a).coord l x) →
      ∃ l, (bs b).coord l x ≤ 0 := fun a b hab x hx => by
    by_contra hn
    push Not at hn
    have h1 := hbsh a (by rw [(bs a).convexHull_eq_nonneg_coord]; exact fun l => (hx l).le)
    have h2 := hbsh b (by rw [(bs b).convexHull_eq_nonneg_coord]; exact fun l => (hn l).le)
    rw [Metric.mem_closedBall] at h1 h2
    linarith [hρd a b hab, dist_triangle_left (p a) (p b) x]
  obtain ⟨prod, hprod, hprodb, hprodin, -⟩ :=
    exists_product (Finset.univ : Finset {i // rep' i = i}) bs
      (fun a _ b _ hab => hdisj a b hab) g (fun a _ => hg a) fun a _ => hgfix a
  have hawsymm : IsBounded {x | aw.symm x ≠ x} :=
    hawb.subset fun x hx h => hx ((Homeomorph.symm_apply_eq aw).2 h.symm)
  refine ⟨(av.trans prod).trans aw.symm, ?_, fun i => ?_⟩
  · refine ((haw.symm.comp (hprod.comp hav)).isPLWithin
      (isBounded_moved_trans (isBounded_moved_trans havb hprodb) hawsymm)).mono ?_
    have hcard : Fintype.card {i // rep' i = i} ≤ k := by
      simpa using Fintype.card_subtype_le fun i => rep' i = i
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ?_ (by simpa using hcard)))) 2)) ?_
    · exact Nat.mul_pos (Nat.pow_pos (by norm_num))
        (Nat.mul_pos (Nat.mul_pos hG0 (Nat.two_pow_pos N)) hG0)
    · refine (splitBudget_le hkn (by omega) (hM.le.trans (iteratedExp_le_iteratedExp
        (by norm_num) (by omega)))).trans (iteratedExp_le_iteratedExp ?_ le_rfl)
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 (k * m + k * m')) 8)
  · obtain ⟨φ, h1, h2, h3, h4⟩ := hgφ ⟨rep' i, hidem i⟩ i
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    refine ⟨φ, h1, h2, h3, fun t => ?_⟩
    obtain ⟨he, hin⟩ := h4 t
    simp only [Homeomorph.trans_apply]
    rw [hprodin _ (Finset.mem_univ _) _ (hbs _ _ (havc i (φ t))) hin, ← he, aw.symm_apply_apply]

end LowDimensionalTopology.Tower
