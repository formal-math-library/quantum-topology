/-
The rows of the pictures of a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Rows
import Canon.JonesUnknot.Proofs.Halves.Symmetry

/-!
# Rows of pictures

The mirror image of a disc has the row of the disc at `x⁻¹`.  The disc seen from the other side has
the same row, but the places of its rim are met in the opposite order.

* `RefinedNotions.JonesUnknot.Disc.HasRow.mirror`: the mirror image.
* `RefinedNotions.JonesUnknot.Disc.HasRow.turnOver`: the disc seen from the other side.
-/

namespace RefinedNotions

namespace EndMatching

variable {X : Type*} [DecidableEq X] {A : Set X} {M : X → X}

/-- The order of the two ends of a pair does not matter. -/
theorem glue_comm (M : X → X) (x y : X) : glue M x y = glue M y x := by
  funext z
  unfold glue
  split_ifs with h1 h2 <;> simp_all

/-- The order of the two ends of each pair does not matter. -/
theorem glueAll_eq_of_swap {ps qs : List (X × X)}
    (h : List.Forall₂ (fun p q => q = p ∨ q = p.swap) ps qs) (hM : IsFree A M)
    (hnd : (endsOf ps).Nodup) (hps : ∀ x ∈ endsOf ps, x ∈ A) :
    glueAll M qs = glueAll M ps ∧ closed M qs = closed M ps := by
  induction h generalizing A M with
  | nil => exact ⟨rfl, rfl⟩
  | @cons p q ps qs hpq _ ih =>
    have hends : endsOf (p :: ps) = p.1 :: p.2 :: endsOf ps := rfl
    rw [hends] at hnd hps
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hxy, hx'⟩, hy', hr⟩ := hnd
    have h1 := hps p.1 (by simp)
    have h2 := hps p.2 (by simp)
    have e1 : glue M q.1 q.2 = glue M p.1 p.2 := by
      rcases hpq with rfl | rfl
      · rfl
      · exact glue_comm _ _ _
    have e2 : M q.1 = q.2 ↔ M p.1 = p.2 := by
      rcases hpq with rfl | rfl
      · rfl
      · exact ⟨fun h => (congrArg M h.symm).trans (hM.inv _ h2),
          fun h => (congrArg M h.symm).trans (hM.inv _ h1)⟩
    obtain ⟨i1, i2⟩ := ih (hM.glue h1 h2 hxy) hr fun z hz => ⟨hps z (by simp [hz]), by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun e => hx' (e ▸ hz), fun e => hy' (e ▸ hz)⟩⟩
    simp only [glueAll, closed, e1, i1, i2, e2, and_self]

/-- The order of the two ends of each pair does not matter for the sum over all smoothings. -/
theorem totalWith_eq_of_swap {R : Type*} [CommSemiring R] (δ : R) (F : (X → X) → R)
    {cs ds : List ((R × List (X × X)) × (R × List (X × X)))}
    (h : List.Forall₂ (fun c d =>
      (d.1.1 = c.1.1 ∧ List.Forall₂ (fun p q => q = p ∨ q = p.swap) c.1.2 d.1.2) ∧
        d.2.1 = c.2.1 ∧ List.Forall₂ (fun p q => q = p ∨ q = p.swap) c.2.2 d.2.2) cs ds)
    (hM : IsFree A M) (hf : Fits A cs) : totalWith δ F M ds = totalWith δ F M cs := by
  induction h generalizing A M with
  | nil => rfl
  | @cons c d cs ds hcd _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hf
    have h5 := h2.nodup_iff.2 h1
    have h6 : ∀ x ∈ endsOf c.2.2, x ∈ A := fun x hx => h3 x (h2.mem_iff.1 hx)
    have hset : {x | x ∈ endsOf c.2.2} = {x | x ∈ endsOf c.1.2} := Set.ext fun x => h2.mem_iff
    obtain ⟨a1, a2⟩ := glueAll_eq_of_swap hcd.1.2 hM h1 h3
    obtain ⟨b1, b2⟩ := glueAll_eq_of_swap hcd.2.2 hM h5 h6
    rw [totalWith, totalWith, a1, a2, b1, b2, hcd.1.1, hcd.2.1, ih (hM.glueAll c.1.2 h1 h3) h4,
      ih (hset ▸ hM.glueAll c.2.2 h5 h6) h4]

end EndMatching

namespace JonesUnknot.Disc

open EndMatching

variable {R : Type*} [CommRing R] {x : Rˣ} {A : Disc} {v w : List ℕ → R} {u : ℕ → Bool}

/-- **The vector of the mirror image.** -/
theorem HasVector.mirror (h : A.HasVector x v) (hA : A.IsWellFormed) :
    A.mirror.HasVector x⁻¹ fun κ => ((x⁻¹ : Rˣ) : R) ^ A.size * v κ := by
  intro X _ φ M F hM hF
  have hx := x.inv_mul
  have h1 := h (M := M) ⟨hM.injOn, hM.edge, hM.rim⟩ hF
  have key : ∀ (δ : R) (l : List (Bool × ℕ)) (M : X → X), totalWith δ F M ((l.map
      (Prod.map not id)).map fun c => ((1, renamed φ (smoothed c.1 false c.2)),
        (((x⁻¹ : Rˣ) : R), renamed φ (smoothed c.1 true c.2)))) = ((x⁻¹ : Rˣ) : R) ^ l.length *
          totalWith δ F M (l.map fun c => ((1, renamed φ (smoothed c.1 false c.2)),
            ((x : R), renamed φ (smoothed c.1 true c.2)))) := by
    intro δ l
    induction l with
    | nil => simp [totalWith]
    | cons c l ih =>
      intro M
      have e1 : ∀ s, smoothed (!c.1) s c.2 = smoothed c.1 (!s) c.2 := fun s => by
        cases c.1 <;> cases s <;> rfl
      simp only [List.map_cons, totalWith, ih, Prod.map, id, e1, Bool.not_true, Bool.not_false,
        List.length_cons]
      linear_combination (-((x⁻¹ : Rˣ) : R) ^ l.length * δ ^ closed M (renamed φ
        (smoothed c.1 true c.2)) * totalWith δ F (glueAll M (renamed φ (smoothed c.1 true c.2)))
          (l.map fun c => ((1, renamed φ (smoothed c.1 false c.2)),
            ((x : R), renamed φ (smoothed c.1 true c.2))))) * hx
  have h2 := key (-(x : R) - ((x⁻¹ : Rˣ) : R)) A.over.zipIdx M
  rw [List.length_zipIdx, hA.length_over] at h2
  have h3 : A.mirror.steps ((x⁻¹ : Rˣ) : R) φ = (A.over.zipIdx.map (Prod.map not id)).map fun c =>
      ((1, renamed φ (smoothed c.1 false c.2)),
        (((x⁻¹ : Rˣ) : R), renamed φ (smoothed c.1 true c.2))) := by
    rw [steps, Disc.mirror, List.zipIdx_map]
  rw [inv_inv, h3, show -((x⁻¹ : Rˣ) : R) - (x : R) = -(x : R) - ((x⁻¹ : Rˣ) : R) by ring, h2]
  refine (congrArg (_ * ·) h1).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun κ _ => (mul_assoc _ _ _).symm

/-- The negative crossings of a disc and of its mirror image. -/
theorem negative_mirror (hA : A.IsWellFormed) : A.negative u + A.mirror.negative u = A.size := by
  rw [negative, negative, Disc.mirror, List.zipIdx_map, List.countP_map, ← hA.length_over,
    ← List.length_zipIdx (l := A.over) (i := 0), List.length_eq_countP_add_countP
      (fun c => (u (4 * c.2) == u (4 * c.2 + 1)) == c.1)]
  refine congrArg (_ + ·) (List.countP_congr fun c _ => ?_)
  simp only [Function.comp_apply, Prod.map, id]
  cases c.1 <;> cases u (4 * c.2) <;> cases u (4 * c.2 + 1) <;> decide

/-- **The row of the mirror image.** -/
theorem HasRow.mirror (h : A.HasRow u x w) (hA : A.IsWellFormed) : A.mirror.HasRow u x⁻¹ w := by
  have h1 := HasVector.mirror h hA
  unfold HasRow
  convert h1 using 2 with κ
  have hx : ∀ k, ((x⁻¹ : Rˣ) : R) ^ k * (x : R) ^ k = 1 := fun k => by
    rw [← mul_pow, x.inv_mul, one_pow]
  rw [show A.mirror.size = A.size from rfl, ← negative_mirror (u := u) hA, inv_inv,
    neg_pow (x : R), neg_pow ((x⁻¹ : Rˣ) : R)]
  generalize A.negative u = n
  generalize A.mirror.negative u = m
  linear_combination ((-1) ^ (n + m) * (x : R) ^ n * ((x⁻¹ : Rˣ) : R) ^ (2 * m) * w κ) *
    (hx m - hx (2 * n))

/-- The partners of the `m` places of a rim, when the places are met in the opposite order. -/
def reflected (m : ℕ) (κ : List ℕ) : List ℕ :=
  (List.range m).map fun i => m - 1 - κ.getD (m - 1 - i) 0

/-- The opposite order permutes the matchings without crossings. -/
theorem reflected_mem {m : ℕ} {κ : List ℕ} (h : κ ∈ matchings m) :
    reflected m κ ∈ matchings m ∧ reflected m (reflected m κ) = κ := by
  have key : ∀ m ∈ [0, 2, 4, 6, 8], ∀ κ ∈ matchings m,
      reflected m κ ∈ matchings m ∧ reflected m (reflected m κ) = κ := by decide +kernel
  exact key m (mem_of_mem_matchings h) κ h

variable {X : Type*} [DecidableEq X] {φ : ℕ → X} {M : X → X}

/-- A list in the opposite order, matched in the same way. -/
theorem rejoin_reverse {l : List X} (hl : l.Nodup) {κ : List ℕ}
    (hκ : ∀ i < l.length, κ.getD i 0 < l.length) :
    rejoin M l.reverse (fun i => (reflected l.length κ).getD i 0) =
      rejoin M l fun i => κ.getD i 0 := by
  funext z
  by_cases hz : z ∈ l
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hz
    have h1 : l.length - 1 - j < l.reverse.length := by
      rw [List.length_reverse]
      omega
    have h2 : (reflected l.length κ).getD (l.length - 1 - j) 0 = l.length - 1 - κ.getD j 0 := by
      rw [reflected, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
        List.getElem_range, show l.length - 1 - (l.length - 1 - j) = j by omega]
    have h3 := hκ j hj
    have h4 := rejoin_getElem (M := M) (κ := fun i => (reflected l.length κ).getD i 0)
      (List.nodup_reverse.2 hl) h1 (by rw [h2, List.length_reverse]; omega)
    rw [rejoin_getElem hl hj h3]
    simp only [h2, List.getElem_reverse] at h4
    simpa only [show l.length - 1 - (l.length - 1 - j) = j by omega,
      show l.length - 1 - (l.length - 1 - κ.getD j 0) = κ.getD j 0 by omega] using h4
  · rw [rejoin_of_notMem hz, rejoin_of_notMem (mt List.mem_reverse.1 hz)]

omit [DecidableEq X] in
/-- The ends of the arcs of a disc are matched among themselves. -/
theorem HasArcs.isFree (h : A.HasArcs φ M) (hA : A.IsWellFormed)
    (hd : A.darts.Perm (List.range (4 * A.size))) :
    IsFree {z | ∃ d < 4 * A.size, φ d = z ∨ M (φ d) = z} M := by
  have h1 := (List.nodup_append.1 (hd.nodup_iff.2 List.nodup_range)).1
  have key : ∀ d < 4 * A.size, M (φ d) ≠ φ d ∧ M (M (φ d)) = φ d := fun d hd' => by
    rcases List.mem_append.1 (hd.mem_iff.2 (List.mem_range.2 hd')) with h2 | h2
    · obtain ⟨e, he, hde⟩ := List.mem_flatMap.1 h2
      obtain ⟨h3, h4⟩ := h.edge e he
      obtain ⟨h5, h6⟩ := hA.edge_lt e he
      have hne : e.1 ≠ e.2 := by
        have := (List.nodup_flatMap.1 h1).1 e he
        simpa using this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hde
      rcases hde with rfl | rfl
      · exact ⟨h3 ▸ fun e' => hne (h.injOn _ h5 _ h6 e'.symm), by rw [h3, h4]⟩
      · exact ⟨h4 ▸ fun e' => hne (h.injOn _ h5 _ h6 e'), by rw [h4, h3]⟩
    · exact ⟨(h.rim d h2).1 d hd', (h.rim d h2).2⟩
  refine ⟨?_, ?_, ?_⟩ <;> rintro _ ⟨d, hd', rfl | rfl⟩
  · exact ⟨d, hd', .inr rfl⟩
  · exact ⟨d, hd', .inl (key d hd').2.symm⟩
  · exact (key d hd').1
  · exact fun e => (key d hd').1 ((key d hd').2.symm.trans e).symm
  · exact (key d hd').2
  · exact congrArg M (key d hd').2

/-- **The vector of the disc seen from the other side.** -/
theorem HasVector.turnOver (h : A.HasVector x v) (hA : A.IsWellFormed)
    (hd : A.darts.Perm (List.range (4 * A.size))) :
    A.turnOver.HasVector x fun κ => v (reflected A.rim.length κ) := by
  intro X _ φ M F hM hF
  have h0 : ∀ d, turnedDart (turnedDart d) = d := turnedDart_turnedDart
  have hM' : A.HasArcs (φ ∘ turnedDart) M := by
    refine ⟨fun d hd d' hd' e => ?_, fun e he => hM.edge _ (List.mem_map_of_mem he), fun d hd => ?_⟩
    · rw [← h0 d, hM.injOn _ (turnedDart_lt hd) _ (turnedDart_lt hd') e, h0]
    · obtain ⟨h1, h2⟩ := hM.rim (turnedDart d) (List.mem_reverse.2 (List.mem_map_of_mem hd))
      exact ⟨fun d' hd' => h1 _ (turnedDart_lt hd'), h2⟩
  have h1 := h hM' fun N N' hN => hF N N' fun z hz => hN z fun d hd => hz _ (turnedDart_lt hd)
  have hends : ∀ b s k, (endsOf (renamed (φ ∘ turnedDart) (smoothed b s k))).Perm
      ([0, 1, 2, 3].map fun i => (φ ∘ turnedDart) (4 * k + i)) := fun b s k => by
    refine (List.Perm.of_eq ?_).trans ((perm_endsOf_smoothed b s).map _)
    cases b <;> cases s <;> rfl
  have hmem : ∀ b s k z, z ∈ endsOf (renamed (φ ∘ turnedDart) (smoothed b s k)) ↔
      ∃ i < 4, (φ ∘ turnedDart) (4 * k + i) = z := fun b s k z => by
    rw [(hends b s k).mem_iff, List.mem_map]
    refine exists_congr fun i => and_congr_left fun _ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hlt : ∀ c ∈ A.over.zipIdx, c.2 < A.size := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [List.getElem_zipIdx]
    rw [List.length_zipIdx, hA.length_over] at hi
    omega
  have hfits : Fits {z | ∃ d < 4 * A.size, (φ ∘ turnedDart) d = z ∨ M ((φ ∘ turnedDart) d) = z}
      (A.steps (x : R) (φ ∘ turnedDart)) := by
    refine fits_of_pairwise (List.forall_mem_map.2 fun c hc => ⟨?_, ?_, fun z hz => ?_⟩) ?_
    · refine (hends _ _ _).nodup_iff.2 (List.Nodup.map_on (fun i hi j hj e => ?_) (by decide))
      have := hlt c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
      have := hM'.injOn _ (by omega) _ (by omega) e
      omega
    · exact (hends _ _ _).trans (hends _ _ _).symm
    · obtain ⟨i, hi, rfl⟩ := (hmem _ _ _ _).1 hz
      have := hlt c hc
      exact ⟨_, by omega, .inl rfl⟩
    · rw [steps, List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij z hz hz'
      rw [List.getElem_zipIdx] at hz hz'
      rw [List.length_zipIdx, hA.length_over] at hi hj
      obtain ⟨k, hk, rfl⟩ := (hmem _ _ _ _).1 hz
      obtain ⟨l, hl, e⟩ := (hmem _ _ _ _).1 hz'
      have := hM'.injOn _ (by omega) _ (by omega) e
      omega
  have h2 : totalWith (-(x : R) - ((x⁻¹ : Rˣ) : R)) F M (A.turnOver.steps (x : R) φ) =
      totalWith (-(x : R) - ((x⁻¹ : Rˣ) : R)) F M (A.steps (x : R) (φ ∘ turnedDart)) := by
    refine totalWith_eq_of_swap _ F ?_ (hM'.isFree hA hd) hfits
    have key : ∀ b s k, List.Forall₂ (fun p q => q = p ∨ q = p.swap)
        (renamed (φ ∘ turnedDart) (smoothed b s k)) (renamed φ (smoothed (!b) s k)) := by
      intro b s k
      have e : ∀ i < 4, turnedDart (4 * k + i) = 4 * k + (4 - i) % 4 := fun i hi => by
        unfold turnedDart
        omega
      have e0 := e 0 (by norm_num)
      have e1 := e 1 (by norm_num)
      have e2 := e 2 (by norm_num)
      have e3 := e 3 (by norm_num)
      cases b <;> cases s <;> simp_all [smoothed, renamed]
    rw [steps, steps, Disc.turnOver, List.zipIdx_map, List.map_map, List.forall₂_map_left_iff,
      List.forall₂_map_right_iff, List.forall₂_same]
    exact fun c _ => ⟨⟨rfl, key _ _ _⟩, rfl, key _ _ _⟩
  have h3 : A.turnOver.outer φ M = (A.outer (φ ∘ turnedDart) M).reverse := by
    simp [outer, Disc.turnOver, List.map_reverse, Function.comp_def]
  have hlen : (A.outer (φ ∘ turnedDart) M).length = A.rim.length := by simp [outer]
  have hnd := hM'.nodup_outer hA (List.nodup_append.1 (hd.nodup_iff.2 List.nodup_range)).2.1
  rw [h2, h1, length_rim_turnOver, h3]
  refine Finset.sum_nbij' (reflected A.rim.length) (reflected A.rim.length)
    (fun κ hκ => (reflected_mem hκ).1) (fun κ hκ => (reflected_mem hκ).1)
    (fun κ hκ => (reflected_mem hκ).2) (fun κ hκ => (reflected_mem hκ).2) fun κ hκ => ?_
  beta_reduce
  rw [(reflected_mem hκ).2]
  congr 2
  exact (hlen ▸ rejoin_reverse hnd fun i hi =>
    hlen ▸ (isFree_of_mem_matchings hκ).mem i (hlen ▸ hi)).symm

/-- A direction of the strands, seen from the other side. -/
theorem IsDirected.turnOver (h : A.IsDirected u) : A.turnOver.IsDirected (u ∘ turnedDart) where
  opp c hc i hi := by
    have e : ∀ i < 4, turnedDart (4 * c + i) = 4 * c + (4 - i) % 4 := fun i hi => by
      unfold turnedDart
      omega
    have h0 := h.opp c hc 0 two_pos
    have h1 := h.opp c hc 1 one_lt_two
    simp only [Function.comp_apply]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rwa [add_assoc, e _ (by norm_num), e _ (by norm_num)]
    · rw [add_assoc, e _ (by norm_num), e _ (by norm_num)]
      simpa using congrArg (!·) h1.symm
  edge := List.forall_mem_map.2 fun e he => by
    simp only [Function.comp_apply, Prod.map, turnedDart_turnedDart, h.edge e he]

/-- The directions on the rim, seen from the other side. -/
theorem map_rim_turnOver : A.turnOver.rim.map (u ∘ turnedDart) = (A.rim.map u).reverse := by
  simp [Disc.turnOver, Function.comp_def, turnedDart_turnedDart]

/-- The negative crossings are the same from the other side. -/
theorem IsDirected.negative_turnOver (h : A.IsDirected u) (hA : A.IsWellFormed) :
    A.turnOver.negative (u ∘ turnedDart) = A.negative u := by
  rw [negative, negative, Disc.turnOver, List.zipIdx_map, List.countP_map]
  refine List.countP_congr fun c hc => ?_
  have hc' : c.2 < A.size := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    rw [List.getElem_zipIdx]
    rw [List.length_zipIdx, hA.length_over] at hi
    omega
  have h1 := h.opp c.2 hc' 1 one_lt_two
  have e0 : turnedDart (4 * c.2) = 4 * c.2 := by
    unfold turnedDart
    omega
  have e1 : turnedDart (4 * c.2 + 1) = 4 * c.2 + 1 + 2 := by
    unfold turnedDart
    omega
  simp only [Function.comp_apply, Prod.map, id, e0, e1, h1]
  cases c.1 <;> cases u (4 * c.2) <;> cases u (4 * c.2 + 1) <;> decide

/-- **The row of the disc seen from the other side.** -/
theorem HasRow.turnOver (h : A.HasRow u x w) (hu : A.IsDirected u) (hA : A.IsWellFormed)
    (hd : A.darts.Perm (List.range (4 * A.size))) :
    A.turnOver.HasRow (u ∘ turnedDart) x fun κ => w (reflected A.rim.length κ) := by
  have h1 := HasVector.turnOver h hA hd
  unfold HasRow
  rwa [hu.negative_turnOver hA]

/-- The reverse of a direction of the strands. -/
theorem IsDirected.not (h : A.IsDirected u) : A.IsDirected fun d => !u d :=
  ⟨fun c hc i hi => congrArg (!·) (h.opp c hc i hi), fun e he => congrArg (!·) (h.edge e he)⟩

/-- **The row does not change when all strands are reversed.** -/
theorem HasRow.not (h : A.HasRow u x w) : A.HasRow (fun d => !u d) x w := by
  have h1 : A.negative (fun d => !u d) = A.negative u := List.countP_congr fun c _ => by
    beta_reduce
    cases u (4 * c.2) <;> cases u (4 * c.2 + 1) <;> simp
  unfold HasRow
  rwa [h1]

end JonesUnknot.Disc

end RefinedNotions
