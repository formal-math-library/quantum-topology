import Canon.CobordismSingularities.Collar.Proofs.Thicken

/-!
# Thickening by several looped directions at once

A tuple in `d₀` directions becomes one in `c + d₀ = d` directions, standing at the time `1/2` of
the first `c` directions, whose intervals are `[0, 1/4] ≤ [3/4, 1]`: the iterate of the
thickening by one looped direction, written without casts of multi-indices.

## Main definitions

* `CobordismSingularities.Collar.frontGraph`: the map of graph spaces.
* `CobordismSingularities.Collar.frontPlain`, `CobordismSingularities.Collar.frontFrBdry`: the
  thickened tuples.

## Main results

* `CobordismSingularities.Collar.image_frontGraph_inter_box`: restrictions in the other
  directions commute.
* `CobordismSingularities.Collar.image_frontGraph_inter_face`: the looped faces are empty.
-/

open Bundle HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

variable {d₀ c d l l' q : ℕ}

/-- The value `a` in the first `c` directions followed by `t`. -/
def frontTimes (hd : c + d₀ = d) (a : ℝ) (t : Fin d₀ → ℝ) : Fin d → ℝ :=
  fun i => if h : (i : ℕ) < c then a else t ⟨i - c, by omega⟩

/-- In the first `c` directions the extended times are `a`. -/
theorem frontTimes_of_lt (hd : c + d₀ = d) (a : ℝ) (t : Fin d₀ → ℝ) {i : Fin d} (h : (i : ℕ) < c) :
    frontTimes hd a t i = a :=
  dif_pos h

/-- In the direction `c + i` the extended times are those of `t` in the direction `i`. -/
theorem frontTimes_of_eq (hd : c + d₀ = d) (a : ℝ) (t : Fin d₀ → ℝ) {i : Fin d₀} {j : Fin d}
    (h : (j : ℕ) = c + i) : frontTimes hd a t j = t i := by
  rw [frontTimes, dif_neg (by omega)]
  exact congrArg t (Fin.ext (by simp [h]))

/-- With no direction in front the times are unchanged. -/
theorem frontTimes_zero (hd : 0 + d₀ = d₀) (a : ℝ) (t : Fin d₀ → ℝ) : frontTimes hd a t = t :=
  funext fun i => frontTimes_of_eq hd a t (by simp)

/-- One more direction in front puts `a` before the extended times. -/
theorem frontTimes_succ (hd : c + d₀ = d) (hd' : (c + 1) + d₀ = d + 1) (a : ℝ) (t : Fin d₀ → ℝ) :
    frontTimes hd' a t = Fin.cons a (frontTimes hd a t) := by
  funext i
  induction i using Fin.cases with
  | zero => exact frontTimes_of_lt hd' a t (by simp)
  | succ i =>
    rw [Fin.cons_succ]
    rcases lt_or_ge (i : ℕ) c with h | h
    · rw [frontTimes_of_lt hd a t h, frontTimes_of_lt hd' a t (by simpa using h)]
    · rw [frontTimes_of_eq hd a t (i := ⟨i - c, by omega⟩) (by simp; omega),
        frontTimes_of_eq hd' a t (i := ⟨i - c, by omega⟩) (by simp; omega)]

variable {X : Type} {F : Type} {E : X → Type}

/-- The map of graph spaces: the point at the times `1/2` of the first `c` directions, the vector
not moving in them. -/
def frontGraph (hd : c + d₀ = d) (z : GraphInf F E d₀ l) : GraphInf F E d l :=
  (((z.1.1.1, (frontTimes hd (1 / 2) z.1.1.2.1, z.1.1.2.2)),
    (z.1.2.1, frontTimes hd 0 z.1.2.2)), z.2)

/-- With no direction in front the map of graph spaces is the identity. -/
theorem frontGraph_zero (hd : 0 + d₀ = d₀) :
    (frontGraph hd : GraphInf F E d₀ l → GraphInf F E d₀ l) = id := by
  funext z
  obtain ⟨⟨⟨x, t, s⟩, v, w⟩, e⟩ := z
  simp [frontGraph, frontTimes_zero]

/-- One more direction in front is one more thickening. -/
theorem frontGraph_succ (hd : c + d₀ = d) (hd' : (c + 1) + d₀ = d + 1) :
    (frontGraph hd' : GraphInf F E d₀ l → GraphInf F E (d + 1) l) =
      thickenGraph ∘ frontGraph hd := by
  funext z
  simp [frontGraph, thickenGraph, frontTimes_succ hd hd']

/-- The intervals of the thickened families: `[0, 1/4] ≤ [3/4, 1]` in the first `c` directions,
then those of `J`, which is indexed by the direction and the level. -/
def frontIntervals (J : ℕ → ∀ k, IntSimplex k l) (c : ℕ) (k : Fin d → ℕ) :
    ∀ i : Fin d, IntSimplex (k i) l :=
  fun i => if (i : ℕ) < c then gapIntervals (k i) l else J (i - c) (k i)

/-- In the first `c` directions the intervals are `[0, 1/4] ≤ [3/4, 1]`. -/
theorem frontIntervals_of_lt (J : ℕ → ∀ k, IntSimplex k l) (k : Fin d → ℕ) {i : Fin d}
    (h : (i : ℕ) < c) : frontIntervals J c k i = gapIntervals (k i) l :=
  if_pos h

/-- In the direction `c + a` the intervals are those of `J` in the direction `a`. -/
theorem frontIntervals_of_eq (J : ℕ → ∀ k, IntSimplex k l) (k : Fin d → ℕ) {a : ℕ} {i : Fin d}
    (h : (i : ℕ) = c + a) : frontIntervals J c k i = J a (k i) := by
  rw [frontIntervals, if_neg (by omega), h, Nat.add_sub_cancel_left]

/-- With no direction in front the intervals are those of `J`. -/
theorem frontIntervals_zero (J : ℕ → ∀ k, IntSimplex k l) (k : Fin d → ℕ) :
    frontIntervals J 0 k = fun i : Fin d => J i (k i) :=
  funext fun i => frontIntervals_of_eq J k (by simp)

/-- One more direction in front thickens the intervals. -/
theorem frontIntervals_succ (J : ℕ → ∀ k, IntSimplex k l) (c : ℕ) (k : Fin (d + 1) → ℕ) :
    frontIntervals J (c + 1) k = thickenIntervals k (frontIntervals J c fun i => k i.succ) := by
  funext i
  induction i using Fin.cases with
  | zero => rw [thickenIntervals_zero, frontIntervals_of_lt J k (by simp)]
  | succ i =>
    rw [thickenIntervals_succ]
    rcases lt_or_ge (i : ℕ) c with h | h
    · rw [frontIntervals_of_lt J k (by simpa using h), frontIntervals_of_lt J _ h]
    · rw [frontIntervals_of_eq J k (a := i - c) (by simp; omega),
        frontIntervals_of_eq J (fun i => k i.succ) (a := i - c) (by omega)]

/-- The intervals and graphs of a thickened tuple. -/
def frontPair (hd : c + d₀ = d) (J : ℕ → ∀ k, IntSimplex k l) (k : Fin d → ℕ)
    (G : Fin q → Set (GraphInf F E d₀ l)) :
    (∀ i, IntSimplex (k i) l) × (Fin q → Set (GraphInf F E d l)) :=
  (frontIntervals J c k, fun β => frontGraph hd '' G β)

/-- A property that passes to thickenings passes from a tuple to its copy with `c` directions in
front. -/
theorem front_induction
    {P : ∀ (d : ℕ) (k : Fin d → ℕ),
      (∀ i, IntSimplex (k i) l) × (Fin q → Set (GraphInf F E d l)) → Prop}
    (step : ∀ (d : ℕ) (k : Fin (d + 1) → ℕ), 0 < k 0 → ∀ p, P d (fun i => k i.succ) p →
      P (d + 1) k (thickenIntervals k p.1, fun β => thickenGraph '' p.2 β))
    (hd : c + d₀ = d) (J : ℕ → ∀ k, IntSimplex k l) {k : Fin d → ℕ} {K : Fin d₀ → ℕ}
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    {G : Fin q → Set (GraphInf F E d₀ l)} (base : P d₀ K (fun i => J i (K i), G)) :
    P d k (frontPair hd J k G) := by
  induction c generalizing d with
  | zero =>
    obtain rfl : d = d₀ := by omega
    obtain rfl : k = K := funext fun i => hK i i (by simp)
    rw [frontPair, frontIntervals_zero, frontGraph_zero]
    simpa using base
  | succ c ih =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨c + d₀, by omega⟩
    have h := step e k (hk 0 (by simp)) _
      (ih (by omega) (k := fun i => k i.succ) (fun i hi => hk i.succ (by simpa using hi))
        (fun i j hj => hK i j.succ (by simp; omega)))
    have e1 : frontPair hd J k G = (thickenIntervals k (frontPair (c := c) (d := e) (by omega) J
        (fun i => k i.succ) G).1,
        fun β => thickenGraph '' (frontPair (c := c) (d := e) (by omega) J
          (fun i => k i.succ) G).2 β) := by
      refine Prod.ext (frontIntervals_succ J c k) (funext fun β => ?_)
      show frontGraph hd '' G β = thickenGraph '' (frontGraph _ '' G β)
      rw [frontGraph_succ (c := c) (d := e) (by omega) hd, Set.image_comp]
    rw [e1]
    exact h

variable {k : Fin d → ℕ} {K : Fin d₀ → ℕ}

/-- Points of a thickened family lie in a box exactly when the point of the family lies in the box
of the other directions. -/
theorem frontTimes_mem_boxFamily (hd : c + d₀ = d) {J : ℕ → ∀ k, IntSimplex k l}
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i) {t : Fin d₀ → ℝ}
    {s : ExtSimplex l} :
    ((frontTimes hd (1 / 2) t, s) : (Fin d → ℝ) × ExtSimplex l) ∈
        boxFamily (frontIntervals J c k) ↔
      (t, s) ∈ boxFamily fun i : Fin d₀ => J i (K i) := by
  have key : ∀ (a : ℕ) (k₁ k₂ : ℕ) (x : ℝ), k₁ = k₂ →
      (((J a k₁).a 0 s < x ∧ x < (J a k₁).b (Fin.last _) s) ↔
        ((J a k₂).a 0 s < x ∧ x < (J a k₂).b (Fin.last _) s)) := by
    rintro a k₁ k₂ x rfl
    rfl
  constructor
  · intro h i
    have hi := h ⟨c + i, by omega⟩
    rw [frontIntervals_of_eq J k (a := i) rfl] at hi
    simp only [frontTimes_of_eq hd (1 / 2) t (j := ⟨c + i, by omega⟩) rfl] at hi
    exact (key _ _ _ _ (hK i _ rfl)).1 hi
  · intro h j
    rcases lt_or_ge (j : ℕ) c with hj | hj
    · rw [frontIntervals_of_lt J k hj]
      simp only [frontTimes_of_lt hd (1 / 2) t hj]
      exact half_mem_gapIntervals (hk j hj) s
    · have e : (j : ℕ) = c + (⟨j - c, by omega⟩ : Fin d₀) := by simp; omega
      rw [frontIntervals_of_eq J k (a := j - c) e]
      simp only [frontTimes_of_eq hd (1 / 2) t e]
      exact (key _ _ _ _ (hK _ j e)).2 (h ⟨j - c, by omega⟩)

/-- Restricting a thickened family to intervals of the same shape. -/
theorem image_frontGraph_inter_box (hd : c + d₀ = d) {J : ℕ → ∀ k, IntSimplex k l}
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    (G : Set (GraphInf F E d₀ l)) :
    frontGraph hd '' G ∩ {z | z.1.1.2 ∈ boxFamily (frontIntervals J c k)} =
      frontGraph hd '' (G ∩ {z | z.1.1.2 ∈ boxFamily fun i : Fin d₀ => J i (K i)}) := by
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨w, ⟨hw, (frontTimes_mem_boxFamily hd hk hK).1 h⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, (frontTimes_mem_boxFamily hd hk hK).2 h⟩

/-- Looped faces: over a single interval of one of the first `c` directions a thickened family is
empty. -/
theorem image_frontGraph_inter_face (hd : c + d₀ = d) (J : ℕ → ∀ k, IntSimplex k l)
    {k₁ : Fin d → ℕ} (g : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1)) {i : Fin d} (hi : (i : ℕ) < c)
    {a : Fin (k i + 1)} (hg : ∀ j, g i j = a) (G : Set (GraphInf F E d₀ l)) :
    frontGraph hd '' G ∩
      {z | z.1.1.2 ∈ boxFamily fun i => (frontIntervals J c k i).reindex (g i)} = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨w, -, rfl⟩, h⟩
  have h0 := h i
  simp only [frontIntervals_of_lt J k hi] at h0
  change (gapIntervals (k i) l).a (g i 0) w.1.1.2.2 < frontTimes hd (1 / 2) w.1.1.2.1 i ∧
    frontTimes hd (1 / 2) w.1.1.2.1 i <
      (gapIntervals (k i) l).b (g i (Fin.last _)) w.1.1.2.2 at h0
  rw [hg, hg, frontTimes_of_lt hd _ _ hi] at h0
  exact gapIntervals_not_half a _ ⟨h0.1.le, h0.2.le⟩

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} {J : ℕ → ∀ k, IntSimplex k l}

/-- A thickened tuple of structured bordisms is a tuple. -/
theorem exists_frontPlain (hd : c + d₀ = d) (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    (p : StableStrTuple F E n d₀ q K l) (hI : p.1.1 = fun i : Fin d₀ => J i (K i)) :
    ∃ τ : StableStrTuple F E n d q k l, τ.1 = frontPair hd J k p.1.2 :=
  front_induction (P := fun d k x => ∃ τ : StableStrTuple F E n d q k l, τ.1 = x)
    (fun _ k hk' x ⟨τ, hτ⟩ => ⟨thickenPlain hk' τ, by rw [← hτ]; rfl⟩) hd J hk hK
    ⟨p, Prod.ext hI rfl⟩

/-- The thickening of a tuple of structured bordisms by `c` looped directions. -/
def frontPlain (hd : c + d₀ = d) (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    (p : StableStrTuple F E n d₀ q K l) (hI : p.1.1 = fun i : Fin d₀ => J i (K i)) :
    StableStrTuple F E n d q k l :=
  ⟨frontPair hd J k p.1.2, by
    obtain ⟨τ, hτ⟩ := exists_frontPlain hd hk hK p hI
    rw [← hτ]
    exact τ.2⟩

/-- A thickened tuple of framed bordisms with free boundary is a tuple. -/
theorem exists_frontFrBdry {n : ℕ} (hd : c + d₀ = d)
    (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    (p : StableFrBdryTuple n d₀ q K l) (hI : p.1.1.1 = fun i : Fin d₀ => J i (K i)) :
    ∃ τ : StableFrBdryTuple n d q k l, τ.1.1 = frontPair hd J k p.1.1.2 :=
  front_induction (P := fun d k x => ∃ τ : StableFrBdryTuple n d q k l, τ.1.1 = x)
    (fun _ k hk' x ⟨τ, hτ⟩ => ⟨thickenFrBdry hk' τ, by rw [← hτ]; rfl⟩) hd J hk hK
    ⟨p, Prod.ext hI rfl⟩

/-- The thickening of a tuple of framed bordisms with free boundary by `c` looped directions. -/
def frontFrBdry {n : ℕ} (hd : c + d₀ = d) (hk : ∀ i : Fin d, (i : ℕ) < c → 0 < k i)
    (hK : ∀ (i : Fin d₀) (j : Fin d), (j : ℕ) = c + i → k j = K i)
    (p : StableFrBdryTuple n d₀ q K l) (hI : p.1.1.1 = fun i : Fin d₀ => J i (K i)) :
    StableFrBdryTuple n d q k l :=
  ⟨⟨frontPair hd J k p.1.1.2, by
    obtain ⟨τ, hτ⟩ := exists_frontFrBdry hd hk hK p hI
    rw [← hτ]
    exact τ.1.2⟩, by
    obtain ⟨τ, hτ⟩ := exists_frontFrBdry hd hk hK p hI
    intro β
    show GraphInf.IsInwardFramed ((frontPair hd J k p.1.1.2).2 β)
    rw [← hτ]
    exact τ.2 β⟩

end CobordismSingularities.Collar
