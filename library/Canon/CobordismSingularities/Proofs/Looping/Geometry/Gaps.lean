import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.HigherCat.CutIndex

/-!
# The gaps between intervals

With more directions from a given one on than the dimension, a family of bordisms has no point
over an interval of that direction: it lies in the gaps between consecutive intervals.  The gaps
are disjoint and behave under monotone maps of intervals as the steps of Segal's functor.

## Main definitions

* `CobordismSingularities.Looping.Gap I a t s`: the time `t` is in the gap `a` at `s`.
* `CobordismSingularities.Looping.Avoids I M`: no point of `M` lies over the intervals `I` of
  the first direction.

## Main results

* `CobordismSingularities.Looping.avoids_first`: families avoid the first intervals.
* `CobordismSingularities.Looping.exists_gap`, `Gap.unique`: a point is in exactly one gap.
* `CobordismSingularities.Looping.gap_reindex_iff`: gaps of selected intervals.
-/

open HigherBord HigherCat Bundle

namespace CobordismSingularities.Looping

variable {k k' l m : ℕ}

/-- The time `t` lies strictly between the intervals `a` and `a + 1` at the parameter `s`. -/
def Gap (I : IntSimplex k l) (a : Fin k) (t : ℝ) (s : ExtSimplex l) : Prop :=
  I.b a.castSucc s < t ∧ t < I.a a.succ s

/-- A time is in at most one gap. -/
theorem Gap.unique {I : IntSimplex k l} {a a' : Fin k} {t : ℝ} {s : ExtSimplex l}
    (h : Gap I a t s) (h' : Gap I a' t s) : a = a' := by
  by_contra hne
  wlog hlt : a < a' generalizing a a'
  · exact this h' h (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have h1 : I.a a.succ s ≤ I.a a'.castSucc s :=
    I.a_mono _ _ (Fin.succ_le_castSucc_iff.2 hlt) s
  linarith [h.2, h'.1, I.lt a'.castSucc s]

/-- A time in a gap is over no interval. -/
theorem Gap.not_mem {I : IntSimplex k l} {a : Fin k} {t : ℝ} {s : ExtSimplex l}
    (h : Gap I a t s) (j : Fin (k + 1)) : ¬(I.a j s ≤ t ∧ t ≤ I.b j s) := by
  rintro ⟨h1, h2⟩
  rcases le_or_gt j a.castSucc with hj | hj
  · linarith [I.b_mono j _ hj s, h.1]
  · linarith [I.a_mono _ j (Fin.castSucc_lt_iff_succ_le.1 hj) s, h.2]

/-- A time in a gap is inside the box. -/
theorem Gap.mem_box {I : IntSimplex k l} {a : Fin k} {t : ℝ} {s : ExtSimplex l}
    (h : Gap I a t s) : I.b 0 s < t ∧ t < I.a (Fin.last k) s :=
  ⟨(I.b_mono 0 _ (Fin.zero_le _) s).trans_lt h.1,
    h.2.trans_le (I.a_mono _ _ (Fin.le_last _) s)⟩

/-- A time of the box over no interval is in a gap. -/
theorem exists_gap {I : IntSimplex k l} {t : ℝ} {s : ExtSimplex l}
    (h0 : I.a 0 s < t) (h1 : t < I.b (Fin.last k) s)
    (h : ∀ j, ¬(I.a j s ≤ t ∧ t ≤ I.b j s)) : ∃ a, Gap I a t s := by
  classical
  have hb0 : I.b 0 s < t := not_le.1 fun hle => h 0 ⟨h0.le, hle⟩
  obtain ⟨j, hj, hmax⟩ :=
    (Finset.univ.filter fun j : Fin (k + 1) => I.b j s < t).exists_max_image id
    ⟨0, by simp [hb0]⟩
  have hjb : I.b j s < t := (Finset.mem_filter.1 hj).2
  obtain ⟨a, rfl⟩ : ∃ a : Fin k, a.castSucc = j := by
    refine Fin.exists_castSucc_eq.2 fun hlast => ?_
    subst hlast
    linarith
  refine ⟨a, hjb, ?_⟩
  by_contra hle
  refine h a.succ ⟨not_lt.1 hle, not_lt.1 fun hb => ?_⟩
  have := hmax a.succ (by simp [hb])
  exact absurd this (not_le.2 (Fin.castSucc_lt_succ (i := a)))

/-- A gap lies in the new gap `i` of selected intervals exactly when Segal's functor sends its
step to that of `i`; so a time avoiding all intervals is in the new gap `i` exactly when it is
in one of these gaps. -/
theorem gap_reindex_iff (I : IntSimplex k l) (g : Fin (k' + 1) →o Fin (k + 1)) (i : Fin k')
    {a : Fin k} {t : ℝ} {s : ExtSimplex l} (h : Gap I a t s) :
    Gap (I.reindex g) i t s ↔ cutIndex g a.succ = i.succ := by
  rw [cutIndex_eq_succ_iff]
  show (I.b (g i.castSucc) s < t ∧ t < I.a (g i.succ) s) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨not_le.1 fun hle => ?_, not_lt.1 fun hlt => ?_⟩
    · linarith [I.a_mono _ _ hle s, h.2, I.lt (g i.castSucc) s]
    · have hle : g i.succ ≤ a.castSucc := Fin.le_castSucc_iff.2 hlt
      linarith [I.b_mono _ _ hle s, h.1, I.lt (g i.succ) s]
  · rintro ⟨h1, h2⟩
    exact ⟨(I.b_mono _ _ (Fin.le_castSucc_iff.2 h1) s).trans_lt h.1,
      h.2.trans_le (I.a_mono _ _ h2 s)⟩

variable {n d : ℕ} {K : Fin (d + 1) → ℕ} {r : ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The points of a set of triples of a graph space with times in the box and over no interval of
the first direction. -/
def Avoids (I : ∀ i : Fin (d + 1), IntSimplex (K i) l) (G : Set (GraphInf F E (d + 1) l)) :
    Prop :=
  ∀ z ∈ G, z.1.1.2 ∈ boxFamily I ∧
    ∀ j, ¬((I 0).a j z.1.1.2.2 ≤ z.1.1.2.1 0 ∧ z.1.1.2.1 0 ≤ (I 0).b j z.1.1.2.2)

/-- A point of such a set is in a gap. -/
theorem Avoids.exists_gap {I : ∀ i : Fin (d + 1), IntSimplex (K i) l}
    {G : Set (GraphInf F E (d + 1) l)} (h : Avoids I G) {z : GraphInf F E (d + 1) l}
    (hz : z ∈ G) : ∃ a, Gap (I 0) a (z.1.1.2.1 0) z.1.1.2.2 :=
  Looping.exists_gap ((h z hz).1 0).1 ((h z hz).1 0).2 (h z hz).2

/-- A part of such a set is one. -/
theorem Avoids.mono {I : ∀ i : Fin (d + 1), IntSimplex (K i) l}
    {G G' : Set (GraphInf F E (d + 1) l)} (h : Avoids I G) (hG : G' ⊆ G) : Avoids I G' :=
  fun z hz => h z (hG hz)

/-- A family has no point over an interval of the first direction when its dimension is at most
the number of the other directions. -/
theorem avoids_first (σ : PBordSimplex r n (d + 1) K l) (hnd : n ≤ d) {x : Total r (d + 1) l}
    (hx : x ∈ σ.M) (j : Fin (K 0 + 1)) :
    ¬((σ.I 0).a j x.2.2 ≤ x.2.1 0 ∧ x.2.1 0 ≤ (σ.I 0).b j x.2.2) := by
  rintro ⟨h1, h2⟩
  have h := σ.card_le_of_mem_interval 0 j x hx h1 h2
  have hcard : Fintype.card {i : Fin (d + 1) // 0 ≤ i} = d + 1 :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv fun i : Fin (d + 1) => Fin.zero_le i)).trans
      (Fintype.card_fin _)
  omega

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The graphs of a tuple avoid the first intervals. -/
theorem avoids_tuple {q : ℕ} (p : StableStrTuple F E n (d + 1) q K l) (hnd : n ≤ d) (β : Fin q) :
    Avoids p.1.1 (p.1.2 β) := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  intro z hz
  rw [← hG] at hz
  obtain ⟨x, rfl⟩ := hz
  rw [← hI]
  exact ⟨σ.subset_box _ x.2.1, fun j => avoids_first σ.toPBordSimplex hnd x.2.1 j⟩

end CobordismSingularities.Looping
