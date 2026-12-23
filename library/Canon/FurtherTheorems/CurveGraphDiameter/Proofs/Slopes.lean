/-
Graphs on the curve classes of a surface whose edges are given by intersection numbers.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.Farey

/-!
# Graphs of curves with few common points

On the torus, the once-punctured torus and the sphere with four punctures two curves that are not
isotopic meet.  Here the curves have slopes, and the intersection numbers grow with the determinants
of the slopes.  The three properties that the graph of the curves with the fewest common points
needs are invariant under homeomorphisms.

## Main definitions

* `FurtherTheorems.CurveGraphDiameter.JoinsClasses S k`: intersections of number `k` join the classes.
* `FurtherTheorems.CurveGraphDiameter.HasSlopes S k`: `k` times the determinant bounds the
  intersection number.
* `FurtherTheorems.CurveGraphDiameter.MeetAtLeast S k`: different classes meet in `k` points.

## Main results

* `FurtherTheorems.CurveGraphDiameter.HasSlopes.exists_lt_dist`: the diameter is infinite.
-/

open Surface

namespace FurtherTheorems.CurveGraphDiameter

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {k : ℕ}

/-- A graph on the curve classes of `S` is connected when all different classes with members of
intersection number `k` are neighbours. -/
def JoinsClasses (S : Type*) [TopologicalSpace S] (k : ℕ) : Prop :=
  ∀ G : SimpleGraph (EssentialCurveClass S), (∀ a b, a ≠ b → ∀ C ∈ a, ∀ D ∈ b,
    geometricIntersection C D = k → G.Adj a b) → G.Connected

/-- The curve classes of `S` have slopes, among them all coprime pairs, such that the members of two
classes meet at least in `k` times as many points as the determinant of their slopes says. -/
def HasSlopes (S : Type*) [TopologicalSpace S] (k : ℕ) : Prop :=
  ∃ R : EssentialCurveClass S → ℤ × ℤ → Prop, (∀ a, ∃ v, v ≠ 0 ∧ R a v) ∧
    (∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → ∃ a, R a v) ∧ (∀ a v w, R a v → R a w → det v w = 0) ∧
      ∀ a b v w, R a v → R b w → ∀ C ∈ a, ∀ D ∈ b,
        ((k * (det v w).natAbs : ℕ) : ℕ∞) ≤ geometricIntersection C D

/-- The members of different curve classes of `S` have at least `k` common points. -/
def MeetAtLeast (S : Type*) [TopologicalSpace S] (k : ℕ) : Prop :=
  ∀ a b : EssentialCurveClass S, a ≠ b → ∀ C ∈ a, ∀ D ∈ b, (k : ℕ∞) ≤ (C ∩ D).encard

/-- The curve classes of homeomorphic surfaces correspond to each other. -/
def classEquiv (e : S ≃ₜ T) : EssentialCurveClass S ≃ EssentialCurveClass T :=
  (curveGraphCongr e).toEquiv

/-- The image of a member is a member of the corresponding class. -/
theorem mem_classEquiv (e : S ≃ₜ T) {a : EssentialCurveClass S} {C : Set S} (hC : C ∈ a) :
    e '' C ∈ classEquiv e a :=
  EssentialCurveClass.mem_congrFun e hC

/-- The first property passes to homeomorphic surfaces. -/
theorem JoinsClasses.congr (h : JoinsClasses S k) (e : S ≃ₜ T) : JoinsClasses T k := fun G hG =>
  (SimpleGraph.Iso.comap (classEquiv e) G).connected_iff.1 (h _ fun _ _ hab C hC D hD hCD =>
    hG _ _ ((classEquiv e).injective.ne hab) _ (mem_classEquiv e hC) _ (mem_classEquiv e hD)
      ((geometricIntersection_image e C D).trans hCD))

/-- The second property passes to homeomorphic surfaces. -/
theorem HasSlopes.congr (h : HasSlopes S k) (e : S ≃ₜ T) : HasSlopes T k := by
  obtain ⟨R, hex, hsurj, hself, hle⟩ := h
  refine ⟨fun b => R (classEquiv e.symm b), fun b => hex _, fun v hv => ?_, fun b => hself _,
    fun a b v w ha hb C hC D hD => ?_⟩
  · obtain ⟨a, ha⟩ := hsurj v hv
    exact ⟨(classEquiv e.symm).symm a, by simpa using ha⟩
  · have h := hle _ _ v w ha hb _ (mem_classEquiv e.symm hC) _ (mem_classEquiv e.symm hD)
    rwa [geometricIntersection_image] at h

/-- The third property passes to homeomorphic surfaces. -/
theorem MeetAtLeast.congr (h : MeetAtLeast S k) (e : S ≃ₜ T) : MeetAtLeast T k :=
  fun a b hab C hC D hD => by
    have := h _ _ ((classEquiv e.symm).injective.ne hab) _ (mem_classEquiv e.symm hC) _
      (mem_classEquiv e.symm hD)
    rwa [← Set.image_inter e.symm.injective, e.symm.injective.encard_image] at this

/-- A connected graph on classes with slopes has infinite diameter when the members of neighbours
have intersection numbers at most `k`. -/
theorem HasSlopes.exists_lt_dist (h : HasSlopes S k) (hk : k ≠ 0)
    {G : SimpleGraph (EssentialCurveClass S)} (hG : G.Connected)
    (hle : ∀ a b, G.Adj a b → ∃ C ∈ a, ∃ D ∈ b, geometricIntersection C D ≤ k) (N : ℕ) :
    ∃ a b, N < G.dist a b := by
  obtain ⟨R, hex, hsurj, hself, hdet⟩ := h
  refine exists_lt_dist_of_slopes hG hex hsurj (fun a b v w hab ha hb => ?_) N
  rcases hab with rfl | hab
  · simp [hself a v w ha hb]
  · obtain ⟨C, hC, D, hD, h⟩ := hle a b hab
    have h1 := (hdet a b v w ha hb C hC D hD).trans h
    rw [Nat.cast_le, mul_le_iff_le_one_right (Nat.pos_of_ne_zero hk)] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1

/-- When intersections of number `m` join all classes, `m` is at least `k`. -/
theorem HasSlopes.le_of_forall_reflTransGen (h : HasSlopes S k) {m : ℕ∞}
    (hm : ∀ a b : EssentialCurveClass S, Relation.ReflTransGen
      (fun a b => ∃ C ∈ a, ∃ D ∈ b, geometricIntersection C D = m) a b) : k ≤ m := by
  obtain ⟨R, hex, hsurj, hself, hle⟩ := h
  by_contra hmk
  have key : ∀ {a b}, Relation.ReflTransGen
      (fun a b => ∃ C ∈ a, ∃ D ∈ b, geometricIntersection C D = m) a b →
        ∀ v w, R a v → R b w → det v w = 0 := fun {a b} hab => by
    induction hab with
    | refl => exact hself a
    | @tail c b _ hcb ih =>
      intro v w ha hb
      obtain ⟨z, hz, hc⟩ := hex c
      obtain ⟨C, hC, D, hD, rfl⟩ := hcb
      have h1 := ih v z ha hc
      have h2 : det z w = 0 := by
        by_contra h0
        refine hmk (le_trans ?_ (hle c b z w hc hb C hC D hD))
        exact_mod_cast Nat.le_mul_of_pos_right k (Int.natAbs_pos.2 h0)
      simp only [det_eq] at h1 h2 ⊢
      by_cases hz1 : z.1 = 0
      · have hz2 : z.2 ≠ 0 := fun hz2 => hz (Prod.ext hz1 hz2)
        exact (mul_eq_zero.1 (by linear_combination v.2 * h2 + w.2 * h1 :
          z.2 * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_left hz2
      · exact (mul_eq_zero.1 (by linear_combination v.1 * h2 + w.1 * h1 :
          z.1 * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_left hz1
  obtain ⟨a, ha⟩ := hsurj (1, 0) isCoprime_one_left
  obtain ⟨b, hb⟩ := hsurj (0, 1) isCoprime_one_right
  simpa [det_eq] using key (hm a b) _ _ ha hb

/-- The properties hold when the slopes are coprime pairs up to sign that determine the classes, and
slopes of determinant one belong to curves which meet once. -/
theorem properties_of_slopes {R : EssentialCurveClass S → ℤ × ℤ → Prop}
    (hex : ∀ a, ∃ v, R a v) (hcop : ∀ a v, R a v → IsCoprime v.1 v.2)
    (hsurj : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 → ∃ a, R a v) (hneg : ∀ a v, R a v → R a (-v))
    (heq : ∀ a b v, R a v → R b v → a = b) (hself : ∀ a v w, R a v → R a w → det v w = 0)
    (hle : ∀ a b v w, R a v → R b w → ∀ C ∈ a, ∀ D ∈ b,
      ((det v w).natAbs : ℕ∞) ≤ geometricIntersection C D)
    (hone : ∀ a b v w, R a v → R b w → det v w = 1 →
      ∃ C ∈ a, ∃ D ∈ b, geometricIntersection C D ≤ 1) :
    JoinsClasses S 1 ∧ HasSlopes S 1 ∧ MeetAtLeast S 1 := by
  refine ⟨fun G hG => connected_of_slopes (fun a => (hex a).imp fun v ha => ⟨hcop a v ha, ha⟩)
    hsurj hneg heq fun a b v w ha hb hvw => ?_, ⟨R, fun a => ?_, hsurj, hself,
      fun a b v w ha hb C hC D hD => ?_⟩, fun a b hab C hC D hD => ?_⟩
  · obtain ⟨C, hC, D, hD, h⟩ := hone a b v w ha hb hvw
    refine hG a b ?_ C hC D hD (h.antisymm ?_)
    · rintro rfl
      simp [hself a v w ha hb] at hvw
    · simpa [hvw] using hle a b v w ha hb C hC D hD
  · obtain ⟨v, ha⟩ := hex a
    exact ⟨v, fun h => not_isCoprime_zero_zero (h ▸ hcop a v ha), ha⟩
  · simpa using hle a b v w ha hb C hC D hD
  · obtain ⟨v, ha⟩ := hex a
    obtain ⟨w, hb⟩ := hex b
    have h0 : det v w ≠ 0 := fun h0 => by
      rcases eq_or_eq_neg_of_det_eq_zero (hcop a v ha) (hcop b w hb) h0 with rfl | rfl
      · exact hab (heq a b w ha hb)
      · exact hab (heq a b _ (hneg a v ha) hb)
    refine le_trans ?_ ((hle a b v w ha hb C hC D hD).trans
      (geometricIntersection_le_encard_inter_self C D))
    exact_mod_cast Int.natAbs_pos.2 h0

end FurtherTheorems.CurveGraphDiameter
