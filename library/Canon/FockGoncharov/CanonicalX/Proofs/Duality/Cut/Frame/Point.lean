import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Defs
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Stable.Strict
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.OneLeg

/-!
# The point of a frame

The point of a frame with the main weights `κ` and the ties `s` of the classes is the sum of the
multiples of the classes and of their ties. Its shear along a branch is tied and bounded.

## Main definitions

* `framePoint`: the point of a frame with given main weights and ties.

## Main results

* `isTiedBranch_point`, `abs_shear_point_le`: the shear along a branch.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*}

/-- The second child minus the first at a node, from the values at the head of the edge. -/
def halfDiff (Γ : TrivalentRibbonGraph E) (v : E → ℤ) (d : E × Bool) : ℤ :=
  -endShear Γ v (otherEnd d) / 2

variable [DecidableEq E]

/-- The weighted sum of the classes of the nodes of a branch and of their ties. -/
def Branch.point (κ s : (E → ℤ) → ℤ) : Branch E → E → ℤ
  | .loop _ => 0
  | .band _ _ _ => 0
  | .node p₁ p₂ t₁ t₂ => κ (Branch.node p₁ p₂ t₁ t₂).vec • (Branch.node p₁ p₂ t₁ t₂).vec +
      s (Branch.node p₁ p₂ t₁ t₂).vec • Stable.tie (Branch.node p₁ p₂ t₁ t₂) +
      (t₁.point κ s + t₂.point κ s)

/-- The weighted sum of the classes of the bands and of their ties. -/
def bandsPoint (L : List (E × E)) (κ s : (E → ℤ) → ℤ) : E → ℤ :=
  (L.map fun p => κ (bandClass p.1 p.2) • bandClass p.1 p.2 +
    s (bandClass p.1 p.2) • (Pi.single p.1 1 - Pi.single p.2 1)).sum

/-- The weighted sum of the classes of a frame and of their ties. -/
def framePoint (L : List (E × E)) (T : List (Tree E)) (κ s : (E → ℤ) → ℤ) : E → ℤ :=
  bandsPoint L κ s + (T.map fun c => c.left.point κ s + c.right.point κ s).sum

variable {Γ : TrivalentRibbonGraph E} {L : List (E × E)} {κ s : (E → ℤ) → ℤ} {t : Branch E}
  {d : E × Bool}

/-- The class vanishes at the edges off the bands that are no stems. -/
theorem vec_eq_zero (ht : t.OnBands L) {e : E} (he : IsOffBands L e) (h : e ∉ t.stems) :
    t.vec e = 0 := by
  induction t with
  | loop l => exact ht.elim
  | band a b x =>
    obtain ⟨h0, h1⟩ := he _ ht
    simp [Branch.vec, h0, h1]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.stems, List.mem_cons, List.mem_append, not_or] at h
    simp [Branch.vec, ih₁ ht.2.1 h.2.2.1, ih₂ ht.2.2 h.2.2.2, h.1, h.2.1]

/-- The class is two at every stem. -/
theorem vec_eq_two (ht : t.OnBands L) (hn : t.stems.Nodup) {e : E} (h : e ∈ t.stems) :
    t.vec e = 2 := by
  induction t with
  | loop l => exact ht.elim
  | band a b x => simp [Branch.stems] at h
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    simp only [Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at hn h
    obtain ⟨⟨n12, n11, n1'⟩, ⟨n21, n22⟩, hn₁, hn₂, hdisj⟩ := hn
    have off := fun {t : Branch E} {e : E} (ht : t.OnBands L) (h : e ∈ t.stems) =>
      Branch.OnBands.isOffBands ht h
    rcases h with rfl | rfl | h | h
    · simp [Branch.vec, vec_eq_zero ht.2.1 ht.1.1 n11, vec_eq_zero ht.2.2 ht.1.1 n1', n12]
    · simp [Branch.vec, vec_eq_zero ht.2.1 ht.1.2 n21, vec_eq_zero ht.2.2 ht.1.2 n22,
        Ne.symm n12]
    · have e1 : e ≠ p₁.1 := fun e' => n11 (e' ▸ h)
      have e2 : e ≠ p₂.1 := fun e' => n21 (e' ▸ h)
      simp [Branch.vec, ih₁ ht.2.1 hn₁ h,
        vec_eq_zero ht.2.2 (off ht.2.1 h) (fun h' => hdisj e h e h' rfl), e1, e2]
    · have e1 : e ≠ p₁.1 := fun e' => n1' (e' ▸ h)
      have e2 : e ≠ p₂.1 := fun e' => n22 (e' ▸ h)
      simp [Branch.vec, ih₂ ht.2.2 hn₂ h,
        vec_eq_zero ht.2.1 (off ht.2.2 h) (fun h' => hdisj e h' e h rfl), e1, e2]

/-- The sum over the nodes vanishes at the edges off the bands that are no stems. -/
theorem point_eq_zero (ht : t.OnBands L) {e : E} (he : IsOffBands L e) (h : e ∉ t.stems) :
    t.point κ s e = 0 := by
  induction t with
  | loop l => rfl
  | band a b x => rfl
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    have hv := vec_eq_zero ht he h
    simp only [Branch.stems, List.mem_cons, List.mem_append, not_or] at h
    simp [Branch.point, hv, ih₁ ht.2.1 h.2.2.1, ih₂ ht.2.2 h.2.2.2, Stable.tie,
      h.1, h.2.1]

/-- The sum over the nodes takes one value on the two edges of a band. -/
theorem point_band (hL : IsBands Γ L) (ht : t.OnBands L) {p : E × E} (hp : p ∈ L) :
    t.vec p.1 = t.vec p.2 ∧ t.point κ s p.1 = t.point κ s p.2 := by
  induction t with
  | loop l => exact ht.elim
  | band a b x =>
    refine ⟨?_, rfl⟩
    by_cases h : p = (b.1, a.1)
    · subst h
      have := (hL.2 _ hp).ne
      simp [Branch.vec, this, Ne.symm this]
    · have n : ∀ {x y : E}, (x = p.1 ∨ x = p.2) → (y = a.1 ∨ y = b.1) → x ≠ y :=
        fun hx hy e => h (hL.eq_of_mem hp ht (by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [e]))
      simp [Branch.vec, n (Or.inl rfl) (Or.inl rfl), n (Or.inl rfl) (Or.inr rfl),
        n (Or.inr rfl) (Or.inl rfl), n (Or.inr rfl) (Or.inr rfl)]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨v1, w1⟩ := ih₁ ht.2.1
    obtain ⟨v2, w2⟩ := ih₂ ht.2.2
    obtain ⟨a1, a2⟩ := ht.1.1 p hp
    obtain ⟨b1, b2⟩ := ht.1.2 p hp
    have hv : (Branch.node p₁ p₂ t₁ t₂).vec p.1 = (Branch.node p₁ p₂ t₁ t₂).vec p.2 := by
      simp [Branch.vec, v1, v2, Ne.symm a1, Ne.symm a2, Ne.symm b1, Ne.symm b2]
    refine ⟨hv, ?_⟩
    simp [Branch.point, hv, w1, w2, Stable.tie, Ne.symm a1, Ne.symm a2,
      Ne.symm b1, Ne.symm b2]

/-- The band sum at the edges off the bands. -/
theorem bandsPoint_eq_zero {e : E} (he : IsOffBands L e) : bandsPoint L κ s e = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨h0, h1⟩ := he p List.mem_cons_self
    have h := ih fun q hq => he q (List.mem_cons_of_mem _ hq)
    rw [bandsPoint] at h ⊢
    rw [List.map_cons, List.sum_cons, Pi.add_apply, h]
    simp [bandClass, h0, h1]

/-- The band sum on a band. -/
theorem bandsPoint_band (h : IsBands Γ L) {p : E × E} (hp : p ∈ L) :
    bandsPoint L κ s p.1 = κ (bandClass p.1 p.2) + s (bandClass p.1 p.2) ∧
      bandsPoint L κ s p.2 = κ (bandClass p.1 p.2) - s (bandClass p.1 p.2) := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons a L ih =>
    obtain ⟨hpw, hb⟩ := h
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.1 hp with rfl | hp'
    · have o₁ : IsOffBands L p.1 := fun q hq => ⟨(hpw.1 q hq).1, (hpw.1 q hq).2.1⟩
      have o₂ : IsOffBands L p.2 := fun q hq => ⟨(hpw.1 q hq).2.2.1, (hpw.1 q hq).2.2.2⟩
      have z₁ := bandsPoint_eq_zero (κ := κ) (s := s) o₁
      have z₂ := bandsPoint_eq_zero (κ := κ) (s := s) o₂
      have hne := (hb p List.mem_cons_self).ne
      rw [bandsPoint] at z₁ z₂ ⊢
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, z₁, z₂]
      simp [bandClass, hne, Ne.symm hne, sub_eq_add_neg]
    · obtain ⟨n1, n2, n3, n4⟩ := hpw.1 p hp'
      obtain ⟨e1, e2⟩ := ih ⟨hpw.2, fun q hq => hb q (List.mem_cons_of_mem _ hq)⟩ hp'
      rw [bandsPoint] at e1 e2 ⊢
      simp only [List.map_cons, List.sum_cons, Pi.add_apply, e1, e2]
      simp [bandClass, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4]

/-- The trees of a frame apart from one contribute nothing at an edge of that one. -/
theorem sum_trees_apply (T : List (Tree E))
    (hT : ∀ c ∈ T, c.left.OnBands L ∧ c.right.OnBands L) (hn : (T.flatMap Tree.edges).Nodup)
    {c : Tree E} (hc : c ∈ T) {e : E} (he : e ∈ c.edges) (hoff : IsOffBands L e) :
    (T.map fun c => c.left.point κ s + c.right.point κ s).sum e =
      c.left.point κ s e + c.right.point κ s e := by
  induction T with
  | nil => exact absurd hc List.not_mem_nil
  | cons a T ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    have zero : ∀ b ∈ a :: T, e ∉ b.edges → b.left.point κ s e = 0 ∧ b.right.point κ s e = 0 :=
      fun b hb hne => by
        simp only [Tree.edges, List.mem_cons, List.mem_append, not_or] at hne
        exact ⟨point_eq_zero (hT b hb).1 hoff hne.2.1, point_eq_zero (hT b hb).2 hoff hne.2.2⟩
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    by_cases h : e ∈ a.edges
    · have hrest : ∀ b ∈ T, e ∉ b.edges := fun b hb hbe =>
        hn.2.2 e h e (List.mem_flatMap.2 ⟨b, hb, hbe⟩) rfl
      have hsum : (T.map fun c => c.left.point κ s + c.right.point κ s).sum e = 0 := by
        rw [Pi.list_sum_apply, List.map_map]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        obtain ⟨z1, z2⟩ := zero b (List.mem_cons_of_mem _ hb) (hrest b hb)
        simp [z1, z2]
      rcases List.mem_cons.1 hc with rfl | hc'
      · rw [hsum, add_zero]
      · exact absurd he (hrest c hc')
    · obtain ⟨z1, z2⟩ := zero a List.mem_cons_self h
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact absurd he h
      · rw [ih (fun b hb => hT b (List.mem_cons_of_mem _ hb)) hn.2.1 hc', z1, z2]
        ring

/-- The trees of a frame take one value on the two edges of a band. -/
theorem sum_trees_band (hL : IsBands Γ L) {p : E × E} (hp : p ∈ L) (T : List (Tree E))
    (hT : ∀ c ∈ T, c.left.OnBands L ∧ c.right.OnBands L) :
    (T.map fun c => c.left.point κ s + c.right.point κ s).sum p.1 =
      (T.map fun c => c.left.point κ s + c.right.point κ s).sum p.2 := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply,
      (point_band hL (hT a List.mem_cons_self).1 hp).2,
      (point_band hL (hT a List.mem_cons_self).2 hp).2,
      ih fun b hb => hT b (List.mem_cons_of_mem _ hb)]

variable [Fintype E]

/-- The weight of the class of a branch is its value. -/
theorem Branch.pairing_vec (t : Branch E) (m : E → ℤ) : pairing t.vec m = value m t := by
  induction t with
  | loop l =>
    rw [pairing_comm, Branch.vec, pairing_single, value, mul_one]
  | band a b x =>
    rw [pairing_comm, Branch.vec, pairing_add_right, pairing_single, pairing_single, value]
    ring
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    rw [Branch.vec, pairing_add_left, pairing_add_left, ih₁, ih₂, pairing_comm, two_nsmul,
      pairing_add_right, pairing_add_right, pairing_single, pairing_single, value]
    ring

section Branches

variable {m v : E → ℤ} {K R N B : ℤ}

omit [Fintype E] in
/-- A point that agrees on the stems with the sum over the nodes up to `2 * A` is tied on the
branch. -/
theorem isTiedBranch_point (ht : t.Hangs Γ d) (hOn : t.OnBands L) (hn : t.stems.Nodup) {A : ℤ}
    (hv : ∀ e ∈ t.stems, v e = t.point κ s e + 2 * A) (hd : |v d.1 - 2 * A| ≤ B)
    (hband : ∀ p ∈ L, v p.1 - v p.2 = 2 * s (bandClass p.1 p.2))
    (htie : ∀ q ∈ t.parts d, Tied K R (value m q.2) (s q.2.vec) ∧ |s q.2.vec| ≤ B)
    (hnode : ∀ q ∈ t.parts d, ∀ p₁ p₂ t₁ t₂, q.2 = Branch.node p₁ p₂ t₁ t₂ →
      0 ≤ m p₁.1 ∧ m p₂.1 + value m t₂ ≤ 0 ∧ 0 ≤ value m q.2 ∧
        value m t₁ + value m t₂ + m p₁.1 - m p₂.1 + 2 ≤ N ∧
          100 * K * N + B ≤ 2 * κ q.2.vec)
    (hK : 60 * R * N ≤ K) :
    IsTiedBranch L m (shear Γ v) (halfDiff Γ v) K R N t d ∧
      halfDiff Γ v d = s t.vec ∧ endShear Γ v (otherEnd d) = -2 * s t.vec := by
  induction t generalizing d A with
  | loop l => exact hOn.elim
  | band a b x =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht
    have r1 : Γ.rot x = otherEnd a := by rw [← e5, ← e4, Γ.rot_rot_rot]
    have hvec : bandClass b.1 a.1 = (Branch.band a b x).vec := add_comm _ _
    have hs := hvec ▸ hband _ hOn
    have hend : endShear Γ v (otherEnd d) = -2 * s (Branch.band a b x).vec := by
      rw [endShear, e1, e2]
      linarith
    have hh : halfDiff Γ v d = s (Branch.band a b x).vec := by
      rw [halfDiff, hend]
      omega
    refine ⟨⟨hOn, ?_, ?_⟩, hh, hend⟩
    · rw [hh, shear_fst, shear_fst, e2, e3, e4, e5, e1, r1]
      simp only [show (otherEnd a).1 = a.1 from rfl, show (otherEnd b).1 = b.1 from rfl,
        show (otherEnd d).1 = d.1 from rfl]
      linarith
    · rw [hh]
      exact (htie (d, .band a b x) (by simp [Branch.parts])).1
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨e1, e2, e3⟩, g1, g2⟩ := ht
    obtain ⟨⟨o1, o2⟩, on1, on2⟩ := hOn
    set q : Branch E := .node p₁ p₂ t₁ t₂ with hq
    have hmem : (d, q) ∈ q.parts d := by simp [hq, Branch.parts]
    obtain ⟨hY, hX, hval, hN, hM⟩ := hnode _ hmem p₁ p₂ t₁ t₂ rfl
    obtain ⟨hT, hsB⟩ := htie _ hmem
    have hn' := hn
    simp only [hq, Branch.stems, List.nodup_cons, List.mem_cons, List.mem_append, not_or,
      List.nodup_append] at hn'
    obtain ⟨⟨n12, n11, n1'⟩, ⟨n21, n22⟩, hn₁, hn₂, hdisj⟩ := hn'
    have hp1 : p₁.1 ∈ q.stems := by simp [hq, Branch.stems]
    have hp2 : p₂.1 ∈ q.stems := by simp [hq, Branch.stems]
    have hOn' : q.OnBands L := ⟨⟨o1, o2⟩, on1, on2⟩
    have v1 : v p₁.1 = 2 * (A + κ q.vec) - s q.vec := by
      rw [hv _ hp1, hq, Branch.point, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        point_eq_zero on1 o1 n11, point_eq_zero on2 o1 n1']
      simp [← hq, vec_eq_two hOn' hn hp1, Stable.tie, n12]
      simp [hq]
      ring
    have v2 : v p₂.1 = 2 * (A + κ q.vec) + s q.vec := by
      rw [hv _ hp2, hq, Branch.point, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        point_eq_zero on1 o2 n21, point_eq_zero on2 o2 n22]
      simp [← hq, vec_eq_two hOn' hn hp2]
      simp [hq, Stable.tie, Ne.symm n12]
      ring
    have inv : ∀ {u : Branch E}, u = t₁ ∨ u = t₂ → ∀ e ∈ u.stems,
        v e = u.point κ s e + 2 * (A + κ q.vec) := by
      intro u hu e he
      have heq : e ∈ q.stems := by
        rcases hu with rfl | rfl <;> simp [hq, Branch.stems, he]
      have hoff : IsOffBands L e := Branch.OnBands.isOffBands hOn' heq
      have hne : e ≠ p₁.1 ∧ e ≠ p₂.1 := by
        rcases hu with rfl | rfl
        · exact ⟨fun e' => n11 (e' ▸ he), fun e' => n21 (e' ▸ he)⟩
        · exact ⟨fun e' => n1' (e' ▸ he), fun e' => n22 (e' ▸ he)⟩
      have hsum : t₁.point κ s e + t₂.point κ s e = u.point κ s e := by
        rcases hu with rfl | rfl
        · rw [point_eq_zero on2 hoff fun h => hdisj e he e h rfl, add_zero]
        · rw [point_eq_zero on1 hoff fun h => hdisj e h e he rfl, zero_add]
      rw [hv e heq, hq, Branch.point, Pi.add_apply, Pi.add_apply, Pi.add_apply, hsum]
      simp [← hq, vec_eq_two hOn' hn heq]
      simp [hq, Stable.tie, hne.1, hne.2]
      ring
    obtain ⟨P1, s1, x1⟩ := ih₁ g1 on1 hn₁ (inv (Or.inl rfl))
      (by rw [v1]; simpa using hsB)
      (fun x hx => htie x (by simp [hq, Branch.parts, hx]))
      (fun x hx => hnode x (by simp [hq, Branch.parts, hx]))
    obtain ⟨P2, s2, x2⟩ := ih₂ g2 on2 hn₂ (inv (Or.inr rfl))
      (by rw [v2]; simpa using hsB)
      (fun x hx => htie x (by simp [hq, Branch.parts, hx]))
      (fun x hx => hnode x (by simp [hq, Branch.parts, hx]))
    have hend : endShear Γ v (otherEnd d) = -2 * s q.vec := by
      rw [endShear, e1, e2, v1, v2]
      ring
    have hh : halfDiff Γ v d = s q.vec := by
      rw [halfDiff, hend]
      omega
    refine ⟨⟨⟨o1, o2⟩, ⟨2 * κ q.vec + 2 * A - v d.1, ⟨hY, hX, hval, by linarith, hK, ?_, ?_⟩,
      ?_, ?_⟩, P1, P2⟩, hh, hend⟩
    · have := abs_le.1 hd
      linarith
    · rw [hh]
      exact hT
    · rw [shear_fst, hh, s1]
      rw [endShear] at x1
      simp only [e2, e3, show (otherEnd d).1 = d.1 from rfl, v2]
      linarith
    · rw [shear_fst, hh, s2]
      rw [endShear] at x2
      simp only [e3, e1, show (otherEnd d).1 = d.1 from rfl, v1]
      linarith

/-- The shear of the node sum at the edges of a band is bounded by the ties. -/
theorem abs_shear_point_le (ht : t.Hangs Γ d) (hd : IsOffBands L d.1)
    (hOn : t.OnBands L) (hB : ∀ q ∈ t.parts d, |s q.2.vec| ≤ B) {e : E}
    (he : ¬ IsOffBands L e) :
    |shear Γ (t.point κ s) e| ≤ 2 * B * (t.parts d).length := by
  induction t generalizing d with
  | loop l => exact hOn.elim
  | band a b x =>
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (d, .band a b x) (by simp [Branch.parts]))
    rw [Branch.point, shear_zero, Pi.zero_apply, abs_zero]
    positivity
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨o1, o2⟩, on1, on2⟩ := hOn
    have h1 := shear_vec ht
    have h2 := shear_tie_node ht
    obtain ⟨-, g1, g2⟩ := ht
    have i1 := ih₁ g1 o1 on1 fun x hx => hB x (by simp [Branch.parts, hx])
    have i2 := ih₂ g2 o2 on2 fun x hx => hB x (by simp [Branch.parts, hx])
    have hs := hB (d, .node p₁ p₂ t₁ t₂) (by simp [Branch.parts])
    have n : ∀ {f : E}, IsOffBands L f → e ≠ f := fun hf e' => he (e' ▸ hf)
    have tb : ∀ {u : Branch E}, u.OnBands L → |Stable.tie u e| ≤ 1 := by
      intro u hu
      cases u with
      | loop l => exact hu.elim
      | band a b x =>
        simp only [Stable.tie, Pi.sub_apply, Pi.single_apply]
        split_ifs <;> norm_num
      | node q₁ q₂ u₁ u₂ => simp [Stable.tie, n hu.1.1, n hu.1.2]
    set S := s (Branch.node p₁ p₂ t₁ t₂).vec with hSdef
    have t0 : Stable.tie (Branch.node p₁ p₂ t₁ t₂) e = 0 := by
      simp [Stable.tie, n o1, n o2]
    have e0 : shear Γ ((Branch.node p₁ p₂ t₁ t₂).point κ s) e =
        S * (Stable.tie t₂ e - Stable.tie t₁ e) +
          (shear Γ (t₁.point κ s) e + shear Γ (t₂.point κ s) e) := by
      rw [Branch.point, shear_add, shear_add, shear_add, shear_smul, shear_smul, h1, h2, ← hSdef]
      simp [t0, n hd, n o1, n o2]
    have hS : |S * (Stable.tie t₂ e - Stable.tie t₁ e)| ≤ B * 2 := by
      rw [abs_mul]
      have hdiff := (abs_sub (Stable.tie t₂ e) (Stable.tie t₁ e)).trans
        (add_le_add (tb on2) (tb on1))
      exact mul_le_mul hs (by linarith) (abs_nonneg _) ((abs_nonneg _).trans hs)
    rw [e0, Branch.parts, List.length_cons, List.length_append]
    push_cast
    calc _ ≤ |S * (Stable.tie t₂ e - Stable.tie t₁ e)| +
          (|shear Γ (t₁.point κ s) e| + |shear Γ (t₂.point κ s) e|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ _ := by linarith

end Branches

end ConjectureProofs.FGDuality.Cut
