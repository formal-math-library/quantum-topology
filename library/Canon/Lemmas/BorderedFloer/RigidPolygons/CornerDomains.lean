/-
Positive domains on the corners of a bordered code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Count
import Canon.Lemmas.BorderedFloer.RigidPolygons.CommonPoints
import Canon.Lemmas.BorderedFloer.RigidPolygons.Parts

/-!
# Corner domains

A positive domain on a diagram is a function on the corners of its code: constant on the circuits,
zero at the marked corners and with the jumps of the two generators at the crossings.  Its index is
read off the bigons and the corners at the generators.  Where the functions of index one are at
most one, small at the points that move and zero at the others, they are the counted polygons: if
one were not linked, it would be idle on a part, and doubling this part would give another one.

## Main definitions

* `BorderedFloer.RigidPolygons.IsCornerDomain`: positive domains on the corners.
* `BorderedFloer.RigidPolygons.cornerIndex`: four times the index.
* `BorderedFloer.RigidPolygons.rigidCorners`: those of index one with given corners at the extra
  point.

## Main results

* `BorderedFloer.RigidPolygons.ncard_rigidCorners`: they are the counted polygons.
-/

open HeegaardFloer BorderedFloer.CodeGluing

namespace BorderedFloer.RigidPolygons

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S R : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)} {N : Fin m × ZMod 4 → ℤ} {J : Finset (ZMod 4)}

/-- A positive domain from `x` to `y`, by its values at the corners. -/
structure IsCornerDomain (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (x y : Finset (Fin m)) (N : Fin m × ZMod 4 → ℤ) : Prop where
  /-- It is not negative. -/
  nonneg : ∀ d, 0 ≤ N d
  /-- It is constant on the circuits. -/
  faceNext : ∀ d, N (faceNext edge d) = N d
  /-- It is zero at the corners of the base point. -/
  marked : ∀ d ∈ P, N d = 0
  /-- It runs from `x` to `y`. -/
  jump : ∀ p, p ≠ p₀ → N (p, 0) - N (p, 1) + N (p, 2) - N (p, 3) =
    (if p ∈ x then 1 else 0) - if p ∈ y then 1 else 0

/-- Four times the index of a domain without chords: the corners of bigons and those at the points
of the two generators. -/
def cornerIndex (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (x y : Finset (Fin m))
    (N : Fin m × ZMod 4 → ℤ) : ℤ :=
  (∑ d with faceNext edge (faceNext edge d) = d, N d) + (∑ p ∈ x, ∑ j, N (p, j)) +
    ∑ p ∈ y, ∑ j, N (p, j)

/-- The domains of index one that meet the extra point in the corners `J`. -/
def rigidCorners (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (J : Finset (ZMod 4)) (x y : Finset (Fin m)) :
    Set (Fin m × ZMod 4 → ℤ) :=
  {N | IsCornerDomain p₀ edge P x y N ∧ (∀ j, N (p₀, j) = if j ∈ J then 1 else 0) ∧
    cornerIndex edge x y N = if J = ∅ then 4 else 2}

/-- The jumps along the lower curve at a crossing, by the corners. -/
theorem jump_add_jump (S : Finset (Fin m × ZMod 4)) (p : Fin m) :
    jump S (p, 0) + jump S (p, 2) = (if (p, 0) ∈ S then 1 else 0) -
      (if (p, 1) ∈ S then 1 else 0) + (if (p, 2) ∈ S then 1 else 0) -
        if (p, 3) ∈ S then 1 else 0 := by
  have e : (0 : ZMod 4) - 1 = 3 ∧ (2 : ZMod 4) - 1 = 1 := by decide
  simp only [jump, e]
  ring

/-- The index of the domain of a union of faces without corners at the common points. -/
theorem cornerIndex_indicator (hx : p₀ ∉ x) (hy : p₀ ∉ y) (hloc : IsLocal p₀ S x y)
    (hcommon : ∀ p, p ∈ x → p ∈ y → cornerCount S p = 0) :
    cornerIndex edge x y (fun d => if d ∈ S then 1 else 0) =
      (turns p₀ S).card + (bigonCorners edge S).card := by
  have hsum : ∀ z : Finset (Fin m), (∑ p ∈ z, ∑ j, if (p, j) ∈ S then (1 : ℤ) else 0) =
      ∑ p, if p ∈ z then (cornerCount S p : ℤ) else 0 := fun z => by
    simp [cornerCount]
  have hone : ∀ p, p ≠ p₀ → (cornerCount S p = 1 ↔ ¬(p ∈ x ↔ p ∈ y)) := fun p hp => by
    have key : ∀ T : Finset (ZMod 4), T.card ≠ 3 → ∀ a b : Prop, ∀ [Decidable a] [Decidable b],
        ((if 0 ∈ T then 1 else 0) - (if 1 ∈ T then 1 else 0) +
          (if (2 : ZMod 4) ∈ T then 1 else 0) - if (3 : ZMod 4) ∈ T then 1 else 0 : ℤ) =
          (if a then 1 else 0) - (if b then 1 else 0) → (T.card = 1 ↔ ¬(a ↔ b)) := by
      intro T hT a b _ _
      by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, if_true, if_false] <;>
        revert T <;> decide
    have hd := hloc.domain p hp
    rw [jump_add_jump] at hd
    exact key (Finset.univ.filter fun j => (p, j) ∈ S) (hloc.three p hp) _ _ (by simpa using hd)
  have hpoint : ∀ p, (if p ∈ x then (cornerCount S p : ℤ) else 0) +
      (if p ∈ y then (cornerCount S p : ℤ) else 0) = if p ∈ turns p₀ S then 1 else 0 := fun p => by
    by_cases hp : p = p₀
    · subst hp
      simp [hx, hy, turns]
    · have h1 := hone p hp
      have h0 := hcommon p
      by_cases hpx : p ∈ x <;> by_cases hpy : p ∈ y <;> simp_all [turns]
  have hbigon : (Finset.univ.filter fun d => faceNext edge (faceNext edge d) = d) ∩ S =
      bigonCorners edge S := by
    ext d
    simp [bigonCorners, and_comm]
  rw [cornerIndex, add_assoc, hsum, hsum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun p _ => hpoint p]
  simp [hbigon, add_comm]

/-- **A counted polygon is a rigid domain.** -/
theorem indicator_mem_rigidCorners (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hS : S ∈ labelledPolygons p₀ edge P J x y) :
    (fun d => if d ∈ S then 1 else 0) ∈ rigidCorners p₀ edge P J x y := by
  obtain ⟨-, hu, hc, rfl⟩ := Finset.mem_filter.1 hS
  obtain ⟨hloc, hdisc, -⟩ := (isCountedPolygon_iff h hu).1 hc
  refine ⟨⟨fun d => by split_ifs <;> simp, fun d => if_congr (hu.1 d) rfl rfl,
    fun d hd => if_neg fun hm => hu.2 d hm hd, fun p hp => ?_⟩, fun j => by simp [pointLabels], ?_⟩
  · rw [← hloc.domain p hp, jump_add_jump]
  · rw [cornerIndex_indicator hx.1 hy.1 hloc fun p => cornerCount_eq_zero h hup hx hy hu hc]
    have he := euler_half h hu hloc hx hy
    have hχ := hdisc.1
    rw [ends] at he
    split_ifs at he ⊢ <;> norm_cast <;> omega

/-- The domain of a union of faces with one corner at each point that moves and none at the others
satisfies the local conditions on a counted polygon. -/
theorem IsCornerDomain.isLocal
    (hd : IsCornerDomain p₀ edge P x y fun d => if d ∈ S then 1 else 0)
    (hcommon : ∀ p, p ∈ x → p ∈ y → cornerCount S p = 0)
    (hmove : ∀ p, ¬(p ∈ x ↔ p ∈ y) → cornerCount S p = 1) : IsLocal p₀ S x y := by
  have hcount : ∀ p, p ≠ p₀ → cornerCount S p ≠ 3 ∧ ∀ j, (p, j) ∈ S → (p, j + 2) ∈ S →
      (p, j + 1) ∈ S ∨ (p, j + 3) ∈ S := fun p hp => by
    have key : ∀ T : Finset (ZMod 4), (T.card = 1 ∨ ((if 0 ∈ T then 1 else 0) -
        (if 1 ∈ T then 1 else 0) + (if (2 : ZMod 4) ∈ T then 1 else 0) -
          if (3 : ZMod 4) ∈ T then 1 else 0 : ℤ) = 0) →
        T.card ≠ 3 ∧ ∀ j ∈ T, j + 2 ∈ T → j + 1 ∈ T ∨ j + 3 ∈ T := by decide
    have := key (Finset.univ.filter fun j => (p, j) ∈ S) (by
      by_cases hxy : p ∈ x ↔ p ∈ y
      · exact Or.inr (by simpa [hxy] using hd.jump p hp)
      · exact Or.inl (hmove p hxy))
    simpa [cornerCount] using this
  refine ⟨fun p hp => (jump_add_jump S p).trans (hd.jump p hp), fun p hp => (hcount p hp).1,
    fun p hp => ?_, fun p j hp => (hcount p hp).2 j⟩
  by_cases hxy : p ∈ x ↔ p ∈ y
  · simp only [Finset.mem_union, hxy, or_self] at hp
    simp [hcommon p (hxy.2 hp) hp]
  · simp [hmove p hxy]

/-- Doubling a part of a rigid domain without corners at the extra point, turns and bigons gives a
rigid domain. -/
theorem add_indicator_mem_rigidCorners (hx : p₀ ∉ x) (hy : p₀ ∉ y)
    (hS : (fun d => if d ∈ S then 1 else 0) ∈ rigidCorners p₀ edge P J x y)
    (hcommon : ∀ p, p ∈ x → p ∈ y → cornerCount S p = 0)
    (hmove : ∀ p, ¬(p ∈ x ↔ p ∈ y) → cornerCount S p = 1) (hR : IsPart edge S R)
    (hJ : pointLabels p₀ R = ∅) (ht : turns p₀ R = ∅) (hb : bigonCorners edge R = ∅) :
    (fun d => (if d ∈ S then 1 else 0) + if d ∈ R then 1 else 0) ∈
      rigidCorners p₀ edge P J x y := by
  obtain ⟨hd, hJS, hidx⟩ := hS
  have hsame : ∀ {p j}, (p, j) ∈ R → ∀ k, (p, k) ∈ R ↔ (p, k) ∈ S := fun hj k =>
    ⟨fun hk => hR.subset hk, hR.mem _ _ _ hj⟩
  have hoff : ∀ p, p ∈ x ∨ p ∈ y → ∀ j, (p, j) ∉ R := fun p hp j hj => by
    by_cases hiff : p ∈ x ↔ p ∈ y
    · exact Finset.notMem_empty j (Finset.card_eq_zero.1 (hcommon p (by tauto) (by tauto)) ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ j, hR.subset hj⟩)
    · refine Finset.notMem_empty p (ht ▸ Finset.mem_filter.2 ⟨Finset.mem_univ p,
        fun e => hp.elim (e ▸ hx) (e ▸ hy), ?_⟩)
      rw [cornerCount, Finset.filter_congr fun k _ => hsame hj k]
      exact hmove p hiff
  have hzero : ∀ z : Finset (Fin m), (∀ p ∈ z, p ∈ x ∨ p ∈ y) →
      (∑ p ∈ z, ∑ j, if (p, j) ∈ R then (1 : ℤ) else 0) = 0 := fun z hz =>
    Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun j _ => if_neg (hoff p (hz p hp) j)
  have hbigon : (∑ d with faceNext edge (faceNext edge d) = d, if d ∈ R then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun d hd => if_neg fun hm => Finset.notMem_empty d
      (hb ▸ Finset.mem_filter.2 ⟨hm, (Finset.mem_filter.1 hd).2⟩)
  refine ⟨⟨fun d => add_nonneg (hd.nonneg d) (by split_ifs <;> simp),
    fun d => congrArg₂ (· + ·) (hd.faceNext d) (if_congr (hR.closed d) rfl rfl),
    fun d hdP => ?_, fun p hp => ?_⟩, fun j => ?_, ?_⟩
  · have hdS : d ∉ S := by simpa using hd.marked d hdP
    simp [hdS, mt (@hR.subset d) hdS]
  · rw [← hd.jump p hp]
    by_cases hp' : ∃ j, (p, j) ∈ R
    · obtain ⟨j, hj⟩ := hp'
      have := hd.jump p hp
      rw [if_neg fun hm => hoff p (Or.inl hm) j hj, if_neg fun hm => hoff p (Or.inr hm) j hj]
        at this
      simp only [hsame hj]
      linarith
    · simp [not_exists.1 hp']
  · have hj : (p₀, j) ∉ R := fun hj => Finset.notMem_empty j
      (hJ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    simpa [hj] using hJS j
  · rw [← hidx]
    simp only [cornerIndex, Finset.sum_add_distrib, hbigon, hzero x fun p => Or.inl,
      hzero y fun p => Or.inr, add_zero]

/-- **A rigid domain is a counted polygon**, where the generators differ and the rigid domains are
at most one, have one corner at each point that moves and none at the others. -/
theorem exists_of_mem_rigidCorners (h : IsLoopCode p₀ edge low P)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hcell : ∀ N ∈ rigidCorners p₀ edge P J x y, x ≠ y ∧ (∀ d, N d ≤ 1) ∧
      (∀ p ∈ x ∩ y, ∀ j, N (p, j) = 0) ∧ ∀ p ∈ x \ y ∪ y \ x, ∑ j, N (p, j) = 1)
    (hN : N ∈ rigidCorners p₀ edge P J x y) :
    ∃ S ∈ labelledPolygons p₀ edge P J x y, (fun d => if d ∈ S then 1 else 0) = N := by
  obtain ⟨hxy, hle, hcommon, hmove⟩ := hcell N hN
  obtain ⟨S, rfl⟩ : ∃ S : Finset (Fin m × ZMod 4), (fun d => if d ∈ S then 1 else 0) = N := by
    refine ⟨Finset.univ.filter fun d => N d = 1, funext fun d => ?_⟩
    have h1 := hle d
    have h0 := hN.1.nonneg d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hite : ∀ a b : Prop, ∀ [Decidable a] [Decidable b],
      (if a then (1 : ℤ) else 0) = (if b then 1 else 0) → (a ↔ b) := fun a b _ _ hab => by
    by_cases ha : a <;> by_cases hb : b <;> simp_all
  obtain rfl : pointLabels p₀ S = J := by
    ext j
    simpa [pointLabels] using hite _ _ (hN.2.1 j)
  have hS : IsFaceUnion edge P S := ⟨fun d => hite _ _ (hN.1.faceNext d),
    fun d hd hP => by simpa [hd] using hN.1.marked d hP⟩
  replace hcommon : ∀ p, p ∈ x → p ∈ y → cornerCount S p = 0 := fun p hpx hpy =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj => by
      simpa [hj] using hcommon p (Finset.mem_inter.2 ⟨hpx, hpy⟩) j)
  replace hmove : ∀ p, ¬(p ∈ x ↔ p ∈ y) → cornerCount S p = 1 := fun p hp => by
    have := hmove p (by simp only [Finset.mem_union, Finset.mem_sdiff]; tauto)
    simp only [Finset.sum_boole] at this
    exact_mod_cast this
  have hloc := hN.1.isLocal hcommon hmove
  have htb : (turns p₀ S).card + (bigonCorners edge S).card =
      if pointLabels p₀ S = ∅ then 4 else 2 := by
    exact_mod_cast (cornerIndex_indicator hx.1 hy.1 hloc hcommon).symm.trans hN.2.2
  have hopp := no_opposite h hS hloc hx hy
  have hlink : IsLinked edge S := by
    by_contra hno
    obtain ⟨R, hR, ⟨r, hr⟩, hJ, ht, hb⟩ := exists_idle_part h hS hloc.three hopp hno htb
    have := (hcell _ (add_indicator_mem_rigidCorners hx.1 hy.1 hN hcommon hmove hR hJ ht hb)).2.1 r
    simp [hr, hR.subset hr] at this
  have ht : (turns p₀ S).Nonempty := Finset.nonempty_iff_ne_empty.2 fun ht =>
    hxy (eq_of_turns_eq_empty hloc ht hx.1 hy.1)
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => ht.ne_empty
    (h0 ▸ turns_empty p₀)
  have he := euler_half h hS hloc hx hy
  rw [ends] at he
  obtain ⟨r, hr⟩ := even_card_bigonCorners h hS
  have hpos := ht.card_pos
  refine ⟨S, Finset.mem_filter.2 ⟨Finset.mem_univ S, hS, (isCountedPolygon_iff h hS).2 ⟨hloc,
    (isEmbeddedDisc_iff h.edge_edge hS.1).2 ⟨?_, hopp, hne, hlink⟩, ?_⟩, rfl⟩, rfl⟩ <;>
    split_ifs at he htb ⊢ <;> omega

/-- **The rigid corner domains are the counted polygons**, where the generators differ and the
domains are at most one, have one corner at each point that moves and none at the others. -/
theorem ncard_rigidCorners (h : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (hcell : ∀ N ∈ rigidCorners p₀ edge P J x y, x ≠ y ∧ (∀ d, N d ≤ 1) ∧
      (∀ p ∈ x ∩ y, ∀ j, N (p, j) = 0) ∧ ∀ p ∈ x \ y ∪ y \ x, ∑ j, N (p, j) = 1) :
    (rigidCorners p₀ edge P J x y).ncard = (labelledPolygons p₀ edge P J x y).card := by
  have hinj : Function.Injective fun (S : Finset (Fin m × ZMod 4)) d =>
      if d ∈ S then (1 : ℤ) else 0 := fun S T hST => Finset.ext fun d => by
    have := congrFun hST d
    by_cases hS : d ∈ S <;> by_cases hT : d ∈ T <;> simp_all
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj]
  refine congrArg Set.ncard (Set.Subset.antisymm
    (fun N hN => exists_of_mem_rigidCorners h hx hy hcell hN) ?_)
  rintro _ ⟨S, hS, rfl⟩
  exact indicator_mem_rigidCorners h hup hx hy hS

end BorderedFloer.RigidPolygons
