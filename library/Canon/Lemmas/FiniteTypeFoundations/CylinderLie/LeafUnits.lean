/-
Leaves split until each goes round at most one strand.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafReadOff

/-!
# Leaves split into units

`2 * h` bands, joined in consecutive pairs, are followed by the legs of leaves. Modulo slides and
commutators the twists of the legs are products of letters: a leaf round a pair of bands, round
another leaf, or round itself, with a sign. By splitting, each end of a letter gets a leaf of its
own.

## Main definitions

* `FiniteTypeFoundations.PureBraid.slideClass`: a braid modulo slides and commutators.
* `FiniteTypeFoundations.PureBraid.unitsBraid`: twists of bands followed by letters.

## Main results

* `FiniteTypeFoundations.PureBraid.exists_moves_units`.
-/

open Braid Braid.PureBraidGroup

noncomputable section

namespace FiniteTypeFoundations.PureBraid

variable {ℓ h n : ℕ} {pairs : Set (ℕ × ℕ)}

/-- The pairs of consecutive bands. -/
def consecutivePairs (h : ℕ) : Set (ℕ × ℕ) := {p | ∃ i < h, p = (2 * i, 2 * i + 1)}

/-- The braids which a slide inserts. -/
def slideBraids (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) (N : ℕ) : Set ↥(PureBraidGroup N) :=
  {z | ∃ u v w : Fin N, IsSlidePair ℓ pairs u v ∧ w ≠ u ∧ w ≠ v ∧
    (ℓ ≤ w.val ∨ (ℓ ≤ u.val ∧ ℓ ≤ v.val)) ∧ z = pureA u w * pureA v w}

/-- The classes of slides in the abelianisation. -/
def slideClasses (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) (N : ℕ) :
    Subgroup (Abelianization ↥(PureBraidGroup N)) :=
  (Subgroup.closure (slideBraids ℓ pairs N)).map Abelianization.of

/-- A braid modulo slides and commutators. -/
def slideClass (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) {N : ℕ} :
    ↥(PureBraidGroup N) →* Abelianization ↥(PureBraidGroup N) ⧸ slideClasses ℓ pairs N :=
  (QuotientGroup.mk' _).comp Abelianization.of

/-- A slide has trivial class. -/
theorem slideClass_slide {N : ℕ} {u v w : Fin N} (huv : IsSlidePair ℓ pairs u v) (hu : w ≠ u)
    (hv : w ≠ v) (hleg : ℓ ≤ w.val ∨ (ℓ ≤ u.val ∧ ℓ ≤ v.val)) :
    slideClass ℓ pairs (pureA v w) = (slideClass ℓ pairs (pureA u w))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, mul_comm, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem _
    (Subgroup.subset_closure ⟨u, v, w, huv, hu, hv, hleg, rfl⟩))

/-- A strand has no twist with itself. -/
theorem pureA_self {N : ℕ} (a : Fin N) : pureA a a = 1 := Subtype.ext (by simp [pureA])

/-- Twists are symmetric in their strands. -/
theorem pureA_symm {N : ℕ} (a b : Fin N) : pureA a b = pureA b a := Subtype.ext (A_symm a b)

/-- **Equal classes are joined by moves**, if the images after forgetting the legs agree. -/
theorem LeafMoves.of_slideClass {x y : ↥(PureBraidGroup (ℓ + 2 * n))} (t : Fin n → ℤ)
    (hr : ∀ r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n)),
      (∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
        (z : BraidGroup (ℓ + 2 * n)) = A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) → r x = r y)
    (he : slideClass ℓ pairs x = slideClass ℓ pairs y) :
    LeafMoves ℓ pairs x t y t (MonoidHom.id _) id := by
  have hS : (Abelianization.of x)⁻¹ * Abelianization.of y ∈ slideClasses ℓ pairs _ :=
    QuotientGroup.eq.1 he
  obtain ⟨m, hm, em⟩ := hS
  have hker : ∀ r : ↥(PureBraidGroup (ℓ + 2 * n)) →* ↥(PureBraidGroup (ℓ + 2 * n)),
      (∀ a b : Fin (ℓ + 2 * n), ∀ z : ↥(PureBraidGroup (ℓ + 2 * n)),
        (z : BraidGroup (ℓ + 2 * n)) = A a b →
        r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z) →
      Subgroup.closure (slideBraids ℓ pairs (ℓ + 2 * n)) ≤ r.ker := by
    intro r hr
    rw [Subgroup.closure_le]
    rintro _ ⟨u, v, w, -, -, -, hw, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, hr u w _ rfl, hr v w _ rfl,
      if_pos (hw.symm.imp And.left id), if_pos (hw.symm.imp And.right id), one_mul]
  have hmove : ∀ z ∈ Subgroup.closure (slideBraids ℓ pairs (ℓ + 2 * n)),
      ∀ y : ↥(PureBraidGroup (ℓ + 2 * n)),
        LeafMoves ℓ pairs y t (y * z) t (MonoidHom.id _) id := by
    intro z hz
    induction hz using Subgroup.closure_induction'' with
    | mem z hz =>
      obtain ⟨u, v, w, huv, hu, hv, hw, rfl⟩ := hz
      intro y
      simpa using LeafMoves.slide (x := y) (t := t) u v w 1 huv hu hv hw
    | inv_mem z hz =>
      obtain ⟨u, v, w, huv, hu, hv, hw, rfl⟩ := hz
      intro y
      simpa using LeafMoves.slide (x := y) (t := t) u v w (-1) huv hu hv hw
    | one => exact fun y => .same ⟨by simp, fun _ _ => by simp⟩
    | mul a b _ _ iha ihb =>
      intro y
      simpa [mul_assoc] using (iha y).trans (ihb (y * a))
  refine (hmove m hm x).trans (.same ⟨?_, fun r hr' => ?_⟩)
  · have hlow : (x * m)⁻¹ * y ∈ Abelianization.of.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, em]
      group
    rw [Abelianization.ker_of] at hlow
    simpa [pureLCS, commutator_def] using hlow
  · rw [map_mul, MonoidHom.mem_ker.1 (hker r hr' hm), mul_one, hr r hr']

/-- A letter: a leaf round a pair of bands or round a leaf, with a sign. -/
abbrev LeafLetter (h n : ℕ) := Fin n × (Fin h ⊕ Fin n) × Bool

/-- The leaves at the ends of a letter. -/
def letterEnds (z : LeafLetter h n) : List (Fin n) :=
  z.1 :: z.2.1.elim (fun _ => []) fun b => [b]

/-- The leaves of a letter, renamed. -/
def mapLetter {n' : ℕ} (σ : Fin n → Fin n') (z : LeafLetter h n) : LeafLetter h n' :=
  (σ z.1, z.2.1.map id σ, z.2.2)

/-- The left leg of a leaf among bands and legs. -/
def leftLeg (h : ℕ) (a : Fin n) : Fin (2 * h + 2 * n) := ⟨2 * h + 2 * a.val, by omega⟩

/-- The right leg of a leaf among bands and legs. -/
def rightLeg (h : ℕ) (a : Fin n) : Fin (2 * h + 2 * n) := ⟨2 * h + 2 * a.val + 1, by omega⟩

/-- The strand round which the left leg of the first leaf of a letter goes. -/
def letterStrand (z : LeafLetter h n) : Fin (2 * h + 2 * n) :=
  z.2.1.elim (fun P => ⟨2 * P.val, by omega⟩) fun b =>
    if b = z.1 then rightLeg h z.1 else leftLeg h b

/-- The twist of a letter. -/
def letterTwist (z : LeafLetter h n) : Fin (2 * h + 2 * n) × Fin (2 * h + 2 * n) × Bool :=
  (leftLeg h z.1, letterStrand z, z.2.2)

/-- Twists of bands, among bands and legs. -/
def bandTwists (n : ℕ) (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) :
    List (Fin (2 * h + 2 * n) × Fin (2 * h + 2 * n) × Bool) :=
  B.map fun z => (z.1.castAdd _, z.2.1.castAdd _, z.2.2)

/-- The braid of twists of bands followed by letters. -/
def unitsBraid (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) (L : List (LeafLetter h n)) :
    ↥(PureBraidGroup (2 * h + 2 * n)) :=
  twists (bandTwists n B ++ L.map letterTwist)

/-- The class of one twist. -/
def twistClass (ℓ : ℕ) (pairs : Set (ℕ × ℕ)) {N : ℕ} (z : Fin N × Fin N × Bool) :
    Abelianization ↥(PureBraidGroup N) ⧸ slideClasses ℓ pairs N :=
  if z.2.2 then slideClass ℓ pairs (pureA z.1 z.2.1)
  else (slideClass ℓ pairs (pureA z.1 z.2.1))⁻¹

/-- The class of twists is the product of their classes. -/
theorem slideClass_twists {N : ℕ} (l : List (Fin N × Fin N × Bool)) :
    slideClass ℓ pairs (twists l) = (l.map (twistClass ℓ pairs)).prod := by
  rw [twists, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_apply, twistClass]
  split_ifs <;> simp

/-- Twists of strands one of which is a leg die when the legs are forgotten. -/
theorem forget_twists_eq_one {N : ℕ} {r : ↥(PureBraidGroup N) →* ↥(PureBraidGroup N)}
    (hr : ∀ a b : Fin N, ∀ z : ↥(PureBraidGroup N), (z : BraidGroup N) = A a b →
      r z = if ℓ ≤ a.val ∨ ℓ ≤ b.val then 1 else z)
    {l : List (Fin N × Fin N × Bool)} (hl : ∀ z ∈ l, ℓ ≤ z.1.val ∨ ℓ ≤ z.2.1.val) :
    r (twists l) = 1 := by
  rw [twists, map_list_prod, List.map_map]
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
  have e : r (pureA z.1 z.2.1) = 1 := by rw [hr _ _ _ rfl, if_pos (hl z hz)]
  simp [apply_ite, e]

/-- The twist of a letter has a leg. -/
theorem le_letterTwist (z : LeafLetter h n) : 2 * h ≤ (letterTwist z).1.val := by
  simp [letterTwist, leftLeg]

/-- Twists with legs of one class after given twists of bands are joined by moves. -/
theorem LeafMoves.of_twistClass (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) (t : Fin n → ℤ)
    {l l' : List (Fin (2 * h + 2 * n) × Fin (2 * h + 2 * n) × Bool)}
    (hl : ∀ z ∈ l, 2 * h ≤ z.1.val ∨ 2 * h ≤ z.2.1.val)
    (hl' : ∀ z ∈ l', 2 * h ≤ z.1.val ∨ 2 * h ≤ z.2.1.val)
    (he : (l.map (twistClass (2 * h) pairs)).prod = (l'.map (twistClass (2 * h) pairs)).prod) :
    LeafMoves (2 * h) pairs (twists (bandTwists n B ++ l)) t (twists (bandTwists n B ++ l')) t
      (MonoidHom.id _) id :=
  .of_slideClass t (fun r hr => by
      simp only [twists_append, map_mul, forget_twists_eq_one hr hl, forget_twists_eq_one hr hl'])
    (by simp only [twists_append, map_mul, slideClass_twists, he])

/-- Where the other leaves go when the leaf `i` is split. -/
theorem val_succAbove_succ (i j : Fin n) :
    (i.succ.succAbove j).val = if j.val ≤ i.val then j.val else j.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp <;> omega

/-- The left legs when a leaf is split. -/
theorem splitPlace_leftLeg (i a : Fin n) :
    splitPlace (2 * h) i (leftLeg h a) = leftLeg h (i.succ.succAbove a) := by
  ext
  rcases le_or_gt a.val i.val with ha | ha
  · simp [splitPlace, leftLeg, val_succAbove_succ, ha]
  · simp [splitPlace, leftLeg, val_succAbove_succ, ha.not_ge]
    omega

/-- The right legs when a leaf is split, but that of this leaf. -/
theorem splitPlace_rightLeg {i a : Fin n} (ha : a ≠ i) :
    splitPlace (2 * h) i (rightLeg h a) = rightLeg h (i.succ.succAbove a) := by
  ext
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha) with ha | ha
  · simp [splitPlace, rightLeg, val_succAbove_succ, ha.le,
      show 2 * h + 2 * a.val + 1 ≤ 2 * h + 2 * i.val by omega]
  · simp [splitPlace, rightLeg, val_succAbove_succ, ha.not_ge,
      show ¬ 2 * h + 2 * a.val + 1 ≤ 2 * h + 2 * i.val by omega]
    omega

/-- The right leg of the split leaf is that of the new one. -/
theorem splitPlace_rightLeg_self (i : Fin n) :
    splitPlace (2 * h) i (rightLeg h i) = rightLeg h i.succ := by
  ext
  simp [splitPlace, rightLeg]
  omega

/-- A letter which is not of the split leaf with itself is renamed. -/
theorem splitPlace_letterTwist (i : Fin n) (z : LeafLetter h n)
    (hz : z.1 = i → z.2.1 ≠ Sum.inr i) :
    Prod.map (splitPlace (2 * h) i) (Prod.map (splitPlace (2 * h) i) id) (letterTwist z) =
      letterTwist (mapLetter i.succ.succAbove z) := by
  obtain ⟨a, o, s⟩ := z
  refine Prod.ext (splitPlace_leftLeg i a) (Prod.ext ?_ rfl)
  rcases o with P | b
  · ext
    simp only [letterTwist, letterStrand, mapLetter, Prod.map, Sum.map_inl, Sum.elim_inl,
      splitPlace, id]
    split_ifs <;> omega
  · rcases eq_or_ne b a with rfl | hb
    · simp only [letterTwist, letterStrand, mapLetter, Prod.map, Sum.map_inr, Sum.elim_inr,
        if_true]
      exact splitPlace_rightLeg fun e => hz e (congrArg Sum.inr e)
    · simp only [letterTwist, letterStrand, mapLetter, Prod.map, Sum.map_inr, Sum.elim_inr,
        hb, Fin.succAbove_right_inj, if_false]
      exact splitPlace_leftLeg i b

/-- One split, followed by moves. -/
theorem LeafMoves.split_twistClass (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) (t : Fin n → ℤ)
    (i : Fin n) (l : List (Fin (2 * h + 2 * n) × Fin (2 * h + 2 * n) × Bool))
    (l' : List (Fin (2 * h + 2 * (n + 1)) × Fin (2 * h + 2 * (n + 1)) × Bool))
    (hl : ∀ z ∈ l, 2 * h ≤ z.1.val) (hl' : ∀ z ∈ l', 2 * h ≤ z.1.val)
    (he : ((l.map (Prod.map (splitPlace (2 * h) i) (Prod.map (splitPlace (2 * h) i) id))).map
        (twistClass (2 * h) pairs)).prod = (l'.map (twistClass (2 * h) pairs)).prod) :
    ∃ (ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup (n + 1))) (π : Fin (n + 1) → Fin n),
      LeafMoves (2 * h) pairs (twists (bandTwists n B ++ l)) t
        (twists (bandTwists (n + 1) B ++ l')) (splitFraming i t) ψ π := by
  have hB : (bandTwists n B).map (fun z => (splitPlace (2 * h) i z.1,
      splitPlace (2 * h) i z.2.1, z.2.2)) = bandTwists (n + 1) B := by
    simp only [bandTwists, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    have := z.1.isLt
    have := z.2.1.isLt
    simp only [Function.comp_apply, Prod.ext_iff, Fin.ext_iff, splitPlace, Fin.val_castAdd,
      and_true]
    split_ifs <;> omega
  have h₁ := LeafMoves.split (pairs := pairs) (bandTwists n B ++ l) (t := t) i
  rw [List.map_append, hB] at h₁
  refine ⟨_, _, h₁.trans (LeafMoves.of_twistClass B _ (fun z hz => ?_)
    (fun z hz => Or.inl (hl' z hz)) he)⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  have := hl y hy
  exact Or.inl (by simp only [splitPlace]; split_ifs <;> omega)

/-- A split leaf round itself becomes two leaves round each other. -/
def splitLetter (i : Fin n) (z : LeafLetter h n) : LeafLetter h (n + 1) :=
  if z.1 = i ∧ z.2.1 = Sum.inr i then (i.succ.succAbove i, Sum.inr i.succ, !z.2.2)
  else mapLetter i.succ.succAbove z

/-- A leaf round itself. -/
def isSelf (z : LeafLetter h n) : Bool := decide (z.2.1 = Sum.inr z.1)

theorem letterEnds_mapLetter {n' : ℕ} (σ : Fin n → Fin n') (z : LeafLetter h n) :
    letterEnds (mapLetter σ z) = (letterEnds z).map σ := by
  obtain ⟨a, P | b, s⟩ := z <;> rfl

theorem flatMap_letterEnds_mapLetter {n' : ℕ} (σ : Fin n → Fin n') (L : List (LeafLetter h n)) :
    (L.map (mapLetter σ)).flatMap letterEnds = (L.flatMap letterEnds).map σ := by
  simp [List.flatMap_map, List.map_flatMap, letterEnds_mapLetter]

/-- The letter of one leaf and of a leaf round it have one class. -/
theorem twistClass_swap {a b : Fin n} (hab : a ≠ b) (s : Bool) :
    twistClass (2 * h) pairs (letterTwist ((a, Sum.inr b, s) : LeafLetter h n)) =
      twistClass (2 * h) pairs (letterTwist ((b, Sum.inr a, s) : LeafLetter h n)) := by
  simp [twistClass, letterTwist, letterStrand, hab, hab.symm, pureA_symm (leftLeg h a)]

/-- The classes of twists of the two legs of a leaf with one strand are inverse. -/
theorem slideClass_rightLeg (a : Fin n) {w : Fin (2 * h + 2 * n)} (hl : w ≠ leftLeg h a)
    (hr : w ≠ rightLeg h a) :
    slideClass (2 * h) pairs (pureA (rightLeg h a) w) =
      (slideClass (2 * h) pairs (pureA (leftLeg h a) w))⁻¹ :=
  slideClass_slide (Or.inr ⟨a, rfl, rfl⟩) hl hr
    (Or.inr ⟨by simp [leftLeg], by simp [rightLeg]; omega⟩)

/-- The strand of a letter is no leg of another leaf but the left one of its partner. -/
theorem letterStrand_ne {z : LeafLetter h n} {c : Fin n} (h1 : z.2.1 ≠ Sum.inr c)
    (h2 : z.2.1 ≠ Sum.inr z.1) :
    letterStrand z ≠ leftLeg h c ∧ letterStrand z ≠ rightLeg h c := by
  obtain ⟨a, P | b, s⟩ := z <;>
    simp only [letterStrand, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inr.injEq, Fin.ext_iff] at *
  · simp only [leftLeg, rightLeg]
    omega
  · rw [if_neg h2]
    simp only [leftLeg, rightLeg]
    omega

/-- The other leaves keep their ends when a leaf is split. -/
theorem count_letterEnds_splitLetter (i : Fin n) {j : Fin n} (hj : j ≠ i) (z : LeafLetter h n) :
    (letterEnds (splitLetter i z)).count (i.succ.succAbove j) = (letterEnds z).count j := by
  obtain ⟨a, o, s⟩ := z
  simp only [splitLetter]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    simp [letterEnds, hj.symm, (Fin.succAbove_ne a.succ j).symm, -Fin.succAbove_succ_self]
  · rw [letterEnds_mapLetter, List.count_map_of_injective _ _ Fin.succAbove_right_injective]

/-- A split leaf gives as many ends of its kind as it had. -/
theorem countP_letterEnds_splitLetter (i : Fin n) {fresh : Fin n → Bool} (hi : fresh i = false)
    (z : LeafLetter h n) :
    (letterEnds (splitLetter i z)).countP
        (fun a => !(Fin.insertNth i.succ false fresh : Fin (n + 1) → Bool) a) =
      (letterEnds z).countP fun a => !fresh a := by
  obtain ⟨a, o, s⟩ := z
  simp only [splitLetter]
  split_ifs with hc
  · obtain ⟨rfl, rfl⟩ := hc
    simp [letterEnds, hi, -Fin.succAbove_succ_self]
  · rw [letterEnds_mapLetter, List.countP_map]
    exact List.countP_congr fun c _ => by simp

/-- No new leaf is round itself. -/
theorem isSelf_splitLetter {i : Fin n} {z : LeafLetter h n} (hz : isSelf (splitLetter i z)) :
    isSelf z ∧ z.1 ≠ i := by
  obtain ⟨a, o, s⟩ := z
  simp only [splitLetter] at hz
  split_ifs at hz with hc
  · obtain ⟨rfl, rfl⟩ := hc
    simp [isSelf, (Fin.succAbove_ne a.succ a).symm, -Fin.succAbove_succ_self] at hz
  · rcases o with P | b
    · simp [isSelf, mapLetter] at hz
    · simp [isSelf, mapLetter] at hz
      subst hz
      exact ⟨by simp [isSelf], fun e => hc ⟨e, by simp_all⟩⟩

/-- A leaf round itself is split by a cup between its legs. -/
theorem exists_moves_splitLetter (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) (t : Fin n → ℤ)
    (i : Fin n) (L : List (LeafLetter h n)) :
    ∃ ψ π, LeafMoves (2 * h) pairs (unitsBraid B L) t (unitsBraid B (L.map (splitLetter i)))
      (splitFraming i t) ψ π :=
  LeafMoves.split_twistClass B t i (L.map letterTwist)
    ((L.map (splitLetter i)).map letterTwist)
    (fun z hz => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact le_letterTwist y)
    (fun z hz => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact le_letterTwist y)
    (by
      simp only [List.map_map]
      refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
      obtain ⟨a, o, s⟩ := z
      simp only [Function.comp_apply, splitLetter]
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc
        simp only [letterTwist, letterStrand, Prod.map, Sum.elim_inr, if_true, id,
          splitPlace_leftLeg, splitPlace_rightLeg_self, twistClass,
          if_neg (Fin.succAbove_ne a.succ a).symm]
        rw [pureA_symm _ (rightLeg h a.succ), pureA_symm _ (leftLeg h a.succ),
          slideClass_rightLeg a.succ
            (by simp [leftLeg, Fin.ext_iff])
            (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega)]
        cases s <;> simp
      · rw [splitPlace_letterTwist i _ fun e e' => hc ⟨e, e'⟩])

/-- An end of a letter is put on a new leaf. -/
theorem exists_moves_splitEnd (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) (t : Fin n → ℤ)
    {i : Fin n} {o : Fin h ⊕ Fin n} (ho : o ≠ Sum.inr i) (s : Bool) (R : List (LeafLetter h n))
    (hrest : ∀ y ∈ R, isSelf y = false) :
    ∃ ψ π, LeafMoves (2 * h) pairs (unitsBraid B ((i, o, s) :: R)) t
      (unitsBraid B ((i.succ, o.map id i.succ.succAbove, s) :: R.map (mapLetter i.succ.succAbove)))
      (splitFraming i t) ψ π := by
  set σ := i.succ.succAbove with hσ
  set z' : LeafLetter h (n + 1) := (i.succ, o.map id σ, s) with hz'
  have hσne : ∀ j, σ j ≠ i.succ := Fin.succAbove_ne _
  obtain ⟨hwl, hwr⟩ := letterStrand_ne (z := ((i, o, s) : LeafLetter h n)) (c := i) ho ho
  obtain ⟨hwl', hwr'⟩ := letterStrand_ne (z := z') (c := i.succ)
    (by rcases o with P | c <;> simp [hz', hσne])
    (by rcases o with P | c <;> simp [hz', hσne])
  have hsp := congrArg (fun x => x.2.1)
    (splitPlace_letterTwist (h := h) i ((i, o, s) : LeafLetter h n) fun _ => ho)
  have hst : letterStrand (mapLetter σ ((i, o, s) : LeafLetter h n)) = letterStrand z' := by
    rcases o with P | c
    · rfl
    · simp only [ne_eq, Sum.inr.injEq] at ho
      simp [letterStrand, mapLetter, hz', hσ, ho, Fin.succAbove_ne,
        -Fin.succAbove_succ_self]
  obtain ⟨ψ, π, hm⟩ := LeafMoves.split_twistClass (pairs := pairs) B t i
    ((rightLeg h i, letterStrand ((i, o, s) : LeafLetter h n), !s) ::
      R.map letterTwist)
    ((z' :: R.map (mapLetter σ)).map letterTwist)
    (fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [rightLeg]; omega
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact le_letterTwist x)
    (fun y hy => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact le_letterTwist x)
    (by
      simp only [List.map_cons, List.prod_cons, List.map_map]
      congr 1
      · simp only [Prod.map, letterTwist, id] at hsp ⊢
        rw [splitPlace_rightLeg_self, hsp, hst]
        simp only [twistClass, slideClass_rightLeg i.succ hwl' hwr']
        cases s <;> simp [hz']
      · refine congrArg List.prod (List.map_congr_left fun y hy => ?_)
        simp only [Function.comp_apply]
        rw [splitPlace_letterTwist i y fun e e' => by
          simpa [isSelf, e, e'] using hrest y hy])
  refine ⟨_, _, (LeafMoves.of_twistClass B t (fun y hy => Or.inl ?_) (fun y hy => Or.inl ?_)
    ?_).trans hm⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact le_letterTwist x
  · rcases List.mem_cons.1 hy with rfl | hy
    · simp [rightLeg]; omega
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy; exact le_letterTwist x
  · simp only [List.map_cons, List.prod_cons, List.map_map]
    congr 1
    simp only [letterTwist, twistClass, slideClass_rightLeg i hwl hwr]
    cases s <;> simp

/-- **Each end of a letter gets a leaf of its own.** -/
theorem exists_moves_fresh (B : List (Fin (2 * h) × Fin (2 * h) × Bool)) :
    ∀ (k : ℕ) {n : ℕ} (L : List (LeafLetter h n)) (fresh : Fin n → Bool) (t : Fin n → ℤ),
      (∀ a, fresh a → (L.flatMap letterEnds).count a ≤ 1 ∧ t a = 0) →
      L.countP isSelf + (L.flatMap letterEnds).countP (fun a => !fresh a) ≤ k →
      ∃ (n' : ℕ) (L' : List (LeafLetter h n')) (t' : Fin n' → ℤ)
        (ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')) (π : Fin n' → Fin n),
        (L'.flatMap letterEnds).Nodup ∧ (∀ a ∈ L'.flatMap letterEnds, t' a = 0) ∧
          LeafMoves (2 * h) pairs (unitsBraid B L) t (unitsBraid B L') t' ψ π := by
  intro k
  induction k with
  | zero =>
    intro n L fresh t hf hk
    have hall : ∀ a ∈ L.flatMap letterEnds, fresh a = true := fun a ha => by
      simpa using List.countP_eq_zero.1 (Nat.eq_zero_of_le_zero (le_of_add_le_right hk)) a ha
    exact ⟨n, L, t, MonoidHom.id _, id, List.nodup_iff_count_le_one.2 fun a => by
      by_cases ha : a ∈ L.flatMap letterEnds
      · exact (hf a (hall a ha)).1
      · simp [List.count_eq_zero_of_not_mem ha],
      fun a ha => (hf a (hall a ha)).2, .same ⟨by simp, fun _ _ => rfl⟩⟩
  | succ k ih =>
    intro n L fresh t hf hk
    -- one step, whatever it is, then the steps after it
    suffices hstep : ∀ (L₀ : List (LeafLetter h n)),
        (L.map fun z => twistClass (2 * h) pairs (letterTwist z)).prod =
          (L₀.map fun z => twistClass (2 * h) pairs (letterTwist z)).prod → ∀ (i : Fin n)
        (L₁ : List (LeafLetter h (n + 1))) (b : Bool),
        (∃ ψ π, LeafMoves (2 * h) pairs (unitsBraid B L₀) t (unitsBraid B L₁) (splitFraming i t)
          ψ π) →
        fresh i = false →
        (∀ j, j ≠ i → (L₁.flatMap letterEnds).count (i.succ.succAbove j) =
          (L.flatMap letterEnds).count j) →
        (b → (L₁.flatMap letterEnds).count i.succ ≤ 1) →
        L₁.countP isSelf + (L₁.flatMap letterEnds).countP
          (fun a => !(Fin.insertNth i.succ b fresh : Fin (n + 1) → Bool) a) ≤ k →
        ∃ (n' : ℕ) (L' : List (LeafLetter h n')) (t' : Fin n' → ℤ)
          (ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')) (π : Fin n' → Fin n),
          (L'.flatMap letterEnds).Nodup ∧ (∀ a ∈ L'.flatMap letterEnds, t' a = 0) ∧
            LeafMoves (2 * h) pairs (unitsBraid B L) t (unitsBraid B L') t' ψ π by
      by_cases hself : ∃ z ∈ L, isSelf z
      · obtain ⟨⟨i, o, s⟩, hz, hzs⟩ := hself
        obtain rfl : o = Sum.inr i := by simpa [isSelf] using hzs
        have hi : fresh i = false := by
          by_contra hne
          have := (hf i (by simpa using hne)).1
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
          simp [letterEnds, List.count_append] at this
          omega
        refine hstep L rfl i (L.map (splitLetter i)) false ?_ hi ?_ (by simp) ?_
        · exact exists_moves_splitLetter B t i L
        · intro j hj
          simp only [List.count_flatMap, List.map_map, Function.comp_def,
            count_letterEnds_splitLetter i hj]
        · have hE : ((L.map (splitLetter i)).flatMap letterEnds).countP
              (fun a => !(Fin.insertNth i.succ false fresh : Fin (n + 1) → Bool) a) =
              (L.flatMap letterEnds).countP fun a => !fresh a := by
            simp only [List.countP_flatMap, List.map_map, Function.comp_def,
              countP_letterEnds_splitLetter i hi]
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
          have hle : ∀ l : List (LeafLetter h n),
              (l.map (splitLetter i)).countP isSelf ≤ l.countP isSelf := fun l => by
            rw [List.countP_map]
            exact List.countP_mono_left fun c _ hc => (isSelf_splitLetter hc).1
          have hnot : isSelf (splitLetter i ((i, Sum.inr i, s) : LeafLetter h n)) = false := by
            simpa using fun hc => (isSelf_splitLetter hc).2 rfl
          simp only [List.countP_append, List.countP_cons, hzs, if_true] at hk
          have h₁ := hle l₁
          have h₂ := hle l₂
          rw [hE, List.map_append, List.map_cons, List.countP_append, List.countP_cons, hnot]
          simp only [Bool.false_eq_true, if_false]
          omega
      · push Not at hself
        by_cases hend : ∀ a ∈ L.flatMap letterEnds, fresh a = true
        · have h0 : L.countP isSelf + (L.flatMap letterEnds).countP (fun a => !fresh a) ≤ k := by
            rw [List.countP_eq_zero.2 hself, List.countP_eq_zero.2 fun a ha => by simp [hend a ha]]
            exact Nat.zero_le _
          exact ih L fresh t hf h0
        push Not at hend
        obtain ⟨i, hi, hfr⟩ := hend
        obtain ⟨z, hz, hiz⟩ := List.mem_flatMap.1 hi
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
        have hrest : ∀ y ∈ l₁ ++ l₂, isSelf y = false := fun y hy =>
          Bool.eq_false_iff.2 (hself y (by simp at hy ⊢; tauto))
        -- the chosen end is put first
        obtain ⟨o, s, hends, hclass, ho⟩ : ∃ (o : Fin h ⊕ Fin n) (s : Bool),
            (letterEnds z).Perm (letterEnds ((i, o, s) : LeafLetter h n)) ∧
              twistClass (2 * h) pairs (letterTwist z) =
                twistClass (2 * h) pairs (letterTwist ((i, o, s) : LeafLetter h n)) ∧
              o ≠ Sum.inr i := by
          obtain ⟨a, o, s⟩ := z
          have hne : o ≠ Sum.inr a := by simpa [isSelf] using hself (a, o, s) (by simp)
          rcases o with P | c
          · obtain rfl : i = a := by simpa [letterEnds] using hiz
            exact ⟨_, s, List.Perm.refl _, rfl, hne⟩
          · obtain rfl | rfl : i = a ∨ i = c := by simpa [letterEnds] using hiz
            · exact ⟨_, s, List.Perm.refl _, rfl, hne⟩
            · have hca : i ≠ a := fun e => hne (by rw [e])
              exact ⟨Sum.inr a, s, List.Perm.swap _ _ _, twistClass_swap hca.symm s,
                fun e => hca (Sum.inr.inj e).symm⟩
        have hE : ((l₁ ++ z :: l₂).flatMap letterEnds).Perm
            (((i, o, s) :: (l₁ ++ l₂)).flatMap letterEnds) := by
          refine (List.perm_middle.flatMap_right _).trans ?_
          simp only [List.flatMap_cons]
          exact hends.append_right _
        set σ := i.succ.succAbove with hσ
        have hi' : fresh i = false := by simpa using hfr
        set z' : LeafLetter h (n + 1) := (i.succ, o.map id σ, s) with hz'
        have hσne : ∀ j, σ j ≠ i.succ := Fin.succAbove_ne _
        have hz's : isSelf z' = false := by
          rcases o with P | c <;> simp [isSelf, hz', hσne]
        have hL₁ : (z' :: (l₁ ++ l₂).map (mapLetter σ)).flatMap letterEnds =
            i.succ :: (o.elim (fun _ => []) (fun b => [b]) ++
              (l₁ ++ l₂).flatMap letterEnds).map σ := by
          rw [List.flatMap_cons, flatMap_letterEnds_mapLetter, List.map_append]
          rcases o with P | c <;> simp [letterEnds, hz']
        refine hstep ((i, o, s) :: (l₁ ++ l₂)) ?_ i (z' :: (l₁ ++ l₂).map (mapLetter σ)) true ?_
          hi' ?_ ?_ ?_
        · rw [((List.perm_middle (a := z) (l₁ := l₁) (l₂ := l₂)).map _).prod_eq, List.map_cons,
            List.map_cons, List.prod_cons, List.prod_cons, hclass]
        · exact exists_moves_splitEnd B t ho s (l₁ ++ l₂) hrest
        · intro j hj
          rw [hL₁, hE.count_eq, List.count_cons, if_neg (by simp),
            List.count_map_of_injective _ _ Fin.succAbove_right_injective, List.flatMap_cons]
          rcases o with P | c <;> simp [letterEnds, List.count_cons, hj.symm]
        · intro _
          rw [hL₁, List.count_cons, List.count_eq_zero_of_not_mem]
          · simp
          · simp only [List.mem_map, not_exists, not_and]
            exact fun j _ => hσne j
        · have hs₁ : (z' :: (l₁ ++ l₂).map (mapLetter σ)).countP isSelf = 0 := by
            rw [List.countP_eq_zero]
            intro y hy
            rcases List.mem_cons.1 hy with rfl | hy
            · simp [hz's]
            · obtain ⟨⟨a, o', s'⟩, hx, rfl⟩ := List.mem_map.1 hy
              have := hrest _ hx
              rcases o' with P | c <;> simp [isSelf, mapLetter, hσ] at this ⊢
              exact this
          have hq : ((l₁ ++ z :: l₂).flatMap letterEnds).countP (fun a => !fresh a) =
              (o.elim (fun _ => []) (fun b => [b]) ++ (l₁ ++ l₂).flatMap letterEnds).countP
                (fun a => !fresh a) + 1 := by
            rw [hE.countP_eq, List.flatMap_cons]
            simp [letterEnds, hi']
          rw [hs₁, hL₁, List.countP_cons, List.countP_map]
          simp only [Fin.insertNth_apply_same, Bool.not_true, Bool.false_eq_true, if_false,
            Function.comp_def, hσ, Fin.insertNth_apply_succAbove]
          omega
    intro L₀ hperm i L₁ b hmove hi hcount hb hk'
    obtain ⟨ψ₁, π₁, hmove⟩ := hmove
    obtain ⟨n', L', t', ψ, π, hnd, ht', hm⟩ := ih L₁ (Fin.insertNth i.succ b fresh)
      (splitFraming i t) (fun a => by
        induction a using Fin.succAboveCases i.succ with
        | x => intro hab; exact ⟨hb (by simpa using hab), by simp [splitFraming]⟩
        | p j =>
          intro hab
          rw [Fin.insertNth_apply_succAbove] at hab
          have hj : j ≠ i := fun e => by simp [e, hi] at hab
          exact ⟨(hcount j hj).trans_le (hf j hab).1, by simp [splitFraming, (hf j hab).2]⟩) hk'
    have h₀ :
        LeafMoves (2 * h) pairs (unitsBraid B L) t (unitsBraid B L₀) t (MonoidHom.id _) id := by
      refine LeafMoves.of_twistClass B t ?_ ?_
        (by simpa [List.map_map, Function.comp_def] using hperm) <;>
        · intro z hz
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
          exact Or.inl (le_letterTwist y)
    exact ⟨n', L', t', _, _, hnd, ht', (h₀.trans hmove).trans hm⟩

/-- **Leaves split into units.** A braid of bands and legs whose image after the legs are
forgotten is that of given twists of the bands is carried by moves to these twists followed by
letters, no two ends of which are on one leaf and none on a leaf with a framing. -/
theorem exists_moves_units (B : List (Fin (2 * h) × Fin (2 * h) × Bool))
    (x : ↥(PureBraidGroup (2 * h + 2 * n))) (t : Fin n → ℤ)
    (hx : ∀ r : ↥(PureBraidGroup (2 * h + 2 * n)) →* ↥(PureBraidGroup (2 * h + 2 * n)),
      (∀ a b : Fin (2 * h + 2 * n), ∀ z : ↥(PureBraidGroup (2 * h + 2 * n)),
        (z : BraidGroup (2 * h + 2 * n)) = A a b →
        r z = if 2 * h ≤ a.val ∨ 2 * h ≤ b.val then 1 else z) →
      r x = r (twists (bandTwists n B))) :
    ∃ (n' : ℕ) (L : List (LeafLetter h n')) (t' : Fin n' → ℤ)
      (ψ : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n')) (π : Fin n' → Fin n),
      (L.flatMap letterEnds).Nodup ∧ (∀ a ∈ L.flatMap letterEnds, t' a = 0) ∧
        LeafMoves (2 * h) (consecutivePairs h) x t (unitsBraid B L) t' ψ π := by
  obtain ⟨r, hr'⟩ := exists_forget ({a : Fin (2 * h + 2 * n) | 2 * h ≤ a.val} : Finset _)
  have hr : ∀ a b : Fin (2 * h + 2 * n), ∀ z : ↥(PureBraidGroup (2 * h + 2 * n)),
      (z : BraidGroup (2 * h + 2 * n)) = A a b →
      r z = if 2 * h ≤ a.val ∨ 2 * h ≤ b.val then 1 else z := fun a b z hz => by
    simpa using hr' a b z hz
  set q := slideClass (2 * h) (consecutivePairs h) (N := 2 * h + 2 * n)
  set H := Subgroup.closure (Set.range fun z : LeafLetter h n =>
    twistClass (2 * h) (consecutivePairs h) (letterTwist z)) with hH
  have hlet : ∀ a o, q (pureA (leftLeg h a) (letterStrand ((a, o, true) : LeafLetter h n))) ∈ H :=
    fun a o => Subgroup.subset_closure ⟨(a, o, true), by simp [twistClass, letterTwist, q]⟩
  -- the twists of a leg
  have hleft : ∀ (a : Fin n) (w : Fin (2 * h + 2 * n)), q (pureA (leftLeg h a) w) ∈ H := by
    intro a w
    rcases lt_or_ge w.val (2 * h) with hw | hw
    · have hP : (w.val / 2) < h := by omega
      rcases Nat.mod_two_eq_zero_or_one w.val with hm | hm
      · convert hlet a (Sum.inl ⟨w.val / 2, hP⟩) using 3
        ext
        simp [letterStrand]
        omega
      · rw [pureA_symm, slideClass_slide (u := ⟨2 * (w.val / 2), by omega⟩) (v := w)
          (Or.inl (show (2 * (w.val / 2), w.val) ∈ consecutivePairs h from ⟨_, hP, by simp; omega⟩))
          (by simp [leftLeg, Fin.ext_iff]; omega) (by simp [leftLeg, Fin.ext_iff]; omega)
          (Or.inl (by simp [leftLeg])), pureA_symm]
        exact inv_mem (hlet a (Sum.inl ⟨w.val / 2, hP⟩))
    · obtain ⟨b, rfl | rfl⟩ : ∃ b : Fin n, w = leftLeg h b ∨ w = rightLeg h b :=
        ⟨⟨(w.val - 2 * h) / 2, by omega⟩, by simp [leftLeg, rightLeg, Fin.ext_iff]; omega⟩
      · rcases eq_or_ne b a with rfl | hb
        · rw [pureA_self, map_one]
          exact one_mem H
        · simpa [letterStrand, hb] using hlet a (Sum.inr b)
      · rcases eq_or_ne b a with rfl | hb
        · simpa [letterStrand] using hlet b (Sum.inr b)
        · rw [pureA_symm, slideClass_rightLeg b
            (by simp [leftLeg, Fin.ext_iff, Fin.val_ne_of_ne hb.symm])
            (by simp [leftLeg, rightLeg, Fin.ext_iff]; omega), pureA_symm]
          exact inv_mem (by simpa [letterStrand, hb] using hlet a (Sum.inr b))
  have hright : ∀ (a : Fin n) (w : Fin (2 * h + 2 * n)), q (pureA (rightLeg h a) w) ∈ H := by
    intro a w
    rcases eq_or_ne w (leftLeg h a) with rfl | h1
    · rw [pureA_symm]
      exact hleft a _
    rcases eq_or_ne w (rightLeg h a) with rfl | h2
    · rw [pureA_self, map_one]
      exact one_mem H
    rw [slideClass_rightLeg a h1 h2]
    exact inv_mem (hleft a w)
  have hleg : ∀ v w : Fin (2 * h + 2 * n), 2 * h ≤ v.val → q (pureA v w) ∈ H := by
    intro v w hv
    obtain ⟨b, rfl | rfl⟩ : ∃ b : Fin n, v = leftLeg h b ∨ v = rightLeg h b :=
      ⟨⟨(v.val - 2 * h) / 2, by omega⟩, by simp [leftLeg, rightLeg, Fin.ext_iff]; omega⟩
    exacts [hleft b w, hright b w]
  -- a braid differs from its bands by letters
  have hdiff : (QuotientGroup.mk' H).comp (q.comp r) = (QuotientGroup.mk' H).comp q := by
    refine hom_ext fun a b => ?_
    simp only [MonoidHom.comp_apply, hr a b ⟨A a b, A_mem a b⟩ rfl]
    split_ifs with hab
    · rw [map_one, map_one, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rcases hab with hab | hab
      · exact hleg a b hab
      · have := hleg b a hab
        rwa [pureA_symm] at this
    · rfl
  have hxH : (q (r x))⁻¹ * q x ∈ H := QuotientGroup.eq.1 (DFunLike.congr_fun hdiff x)
  have hlist : ∀ c ∈ H, ∃ L : List (LeafLetter h n),
      (L.map fun z => twistClass (2 * h) (consecutivePairs h) (letterTwist z)).prod = c := by
    intro c hc
    induction hc using Subgroup.closure_induction'' with
    | mem c hc =>
      obtain ⟨z, rfl⟩ := hc
      exact ⟨[z], by simp⟩
    | inv_mem c hc =>
      obtain ⟨⟨a, o, s⟩, rfl⟩ := hc
      refine ⟨[(a, o, !s)], ?_⟩
      cases s <;> simp [twistClass, letterTwist, letterStrand]
    | one => exact ⟨[], rfl⟩
    | mul c d _ _ ihc ihd =>
      obtain ⟨Lc, rfl⟩ := ihc
      obtain ⟨Ld, rfl⟩ := ihd
      exact ⟨Lc ++ Ld, by simp⟩
  obtain ⟨L, hL⟩ := hlist _ hxH
  obtain ⟨n', L', t', ψ, π, hnd, ht', hm⟩ := exists_moves_fresh (pairs := consecutivePairs h) B
    (L.countP isSelf + (L.flatMap letterEnds).countP fun _ => !false) L (fun _ => false) t
    (by simp) le_rfl
  have hlegs : ∀ z ∈ L.map letterTwist, 2 * h ≤ z.1.val ∨ 2 * h ≤ z.2.1.val := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact Or.inl (le_letterTwist y)
  refine ⟨n', L', t', _, _, hnd, ht', (LeafMoves.of_slideClass t (fun r₁ hr₁ => ?_) ?_).trans hm⟩
  · rw [hx r₁ hr₁, unitsBraid, twists_append, map_mul r₁, forget_twists_eq_one hr₁ hlegs, mul_one]
  · rw [unitsBraid, twists_append, map_mul, slideClass_twists (L.map letterTwist), List.map_map]
    have hB : r (twists (bandTwists n B)) = twists (bandTwists n B) := by
      rw [twists, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun z hz => ?_)
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
      have := y.1.isLt
      have := y.2.1.isLt
      have e : r (pureA (Fin.castAdd (2 * n) y.1) (Fin.castAdd (2 * n) y.2.1)) =
          pureA (Fin.castAdd (2 * n) y.1) (Fin.castAdd (2 * n) y.2.1) := by
        rw [hr _ _ _ rfl, if_neg (by simp)]
      simp only [Function.comp_apply]
      split_ifs <;> simp [e]
    rw [← hB, ← hx r hr]
    simp only [Function.comp_def, hL]
    exact (mul_inv_cancel_left _ _).symm

end FiniteTypeFoundations.PureBraid

end
