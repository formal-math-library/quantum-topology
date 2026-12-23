/-
One row of a sliced diagram: the climbed steps, the skein relation and the mirror image.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Minima
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Kauffman's state weights across one row

The climbed steps are stated for times that increase along the strands, as a walk gives them.
The state weights at a positive and at a negative crossing differ by `u - u⁻¹` times those of the
oriented smoothing, and exchanging upper and lower strands exchanges `u` and `u⁻¹`.

## Main results

* `BorderedKnot.StateSum.crossingOp_sub_crossingOp`: the skein relation.
* `BorderedKnot.StateSum.map_crossingOp`: the mirror image.
* `BorderedKnot.StateSum.Climbed.crossing_step`, `Climbed.max_step`, `Climbed.min_step`,
  `Climbed.smooth_same`, `Climbed.smooth_turn`: the climbed steps.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- Times increase along the strand that leads between `q` above and `q'` below. -/
def Flows (L L' : Line) (q q' : ℕ) : Prop :=
  if L.up q then L'.time q' ≤ L.time q else L.time q ≤ L'.time q'

/-- The time at which the strand `q` enters the row, if it leaves it at `q'` below. -/
def inTime (L L' : Line) (q q' : ℕ) : ℕ := if L.up q then L'.time q' else L.time q

/-- A crossing whose lower strand is entered first, with times increasing along the strands. -/
theorem Climbed.crossing_step {L L' : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u L G)
    (h : CrossRel L L' p) (cp : Bool)
    (hflow : ∀ q, q < L.m → Flows L L' q (Equiv.swap p (p + 1) q))
    (hclimb : inTime L L' (if cp then p else p + 1) (if cp then p + 1 else p) <
      inTime L L' (if cp then p + 1 else p) (if cp then p else p + 1)) :
    Climbed u L' (crossingOp u (p + 1) (L.up p) (L.up (p + 1)) cp G) := by
  set e := Equiv.swap p (p + 1) with he
  set L₁ : Line := ⟨L.m, L.up, fun q => inTime L L' q (e q)⟩ with hL₁
  set L₂ : Line := ⟨L'.m, L'.up, fun q => L₁.time (e q)⟩ with hL₂
  have h₁ : Climbed u L₁ G := hcl.retime rfl (fun _ _ => rfl)
    (fun q hq hu => by simpa [Flows, inTime, hu, hL₁] using hflow q hq)
    (fun q _ hd => by simp [inTime, hd, hL₁])
  have hrel : CrossRel L₁ L₂ p := ⟨h.lt, h.m_eq, h.up_left, h.up_right, h.up_other⟩
  have hl : ∀ q, L₂.time (e q) = L₁.time q := fun q => by simp [hL₂, he]
  have h₂ : Climbed u L₂ (crossingOp u (p + 1) (L.up p) (L.up (p + 1)) cp G) :=
    h₁.crossing hrel cp (fun q _ => hl q) (by cases cp <;> simpa [hL₁, he] using hclimb)
  have hback : ∀ q, q < L'.m → e q < L.m := fun q hq => by
    have := h.lt
    rw [h.m_eq] at hq
    rw [he, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hdir : ∀ q, L'.up q = L.up (e q) := fun q => by
    rw [← h.up_swap (e q), he, Equiv.swap_apply_self]
  refine h₂.retime rfl (fun _ _ => rfl) (fun q hq hu => ?_) (fun q hq hd => ?_)
  · have := hflow _ (hback q hq)
    simp only [hL₂, hdir] at hu
    simp_all [Flows, inTime]
  · have := hflow _ (hback q hq)
    simp only [hL₂, hdir] at hd
    simp_all [Flows, inTime]

/-- A maximum, with times increasing along the strands. -/
theorem Climbed.max_step {L L' : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u L G)
    (h : CapRel L L' p) (hflow : ∀ q, q < L.m → Flows L L' q (skip p q))
    (hnew : L'.time h.upn ≤ L'.time h.dn) : Climbed u L' (maxOp p G) := by
  set L₁ : Line := ⟨L.m, L.up, fun q => L'.time (skip p q)⟩ with hL₁
  refine (hcl.retime (L' := L₁) rfl (fun _ _ => rfl) (fun q hq hu => ?_) fun q hq hd => ?_).max
    ⟨h.le, h.m_eq, h.up_turn, h.up_other⟩ (fun q _ => rfl) hnew
  · simpa [Flows, hu, hL₁] using hflow q hq
  · simpa [Flows, hd, hL₁] using hflow q hq

/-- A minimum that completes no component, with times increasing along the strands. -/
theorem Climbed.min_step {L L' : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u L G)
    (h : CapRel L' L p) (hflow : ∀ q, q < L'.m → Flows L L' (skip p q) q)
    (hturn : L.time h.dn < L.time h.upn) : Climbed u L' (minOp p G) := by
  set L₁ : Line := ⟨L'.m, L'.up, fun q => L.time (skip p q)⟩ with hL₁
  refine (hcl.min (S := L₁) ⟨h.le, h.m_eq, h.up_turn, h.up_other⟩ (fun q _ => rfl) hturn).retime
    rfl (fun _ _ => rfl) (fun q hq hu => ?_) fun q hq hd => ?_
  · have h₁ : L.up (skip p q) = true := (h.up_other q hq).trans hu
    simpa [Flows, h₁, hL₁] using hflow q hq
  · have h₁ : L.up (skip p q) = false := (h.up_other q hq).trans hd
    simpa [Flows, h₁, hL₁] using hflow q hq

/-- The oriented smoothing of two strands of the same direction. -/
theorem Climbed.smooth_same {L L' : Line} {G : Finset ℕ → R} (hcl : Climbed u L G)
    (hm : L'.m = L.m) (hup : ∀ q, q < L.m → L'.up q = L.up q)
    (hflow : ∀ q, q < L.m → Flows L L' q q) : Climbed u L' G :=
  hcl.retime hm hup (fun q hq hu => by simpa [Flows, hu] using hflow q hq)
    fun q hq hd => by simpa [Flows, hd] using hflow q hq

/-- The oriented smoothing of two strands of opposite directions, if it completes no
component. -/
theorem Climbed.smooth_turn {L L' : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u L G)
    {M : Line} (h : CapRel M L p) (h' : CapRel M L' p)
    (hflow : ∀ q, q < M.m → Flows L L' (skip p q) (skip p q))
    (hturn : L.time h.dn < L.time h.upn) (hnew : L'.time h'.upn ≤ L'.time h'.dn) :
    Climbed u L' (maxOp p (minOp p G)) := by
  set M₁ : Line := ⟨M.m, M.up, fun q => L.time (skip p q)⟩ with hM₁
  refine (hcl.min (S := M₁) ⟨h.le, h.m_eq, h.up_turn, h.up_other⟩ (fun q _ => rfl)
    hturn).max_step (L' := L') ⟨h'.le, h'.m_eq, h'.up_turn, h'.up_other⟩ (fun q hq => ?_) hnew
  have := hflow q hq
  have h₁ : L.up (skip p q) = M.up q := h.up_other q hq
  simpa [Flows, h₁, hM₁] using this

/-- The state weights below the oriented smoothing of a crossing. -/
def smoothOp (p : ℕ) (same : Bool) (G : Finset ℕ → R) : Finset ℕ → R :=
  if same then G else maxOp p (minOp p G)

/-- **The skein relation of the state weights.** -/
theorem crossingOp_sub_crossingOp (u : Rˣ) (p : ℕ) (a b cp : Bool) (G : Finset ℕ → R)
    (x : Finset ℕ) :
    crossingOp u (p + 1) a b cp G x - crossingOp u (p + 1) a b (!cp) G x =
      (if (a == b) == cp then 1 else -1) * ((u : R) - ((u⁻¹ : Rˣ) : R)) *
        smoothOp p (a == b) G x := by
  by_cases hsame : a = b
  · subst hsame
    rw [show smoothOp p (a == a) G = G by simp [smoothOp]]
    by_cases hc : p + 1 ∈ x <;> cases a <;> cases cp <;>
      simp [crossingOp, hc, wN, wS, wW, wE, quadrant, signUnit] <;> ring
  · have hab : b = !a := by cases a <;> cases b <;> simp_all
    subst hab
    rw [show smoothOp p (a == !a) G = maxOp p (minOp p G) by simp [smoothOp]]
    by_cases hc : p + 1 ∈ x
    swap
    · cases a <;> cases cp <;>
        simp [crossingOp, maxOp, hc, wS, quadrant]
    have hY : ((((x.erase (p + 1)).image (drop p))).erase p).image (skip p) =
        ((x.erase (p + 1)).erase p).erase (p + 2) := by
      ext j
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨y, ⟨hy, i, ⟨hi, hix⟩, rfl⟩, rfl⟩
        unfold drop skip at *
        split_ifs at * <;> refine ⟨by omega, by omega, by omega, ?_⟩
        · exact hix
        · omega
        · omega
        · rwa [show i - 2 + 2 = i by omega]
      · rintro ⟨h₂, h₀, h₁, hj⟩
        refine ⟨drop p j, ⟨?_, j, ⟨h₁, hj⟩, rfl⟩, ?_⟩ <;> unfold drop <;>
          [skip; unfold StateSum.skip] <;> split_ifs <;> omega
    have hp : p ∈ (x.erase (p + 1)).image (drop p) ↔ p ∈ x ∨ p + 2 ∈ x := by
      simp only [mem_image, mem_erase]
      constructor
      · rintro ⟨i, ⟨hi, hix⟩, h⟩
        unfold drop at h
        split_ifs at h with h'
        · exact Or.inl (h ▸ hix)
        · exact Or.inr (by rwa [show p + 2 = i by omega])
      · rintro (h | h)
        · exact ⟨p, ⟨by omega, h⟩, if_pos le_rfl⟩
        · exact ⟨p + 2, ⟨by omega, h⟩, by rw [drop, if_neg (by omega)]; omega⟩
    set X := (x.erase (p + 1)).image (drop p) with hX
    have hout : ∀ y, ((x.erase (p + 1)).erase p).erase (p + 2) = y → minOp p G X =
        if p ∈ X then G (insert p (insert (p + 2) y)) else G (insert p y) + G (insert (p + 2) y) :=
      fun y hy => by
        unfold minOp
        split_ifs with h
        · rw [hY, hy]
        · rw [show X.image (skip p) = y by rw [← hy, ← hY, erase_eq_of_notMem h]]
    by_cases h₀ : p ∈ x <;> by_cases h₂ : p + 2 ∈ x
    · cases a <;> cases cp <;>
        simp [crossingOp, maxOp, hc, h₀, h₂, wN, quadrant]
    · have hset : insert p (insert (p + 2) (((x.erase (p + 1)).erase p).erase (p + 2))) =
          insert (p + 2) (x.erase (p + 1)) := by
        ext j
        simp only [mem_insert, mem_erase]
        grind
      rw [show maxOp p (minOp p G) x = minOp p G X from if_pos ⟨hc, fun h => h₂ h.2⟩,
        hout _ rfl, if_pos (hp.2 (Or.inl h₀)),
        hset]
      cases a <;> cases cp <;>
        simp [crossingOp, hc, h₀, h₂, wN, wE, quadrant, signUnit] <;> ring
    · have hset : insert p (insert (p + 2) (((x.erase (p + 1)).erase p).erase (p + 2))) =
          insert p (x.erase (p + 1)) := by
        ext j
        simp only [mem_insert, mem_erase]
        grind
      rw [show maxOp p (minOp p G) x = minOp p G X from if_pos ⟨hc, fun h => h₀ h.1⟩,
        hout _ rfl, if_pos (hp.2 (Or.inr h₂)),
        hset]
      cases a <;> cases cp <;>
        simp [crossingOp, hc, h₀, h₂, wN, wW, quadrant, signUnit] <;> ring
    · have hy : ((x.erase (p + 1)).erase p).erase (p + 2) = x.erase (p + 1) := by
        rw [erase_eq_of_notMem, erase_eq_of_notMem] <;> simp [h₀, h₂]
      rw [show maxOp p (minOp p G) x = minOp p G X from if_pos ⟨hc, fun h => h₀ h.1⟩,
        hout _ hy, if_neg (show p ∉ X by rw [hp]; tauto)]
      cases a <;> cases cp <;>
        simp [crossingOp, hc, h₀, h₂, wN, wW, wE, quadrant, signUnit] <;> ring

/-- **The mirror image**: exchanging upper and lower strands exchanges `u` and `u⁻¹`. -/
theorem map_crossingOp {R' : Type*} [CommRing R'] (φ : R →+* R') (u : Rˣ) {u' : R'ˣ}
    (hu : φ (u : R) = ((u'⁻¹ : R'ˣ) : R')) (i : ℕ) (a b cp : Bool) (G : Finset ℕ → R)
    (x : Finset ℕ) :
    φ (crossingOp u i a b cp G x) = crossingOp u' i a b (!cp) (φ ∘ G) x := by
  have hu' : φ ((u⁻¹ : Rˣ) : R) = (u' : R') := by
    have h₁ : Units.map (φ : R →* R') u = u'⁻¹ := Units.ext hu
    have h₂ := congrArg Units.val (congrArg (fun v : R'ˣ => v⁻¹) h₁)
    simpa [← map_inv] using h₂
  unfold crossingOp
  cases a <;> cases b <;> cases cp <;>
    simp [apply_ite φ, wN, wS, wW, wE, quadrant, signUnit, hu, hu']

/-- A ring map commutes with a maximum. -/
theorem map_maxOp {R' : Type*} [CommRing R'] (φ : R →+* R') (p : ℕ) (G : Finset ℕ → R)
    (x : Finset ℕ) : φ (maxOp p G x) = maxOp p (φ ∘ G) x := by
  simp [maxOp, apply_ite φ]

/-- A ring map commutes with a minimum. -/
theorem map_minOp {R' : Type*} [CommRing R'] (φ : R →+* R') (p : ℕ) (G : Finset ℕ → R)
    (x : Finset ℕ) : φ (minOp p G x) = minOp p (φ ∘ G) x := by
  simp [minOp, apply_ite φ]

end BorderedKnot.StateSum
