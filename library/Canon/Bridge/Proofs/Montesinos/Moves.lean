/-
Transfers of colourings under the first two Reidemeister moves.
-/
import Canon.Bridge.Proofs.Montesinos.Straightening

/-!
# Colourings under the first two moves

A monogon and a removable bigon can be straightened: at a monogon all four ends have one colour
and the weight is zero, at a bigon the two weights are opposite.  So both moves give transfers of
colourings.

## Main results

* `Canon.UnorientedDiagram.IsReidemeisterOne.nonempty_colouringTransfer`
* `Canon.UnorientedDiagram.IsReidemeisterTwo.nonempty_colouringTransfer`
-/

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- A slot on the lower strand. -/
def IsLowerSlot (s : Fin 4) : Prop := s = 0 ∨ s = 2

instance (s : Fin 4) : Decidable (IsLowerSlot s) := inferInstanceAs (Decidable (_ ∨ _))

section Colours

variable {G : Type} [Group G] {M : InvolutionClass G} (C : D.Colouring M)

/-- The colour across a crossing: the same on the upper strand, conjugated on the lower one. -/
theorem Colouring.slot_opposite_eq (j : Fin D.numCrossings) (s : Fin 4) :
    C.slot (j, s + 2) =
      if IsLowerSlot s then C.slot (j, 1) * C.slot (j, s) * C.slot (j, 1) else C.slot (j, s) := by
  have h1 := M.mul_self _ (C.slot_mem (j, 1))
  fin_cases s
  · exact C.slot_under j
  · exact (C.slot_over j).symm
  · show C.slot (j, 0) = C.slot (j, 1) * C.slot (j, 2) * C.slot (j, 1)
    rw [C.slot_under j]
    simp only [← mul_assoc, h1, one_mul]
    rw [mul_assoc, h1, mul_one]
  · exact C.slot_over j

/-- The colour of an upper slot is that of slot `1`. -/
theorem Colouring.slot_eq_of_not_lower (j : Fin D.numCrossings) {s : Fin 4}
    (hs : ¬ IsLowerSlot s) : C.slot (j, s) = C.slot (j, 1) := by
  fin_cases s
  · exact absurd (.inl rfl) hs
  · rfl
  · exact absurd (.inr rfl) hs
  · exact (C.slot_over j).symm

/-- At a monogon all ends have one colour. -/
theorem Colouring.slot_eq_of_isKink {c : Fin D.numCrossings} {s : Fin 4} (hk : D.IsKink c s)
    (t : Fin 4) : C.slot (c, t) = C.slot (c, 1) := by
  have h1 := M.mul_self _ (C.slot_mem (c, 1))
  have he : C.slot (c, s + 1) = C.slot (c, s) := hk ▸ C.slot_edge (c, s)
  have h3 := (C.slot_over c).symm
  have h2 := C.slot_under c
  have h0 : C.slot (c, 0) = C.slot (c, 1) ↔ C.slot (c, 2) = C.slot (c, 1) := by
    refine ⟨fun h => by rw [h2, h, h1, one_mul], fun h => ?_⟩
    have := congrArg (fun g => C.slot (c, 1) * g * C.slot (c, 1)) (h2.symm.trans h)
    simp only [← mul_assoc, h1, one_mul] at this
    rwa [mul_assoc, h1, mul_one] at this
  have key : C.slot (c, 0) = C.slot (c, 1) := by
    fin_cases s
    · exact he.symm
    · exact h0.2 he
    · exact h0.2 (he.symm.trans h3)
    · exact he.trans h3
  fin_cases t
  exacts [key, rfl, h0.1 key, h3]

end Colours

/-- A monogon can be straightened. -/
theorem IsKink.isStraightening {c : Fin D.numCrossings} {s : Fin 4} (hk : D.IsKink c s) :
    IsStraightening D {c} {(c, s), (c, s + 1)} := by
  have he' : D.edge (c, s + 1) = (c, s) := by rw [← hk, D.edge_edge]
  have hmem : ∀ z ∈ ({(c, s), (c, s + 1)} : Finset (Fin D.numCrossings × Fin 4)),
      z = (c, s) ∨ z = (c, s + 1) := fun z hz => by simpa using hz
  have hfst : ∀ z ∈ ({(c, s), (c, s + 1)} : Finset (Fin D.numCrossings × Fin 4)), z.1 = c :=
    fun z hz => by rcases hmem z hz with rfl | rfl <;> rfl
  refine ⟨fun z hz => by simp [hfst z hz], fun z hz => ?_, fun z hz => ?_,
    fun {G} _ {M} C z hz => ?_, fun f hsq hedge hopp z hz => ?_, fun {G} _ {M} C R hR z hz => ?_,
    fun {G Y A} _ _ _ {M} Φ C R hR => ?_⟩
  · rcases hmem z hz with rfl | rfl
    · rw [hk]; simp
    · rw [he']; simp
  · obtain ⟨j, t⟩ := z
    obtain rfl : j = c := by simpa using hz
    simp only [opposite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
    clear * -
    revert s t
    decide
  · rcases hmem z hz with rfl | rfl
    · rw [hk]
      exact (C.slot_eq_of_isKink hk _).trans (C.slot_eq_of_isKink hk _).symm
    · rw [he']
      exact (C.slot_eq_of_isKink hk _).trans (C.slot_eq_of_isKink hk _).symm
  · have h02 : f (c, 2) = f (c, 0) := hopp (c, 0) (Finset.mem_singleton_self c)
    have h13 : f (c, 3) = f (c, 1) := hopp (c, 1) (Finset.mem_singleton_self c)
    have he : f (c, s + 1) = f (c, s) := hk ▸ hedge (c, s)
    have key : ∀ t, f (c, t) = f (c, 1) := by
      have h01 : f (c, 0) = f (c, 1) := by
        fin_cases s
        · exact he.symm
        · exact h02.symm.trans he
        · exact h02.symm.trans (he.symm.trans h13)
        · exact he.trans h13
      intro t
      fin_cases t
      exacts [h01, rfl, h02.trans h01, h13]
    have hu : ∀ z ∈ ({(c, s), (c, s + 1)} : Finset (Fin D.numCrossings × Fin 4)),
        D.unstraighten {(c, s), (c, s + 1)} f z = f (c, 1) := fun z hz => by
      unfold unstraighten
      obtain ⟨j, t⟩ := z
      obtain rfl : j = c := hfst _ hz
      split_ifs
      · rw [key t, hsq, one_mul]
      · exact key t
    rw [hu z hz]
    refine hu _ ?_
    rcases hmem z hz with rfl | rfl
    · rw [hk]; simp
    · rw [he']; simp
  · rcases hmem z hz with rfl | rfl
    · rw [hk]
      have h := hR.2 (c, s)
      rw [hk] at h
      show R (c, s + 1 + 2) = R (c, s + 2 - 1)
      rw [show s + 1 + 2 = s - 1 by clear * -; decide +revert, show s + 2 - 1 = s + 1 by clear * -; decide +revert]
      exact h.symm
    · rw [he']
      show R (c, s + 2) = R (c, s + 1 + 2 - 1)
      rw [show s + 1 + 2 - 1 = s + 2 by clear * -; decide +revert]
  · have hx : ∀ t, C.slot (c, t) = C.slot (c, 1) := C.slot_eq_of_isKink hk
    have h1 := M.mul_self _ (C.slot_mem (c, 1))
    have r0 : R (c, 0) = R (c, 3) * C.slot (c, 1) := by rw [← hx 0]; exact hR.1 (c, 0)
    have r1 : R (c, 1) = R (c, 3) := by
      have h : R (c, 1) = R (c, 0) * C.slot (c, 1) := hR.1 (c, 1)
      rw [h, r0, mul_assoc, h1, mul_one]
    have r2 : R (c, 2) = R (c, 3) * C.slot (c, 1) := by
      have h : R (c, 2) = R (c, 1) * C.slot (c, 2) := hR.1 (c, 2)
      rw [h, r1, hx]
    rw [Finset.sum_singleton]
    simp only [ShadowCocycle.weight, ShadowCocycle.corner, r0, r1, r2, mul_inv_rev,
      M.inv_eq (C.slot_mem (c, 1)), ← mul_assoc, Φ.degenerate, sub_self, add_zero]

/-- A removable bigon can be straightened. -/
theorem IsBigon.isStraightening {c d : Fin D.numCrossings} {s t : Fin 4}
    (hb : D.IsBigon c d s t) :
    IsStraightening D {c, d} {(c, s), (c, s + 3), (d, t), (d, t + 1)} := by
  obtain ⟨hcd, e₁, e₂, hpar⟩ := hb
  have e₁' : D.edge (d, t) = (c, s) := by rw [← e₁, D.edge_edge]
  have e₂' : D.edge (d, t + 1) = (c, s + 3) := by rw [← e₂, D.edge_edge]
  have hlow : (IsLowerSlot s ↔ IsLowerSlot t) ∧ (IsLowerSlot (s + 3) ↔ IsLowerSlot (t + 1)) ∧
      (IsLowerSlot s ↔ ¬ IsLowerSlot (s + 3)) := by
    revert hpar
    clear * -
    revert s t
    decide
  set I : Finset (Fin D.numCrossings × Fin 4) := {(c, s), (c, s + 3), (d, t), (d, t + 1)} with hI
  have hmem : ∀ z ∈ I, z = (c, s) ∨ z = (c, s + 3) ∨ z = (d, t) ∨ z = (d, t + 1) :=
    fun z hz => by simpa [hI] using hz
  -- the two upper colours agree
  have hY : ∀ {G : Type} [Group G] {M : InvolutionClass G} (C : D.Colouring M),
      C.slot (d, 1) = C.slot (c, 1) := by
    intro G _ M C
    by_cases h : IsLowerSlot s
    · rw [← C.slot_eq_of_not_lower d (mt hlow.2.1.2 (hlow.2.2.1 h)),
        ← C.slot_eq_of_not_lower c (hlow.2.2.1 h), ← e₂, C.slot_edge]
    · rw [← C.slot_eq_of_not_lower d (mt hlow.1.2 h), ← C.slot_eq_of_not_lower c h, ← e₁,
        C.slot_edge]
  have hout : ∀ {G : Type} [Group G] {M : InvolutionClass G} (C : D.Colouring M),
      C.slot (d, t + 2) = C.slot (c, s + 2) ∧
        C.slot (d, t + 1 + 2) = C.slot (c, s + 3 + 2) := by
    intro G _ M C
    rw [C.slot_opposite_eq d t, C.slot_opposite_eq c s, C.slot_opposite_eq d (t + 1),
      C.slot_opposite_eq c (s + 3), hY C]
    have k₁ : C.slot (d, t) = C.slot (c, s) := e₁ ▸ C.slot_edge (c, s)
    have k₂ : C.slot (d, t + 1) = C.slot (c, s + 3) := e₂ ▸ C.slot_edge (c, s + 3)
    simp only [k₁, k₂, hlow.1, hlow.2.1, and_self]
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun {G} _ {M} C z hz => ?_,
    fun f hsq hedge hopp z hz => ?_, fun {G} _ {M} C R hR z hz => ?_,
    fun {G Y A} _ _ _ {M} Φ C R hR => ?_⟩
  · rcases hmem z hz with rfl | rfl | rfl | rfl <;> simp
  · rcases hmem z hz with rfl | rfl | rfl | rfl <;> simp [hI, e₁, e₂, e₁', e₂']
  · obtain ⟨j, k⟩ := z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [hI, opposite, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hz with rfl | rfl
    · simp only [hcd, false_and, or_false, true_and]
      clear * -
      revert s k
      decide
    · simp only [hcd.symm, false_and, false_or, true_and]
      clear * -
      revert t k
      decide
  · rcases hmem z hz with rfl | rfl | rfl | rfl
    · rw [e₁]; exact (hout C).1
    · rw [e₂]; exact (hout C).2
    · rw [e₁']; exact (hout C).1.symm
    · rw [e₂']; exact (hout C).2.symm
  · -- the upper colours of the straightened function agree, and edges keep their height
    have hup : ∀ j ∈ ({c, d} : Finset (Fin D.numCrossings)), ∀ k, ¬ IsLowerSlot k →
        f (j, k) = f (j, 1) := fun j hj k hk => by
      fin_cases k
      · exact absurd (.inl rfl) hk
      · rfl
      · exact absurd (.inr rfl) hk
      · exact hopp (j, 1) hj
    have hfY : f (d, 1) = f (c, 1) := by
      by_cases h : IsLowerSlot s
      · rw [← hup d (by simp) _ (mt hlow.2.1.2 (hlow.2.2.1 h)),
          ← hup c (by simp) _ (hlow.2.2.1 h), ← e₂, hedge]
      · rw [← hup d (by simp) _ (mt hlow.1.2 h), ← hup c (by simp) _ h, ← e₁, hedge]
    have h₁ : f (d, t) = f (c, s) := e₁ ▸ hedge (c, s)
    have h₂ : f (d, t + 1) = f (c, s + 3) := e₂ ▸ hedge (c, s + 3)
    have ha : D.unstraighten I f (d, t) = D.unstraighten I f (c, s) := by
      have m₁ : (c, s) ∈ I := by simp [hI]
      have m₂ : (d, t) ∈ I := by simp [hI]
      simp only [unstraighten, m₁, m₂, true_and, h₁, hfY]
      exact if_congr hlow.1.symm rfl rfl
    have hb' : D.unstraighten I f (d, t + 1) = D.unstraighten I f (c, s + 3) := by
      have m₁ : (c, s + 3) ∈ I := by simp [hI]
      have m₂ : (d, t + 1) ∈ I := by simp [hI]
      simp only [unstraighten, m₁, m₂, true_and, h₂, hfY]
      exact if_congr hlow.2.1.symm rfl rfl
    rcases hmem z hz with rfl | rfl | rfl | rfl
    · rw [e₁]; exact ha
    · rw [e₂]; exact hb'
    · rw [e₁']; exact ha.symm
    · rw [e₂']; exact hb'.symm
  · have k₁ : R (d, t + 1) = R (c, s + 2) := by
      have h := hR.2 (c, s + 3)
      rw [e₂] at h
      rwa [show D.prevSlot (c, s + 3) = (c, s + 2) from
        Prod.ext rfl (show s + 3 - 1 = s + 2 by clear * -; decide +revert)] at h
    have k₂ : R (d, t + 2) = R (c, s + 1) := by
      have h : R (d, t + 2) = R (d, t + 1) * C.slot (d, t + 2) := by
        have h := hR.1 (d, t + 2)
        rwa [show D.prevSlot (d, t + 2) = (d, t + 1) from
          Prod.ext rfl (show t + 2 - 1 = t + 1 by clear * -; decide +revert)] at h
      have h' : R (c, s + 2) = R (c, s + 1) * C.slot (c, s + 2) := by
        have h := hR.1 (c, s + 2)
        rwa [show D.prevSlot (c, s + 2) = (c, s + 1) from
          Prod.ext rfl (show s + 2 - 1 = s + 1 by clear * -; decide +revert)] at h
      rw [h, k₁, h', (hout C).1, mul_assoc, M.mul_self _ (C.slot_mem _), mul_one]
    have k₃ : R (d, t + 3) = R (c, s) := by
      have h : R (d, t + 3) = R (d, t + 2) * C.slot (d, t + 3) := by
        have h := hR.1 (d, t + 3)
        rwa [show D.prevSlot (d, t + 3) = (d, t + 2) from
          Prod.ext rfl (show t + 3 - 1 = t + 2 by clear * -; decide +revert)] at h
      have h' : R (c, s + 1) = R (c, s) * C.slot (c, s + 1) := by
        have h := hR.1 (c, s + 1)
        rwa [show D.prevSlot (c, s + 1) = (c, s) from
          Prod.ext rfl (show s + 1 - 1 = s by clear * -; decide +revert)] at h
      have e := (hout C).2
      rw [show t + 1 + 2 = t + 3 by clear * -; decide +revert,
        show s + 3 + 2 = s + 1 by clear * -; decide +revert] at e
      rw [h, k₂, h', e, mul_assoc, M.mul_self _ (C.slot_mem _), mul_one]
    rcases hmem z hz with rfl | rfl | rfl | rfl
    · rw [e₁]
      show R (d, t + 2) = R (c, s + 2 - 1)
      rw [k₂, show s + 2 - 1 = s + 1 by clear * -; decide +revert]
    · rw [e₂]
      show R (d, t + 1 + 2) = R (c, s + 3 + 2 - 1)
      rw [show t + 1 + 2 = t + 3 by clear * -; decide +revert, k₃,
        show s + 3 + 2 - 1 = s by clear * -; decide +revert]
    · rw [e₁']
      show R (c, s + 2) = R (d, t + 2 - 1)
      rw [← k₁, show t + 2 - 1 = t + 1 by clear * -; decide +revert]
    · rw [e₂']
      show R (c, s + 3 + 2) = R (d, t + 1 + 2 - 1)
      rw [show s + 3 + 2 = s + 1 by clear * -; decide +revert, ← k₂,
        show t + 1 + 2 - 1 = t + 2 by clear * -; decide +revert]
  · rw [Finset.sum_pair hcd]
    have h0 : R (d, t) = R (c, s + 3) := by
      have h := hR.2 (c, s)
      rw [e₁] at h
      rwa [show D.prevSlot (c, s) = (c, s + 3) from
        Prod.ext rfl (show s - 1 = s + 3 by clear * -; decide +revert)] at h
    have h1 : R (d, t + 1) = R (c, s + 2) := by
      have h := hR.2 (c, s + 3)
      rw [e₂] at h
      rwa [show D.prevSlot (c, s + 3) = (c, s + 2) from
        Prod.ext rfl (show s + 3 - 1 = s + 2 by clear * -; decide +revert)] at h
    have h2 : R (d, t + 2) = R (c, s + 1) := by
      have h := hR.1 (d, t + 2)
      rw [show D.prevSlot (d, t + 2) = (d, t + 1) from
        Prod.ext rfl (show t + 2 - 1 = t + 1 by clear * -; decide +revert)] at h
      have h' := hR.1 (c, s + 2)
      rw [show D.prevSlot (c, s + 2) = (c, s + 1) from
        Prod.ext rfl (show s + 2 - 1 = s + 1 by clear * -; decide +revert)] at h'
      rw [h, h1, h', (hout C).1, mul_assoc, M.mul_self _ (C.slot_mem _), mul_one]
    have h3 : R (d, t + 3) = R (c, s) := by
      have h := hR.2 (d, t)
      rw [e₁'] at h
      rwa [show D.prevSlot (d, t) = (d, t + 3) from
        Prod.ext rfl (show t - 1 = t + 3 by clear * -; decide +revert), eq_comm] at h
    have hflip : ∀ {a b : _}, a * b⁻¹ ∈ M.carrier → b * a⁻¹ = a * b⁻¹ := fun {a b} h => by
      rw [← M.inv_eq h, mul_inv_rev, inv_inv]
    -- the regions at the second corner are those at the first in the opposite order
    have hall : ∀ u, R (d, u) = R (c, s + t + 3 - u) := fun u => by
      obtain ⟨k, rfl⟩ : ∃ k, u = t + k := ⟨u - t, (add_sub_cancel t u).symm⟩
      fin_cases k
      · simpa [show s + t + 3 - t = s + 3 by clear * -; decide +revert] using h0
      · show R (d, t + 1) = R (c, s + t + 3 - (t + 1))
        rw [h1, show s + t + 3 - (t + 1) = s + 2 by clear * -; decide +revert]
      · show R (d, t + 2) = R (c, s + t + 3 - (t + 2))
        rw [h2, show s + t + 3 - (t + 2) = s + 1 by clear * -; decide +revert]
      · show R (d, t + 3) = R (c, s + t + 3 - (t + 3))
        rw [h3, show s + t + 3 - (t + 3) = s by clear * -; decide +revert]
    have hrev : Φ.weight Φ.base (fun u => R (c, 3 - u)) =
        -Φ.weight Φ.base fun u => R (c, u) := by
      have u0 := hflip (hR.meridian C (c, 0)).2
      have u1 := hflip (hR.meridian C (c, 1)).2
      have u3 := hflip (hR.meridian C (c, 3)).2
      rw [show D.prevSlot (c, 0) = (c, 3) from rfl] at u0
      rw [show D.prevSlot (c, 1) = (c, 0) from rfl] at u1
      rw [show D.prevSlot (c, 3) = (c, 2) from rfl] at u3
      simp only [ShadowCocycle.weight, show (3 - 0 : Fin 4) = 3 by decide,
        show (3 - 1 : Fin 4) = 2 by decide, show (3 - 2 : Fin 4) = 1 by decide,
        show (3 - 3 : Fin 4) = 0 by decide, u0, u1, u3]
      abel
    rcases (show s + t + 3 = 3 ∨ s + t + 3 = 1 by revert hpar; clear * -; revert s t; decide)
      with hv | hv
    · rw [show (fun u => R (d, u)) = fun u => R (c, 3 - u) from
        funext fun u => by rw [hall u, hv], hrev, add_neg_cancel]
    · rw [← weight_halfTurn Φ C hR Φ.base d, show (fun u => R (d, u + 2)) = fun u => R (c, 3 - u)
        from funext fun u => by
          rw [hall, hv, show (1 : Fin 4) - (u + 2) = 3 - u by clear * -; decide +revert],
        hrev, add_neg_cancel]

/-- The first move keeps colourings and their sums. -/
theorem IsReidemeisterOne.nonempty_colouringTransfer (h : D.IsReidemeisterOne D')
    (hD : D.IsPlanar) : Nonempty (ColouringTransfer D D') := by
  obtain ⟨c, s, e, hk, he⟩ := h
  exact he.nonempty_colouringTransfer hD hk.isStraightening

/-- The second move keeps colourings and their sums. -/
theorem IsReidemeisterTwo.nonempty_colouringTransfer (h : D.IsReidemeisterTwo D')
    (hD : D.IsPlanar) : Nonempty (ColouringTransfer D D') := by
  obtain ⟨c, d, s, t, e, hb, he⟩ := h
  exact he.nonempty_colouringTransfer hD hb.isStraightening

end Canon.UnorientedDiagram
