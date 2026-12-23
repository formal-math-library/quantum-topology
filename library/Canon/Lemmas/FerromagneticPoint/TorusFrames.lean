/-
Pieces of the plane in a torus.
-/
import Canon.Lemmas.FerromagneticPoint.RoomRing
import Canon.ToricCode.RandomBond

/-!
# Pieces of the plane in a torus

The faces and the bonds of the plane are mapped to a torus.  Small pieces of the plane are mapped
injectively.

## Main definitions

* `AdditionalLemmas.RandomBond.torusFace`, `AdditionalLemmas.RandomBond.torusBond`: the two maps.

## Main results

* `AdditionalLemmas.RandomBond.edgeFaces_torusBond_comp`,
  `AdditionalLemmas.RandomBond.exists_torusBond_comp_eq`: a symmetry of the plane gives a frame.
* `AdditionalLemmas.RandomBond.torusFace_inj`: small pieces.
-/

open ToricCode (edgeFaces)

namespace AdditionalLemmas.RandomBond

/-- The face of the torus at a face of the plane. -/
def torusFace (L : ℕ) (v : ℤ × ℤ) : ZMod L × ZMod L := (v.1, v.2)

/-- The bond of the torus at a bond of the plane. -/
def torusBond (L : ℕ) (e : ℤ × ℤ × Fin 2) : ZMod L × ZMod L × Fin 2 := (e.1, e.2.1, e.2.2)

variable {L : ℕ}

/-- The two faces at a bond. -/
theorem edgeFaces_torusBond (e : ℤ × ℤ × Fin 2) :
    edgeFaces L (torusBond L e) = Prod.map (torusFace L) (torusFace L) (planeEnds e) := by
  obtain ⟨x, y, c⟩ := e
  fin_cases c <;> simp [torusBond, torusFace, planeEnds, edgeFaces]

/-- The bonds at a face come from the plane. -/
theorem exists_torusBond_eq {v : ℤ × ℤ} {e : ZMod L × ZMod L × Fin 2}
    (h : (edgeFaces L e).1 = torusFace L v ∨ (edgeFaces L e).2 = torusFace L v) :
    ∃ e', torusBond L e' = e ∧ ((planeEnds e').1 = v ∨ (planeEnds e').2 = v) := by
  obtain ⟨x, y, c⟩ := e
  obtain ⟨a, b⟩ := v
  fin_cases c
  · rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(a, b, 0), rfl, .inl rfl⟩
    · obtain ⟨rfl, h'⟩ := Prod.mk.inj h
      refine ⟨(a, b + 1, 0), ?_, .inr ?_⟩
      · simp [torusBond, ← h']
      · simp [planeEnds]
  · rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨(a, b, 1), rfl, .inl rfl⟩
    · obtain ⟨h', rfl⟩ := Prod.mk.inj h
      refine ⟨(a + 1, b, 1), ?_, .inr ?_⟩
      · simp [torusBond, ← h']
      · simp [planeEnds]

variable {f : ℤ × ℤ → ℤ × ℤ} {g : ℤ × ℤ × Fin 2 → ℤ × ℤ × Fin 2}

/-- A symmetry of the plane, seen in the torus. -/
theorem edgeFaces_torusBond_comp (h : ∀ e, planeEnds (g e) = Prod.map f f (planeEnds e) ∨
    planeEnds (g e) = (Prod.map f f (planeEnds e)).swap) (e : ℤ × ℤ × Fin 2) :
    edgeFaces L (torusBond L (g e)) =
        Prod.map (fun v => torusFace L (f v)) (fun v => torusFace L (f v)) (planeEnds e) ∨
      edgeFaces L (torusBond L (g e)) = (Prod.map (fun v => torusFace L (f v))
        (fun v => torusFace L (f v)) (planeEnds e)).swap := by
  rw [edgeFaces_torusBond]
  exact (h e).imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl

/-- The bonds at a face come from the plane, in each frame. -/
theorem exists_torusBond_comp_eq (h : ∀ e, planeEnds (g e) = Prod.map f f (planeEnds e) ∨
    planeEnds (g e) = (Prod.map f f (planeEnds e)).swap) (hf : f.Injective) (hg : g.Surjective)
    {v : ℤ × ℤ} {e : ZMod L × ZMod L × Fin 2}
    (he : (edgeFaces L e).1 = torusFace L (f v) ∨ (edgeFaces L e).2 = torusFace L (f v)) :
    ∃ e', torusBond L (g e') = e ∧ ((planeEnds e').1 = v ∨ (planeEnds e').2 = v) := by
  obtain ⟨e', rfl, he'⟩ := exists_torusBond_eq he
  obtain ⟨e', rfl⟩ := hg e'
  refine ⟨e', rfl, ?_⟩
  rcases h e' with h | h <;> rw [h] at he'
  · exact he'.imp (fun h => hf h) fun h => hf h
  · exact he'.symm.imp (fun h => hf h) fun h => hf h

/-- Small pieces of the integers. -/
theorem intCast_inj {a b : ℤ} (h : (a : ZMod L) = b) (h₁ : a < b + L) (h₂ : b < a + L) : a = b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).1 h
  obtain rfl : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hk0 | hk0 <;> nlinarith
  linarith

/-- Small pieces of the plane are mapped injectively. -/
theorem torusFace_inj {v v' : ℤ × ℤ} (h : torusFace L v = torusFace L v')
    (h₁ : v.1 < v'.1 + L ∧ v'.1 < v.1 + L) (h₂ : v.2 < v'.2 + L ∧ v'.2 < v.2 + L) : v = v' :=
  Prod.ext (intCast_inj (congrArg Prod.fst h) h₁.1 h₁.2)
    (intCast_inj (congrArg Prod.snd h) h₂.1 h₂.2)

/-- Small pieces of the plane are mapped injectively. -/
theorem torusBond_inj {e e' : ℤ × ℤ × Fin 2} (h : torusBond L e = torusBond L e')
    (h₁ : e.1 < e'.1 + L ∧ e'.1 < e.1 + L) (h₂ : e.2.1 < e'.2.1 + L ∧ e'.2.1 < e.2.1 + L) :
    e = e' :=
  Prod.ext (intCast_inj (congrArg Prod.fst h) h₁.1 h₁.2) <|
    Prod.ext (intCast_inj (congrArg (fun e => e.2.1) h) h₂.1 h₂.2)
      (congrArg (fun e => e.2.2) h :)

end AdditionalLemmas.RandomBond
