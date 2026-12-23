import Canon.Honeycomb.Vortex
import Mathlib

/-!
# Tests for the vortices of a `ℤ₂` gauge field on the honeycomb lattice

Every choice of signs on the links, read from even to odd, is a gauge field, and its flux is the
product of the six signs on the sides of the hexagon. The field with all signs `1` has no vortex;
changing the sign of one `z`-link puts a vortex on the two hexagons that have this link as a side
and on no other hexagon. The flux does not depend on the signs of pairs of vertices that are not
links, and it is the same for two gauge fields related by a gauge transformation. Reading the
sides in the order in which they follow each other round the hexagon, instead of from even to
odd, gives the opposite sign, so a vortex is a hexagon round which this product is `1`. On a torus the product of all fluxes is `1`, so the number of
vortices is even; on the degenerate lattice `L = 1` there are no vortices.
-/

namespace Honeycomb.VortexSanity

open GaugeField

variable {L : ℕ}

/-- The gauge field with the sign `s e o` on the link that joins the even vertex `(e, 0)` to the
odd vertex `(o, 1)`, read from even to odd (support for the tests). -/
def ofSigns (L : ℕ) (s : ZMod L × ZMod (2 * L) → ZMod L × ZMod (2 * L) → ℤˣ) : GaugeField L :=
  Subtype.mk (fun j k => if j.2 = 0 then s j.1 k.1 else -s k.1 j.1) fun e o _ => by simp

/-- `1 ≠ 0` in `ZMod (2 * L)`. -/
theorem one_ne_zero_two_mul (L : ℕ) : (1 : ZMod (2 * L)) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod (2 * L)) = 0 := by simpa using h
  have := Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 (2 * L)).1 h')
  omega

/-- `1 ≠ 0` in `ZMod L` for `L ≠ 1`. -/
theorem one_ne_zero_of_ne_one (hL : L ≠ 1) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod L) = 0 := by simpa using h
  exact hL (Nat.dvd_one.1 ((ZMod.natCast_eq_zero_iff 1 L).1 h'))

/-- The six sides of a hexagon are links of the lattice. -/
theorem isLink_sides (p : ZMod L × ZMod (2 * L)) :
    IsLink L p p ∧ IsLink L (p + (1, 1)) p ∧ IsLink L (p + (1, 1)) (p + (1, 0)) ∧
      IsLink L (p + (1, 0)) (p + (1, 0)) ∧ IsLink L (p + (1, 0)) (p - (0, 1)) ∧
      IsLink L p (p - (0, 1)) := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ?_), Or.inl rfl, Or.inr (Or.inl ?_),
    Or.inr (Or.inr ?_)⟩ <;> ext <;> simp

/-- For `L ≠ 1` the three even vertices of a hexagon are different, and so are its three odd
vertices: the hexagon has six vertices. -/
theorem hexagon_vertices_ne (hL : L ≠ 1) (p : ZMod L × ZMod (2 * L)) :
    p ≠ p + (1, 1) ∧ p ≠ p + (1, 0) ∧ p + (1, 1) ≠ p + (1, 0) ∧ p ≠ p - (0, 1) ∧
      p + (1, 0) ≠ p - (0, 1) := by
  have h1 := one_ne_zero_two_mul L
  have h2 := one_ne_zero_of_ne_one hL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h1 (by simpa using congrArg Prod.snd h)
  · exact h2 (by simpa using congrArg Prod.fst h)
  · exact h1 (by simpa using congrArg Prod.snd h)
  · exact h1 (by simpa [sub_eq_self] using (congrArg Prod.snd h).symm)
  · exact h2 (by simpa using congrArg Prod.fst h)

/-- On a link the two signs `u_{jk}` and `u_{kj}` are opposite. -/
theorem u_mul_u (u : GaugeField L) (e o : ZMod L × ZMod (2 * L)) (h : IsLink L e o) :
    u.sign (o, 1) (e, 0) * u.sign (e, 0) (o, 1) = -1 := by
  have h' : u.sign (o, 1) (e, 0) = -u.sign (e, 0) (o, 1) := u.2 e o h
  rw [h', neg_mul, Int.units_mul_self]

/-- The constant sign `1` on all pairs of vertices is not a gauge field: it is not antisymmetric. -/
theorem not_gaugeField_one : ¬ ∃ u : GaugeField L, ∀ j k, u.sign j k = 1 := by
  rintro ⟨u, h⟩
  have h' : u.sign (0, 1) (0, 0) = -u.sign (0, 0) (0, 1) := u.2 0 0 (Or.inl rfl)
  rw [h, h] at h'
  exact absurd h' (by decide)

/-- The flux of the gauge field with given signs on the links, read from even to odd, is the
product of the six signs on the sides of the hexagon. -/
theorem flux_ofSigns (s : ZMod L × ZMod (2 * L) → ZMod L × ZMod (2 * L) → ℤˣ)
    (p : ZMod L × ZMod (2 * L)) :
    (ofSigns L s).flux p = s p p * s (p + (1, 1)) p * s (p + (1, 1)) (p + (1, 0)) *
      s (p + (1, 0)) (p + (1, 0)) * s (p + (1, 0)) (p - (0, 1)) * s p (p - (0, 1)) := by
  simp [flux, sign, ofSigns]

/-- The gauge field with the sign `1` on every link, read from even to odd, has flux `1` through
every hexagon: no hexagon carries a vortex. -/
theorem not_hasVortex_one (p : ZMod L × ZMod (2 * L)) :
    (ofSigns L fun _ _ => 1).flux p = 1 ∧ ¬ (ofSigns L fun _ _ => 1).HasVortex p := by
  have h : (ofSigns L fun _ _ => 1).flux p = 1 := by simp [flux_ofSigns]
  exact ⟨h, by simp [HasVortex, h]⟩

/-- Changing the sign of the `z`-link `c` of the field with all signs `1` puts a vortex on the
two hexagons that have this link as a side, the hexagon `c` to its right and the hexagon
`c - (1, 0)` to its left, and on no other hexagon. -/
theorem hasVortex_flip_iff (hL : L ≠ 1) (c p : ZMod L × ZMod (2 * L)) :
    (ofSigns L fun e o => if e = c ∧ o = c then -1 else 1).HasVortex p ↔
      p = c ∨ p + (1, 0) = c := by
  have h1 := one_ne_zero_two_mul L
  have h2 := one_ne_zero_of_ne_one hL
  rw [HasVortex, flux_ofSigns]
  by_cases hp : p = c
  · subst hp
    simp [Prod.ext_iff, h1, h2]
  · by_cases hq : p + (1, 0) = c
    · subst hq
      simp [Prod.ext_iff, h1, h2]
    · simp [hp, hq]

/-- A hexagon carries no vortex exactly when the flux through it is `1`. -/
theorem not_hasVortex_iff (u : GaugeField L) (p : ZMod L × ZMod (2 * L)) :
    ¬ u.HasVortex p ↔ u.flux p = 1 := by
  rw [HasVortex]
  rcases Int.units_eq_one_or (u.flux p) with h | h <;> simp [h]

/-- The flux, and so the vortices, depend only on the signs of the links read from even to odd:
the signs that a gauge field gives to other pairs of vertices play no role. -/
theorem hasVortex_congr (u v : GaugeField L)
    (h : ∀ e o, IsLink L e o → u.sign (e, 0) (o, 1) = v.sign (e, 0) (o, 1)) (p : ZMod L × ZMod (2 * L)) :
    u.flux p = v.flux p ∧ (u.HasVortex p ↔ v.HasVortex p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isLink_sides p
  have hf : u.flux p = v.flux p := by
    simp only [flux, h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4, h _ _ h5, h _ _ h6]
  exact ⟨hf, by rw [HasVortex, HasVortex, hf]⟩

/-- Gauge invariance: the gauge transformation by signs `θ_j` at the vertices, which replaces
`u_{jk}` by `θ_j u_{jk} θ_k`, changes neither the flux nor the vortices. -/
theorem hasVortex_gauge (u u' : GaugeField L) (θ : (ZMod L × ZMod (2 * L)) × Fin 2 → ℤˣ)
    (h : ∀ j k, u'.sign j k = θ j * u.sign j k * θ k) (p : ZMod L × ZMod (2 * L)) :
    u'.flux p = u.flux p ∧ (u'.HasVortex p ↔ u.HasVortex p) := by
  have hf : u'.flux p = u.flux p := by
    simp only [flux, h]
    rcases Int.units_eq_one_or (θ (p, 0)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (θ (p, 1)) with h2 | h2 <;>
    rcases Int.units_eq_one_or (θ (p + (1, 1), 0)) with h3 | h3 <;>
    rcases Int.units_eq_one_or (θ (p + (1, 0), 1)) with h4 | h4 <;>
    rcases Int.units_eq_one_or (θ (p + (1, 0), 0)) with h5 | h5 <;>
    rcases Int.units_eq_one_or (θ (p - (0, 1), 1)) with h6 | h6 <;>
    simp [h1, h2, h3, h4, h5, h6]
  exact ⟨hf, by rw [HasVortex, HasVortex, hf]⟩

/-- The orientation of the sides matters. If the six signs are read in the order in which the
sides follow each other round the hexagon, three of the sides are read from odd to even, and the
product is `-w_p`. -/
theorem flux_eq_neg_around (u : GaugeField L) (p : ZMod L × ZMod (2 * L)) :
    u.flux p = -(u.sign (p, 0) (p, 1) * u.sign (p, 1) (p + (1, 1), 0) *
      u.sign (p + (1, 1), 0) (p + (1, 0), 1) * u.sign (p + (1, 0), 1) (p + (1, 0), 0) *
      u.sign (p + (1, 0), 0) (p - (0, 1), 1) * u.sign (p - (0, 1), 1) (p, 0)) := by
  obtain ⟨-, h2, -, h4, -, h6⟩ := isLink_sides p
  have a2 : u.sign (p, 1) (p + (1, 1), 0) = -u.sign (p + (1, 1), 0) (p, 1) := u.2 _ _ h2
  have a4 : u.sign (p + (1, 0), 1) (p + (1, 0), 0) = -u.sign (p + (1, 0), 0) (p + (1, 0), 1) :=
    u.2 _ _ h4
  have a6 : u.sign (p - (0, 1), 1) (p, 0) = -u.sign (p, 0) (p - (0, 1), 1) := u.2 _ _ h6
  rw [a2, a4, a6]
  simp [flux]

/-- A hexagon carries a vortex exactly when the product of the six signs read round its
boundary, each side in the direction of travel `(p, 0) → (p, 1) → (p + (1, 1), 0) →
(p + (1, 0), 1) → (p + (1, 0), 0) → (p - (0, 1), 1) → (p, 0)`, is `1`: three of the six sides
are then read from odd to even, which turns the flux `-1` of a vortex into `1`. -/
theorem hasVortex_iff_around (u : GaugeField L) (p : ZMod L × ZMod (2 * L)) :
    u.HasVortex p ↔ u.sign (p, 0) (p, 1) * u.sign (p, 1) (p + (1, 1), 0) *
      u.sign (p + (1, 1), 0) (p + (1, 0), 1) * u.sign (p + (1, 0), 1) (p + (1, 0), 0) *
      u.sign (p + (1, 0), 0) (p - (0, 1), 1) * u.sign (p - (0, 1), 1) (p, 0) = 1 := by
  rw [HasVortex, flux_eq_neg_around, neg_inj]

/-- On a torus the product of the fluxes through all hexagons is `1`: every link is a side of
two hexagons. -/
theorem prod_flux [NeZero L] (u : GaugeField L) : ∏ p, u.flux p = 1 := by
  have e5 : ∏ p, u.sign (p + (1, 0), 0) (p - (0, 1), 1) = ∏ q, u.sign (q + (1, 1), 0) (q, 1) :=
    Fintype.prod_equiv (Equiv.subRight (0, 1)) _ _ fun p => by
      have : p - (0, 1) + (1, 1) = p + (1, 0) := by ext <;> simp
      simp [this]
  have e6 : ∏ p, u.sign (p, 0) (p - (0, 1), 1) = ∏ q, u.sign (q + (1, 1), 0) (q + (1, 0), 1) :=
    Fintype.prod_equiv (Equiv.subRight (1, 1)) _ _ fun p => by
      have h1 : p - (1, 1) + (1, 1) = p := by ext <;> simp
      have h2 : p - (1, 1) + (1, 0) = p - (0, 1) := by ext <;> simp
      simp [h1, h2]
  have e4 : ∏ p, u.sign (p + (1, 0), 0) (p + (1, 0), 1) = ∏ q, u.sign (q, 0) (q, 1) :=
    Fintype.prod_equiv (Equiv.addRight (1, 0)) _ _ fun p => rfl
  simp only [flux, Finset.prod_mul_distrib, e4, e5, e6]
  generalize ∏ q, u.sign (q, 0) (q, 1) = A
  generalize ∏ q, u.sign (q + (1, 1), 0) (q, 1) = B
  generalize ∏ q, u.sign (q + (1, 1), 0) (q + (1, 0), 1) = C
  rcases Int.units_eq_one_or A with h | h <;> rcases Int.units_eq_one_or B with h' | h' <;>
    rcases Int.units_eq_one_or C with h'' | h'' <;> simp [h, h', h'']

/-- On a torus the number of hexagons that carry a vortex is even. -/
theorem even_card_hasVortex [NeZero L] (u : GaugeField L) :
    Even (Nat.card {p // u.HasVortex p}) := by
  classical
  have h1 : ∀ p, u.flux p = if u.HasVortex p then -1 else 1 := by
    intro p
    unfold HasVortex
    rcases Int.units_eq_one_or (u.flux p) with h | h <;> simp [h]
  have h2 := prod_flux u
  simp only [h1] at h2
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    neg_one_pow_eq_one_iff_even (by decide)] at h2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h2

/-- On the degenerate lattice `L = 1`, where two of the three links at a vertex join the same
pair of vertices, every flux is `1` and no hexagon carries a vortex. -/
theorem not_hasVortex_of_one (u : GaugeField 1) (p : ZMod 1 × ZMod (2 * 1)) :
    u.flux p = 1 ∧ ¬ u.HasVortex p := by
  have h0 : ∀ q : ZMod 1 × ZMod (2 * 1), q + (1, 0) = q := fun q => by
    ext
    · exact Subsingleton.elim _ _
    · simp
  have h1 : ∀ q : ZMod 1 × ZMod (2 * 1), q + (1, 1) = q + (0, 1) := fun q => by
    ext
    · exact Subsingleton.elim _ _
    · simp
  have h2 : ∀ q : ZMod 1 × ZMod (2 * 1), q - (0, 1) = q + (0, 1) := fun q => by
    ext
    · simp
    · revert q; decide
  have h : u.flux p = 1 := by
    simp only [flux, h0, h1, h2]
    rcases Int.units_eq_one_or (u.sign (p, 0) (p, 1)) with a | a <;>
    rcases Int.units_eq_one_or (u.sign (p + (0, 1), 0) (p, 1)) with b | b <;>
    rcases Int.units_eq_one_or (u.sign (p, 0) (p + (0, 1), 1)) with c | c <;> simp [a, b, c]
  exact ⟨h, by simp [HasVortex, h]⟩

end Honeycomb.VortexSanity
