import Canon.AlgebraicTopology.TQFT.TopologicalOrder.LocalHamiltonian

namespace ToricCodeAnyon.Agreement

open Matrix

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- The star operator `A_v` acts on a state by translating its argument by the flip pattern of
`A_v`: `(A_v φ)(σ) = φ(σ · starField v)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem starOperator_mulVec_eq (v : ZMod L × ZMod M)
    (φ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    SquareLattice.starOperator v *ᵥ φ = fun σ => φ (σ * SquareLattice.starField v) := by
  have hself : SquareLattice.starField v * SquareLattice.starField v = 1 :=
    funext fun _ => Int.units_mul_self _
  funext σ
  simp only [SquareLattice.starOperator, mulVec, dotProduct, of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (σ * SquareLattice.starField v)]
  · rw [if_pos (by rw [mul_assoc, hself, mul_one])]
  · intro τ _ hτ
    rw [if_neg]
    intro h
    apply hτ
    rw [h, mul_assoc, hself, mul_one]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The star operator `A_v` squares to the identity on states: `A_v (A_v ψ) = ψ`, the flip pattern
of `A_v` being its own inverse.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem starOperator_mulVec_starOperator_mulVec (v : ZMod L × ZMod M)
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    SquareLattice.starOperator v *ᵥ (SquareLattice.starOperator v *ᵥ ψ) = ψ := by
  have hself : SquareLattice.starField v * SquareLattice.starField v = 1 :=
    funext fun _ => Int.units_mul_self _
  rw [starOperator_mulVec_eq, starOperator_mulVec_eq]
  funext σ
  simp only [mul_assoc, hself, mul_one]

/-- The plaquette operator `B_p` squares to the identity on states: `B_p (B_p ψ) = ψ`, its
diagonal entries `w_p(s)` being signs.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem plaquetteOperator_mulVec_plaquetteOperator_mulVec (p : ZMod L × ZMod M)
    (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    SquareLattice.plaquetteOperator p *ᵥ (SquareLattice.plaquetteOperator p *ᵥ ψ) = ψ := by
  rw [mulVec_mulVec, SquareLattice.plaquetteOperator, diagonal_mul_diagonal]
  have h : (fun s : Z2GaugeField (SquareLattice.Edge L M) =>
      ((SquareLattice.plaquetteVariable s p : ℤ) : ℂ) *
        ((SquareLattice.plaquetteVariable s p : ℤ) : ℂ)) = fun _ => 1 := by
    funext s
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [h, diagonal_one, one_mulVec]

/-- An operator `X` with `X (X ψ) = ψ`, of which `ψ` is an eigenvector, acts on `ψ` as the sign
`-1` exactly when `ψ ≠ 0` and `X ψ = -ψ`, and as `1` otherwise.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 21, prose (the `+` sign of
Eq. (40) replaced by a `−` sign).
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem mulVec_eq_sign_smul {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (ψ : ι → ℂ)
    (hX : X *ᵥ (X *ᵥ ψ) = ψ) (hc : ∃ c : ℂ, X *ᵥ ψ = c • ψ) (P : Prop) [Decidable P]
    (hP : P ↔ ψ ≠ 0 ∧ X *ᵥ ψ = -ψ) :
    X *ᵥ ψ = (if P then (-1 : ℂ) else 1) • ψ := by
  obtain ⟨c, hc⟩ := hc
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  have hc2 : c * c = 1 := by
    have h : (c * c) • ψ = (1 : ℂ) • ψ := by
      rw [one_smul, mul_smul, ← hc, ← mulVec_smul, ← hc, hX]
    exact smul_left_injective ℂ hψ h
  rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
  · have hne : ¬ P := by
      rw [hP]
      rintro ⟨_, h⟩
      rw [hc, one_smul] at h
      exact hψ (self_eq_neg.mp h)
    rw [if_neg hne, hc]
  · have hpos : P := hP.mpr ⟨hψ, by rw [hc, neg_one_smul]⟩
    rw [if_pos hpos, hc]

/-- A product of operators of each of which `ψ` is an eigenvector acts on `ψ` as the product of
the eigenvalues.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 22, prose.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem list_prod_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] (X : κ → Matrix ι ι ℂ)
    (c : κ → ℂ) (ψ : ι → ℂ) (h : ∀ k, X k *ᵥ ψ = c k • ψ) (l : List κ) :
    (l.map X).prod *ᵥ ψ = (l.map c).prod • ψ := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mulVec_mulVec, ih,
      mulVec_smul, h, smul_smul, mul_comm]

/-- The sign `∏_{s ∈ R} (if s ∈ S then -1 else 1)` is `(-1)` to the number of points of `R` in
`S`, mod 2.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 22, prose.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem prod_sign_eq_neg_one_pow {κ : Type*} (R : Finset κ) (S : Set κ) [DecidablePred (· ∈ S)] :
    (R.toList.map fun s => if s ∈ S then (-1 : ℂ) else 1).prod =
      (-1 : ℂ) ^ (((R.filter (· ∈ S)).card : ZMod 2)).val := by
  rw [Finset.prod_map_toList, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,
    mul_one, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- For a simultaneous eigenstate `ψ` of all `A_s` and `B_p` of the `L × M` torus (`ψ = 0`
allowed), the label `ofRegion ψ Rv Rp` is read off from the products of the stabilizers over the
region: `(∏_{s ∈ Rv} A_s) ψ = (-1)^{(ofRegion ψ Rv Rp).1} ψ` and
`(∏_{p ∈ Rp} B_p) ψ = (-1)^{(ofRegion ψ Rv Rp).2} ψ`, the first coordinate being the e-parity of
the vertices `Rv` and the second the m-parity of the plaquettes `Rp`, the two sets independent.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem prod_mulVec_eq_neg_one_pow_ofRegion (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (hA : ∀ s, ∃ c : ℂ, SquareLattice.starOperator s *ᵥ ψ = c • ψ)
    (hB : ∀ p, ∃ c : ℂ, SquareLattice.plaquetteOperator p *ᵥ ψ = c • ψ)
    (Rv Rp : Finset (ZMod L × ZMod M)) :
    (Rv.toList.map SquareLattice.starOperator).prod *ᵥ ψ =
        ((-1 : ℂ) ^ (ofRegion ψ Rv Rp).1.val) • ψ ∧
      (Rp.toList.map SquareLattice.plaquetteOperator).prod *ᵥ ψ =
        ((-1 : ℂ) ^ (ofRegion ψ Rv Rp).2.val) • ψ := by
  classical
  constructor
  · rw [list_prod_mulVec SquareLattice.starOperator
      (fun s => if s ∈ SquareLattice.electricCharges ψ then (-1 : ℂ) else 1) ψ
      (fun s => mulVec_eq_sign_smul _ ψ (starOperator_mulVec_starOperator_mulVec s ψ) (hA s)
        (s ∈ SquareLattice.electricCharges ψ) Iff.rfl),
      prod_sign_eq_neg_one_pow]
    unfold ofRegion
    convert rfl
  · rw [list_prod_mulVec SquareLattice.plaquetteOperator
      (fun p => if p ∈ SquareLattice.magneticVortices ψ then (-1 : ℂ) else 1) ψ
      (fun p => mulVec_eq_sign_smul _ ψ (plaquetteOperator_mulVec_plaquetteOperator_mulVec p ψ)
        (hB p) (p ∈ SquareLattice.magneticVortices ψ) Iff.rfl),
      prod_sign_eq_neg_one_pow]
    unfold ofRegion
    convert rfl

/-- The characterisation of `ofRegion`: for a nonzero simultaneous eigenstate `ψ` of
all `A_s` and `B_p` of the `L × M` torus, `ofRegion ψ Rv Rp` is the one label `x` with
`(∏_{s ∈ Rv} A_s) ψ = (-1)^{x.1} ψ` and `(∏_{p ∈ Rp} B_p) ψ = (-1)^{x.2} ψ`: its first coordinate
is the e-parity of the vertices `Rv`, its second the m-parity of the plaquettes `Rp`.
See more: Kitaev, Anyons in an exactly solved model and beyond, pp. 21–22, prose.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem ofRegion_eq_iff_prod_mulVec (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (hψ : ψ ≠ 0)
    (hA : ∀ s, ∃ c : ℂ, SquareLattice.starOperator s *ᵥ ψ = c • ψ)
    (hB : ∀ p, ∃ c : ℂ, SquareLattice.plaquetteOperator p *ᵥ ψ = c • ψ)
    (Rv Rp : Finset (ZMod L × ZMod M)) (x : ToricCodeAnyon) :
    ofRegion ψ Rv Rp = x ↔
      (Rv.toList.map SquareLattice.starOperator).prod *ᵥ ψ = ((-1 : ℂ) ^ x.1.val) • ψ ∧
        (Rp.toList.map SquareLattice.plaquetteOperator).prod *ᵥ ψ = ((-1 : ℂ) ^ x.2.val) • ψ := by
  obtain ⟨h1, h2⟩ := prod_mulVec_eq_neg_one_pow_ofRegion ψ hA hB Rv Rp
  constructor
  · rintro rfl
    exact ⟨h1, h2⟩
  · rintro ⟨k1, k2⟩
    have hnat : ∀ n : ℕ, n < 2 → ∀ k : ℕ, k < 2 → (-1 : ℂ) ^ n = (-1 : ℂ) ^ k → n = k := by
      intro n hn k hk
      interval_cases n <;> interval_cases k <;> norm_num
    have key : ∀ a b : ZMod 2, (-1 : ℂ) ^ a.val • ψ = (-1 : ℂ) ^ b.val • ψ → a = b := by
      intro a b h
      have h' : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val := smul_left_injective ℂ hψ h
      exact ZMod.val_injective 2 (hnat _ (ZMod.val_lt a) _ (ZMod.val_lt b) h')
    exact Prod.ext (key _ _ (h1.symm.trans k1)) (key _ _ (h2.symm.trans k2))

/-- A product of star operators acts on a state by translating its argument by the product of
their flip patterns.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem list_prod_starOperator_mulVec (l : List (ZMod L × ZMod M))
    (φ : Z2GaugeField (SquareLattice.Edge L M) → ℂ) :
    (l.map SquareLattice.starOperator).prod *ᵥ φ =
      fun σ => φ (σ * (l.map SquareLattice.starField).prod) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, starOperator_mulVec_eq]
    funext σ
    simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- On the `L × M` torus every edge lies in exactly two stars, so the flip patterns of all the
star operators multiply to `1`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem prod_starField_eq_one :
    ∏ v : ZMod L × ZMod M, SquareLattice.starField v = 1 := by
  have hsq : ∀ u : Z2GaugeField (SquareLattice.Edge L M), u * u = 1 :=
    fun u => funext fun _ => Int.units_mul_self _
  have hc : ∏ v : ZMod L × ZMod M,
      (Pi.mulSingle (v - (1, 0), 0) (-1) : Z2GaugeField (SquareLattice.Edge L M)) =
        ∏ v : ZMod L × ZMod M,
          (Pi.mulSingle (v, 0) (-1) : Z2GaugeField (SquareLattice.Edge L M)) :=
    Fintype.prod_equiv (Equiv.subRight (1, 0))
      (fun v => (Pi.mulSingle (v - (1, 0), 0) (-1) : Z2GaugeField (SquareLattice.Edge L M)))
      (fun v => (Pi.mulSingle (v, 0) (-1) : Z2GaugeField (SquareLattice.Edge L M))) fun _ => rfl
  have hd : ∏ v : ZMod L × ZMod M,
      (Pi.mulSingle (v - (0, 1), 1) (-1) : Z2GaugeField (SquareLattice.Edge L M)) =
        ∏ v : ZMod L × ZMod M,
          (Pi.mulSingle (v, 1) (-1) : Z2GaugeField (SquareLattice.Edge L M)) :=
    Fintype.prod_equiv (Equiv.subRight (0, 1))
      (fun v => (Pi.mulSingle (v - (0, 1), 1) (-1) : Z2GaugeField (SquareLattice.Edge L M)))
      (fun v => (Pi.mulSingle (v, 1) (-1) : Z2GaugeField (SquareLattice.Edge L M))) fun _ => rfl
  have hcomm : ∀ X Y : Z2GaugeField (SquareLattice.Edge L M), X * Y * X * Y = 1 := by
    intro X Y
    rw [mul_right_comm X Y X, mul_assoc (X * X), hsq X, hsq Y, one_mul]
  simp only [SquareLattice.starField, Finset.prod_mul_distrib]
  rw [hc, hd]
  exact hcomm _ _

/-- A product of plaquette operators is the diagonal matrix of the products of their plaquette
variables.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (3), pp. 5–6.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem list_prod_plaquetteOperator (l : List (ZMod L × ZMod M)) :
    (l.map SquareLattice.plaquetteOperator).prod =
      diagonal fun s => (l.map fun p => ((SquareLattice.plaquetteVariable s p : ℤ) : ℂ)).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih, SquareLattice.plaquetteOperator, diagonal_mul_diagonal]
    simp only [List.map_cons, List.prod_cons]

/-- On the `L × M` torus every edge lies on exactly two plaquettes, so the plaquette variables of
any configuration multiply to `1` over all plaquettes.
See more: Kitaev, Anyons in an exactly solved model and beyond, Introduction, eq. (1), p. 5.
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem prod_plaquetteVariable_eq_one (s : Z2GaugeField (SquareLattice.Edge L M)) :
    ∏ p : ZMod L × ZMod M, SquareLattice.plaquetteVariable s p = 1 := by
  have hb : ∏ p : ZMod L × ZMod M, s (p + (1, 0), 1) = ∏ p : ZMod L × ZMod M, s (p, 1) :=
    Fintype.prod_equiv (Equiv.addRight (1, 0)) _ _ fun _ => rfl
  have hc : ∏ p : ZMod L × ZMod M, s (p + (0, 1), 0) = ∏ p : ZMod L × ZMod M, s (p, 0) :=
    Fintype.prod_equiv (Equiv.addRight (0, 1)) _ _ fun _ => rfl
  simp only [SquareLattice.plaquetteVariable,
    SquareLattice.plaquetteBoundary, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, Finset.prod_mul_distrib]
  rw [hb, hc, mul_left_comm (∏ p : ZMod L × ZMod M, s (p, 1)), ← mul_assoc,
    Int.units_mul_self, Int.units_mul_self, one_mul]

/-- On the closed `L × M` torus the total label of a nonzero simultaneous eigenstate `ψ` of all
`A_s` and `B_p` is the vacuum: `ofRegion ψ univ univ = vacuum`, the numbers of e-particles and of
m-particles being even.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 22 (stated in the prose).
Catalogue: qt-def-anyon-types-of-the-z2-toric-code. -/
theorem ofRegion_univ_univ_eq_vacuum (ψ : Z2GaugeField (SquareLattice.Edge L M) → ℂ)
    (hψ : ψ ≠ 0)
    (hA : ∀ s, ∃ c : ℂ, SquareLattice.starOperator s *ᵥ ψ = c • ψ)
    (hB : ∀ p, ∃ c : ℂ, SquareLattice.plaquetteOperator p *ᵥ ψ = c • ψ) :
    ofRegion ψ Finset.univ Finset.univ = vacuum := by
  rw [ofRegion_eq_iff_prod_mulVec ψ hψ hA hB]
  have hw : ∀ s : Z2GaugeField (SquareLattice.Edge L M),
      ∏ p : ZMod L × ZMod M, ((SquareLattice.plaquetteVariable s p : ℤ) : ℂ) = 1 := by
    intro s
    rw [← Int.cast_prod, ← Int.cast_one (R := ℂ)]
    congr 1
    rw [← Units.val_one, ← prod_plaquetteVariable_eq_one s]
    exact (Units.coe_prod (fun p => SquareLattice.plaquetteVariable s p) Finset.univ).symm
  constructor
  · rw [list_prod_starOperator_mulVec, Finset.prod_map_toList, prod_starField_eq_one]
    simp [vacuum]
  · rw [list_prod_plaquetteOperator]
    simp only [Finset.prod_map_toList, hw, diagonal_one, one_mulVec]
    simp [vacuum]

end ToricCodeAnyon.Agreement
