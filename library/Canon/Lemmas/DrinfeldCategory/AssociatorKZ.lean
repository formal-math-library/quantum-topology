import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.KZAssociator.Drinfeld
import Canon.Lie.InvariantTensor
import Canon.Lemmas.Lie.Cabling

/-!
# The Knizhnik–Zamolodchikov series of a Lie algebra over a complex algebra is an associator

For a Lie algebra `g` over a commutative `ℂ`-algebra `K` with a symmetric invariant tensor `t`,
the value `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of the Knizhnik–Zamolodchikov associator satisfies the axioms of an
associator of `(g, t)` in the tensor powers of `U(g)`; its terms of degree at most two are
`1 + (ℏ² / 24) [t₁₂, t₂₃]`, and it commutes with homomorphisms of Lie algebras.

The pentagon and the hexagon relation are transferred from the algebras of horizontal chord
diagrams on four and on three strands, where they hold for the series `KZ.phi`, along the algebra
maps that send the chord `u_ij` to `t_ij / (2 π i)`: for a symmetric invariant tensor the
elements `t_ij` satisfy the infinitesimal braid relations.

## Main definitions

* `LieAlgebra.kzSeries K g t`: the series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` for a Lie algebra over a
  commutative `ℂ`-algebra.

## Main results

* `KZAssociator.eval_phi_pentagon`, `KZAssociator.eval_phi_hexagon`: the pentagon and the hexagon
  relation for the values of `KZ.phi` on elements of any complex algebra that satisfy the
  infinitesimal braid relations.
* `LieAlgebra.KZSeries.commute_legPair_add`: the infinitesimal braid relation
  `[t_ij, t_il + t_jl] = 0` for an invariant tensor.
* `LieAlgebra.isAlgAssociator_kzSeries`: the series is an associator of `(g, t)`.
* `LieAlgebra.coeff_one_kzSeries`, `LieAlgebra.coeff_two_kzSeries`, `LieAlgebra.map_kzSeries`:
  the terms of low degree and the compatibility with homomorphisms.
-/

open scoped TensorProduct

universe u v w

namespace KZAssociator

open ChordDiagram

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- The pentagon equation for the values of the Knizhnik–Zamolodchikov associator on a symmetric
family `u i j` of elements of a complex algebra that satisfies the infinitesimal braid relations
on four strands. -/
theorem eval_phi_pentagon (u : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, u i j = u j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → u i j * (u i l + u j l) = (u i l + u j l) * u i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j) :
    Associator.eval KZ.phi (u 1 2) (u 2 3) *
        Associator.eval KZ.phi (u 0 1 + u 0 2) (u 1 3 + u 2 3) *
        Associator.eval KZ.phi (u 0 1) (u 1 2) =
      Associator.eval KZ.phi (u 0 1) (u 1 2 + u 1 3) *
        Associator.eval KZ.phi (u 0 2 + u 1 2) (u 2 3) := by
  have h := congrArg
    (PowerSeries.map (HorizontalAlgebra.liftFamily (k := ℂ) u hsymm h4T hcomm).toRingHom)
    Associator.isDrinfeldAssociator_phi.pentagon
  simp only [map_mul, map_eval_phi, map_add, HorizontalAlgebra.liftFamily_chord] at h
  exact h.symm

/-- The hexagon equation for the values of the Knizhnik–Zamolodchikov associator on three
elements `a`, `b`, `c` of a complex algebra whose sum commutes with each of them:
`Φ(b, c) exp(π i (a + c)) Φ(a, b) = exp(π i c) Φ(a, c) exp(π i a)`. -/
theorem eval_phi_hexagon (a b c : S) (ha : Commute (a + b + c) a) (hb : Commute (a + b + c) b)
    (hc : Commute (a + b + c) c) :
    Associator.eval KZ.phi b c * Associator.expSeries (Real.pi * Complex.I) (a + c) *
        Associator.eval KZ.phi a b =
      Associator.expSeries (Real.pi * Complex.I) c * Associator.eval KZ.phi a c *
        Associator.expSeries (Real.pi * Complex.I) a := by
  -- the symmetric family on three strands with `u 0 1 = a`, `u 1 2 = b`, `u 0 2 = c`
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → Fin 3 → S, u = ![![0, a, c], ![a, 0, b], ![c, b, 0]] := ⟨_, rfl⟩
  have h01 : u 0 1 = a := by rw [hu]; rfl
  have h12 : u 1 2 = b := by rw [hu]; rfl
  have h02 : u 0 2 = c := by rw [hu]; rfl
  have hsymm : ∀ i j, u i j = u j i := by
    intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> rfl
  have h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      u i j * (u i l + u j l) = (u i l + u j l) * u i j := by
    intro i j l hij hil hjl
    have e10 : u 1 0 = a := by rw [hu]; rfl
    have e21 : u 2 1 = b := by rw [hu]; rfl
    have e20 : u 2 0 = c := by rw [hu]; rfl
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hil
      | exact absurd rfl hjl
      | skip
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h01, h12, h02, e10, e21, e20]
    · linear_combination (norm := noncomm_ring) -ha.eq
    · linear_combination (norm := noncomm_ring) -hc.eq
    · linear_combination (norm := noncomm_ring) -ha.eq
    · linear_combination (norm := noncomm_ring) -hb.eq
    · linear_combination (norm := noncomm_ring) -hc.eq
    · linear_combination (norm := noncomm_ring) -hb.eq
  have hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      u i j * u l m = u l m * u i j := by
    intro i j l m hij hlm hil him hjl hjm
    exfalso
    have h1 := Fin.val_ne_of_ne hij
    have h2 := Fin.val_ne_of_ne hlm
    have h3 := Fin.val_ne_of_ne hil
    have h4 := Fin.val_ne_of_ne him
    have h5 := Fin.val_ne_of_ne hjl
    have h6 := Fin.val_ne_of_ne hjm
    omega
  -- the hexagon relation in the completed algebra of horizontal chord diagrams on three strands
  have r1 := HorizontalAlgebra.chord_mul_add (k := ℂ) (0 : Fin 3) 1 2 (by decide) (by decide)
    (by decide)
  have r2 := HorizontalAlgebra.chord_mul_add (k := ℂ) (1 : Fin 3) 2 0 (by decide) (by decide)
    (by decide)
  rw [HorizontalAlgebra.chord_comm ℂ (1 : Fin 3) 0, HorizontalAlgebra.chord_comm ℂ (2 : Fin 3) 0]
    at r2
  have r3 := HorizontalAlgebra.chord_mul_add (k := ℂ) (0 : Fin 3) 2 1 (by decide) (by decide)
    (by decide)
  rw [HorizontalAlgebra.chord_comm ℂ (2 : Fin 3) 1] at r3
  have key := @kzPhi_hexagon (HorizontalAlgebra ℂ 3) _ _ (HorizontalAlgebra.gradedPart ℂ 3) _
    (finiteDimensional_horizontal 3) (chordOne (0 : Fin 3) 1 (by decide))
    (chordOne (1 : Fin 3) 2 (by decide)) (chordOne (0 : Fin 3) 2 (by decide))
    (by
      show _ * _ = _ * _
      simp only [chordOne]
      linear_combination (norm := noncomm_ring) -r1)
    (by
      show _ * _ = _ * _
      simp only [chordOne]
      linear_combination (norm := noncomm_ring) -r2)
    (by
      show _ * _ = _ * _
      simp only [chordOne]
      linear_combination (norm := noncomm_ring) -r3)
  have h := congrArg (fun x : GradedCompletion (HorizontalAlgebra.gradedPart ℂ 3) =>
    (x : PowerSeries (HorizontalAlgebra ℂ 3))) key
  simp only [MulMemClass.coe_mul] at h
  rw [← eval_phi, ← eval_phi, ← eval_phi, ← expSeries_eq_expS, ← expSeries_eq_expS,
    ← expSeries_eq_expS] at h
  have hexp : ∀ x : HorizontalAlgebra ℂ 3,
      PowerSeries.map (HorizontalAlgebra.liftFamily (k := ℂ) u hsymm h4T hcomm).toRingHom
          (Associator.expSeries (Real.pi * Complex.I) x) =
        Associator.expSeries (Real.pi * Complex.I)
          (HorizontalAlgebra.liftFamily (k := ℂ) u hsymm h4T hcomm x) := by
    intro x
    ext n
    rw [PowerSeries.coeff_map, Associator.expSeries, Associator.expSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    change HorizontalAlgebra.liftFamily (k := ℂ) u hsymm h4T hcomm (_ • x ^ n) = _
    rw [map_smul, map_pow]
  have h' := congrArg
    (PowerSeries.map (HorizontalAlgebra.liftFamily (k := ℂ) u hsymm h4T hcomm).toRingHom) h
  simp only [map_mul, map_eval_phi, hexp, Submodule.coe_add, map_add, chordOne,
    HorizontalAlgebra.liftFamily_chord, h01, h12, h02] at h'
  exact h'

end KZAssociator

namespace LieAlgebra

open UniversalEnvelopingAlgebra

namespace KZSeries

section Relations

variable (K : Type u) [CommRing K] (g : Type v) [LieRing g] [LieAlgebra K g]

/-- Exchanging the two factors of a tensor exchanges the two legs: `(t^{21})_{ji} = t_{ij}` for
`i ≠ j`. -/
theorem legPair_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : g ⊗[K] g) :
    legPair K g n j i (TensorProduct.comm K g g t) = legPair K g n i j t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, legPair_tmul, legPair_tmul, (legι_commute K g n hij a b).eq]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- For a symmetric tensor, `t_{ij} = t_{ji}`. -/
theorem legPair_symm {t : g ⊗[K] g} (ht : TensorProduct.comm K g g t = t) {n : ℕ}
    (i j : Fin n) : legPair K g n i j t = legPair K g n j i t := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have h := legPair_comm K g hij t
    rw [ht] at h
    exact h.symm

/-- The element `t_{ij}` commutes with an element of `g` placed in a factor other than `i` and
`j`. -/
theorem commute_legPair_legι {n : ℕ} {i j l : Fin n} (hil : i ≠ l) (hjl : j ≠ l)
    (t : g ⊗[K] g) (x : g) : Commute (legPair K g n i j t) (legι K g n l x) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact Commute.zero_left _
  | tmul a b =>
    rw [legPair_tmul]
    exact (legι_commute K g n hil a x).mul_left (legι_commute K g n hjl b x)
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂

/-- The elements `t_{ij}` and `s_{lm}` commute when the pairs `{i, j}` and `{l, m}` are
disjoint. -/
theorem commute_legPair_legPair {n : ℕ} {i j l m : Fin n} (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) (t s : g ⊗[K] g) :
    Commute (legPair K g n i j t) (legPair K g n l m s) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact Commute.zero_right _
  | tmul a b =>
    rw [legPair_tmul]
    exact (commute_legPair_legι K g hil hjl t a).mul_right
      (commute_legPair_legι K g him hjm t b)
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_right h₂

/-- For an invariant tensor `t`, the element `t_{ij}` commutes with the sum of the copies of an
element of `g` in the factors `i` and `j`. -/
theorem commute_legPair_legι_add {t : g ⊗[K] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (x : g) :
    Commute (legPair K g n i j t) (legι K g n i x + legι K g n j x) := by
  have hinv := legPair_mem_invariants K g n i j ht
  rw [invariants, Subalgebra.mem_centralizer_iff] at hinv
  have hd : Commute (legPair K g n i j t) (diag K g n x) := (hinv _ ⟨x, rfl⟩).symm
  have hsplit : diag K g n x = legι K g n i x + legι K g n j x +
      ∑ l ∈ (Finset.univ.erase i).erase j, legι K g n l x := by
    rw [diag, legSum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      add_assoc]
  have hrest : Commute (legPair K g n i j t)
      (∑ l ∈ (Finset.univ.erase i).erase j, legι K g n l x) :=
    Commute.sum_right _ _ _ fun l hl => by
      rw [Finset.mem_erase, Finset.mem_erase] at hl
      exact commute_legPair_legι K g (Ne.symm hl.2.1) (Ne.symm hl.1) t x
  have e : legι K g n i x + legι K g n j x =
      diag K g n x - ∑ l ∈ (Finset.univ.erase i).erase j, legι K g n l x :=
    eq_sub_of_add_eq hsplit.symm
  rw [e]
  exact hd.sub_right hrest

/-- The infinitesimal braid relation: for an invariant tensor `t` and distinct `i`, `j`, `l`,
the element `t_{ij}` commutes with `s_{il} + s_{jl}`, for every tensor `s`. -/
theorem commute_legPair_add {t : g ⊗[K] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) {n : ℕ}
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (s : g ⊗[K] g) :
    Commute (legPair K g n i j t) (legPair K g n i l s + legPair K g n j l s) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, add_zero]
    exact Commute.zero_right _
  | tmul a b =>
    rw [legPair_tmul, legPair_tmul, ← add_mul]
    exact (commute_legPair_legι_add K g ht hij a).mul_right
      (commute_legPair_legι K g hil hjl t b)
  | add s₁ s₂ h₁ h₂ =>
    have e : legPair K g n i l (s₁ + s₂) + legPair K g n j l (s₁ + s₂) =
        (legPair K g n i l s₁ + legPair K g n j l s₁) +
          (legPair K g n i l s₂ + legPair K g n j l s₂) := by
      rw [map_add, map_add]
      abel
    rw [e]
    exact h₁.add_right h₂

/-- The homomorphism of tensor powers attached to a partial map `f` of indices sends `t_{ij}`
to the sum of the `t_{ab}` with `a` in the fibre of `i` and `b` in the fibre of `j`. -/
theorem tensorPowerMap_legPair {m n : ℕ} (f : Fin n → Option (Fin m)) (i j : Fin m)
    (t : g ⊗[K] g) {s s' : Finset (Fin n)}
    (hs : Finset.univ.filter (fun a => f a = some i) = s)
    (hs' : Finset.univ.filter (fun b => f b = some j) = s') :
    tensorPowerMap K g f (legPair K g m i j t) = ∑ a ∈ s, ∑ b ∈ s', legPair K g n a b t := by
  subst hs hs'
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [legPair_tmul, map_mul, tensorPowerMap_apply_legι, tensorPowerMap_apply_legι,
      Finset.sum_mul_sum]
    simp only [legPair_tmul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]

end Relations

end KZSeries

section Definition

variable (K : Type u) [CommRing K] [Algebra ℂ K] (g : Type v) [LieRing g] [LieAlgebra K g]

/-- The series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` in `U(g)^{⊗ 3}[[ℏ]]` for a Lie algebra `g` over a commutative
`ℂ`-algebra `K` and a tensor `t` in `g ⊗ g`: the series `KZ.phi` evaluated at
`t₁₂ / (2 π i)` and `t₂₃ / (2 π i)`, the third tensor power of `U(g)` being a `ℂ`-algebra through
`K`. -/
noncomputable def kzSeries (t : g ⊗[K] g) :
    PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g) :=
  letI : Algebra ℂ (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g) :=
    Algebra.compHom _ (algebraMap ℂ K)
  Associator.eval KZ.phi
    (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 0 1 t)
    (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 1 2 t)

end Definition

namespace KZSeries

section Complex

variable (K : Type u) [CommRing K] [Algebra ℂ K] (g : Type v) [LieRing g] [LieAlgebra K g]

/-- The tensor powers of `U(g)` are complex algebras through `K`, for a Lie algebra `g` over a
commutative complex algebra `K`. -/
noncomputable abbrev complexAlgebra (n : ℕ) :
    Algebra ℂ (⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K g) :=
  Algebra.compHom _ (algebraMap ℂ K)

end Complex

end KZSeries

end LieAlgebra

attribute [local instance] LieAlgebra.KZSeries.complexAlgebra

namespace LieAlgebra

open UniversalEnvelopingAlgebra

namespace KZSeries

section Values

variable (K : Type u) [CommRing K] [Algebra ℂ K] (g : Type v) [LieRing g] [LieAlgebra K g]

/-- Homomorphisms of `K`-algebras between tensor powers of enveloping algebras carry values of
the Knizhnik–Zamolodchikov series to values. -/
theorem map_eval_phi {g' : Type w} [LieRing g'] [LieAlgebra K g'] {m n : ℕ}
    (F : (⨂[K] (_ : Fin m), UniversalEnvelopingAlgebra K g) →ₐ[K]
      ⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K g')
    (a b : ⨂[K] (_ : Fin m), UniversalEnvelopingAlgebra K g) :
    PowerSeries.map F.toRingHom (Associator.eval KZ.phi a b) =
      Associator.eval KZ.phi (F a) (F b) :=
  KZAssociator.map_eval_phi
    ({ F.toRingHom with commutes' := fun c => F.commutes (algebraMap ℂ K c) } :
      (⨂[K] (_ : Fin m), UniversalEnvelopingAlgebra K g) →ₐ[ℂ]
        ⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K g') a b

/-- The series `exp(ℏ x / 2)` is the series `exp(π i ℏ y)` for `y = x / (2 π i)`. -/
theorem halfExp_eq_expSeries [Algebra ℚ K] {n : ℕ}
    (x : ⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K g) :
    PowerSeries.halfExp K x = Associator.expSeries (Real.pi * Complex.I)
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • x) := by
  ext d
  rw [PowerSeries.coeff_halfExp, Associator.expSeries, PowerSeries.coeff_mk]
  change _ = algebraMap ℂ K (algebraMap ℚ ℂ ((d.factorial : ℚ)⁻¹) * (Real.pi * Complex.I) ^ d) •
    (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • x) ^ d
  rw [smul_pow, smul_smul, ← map_pow, ← map_mul]
  have hq : ∀ q : ℚ, algebraMap ℚ K q = algebraMap ℂ K (algebraMap ℚ ℂ q) := fun q =>
    RingHom.congr_fun (Subsingleton.elim _ ((algebraMap ℂ K).comp (algebraMap ℚ ℂ))) q
  rw [hq]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_assoc, ← mul_pow]
  have e : (Real.pi : ℂ) * Complex.I * (2 * Real.pi * Complex.I)⁻¹ = 2⁻¹ := by
    field_simp [Complex.I_ne_zero]
  rw [e]
  simp only [eq_ratCast]
  push_cast
  rw [mul_inv, inv_pow, mul_comm]

end Values

end KZSeries

section Associator

variable (K : Type u) [CommRing K] [Algebra ℂ K] (g : Type v) [LieRing g] [LieAlgebra K g]

namespace KZSeries

/-- The series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` as a value of the Knizhnik–Zamolodchikov series in the
complex algebra `U(g)^{⊗ 3}`. -/
theorem kzSeries_eq (t : g ⊗[K] g) :
    kzSeries K g t = Associator.eval KZ.phi
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 0 1 t)
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 1 2 t) :=
  rfl

/-- The image of `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` under a homomorphism of `K`-algebras between tensor
powers of enveloping algebras is the value of the series at the images of `t₁₂` and `t₂₃`. -/
theorem map_kzSeries_eq {g' : Type w} [LieRing g'] [LieAlgebra K g'] {n : ℕ}
    (F : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g) →ₐ[K]
      ⨂[K] (_ : Fin n), UniversalEnvelopingAlgebra K g') (t : g ⊗[K] g) :
    PowerSeries.map F.toRingHom (kzSeries K g t) = Associator.eval KZ.phi
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • F (legPair K g 3 0 1 t))
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • F (legPair K g 3 1 2 t)) := by
  rw [kzSeries_eq, map_eval_phi, map_smul, map_smul]

end KZSeries

/-- The series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` has no term of degree one. -/
theorem coeff_one_kzSeries (t : g ⊗[K] g) : PowerSeries.coeff 1 (kzSeries K g t) = 0 := by
  rw [KZSeries.kzSeries_eq]
  exact KZAssociator.coeff_one_eval_phi _ _

/-- The term of degree two of `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` is `[t₁₂, t₂₃] / 24`. -/
theorem coeff_two_kzSeries [Algebra ℚ K] (t : g ⊗[K] g) :
    PowerSeries.coeff 2 (kzSeries K g t) = algebraMap ℚ K (1 / 24) •
      (legPair K g 3 0 1 t * legPair K g 3 1 2 t - legPair K g 3 1 2 t * legPair K g 3 0 1 t) := by
  rw [KZSeries.kzSeries_eq, KZAssociator.coeff_two_eval_phi]
  change algebraMap ℂ K (-((Real.pi ^ 2 / 6 : ℝ) : ℂ)) •
    ((algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 0 1 t) *
        (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 1 2 t) -
      (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 1 2 t) *
        (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 0 1 t)) = _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul, ← map_mul, ← map_mul]
  have hq : ∀ q : ℚ, algebraMap ℚ K q = algebraMap ℂ K (algebraMap ℚ ℂ q) := fun q =>
    RingHom.congr_fun (Subsingleton.elim _ ((algebraMap ℂ K).comp (algebraMap ℚ ℂ))) q
  rw [hq]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [eq_ratCast]
  push_cast
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

namespace KZSeries

/-- For an invariant tensor `t`, the coefficients of `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` are invariant. -/
theorem coeff_kzSeries_mem_invariants {t : g ⊗[K] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) (d : ℕ) :
    PowerSeries.coeff d (kzSeries K g t) ∈ invariants K g 3 := by
  rw [kzSeries_eq]
  exact KZAssociator.coeff_eval_phi_mem
    ({ (invariants K g 3).toSubsemiring with
        algebraMap_mem' := fun c => (invariants K g 3).algebraMap_mem (algebraMap ℂ K c) } :
      Subalgebra ℂ (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g))
    (Subalgebra.smul_mem _ (legPair_mem_invariants K g 3 0 1 ht) _)
    (Subalgebra.smul_mem _ (legPair_mem_invariants K g 3 1 2 ht) _) d

/-- The counit applied in any factor sends `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` to `1`. -/
theorem counitAt_kzSeries (t : g ⊗[K] g) (i : Fin 3) :
    PowerSeries.map (counitAt K g i).toRingHom (kzSeries K g t) = 1 := by
  rw [map_kzSeries_eq]
  fin_cases i
  · have h : counitAt K g (0 : Fin 3) (legPair K g 3 0 1 t) = 0 :=
      (tensorPowerMap_legPair K g _ 0 1 t (s := ∅) (s' := {0}) (by decide) (by decide)).trans
        Finset.sum_empty
    refine KZAssociator.eval_phi_of_commute ?_
    change (_ • counitAt K g (0 : Fin 3) (legPair K g 3 0 1 t)) * _ =
      _ * (_ • counitAt K g (0 : Fin 3) (legPair K g 3 0 1 t))
    rw [h, smul_zero, zero_mul, mul_zero]
  · have h : counitAt K g (1 : Fin 3) (legPair K g 3 0 1 t) = 0 :=
      (tensorPowerMap_legPair K g _ 0 1 t (s := {0}) (s' := ∅) (by decide) (by decide)).trans
        (by rw [Finset.sum_singleton, Finset.sum_empty])
    refine KZAssociator.eval_phi_of_commute ?_
    change (_ • counitAt K g (1 : Fin 3) (legPair K g 3 0 1 t)) * _ =
      _ * (_ • counitAt K g (1 : Fin 3) (legPair K g 3 0 1 t))
    rw [h, smul_zero, zero_mul, mul_zero]
  · have h : counitAt K g (2 : Fin 3) (legPair K g 3 1 2 t) = 0 :=
      (tensorPowerMap_legPair K g _ 1 2 t (s := {1}) (s' := ∅) (by decide) (by decide)).trans
        (by rw [Finset.sum_singleton, Finset.sum_empty])
    refine KZAssociator.eval_phi_of_commute ?_
    change _ * (_ • counitAt K g (2 : Fin 3) (legPair K g 3 1 2 t)) =
      (_ • counitAt K g (2 : Fin 3) (legPair K g 3 1 2 t)) * _
    rw [h, smul_zero, zero_mul, mul_zero]

/-- For a symmetric tensor `t`, exchanging the first and the last factor sends
`Φ_KZ(ℏ t₁₂, ℏ t₂₃)` to `Φ_KZ(ℏ t₂₃, ℏ t₁₂)`. -/
theorem map_swap_kzSeries {t : g ⊗[K] g} (ht : TensorProduct.comm K g g t = t) :
    PowerSeries.map
        (tensorPowerMap K g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))).toRingHom
        (kzSeries K g t) =
      Associator.eval KZ.phi
        (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 1 2 t)
        (algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 3 0 1 t) := by
  have h1 : tensorPowerMap K g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (legPair K g 3 0 1 t) = legPair K g 3 1 2 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {2}) (s' := {1}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm K g ht 2 1])
  have h2 : tensorPowerMap K g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))
      (legPair K g 3 1 2 t) = legPair K g 3 0 1 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {1}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm K g ht 1 0])
  rw [map_kzSeries_eq, h1, h2]

/-- The pentagon relation for `Φ_KZ(ℏ t₁₂, ℏ t₂₃)`, for a symmetric invariant tensor `t`. -/
theorem pentagon_kzSeries {t : g ⊗[K] g} (ht : IsSymmInvariantTensor K t) :
    PowerSeries.map (legs K g (Fin.succEmb 3)).toRingHom (kzSeries K g t) *
        PowerSeries.map (comulAt K g 1).toRingHom (kzSeries K g t) *
        PowerSeries.map (legs K g Fin.castSuccEmb).toRingHom (kzSeries K g t) =
      PowerSeries.map (comulAt K g 2).toRingHom (kzSeries K g t) *
        PowerSeries.map (comulAt K g 0).toRingHom (kzSeries K g t) := by
  obtain ⟨hsym, hinv⟩ := ht
  have c1a : comulAt K g (1 : Fin 3) (legPair K g 3 0 1 t) =
      legPair K g 4 0 1 t + legPair K g 4 0 2 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {0}) (s' := {1, 2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_pair (by decide)])
  have c1b : comulAt K g (1 : Fin 3) (legPair K g 3 1 2 t) =
      legPair K g 4 1 3 t + legPair K g 4 2 3 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {1, 2}) (s' := {3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton])
  have c2a : comulAt K g (2 : Fin 3) (legPair K g 3 0 1 t) = legPair K g 4 0 1 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {0}) (s' := {1}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  have c2b : comulAt K g (2 : Fin 3) (legPair K g 3 1 2 t) =
      legPair K g 4 1 2 t + legPair K g 4 1 3 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {1}) (s' := {2, 3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_pair (by decide)])
  have c0a : comulAt K g (0 : Fin 3) (legPair K g 3 0 1 t) =
      legPair K g 4 0 2 t + legPair K g 4 1 2 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {0, 1}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton])
  have c0b : comulAt K g (0 : Fin 3) (legPair K g 3 1 2 t) = legPair K g 4 2 3 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {2}) (s' := {3}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  rw [map_kzSeries_eq, map_kzSeries_eq, map_kzSeries_eq, map_kzSeries_eq, map_kzSeries_eq,
    legs_apply_legPair, legs_apply_legPair, legs_apply_legPair, legs_apply_legPair,
    c1a, c1b, c2a, c2b, c0a, c0b, smul_add, smul_add, smul_add, smul_add]
  exact KZAssociator.eval_phi_pentagon
    (fun i j : Fin 4 => algebraMap ℂ K (2 * Real.pi * Complex.I)⁻¹ • legPair K g 4 i j t)
    (fun i j => by rw [legPair_symm K g hsym i j])
    (fun i j l hij hil hjl => by
      rw [← smul_add]
      exact (((commute_legPair_add K g hinv hij hil hjl t).smul_left _).smul_right _).eq)
    (fun i j l m _ _ hil him hjl hjm =>
      (((commute_legPair_legPair K g hil him hjl hjm t t).smul_left _).smul_right _).eq)

/-- The hexagon relation for `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` and `R = exp(ℏ t / 2)`, for a symmetric
invariant tensor `t`. -/
theorem hexagon_kzSeries [Algebra ℚ K] {t : g ⊗[K] g} (ht : IsSymmInvariantTensor K t) :
    PowerSeries.map
        (tensorPowerMap K g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom
        (kzSeries K g t) *
      PowerSeries.map (comulAt K g 1).toRingHom (expHalf K g t) * kzSeries K g t =
    PowerSeries.map (legs K g (Fin.succAboveEmb 1)).toRingHom (expHalf K g t) *
      PowerSeries.map
        (tensorPowerMap K g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom
        (kzSeries K g t) *
      PowerSeries.map (legs K g Fin.castSuccEmb).toRingHom (expHalf K g t) := by
  obtain ⟨hsym, hinv⟩ := ht
  have p1 : tensorPowerMap K g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (legPair K g 3 0 1 t) = legPair K g 3 1 2 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {1}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  have p2 : tensorPowerMap K g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))
      (legPair K g 3 1 2 t) = legPair K g 3 0 2 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {2}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm K g hsym 2 0])
  have q1 : tensorPowerMap K g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (legPair K g 3 0 1 t) = legPair K g 3 0 1 t :=
    (tensorPowerMap_legPair K g _ 0 1 t (s := {1}) (s' := {0}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton, legPair_symm K g hsym 1 0])
  have q2 : tensorPowerMap K g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))
      (legPair K g 3 1 2 t) = legPair K g 3 0 2 t :=
    (tensorPowerMap_legPair K g _ 1 2 t (s := {0}) (s' := {2}) (by decide) (by decide)).trans
      (by rw [Finset.sum_singleton, Finset.sum_singleton])
  -- the sum `t₁₂ + t₂₃ + t₁₃` commutes with its three terms
  have r1 : Commute (legPair K g 3 0 1 t) (legPair K g 3 0 2 t + legPair K g 3 1 2 t) :=
    commute_legPair_add K g hinv (by decide) (by decide) (by decide) t
  have r2 : Commute (legPair K g 3 1 2 t) (legPair K g 3 0 1 t + legPair K g 3 0 2 t) := by
    have h := commute_legPair_add K g hinv (i := (1 : Fin 3)) (j := 2) (l := 0) (by decide)
      (by decide) (by decide) t
    rwa [legPair_symm K g hsym 1 0, legPair_symm K g hsym 2 0] at h
  have r3 : Commute (legPair K g 3 0 2 t) (legPair K g 3 0 1 t + legPair K g 3 1 2 t) := by
    have h := commute_legPair_add K g hinv (i := (0 : Fin 3)) (j := 2) (l := 1) (by decide)
      (by decide) (by decide) t
    rwa [legPair_symm K g hsym 2 1] at h
  have hA : Commute (legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t)
      (legPair K g 3 0 1 t) := by
    have e : legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t =
        legPair K g 3 0 1 t + (legPair K g 3 0 2 t + legPair K g 3 1 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r1.symm
  have hB : Commute (legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t)
      (legPair K g 3 1 2 t) := by
    have e : legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t =
        legPair K g 3 1 2 t + (legPair K g 3 0 1 t + legPair K g 3 0 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r2.symm
  have hC : Commute (legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t)
      (legPair K g 3 0 2 t) := by
    have e : legPair K g 3 0 1 t + legPair K g 3 1 2 t + legPair K g 3 0 2 t =
        legPair K g 3 0 2 t + (legPair K g 3 0 1 t + legPair K g 3 1 2 t) := by abel
    rw [e]
    exact (Commute.refl _).add_left r3.symm
  rw [map_kzSeries_eq, map_kzSeries_eq, p1, p2, q1, q2, map_legs_expHalf, map_legs_expHalf,
    expHalf_eq_halfExp, PowerSeries.map_halfExp, comulAt_one_apply_legPair, kzSeries_eq,
    halfExp_eq_expSeries, halfExp_eq_expSeries, halfExp_eq_expSeries, smul_add]
  refine KZAssociator.eval_phi_hexagon _ _ _ ?_ ?_ ?_
  · rw [← smul_add, ← smul_add]
    exact (hA.smul_left _).smul_right _
  · rw [← smul_add, ← smul_add]
    exact (hB.smul_left _).smul_right _
  · rw [← smul_add, ← smul_add]
    exact (hC.smul_left _).smul_right _

end KZSeries

/-- For a symmetric invariant tensor `t`, the series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` satisfies the axioms of
an associator of `(g, t)`. -/
theorem isAlgAssociator_kzSeries [Algebra ℚ K] {t : g ⊗[K] g}
    (ht : IsSymmInvariantTensor K t) : IsAlgAssociator K g t (kzSeries K g t) where
  invariant := KZSeries.coeff_kzSeries_mem_invariants K g ht.2
  coeff_zero := by
    rw [KZSeries.kzSeries_eq]
    exact KZAssociator.coeff_zero_eval_phi _ _
  counit := KZSeries.counitAt_kzSeries K g t
  mul_swap := by
    rw [KZSeries.map_swap_kzSeries K g ht.1, KZSeries.kzSeries_eq]
    exact KZAssociator.eval_phi_swap_mul _ _
  swap_mul := by
    rw [KZSeries.map_swap_kzSeries K g ht.1, KZSeries.kzSeries_eq]
    exact KZAssociator.eval_phi_swap_mul _ _
  pentagon := KZSeries.pentagon_kzSeries K g ht
  hexagon := KZSeries.hexagon_kzSeries K g ht

end Associator

section Natural

variable (K : Type u) [CommRing K] [Algebra ℂ K] {g g' : Type u} [LieRing g] [LieAlgebra K g]
  [LieRing g'] [LieAlgebra K g']

namespace KZSeries

omit [Algebra ℂ K] in
/-- The homomorphism of tensor powers induced by a homomorphism `φ` of Lie algebras sends
`t_{ij}` to `((φ ⊗ φ) t)_{ij}`. -/
theorem mapTensorPower_legPair (φ : g →ₗ⁅K⁆ g') (n : ℕ) (i j : Fin n) (t : g ⊗[K] g) :
    mapTensorPower K φ n (legPair K g n i j t) =
      legPair K g' n i j (TensorProduct.map (φ : g →ₗ[K] g') (φ : g →ₗ[K] g') t) := by
  have h : ∀ (l : Fin n) (x : g), mapTensorPower K φ n (legι K g n l x) = legι K g' n l (φ x) :=
    fun l x => mapOn_legAt K (Fin n) φ l x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, legPair_tmul, legPair_tmul, map_mul, h, h]
    rfl
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

end KZSeries

/-- The series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` commutes with homomorphisms of Lie algebras. -/
theorem map_kzSeries (φ : g →ₗ⁅K⁆ g') (t : g ⊗[K] g) :
    PowerSeries.map (mapTensorPower K φ 3).toRingHom (kzSeries K g t) =
      kzSeries K g' (TensorProduct.map (φ : g →ₗ[K] g') (φ : g →ₗ[K] g') t) := by
  rw [KZSeries.map_kzSeries_eq, KZSeries.mapTensorPower_legPair, KZSeries.mapTensorPower_legPair,
    KZSeries.kzSeries_eq]

end Natural

end LieAlgebra
