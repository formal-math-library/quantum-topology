import Canon.Lemmas.Checks.QuantumAffine.Presentation
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# The quantum loop algebra by the relations of Hernandez

Hernandez presents the quantum loop algebra by the generators `x^±_{i,r}`, `h_{i,r}` and
`k_i^{±1}`, with the exponentials `exp (± (q - q⁻¹) ∑_{m ≥ 1} h_{i,±m} u ^ (±m))` and the brackets
`[h_{i,r}, x^±_{j,l}] = ± r⁻¹ [r B_ij]_q x^±_{j,r+l}`, `B_ij = d_i a_ij`. The library has the
factor `q_i - q_i⁻¹` and the quantum integers `[r a_ij]_{q_i}` of Chari and Pressley. The two
algebras are the same, and the elements `h_{i,r}` differ by the factor
`(q_i - q_i⁻¹) / (q - q⁻¹)`.

## Main definitions

* `Checks.QuantumAffine.Generators.IsLoop`: the relations of Hernandez, for elements of any algebra.

## Main results

* `Checks.QuantumAffine.Generators.isLoop_iff`: how they follow from those of Chari and Pressley.
* `Checks.QuantumAffine.isLoop_loopGenerators`, `Checks.QuantumAffine.existsUnique_loop_algHom`:
  the library's quantum loop algebra has the generators and relations of Hernandez.
-/

namespace Checks.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine Finset

namespace Generators

variable {I : Type*} {A : Type*} [Ring A] [Algebra ℂ A]
variable (G : Generators I A) (C : CartanDatum I) (q : ℂˣ)

/-- The element `φ^s_{i,r}` of Hernandez, the coefficient of `u ^ r` in
`k_i^s exp (s (q - q⁻¹) ∑_{m ≥ 1} h_{i,s m} u ^ (s m))`. -/
noncomputable def loopPhi (s : ℤˣ) (i : I) (r : ℤ) : A :=
  if 0 ≤ (s : ℤ) * r then ((G.k i ^ (s : ℤ) : Aˣ) : A) * expSeries (fun m : ℕ =>
    (((s : ℤ) : ℂ) * ((q : ℂ) - (q⁻¹ : ℂˣ))) • G.h i ((s : ℤ) * m)) r.natAbs
  else 0

/-- The defining relations of Hernandez for the quantum loop algebra. -/
structure IsLoop : Prop where
  /-- There is no central element. -/
  c_eq : G.c = 1
  /-- The `k_i` commute. -/
  k_k : ∀ i j, Commute (G.k i : A) (G.k j)
  /-- The `k_i` commute with the `h_{j,r}`. -/
  k_h : ∀ i j r, r ≠ 0 → Commute (G.k i : A) (G.h j r)
  /-- The `h_{i,r}` commute. -/
  h_h : ∀ i j r t, r ≠ 0 → t ≠ 0 → Commute (G.h i r) (G.h j t)
  /-- `k_i x^s_{j,r} = q_i^{s a_ij} x^s_{j,r} k_i`. -/
  k_x : ∀ (s : ℤˣ) i j r, (G.k i : A) * G.x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (G.x s j r * G.k i)
  /-- `[h_{i,r}, x^s_{j,l}] = s r⁻¹ [r B_ij]_q x^s_{j,r+l}`. -/
  h_x : ∀ (s : ℤˣ) i j r l, r ≠ 0 → ⁅G.h i r, G.x s j l⁆ =
    (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt q (r * (C.d i * C.cartan i j))) • G.x s j (r + l)
  /-- `(q_i - q_i⁻¹) [x^+_{i,r}, x^-_{i,l}] = φ^+_{i,r+l} - φ^-_{i,r+l}`. -/
  x_comm : ∀ i r l, ⁅G.x 1 i r, G.x (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (G.loopPhi q 1 i (r + l) - G.loopPhi q (-1) i (r + l))
  /-- `[x^+_{i,r}, x^-_{j,l}] = 0` for `i ≠ j`. -/
  x_ne : ∀ i j, i ≠ j → ∀ r l, ⁅G.x 1 i r, G.x (-1) j l⁆ = 0
  /-- The quadratic relation. -/
  x_x : ∀ (s : ℤˣ) i j r l, G.x s i (r + 1) * G.x s j l -
      ((q ^ ((s : ℤ) * (C.d i * C.cartan i j)) : ℂˣ) : ℂ) • (G.x s j l * G.x s i (r + 1)) =
    ((q ^ ((s : ℤ) * (C.d i * C.cartan i j)) : ℂˣ) : ℂ) • (G.x s i r * G.x s j (l + 1)) -
      G.x s j (l + 1) * G.x s i r
  /-- The relation of Drinfeld and Serre. -/
  serre : ∀ (s : ℤˣ) i j, i ≠ j → ∀ m : ℕ, (m : ℤ) = 1 - C.cartan i j → ∀ (r : Fin m → ℤ) (l : ℤ),
    ∑ π : Equiv.Perm (Fin m), ∑ t ∈ range (m + 1), ((-1 : ℂ) ^ t * qBinomial (qPow C q i) m t) •
      (((List.ofFn fun p => G.x s i (r (π p))).take t).prod * G.x s j l *
        ((List.ofFn fun p => G.x s i (r (π p))).drop t).prod) = 0

/-- The elements with each `h_{i,r}` multiplied by `a i`. -/
def rescale (a : I → ℂ) : Generators I A :=
  { G with h := fun i r => a i • G.h i r }

variable {G C q}

/-- The powers of `q_i` as powers of `q`. -/
theorem qPow_zpow (i j : I) (n : ℤ) :
    qPow C q i ^ (n * C.cartan i j) = q ^ (n * (C.d i * C.cartan i j)) := by
  rw [qPow, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

/-- The quantum integers of `q_i` and of `q`. -/
theorem mul_qInt (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (i j : I) (r : ℤ) :
    ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ *
      qInt q (r * (C.d i * C.cartan i j)) = qInt (qPow C q i) (r * C.cartan i j) := by
  have h1 := sub_inv_mul_qInt q (r * (C.d i * C.cartan i j))
  have h2 := sub_inv_mul_qInt (qPow C q i) (r * C.cartan i j)
  rw [← neg_mul, qPow_zpow, qPow_zpow, neg_mul, ← h1] at h2
  rw [mul_right_comm, ← h2, mul_right_comm, mul_inv_cancel₀ (hqi i), one_mul]

/-- The factor between the elements `h_{i,r}` of the two sources. -/
noncomputable abbrev factor (C : CartanDatum I) (q : ℂˣ) (i : I) : ℂ :=
  ((q : ℂ) - (q⁻¹ : ℂˣ)) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹

/-- The two sources have the same elements `φ^±_{i,r}`. -/
theorem phi_rescale (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (s : ℤˣ) (i : I)
    (r : ℤ) : (G.rescale (factor C q)).phi C q s i r = G.loopPhi q s i r := by
  rw [phi, loopPhi]
  congr 3
  funext m
  rw [rescale, smul_smul]
  congr 1
  rw [factor, mul_assoc, mul_left_comm _ ((q : ℂ) - _), mul_inv_cancel₀ (hqi i), mul_one]

/-- The relations of Hernandez are those of Chari and Pressley with `c^{1/2} = 1` and the elements
`h_{i,r}` multiplied by `(q - q⁻¹) / (q_i - q_i⁻¹)`. -/
theorem isLoop_iff (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)
    (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) :
    G.IsLoop C q ↔ G.c = 1 ∧ (G.rescale (factor C q)).IsDrinfeld C q := by
  have ha (i : I) : factor C q i ≠ 0 := mul_ne_zero hq (inv_ne_zero (hqi i))
  have hk (s : ℤˣ) (i j : I) (r : ℤ) : (G.k i : A) * G.x s j r * ((G.k i)⁻¹ : Aˣ) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • G.x s j r ↔
      (G.k i : A) * G.x s j r =
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (G.x s j r * G.k i) := by
    rw [← Units.mul_left_inj (G.k i), Units.inv_mul_cancel_right, smul_mul_assoc]
  have hcz (hc : G.c = 1) (n : ℤ) : ((G.c ^ n : Aˣ) : A) = 1 := by
    rw [hc, one_zpow, Units.val_one]
  constructor
  · intro h
    have hcz := hcz h.c_eq
    have hc : (G.c : A) = 1 := by rw [h.c_eq, Units.val_one]
    exact ⟨h.c_eq, {
      c_x := fun s i r => (hc ▸ Commute.one_left _ : Commute (G.c : A) _)
      c_h := fun i r hr => (hc ▸ Commute.one_left _ : Commute (G.c : A) _)
      c_k := fun i => (hc ▸ Commute.one_left _ : Commute (G.c : A) _)
      k_k := h.k_k
      k_h := fun i j r hr => (h.k_h i j r hr).smul_right _
      k_x := fun s i j r => (hk s i j r).2 (h.k_x s i j r)
      h_x := fun s i j r l hr => by
        change ⁅factor C q i • G.h i r, G.x s j l⁆ = _ • (((G.c ^ _ : Aˣ) : A) * G.x s j (r + l))
        rw [smul_lie', h.h_x s i j r l hr, smul_smul, hcz, one_mul, ← mul_qInt hqi]
        congr 1
        ring
      x_x := fun s i j r l => by
        have := h.x_x s i j r l
        rw [← qPow_zpow] at this
        exact this
      x_comm := fun i r l => by
        rw [phi_rescale hqi, phi_rescale hqi]
        change _ = _ • (((G.c ^ _ : Aˣ) : A) * _ - ((G.c ^ _ : Aˣ) : A) * _)
        rw [hcz, hcz, one_mul, one_mul]
        exact h.x_comm i r l
      x_ne := h.x_ne
      serre := h.serre }⟩
  · rintro ⟨hc, h⟩
    have hcz := hcz hc
    exact {
      c_eq := hc
      k_k := h.k_k
      k_h := fun i j r hr => (Commute.smul_right_iff₀ (ha j)).1 (h.k_h i j r hr)
      h_h := fun i j r t hr ht => by
        have := h.h_h hqi i j hr ht
        change ⁅factor C q i • G.h i r, factor C q j • G.h j t⁆ = ite _
          (_ • (((G.c ^ _ : Aˣ) : A) - ((G.c ^ _ : Aˣ) : A))) _ at this
        rw [hcz, hcz, sub_self, smul_zero, ite_self, smul_lie', lie_smul',
          smul_eq_zero_iff_right (ha i), smul_eq_zero_iff_right (ha j)] at this
        exact sub_eq_zero.1 this
      k_x := fun s i j r => (hk s i j r).1 (h.k_x s i j r)
      h_x := fun s i j r l hr => by
        have := h.h_x s i j r l hr
        change ⁅factor C q i • G.h i r, G.x s j l⁆ =
          _ • (((G.c ^ _ : Aˣ) : A) * G.x s j (r + l)) at this
        rw [smul_lie', hcz, one_mul, ← mul_qInt hqi] at this
        refine smul_right_injective A (ha i) (this.trans ?_)
        simp only [smul_smul]
        congr 1
        ring
      x_x := fun s i j r l => by
        have := h.x_x s i j r l
        rw [qPow_zpow] at this
        exact this
      x_comm := fun i r l => by
        have := h.x_comm i r l
        rw [phi_rescale hqi, phi_rescale hqi] at this
        change _ = _ • (((G.c ^ _ : Aˣ) : A) * _ - ((G.c ^ _ : Aˣ) : A) * _) at this
        rw [hcz, hcz, one_mul, one_mul] at this
        exact this
      x_ne := h.x_ne
      serre := h.serre }

end Generators

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The generators of Hernandez in the library's quantum loop algebra: the elements `h_{i,r}` are
multiplied by `(q_i - q_i⁻¹) / (q - q⁻¹)`. -/
noncomputable def loopGenerators : Generators I (QuantumLoop C q) :=
  ((generators C q).map (toLoop C q)).rescale fun i => (Generators.factor C q i)⁻¹

variable {C q}

/-- The element `h_{i,r}` of Hernandez is the library's element times
`(q_i - q_i⁻¹) / (q - q⁻¹)`. -/
theorem loopGenerators_h (i : I) (r : ℤ) : (loopGenerators C q).h i r =
    (Generators.factor C q i)⁻¹ • toLoop C q ((generators C q).h i r) :=
  rfl

/-- In the quantum loop algebra the central element `c^{1/2}` is `1`. -/
theorem loopGenerators_c : (loopGenerators C q).c = 1 :=
  Units.ext ((RingQuot.mkAlgHom_rel ℂ (s := LoopRel C q) (x := cHalf C q 1) (y := 1)
    ⟨rfl, rfl⟩).trans (map_one _))

/-- Multiplying the elements `h_{i,r}` of Hernandez by `(q - q⁻¹) / (q_i - q_i⁻¹)` gives back the
images of the library's generators. -/
theorem rescale_loopGenerators (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)
    (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) :
    (loopGenerators C q).rescale (Generators.factor C q) = (generators C q).map (toLoop C q) := by
  rw [loopGenerators, Generators.rescale, Generators.rescale]
  congr 1
  funext i r
  exact smul_inv_smul₀ (mul_ne_zero hq (inv_ne_zero (hqi i))) _

/-- The library's quantum loop algebra has the relations of Hernandez. -/
theorem isLoop_loopGenerators (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)
    (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) :
    (loopGenerators C q).IsLoop C q := by
  rw [Generators.isLoop_iff hq hqi, rescale_loopGenerators hq hqi]
  exact ⟨loopGenerators_c, (isDrinfeld_generators C q).map _⟩

/-- **The quantum loop algebra of Hernandez.** Elements of any algebra with the relations of the
source are the images of the generators of the library's quantum loop algebra under a unique
algebra map. -/
theorem existsUnique_loop_algHom {A : Type*} [Ring A] [Algebra ℂ A] {G : Generators I A}
    (hq : (q : ℂ) - (q⁻¹ : ℂˣ) ≠ 0)
    (hqi : ∀ i, (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0) (hG : G.IsLoop C q) :
    ∃! f : QuantumLoop C q →ₐ[ℂ] A,
      (∀ s i r, f ((loopGenerators C q).x s i r) = G.x s i r) ∧
      (∀ i r, r ≠ 0 → f ((loopGenerators C q).h i r) = G.h i r) ∧
      ∀ i, f ((loopGenerators C q).k i) = G.k i := by
  have ha (i : I) : Generators.factor C q i ≠ 0 := mul_ne_zero hq (inv_ne_zero (hqi i))
  obtain ⟨hc, hG'⟩ := (Generators.isLoop_iff hq hqi).1 hG
  obtain ⟨f, ⟨hx, hh, hk, hfc⟩, huniq⟩ := existsUnique_algHom hqi hG'
  have hrel : ∀ ⦃u v⦄, LoopRel C q u v → f u = f v := by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one]
    exact hfc.trans (congrArg Units.val hc)
  obtain ⟨F, hF⟩ : ∃ F : QuantumLoop C q →ₐ[ℂ] A, ∀ a, F (toLoop C q a) = f a :=
    ⟨RingQuot.liftAlgHom ℂ ⟨f, hrel⟩, fun a => RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _⟩
  refine ⟨F, ⟨fun s i r => (hF _).trans (hx s i r), fun i r hr => ?_,
    fun i => (hF _).trans (hk i)⟩, ?_⟩
  · rw [loopGenerators_h, map_smul, hF, hh i r hr]
    exact inv_smul_smul₀ (ha i) _
  · rintro f' ⟨hx', hh', hk'⟩
    apply RingQuot.ringQuot_ext'
    refine (huniq (f'.comp (toLoop C q)) ⟨hx', fun i r hr => ?_, hk', ?_⟩).trans
      (AlgHom.ext fun a => (hF a).symm)
    · have := hh' i r hr
      rw [loopGenerators_h, map_smul] at this
      exact (inv_smul_eq_iff₀ (ha i)).1 this
    · refine (congrArg f' (congrArg Units.val (loopGenerators_c (C := C) (q := q)))).trans ?_
      rw [Units.val_one, map_one]
      exact (congrArg Units.val hc).symm

end Checks.QuantumAffine
