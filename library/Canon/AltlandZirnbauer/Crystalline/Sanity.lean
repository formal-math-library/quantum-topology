import Canon.AltlandZirnbauer.Crystalline
import Canon.AltlandZirnbauer.BandInsulator.Sanity
import Canon.AltlandZirnbauer.SymmetryClass.Sanity
import Canon.Lemmas.AltlandZirnbauer.HalfShift
import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.FurtherTheory.SpaceGroup
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for crystallographic symmetry

The Real torus of momenta and lattices times the ten classes; no symmetry is the product of its
lattice with two of them.  Discrete cocompact groups of isometries with signs, such as the space
groups and the magnetic ones, are crystals whose lattice consists of the translations without signs.
A chain of alternating spins has half translations outside the lattice, and a plane crystal with a
glide reflection is not symmorphic.  Lines over the cubic crystal with inversion show what
restriction along the section is.
-/

noncomputable section

open KTheory AltlandZirnbauer.BandSanity FurtherTheory

namespace AltlandZirnbauer.CrystallineSanity

variable {d : ℕ}

/-! ### The Real torus -/

section RealTorus

variable (σ : LatticeSymmetry d)

/-- A character of the lattice as a point of the Real torus. -/
abbrev torusPoint (χ : σ.Torus) : σ.realTorus.carrier := χ

theorem realTorus_conj_ofAngles (k : Fin d → ℝ) :
    σ.realTorus.conj (torusPoint σ (BrillouinTorus.ofAngles σ.basis k)) =
      torusPoint σ (BrillouinTorus.ofAngles σ.basis (-k)) := by
  refine DFunLike.ext (F := σ.Torus) _ _ fun n => ?_
  show (Circle.exp _)⁻¹ = Circle.exp _
  rw [← Circle.exp_neg]
  simp [Finset.sum_neg_distrib]

/-- The fixed momenta are the characters of square one. -/
theorem realTorus_fixed_iff (χ : σ.Torus) :
    σ.realTorus.conj (torusPoint σ χ) = torusPoint σ χ ↔ ∀ n, χ n * χ n = 1 := by
  constructor
  · intro h n
    exact inv_eq_iff_mul_eq_one.1 (DFunLike.congr_fun (F := σ.Torus) h n)
  · exact fun h => DFunLike.ext (F := σ.Torus) _ _ fun n => inv_eq_iff_mul_eq_one.2 (h n)

/-- Momenta with half-integral angles are fixed. -/
theorem realTorus_fixed_half (k : Fin d → ℤ) :
    σ.realTorus.conj (torusPoint σ (BrillouinTorus.ofAngles σ.basis fun j => (k j : ℝ) / 2)) =
      torusPoint σ (BrillouinTorus.ofAngles σ.basis fun j => (k j : ℝ) / 2) := by
  rw [realTorus_conj_ofAngles]
  refine (ofAngles_periodic σ.basis _ k).symm.trans (congrArg _ (funext fun j => ?_))
  simp only [Pi.neg_apply]
  ring

/-- A quarter turn in one direction is not fixed. -/
theorem realTorus_not_fixed (j : Fin d) :
    σ.realTorus.conj (torusPoint σ (BrillouinTorus.ofAngles σ.basis (Pi.single j (1 / 4)))) ≠
      torusPoint σ (BrillouinTorus.ofAngles σ.basis (Pi.single j (1 / 4))) := by
  intro h
  have h₁ := congrArg (fun z : Circle => (z : ℂ))
    ((realTorus_fixed_iff σ _).1 h (σ.basis (Multiplicative.ofAdd (Pi.single j 1))))
  simp only [Circle.coe_mul, Circle.coe_one] at h₁
  rw [ofAngles_val, Finset.prod_eq_single j ?_ (fun h => absurd (Finset.mem_univ j) h),
    ← Complex.exp_add] at h₁
  · simp only [coord, MulEquiv.symm_apply_apply, toAdd_ofAdd, Pi.single_eq_same] at h₁
    push_cast at h₁
    rw [show (2 : ℂ) * Real.pi * Complex.I * 1 * (1 / 4) + 2 * Real.pi * Complex.I * 1 * (1 / 4) =
      Real.pi * Complex.I by ring, Complex.exp_pi_mul_I] at h₁
    norm_num at h₁
  · intro i _ hi
    simp [coord, hi]

end RealTorus

/-- In dimension one the involution of the Real torus moves some momentum. -/
theorem realTorus_moves :
    ∀ σ : LatticeSymmetry 1, ∃ χ : σ.realTorus.carrier, σ.realTorus.conj χ ≠ χ :=
  fun σ => ⟨_, realTorus_not_fixed σ 0⟩

/-! ### Lattices times the ten classes -/

section Classes

/-- The extension of the symmetries of a class. -/
abbrev classExtension (L : CartanLabel) : TwistedExtension (restrictedSign L.symmetries) :=
  Sanity.model L.symmetries (L.timeReversalSquare.getD 1) (L.particleHoleSquare.getD 1)

/-- The sign `c` on the symmetries of a class. -/
abbrev classParity (L : CartanLabel) : L.symmetries →* ℤˣ :=
  hamiltonianSign.comp L.symmetries.subtype

/-- The lattice times the symmetries of a class. -/
abbrev productClass (d : ℕ) (L : CartanLabel) : LatticeSymmetry d :=
  product d (restrictedSign L.symmetries) (classParity L) (classExtension L)

theorem productClass_isProduct (L : CartanLabel) :
    (productClass d L).IsProductWithClass L := by
  refine ⟨MonoidHom.snd _ _,
    { toFun := fun g => ⟨(g.1, 1), rfl⟩
      map_one' := rfl
      map_mul' := fun g h => Subtype.ext (Prod.ext rfl (one_mul 1).symm) },
    ⟨fun g h hgh => ?_, fun ⟨n, a⟩ => ⟨(n.1.1, a), ?_⟩⟩,
    fun n => ⟨Subtype.ext (Prod.ext rfl n.2.symm), n.2⟩, fun _ => rfl, fun _ => rfl,
    classExtension L, Sanity.model_describes L, MonoidHom.snd _ _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hgh
    exact Prod.ext (congrArg (fun x => x.1.1) h₁) h₂
  · exact Prod.ext (Subtype.ext (Prod.ext rfl n.2.symm)) rfl

/-- **Value: one complex Clifford generator gives zero.** For the chiral class at a point, where
the one non-trivial element is linear and odd, every pair of gradations has the zero class. -/
theorem karoubiK_point_chiral : Subsingleton (KaroubiK (productClass 0 .AIII).twist) :=
  (KTheory.TwistedSanity.karoubiK_point_complex (productClass_isProduct .AIII) (s := 1) rfl).2 rfl

/-- Time reversal in the symmetries of class AI. -/
abbrev reverseAI : CartanLabel.symmetries (.real .AI) :=
  ⟨timeReversal, Subgroup.mem_zpowers _⟩

/-- A product with the chiral class has a symmetry reversing the Hamiltonian. -/
theorem product_chiral_parity {σ : LatticeSymmetry d} :
    σ.IsProductWithClass .AIII → σ.hamiltonian ≠ 1 := by
  rintro ⟨p, q, hpq, -, -, hc, -⟩ h₁
  obtain ⟨g, hg⟩ := hpq.2 (1, ⟨chiral, Subgroup.mem_zpowers _⟩)
  have h := hc g
  rw [h₁, show p g = _ from congrArg Prod.snd hg] at h
  exact absurd h (by simp [chiral])

/-- **A product with a class acts on the torus through the sign `φ` alone**: a unitary symmetry
fixes every momentum, an antiunitary one acts by the involution of the Real torus. -/
theorem isProduct_momentumAct {σ : LatticeSymmetry d} {L : CartanLabel} :
    σ.IsProductWithClass L → ∀ (g : σ.sym) (χ : σ.Torus),
      (σ.antiunitary g = 1 → σ.momentumAct g χ = χ) ∧
        (σ.antiunitary g = -1 → σ.momentumAct g χ = σ.realTorus.conj χ) := by
  rintro ⟨p, q, hpq, hn, -⟩ g χ
  have hc (n : σ.translations) : σ.conjTranslation g⁻¹ n = n := by
    refine Subtype.ext ?_
    show g⁻¹ * n * g⁻¹⁻¹ = n
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    refine hpq.1 (Prod.ext (σ.basis.symm.injective ?_) ?_)
    · simp [mul_comm]
    · simp [(hn n).2]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> refine DFunLike.ext (F := σ.Torus) _ _ fun n => ?_ <;>
    rw [LatticeSymmetry.momentumAct_apply, hc, h]
  · exact zpow_one _
  · exact zpow_neg_one _

theorem AI_not_A : ¬ (productClass d (.real .AI)).IsProductWithClass .A := by
  rintro ⟨p, q, -, -, hφ, -⟩
  have h := hφ (1, reverseAI)
  rw [Subgroup.mem_bot.1 (p (1, reverseAI)).2, map_one] at h
  exact absurd h (by simp [timeReversal])

/-- The square of the lift of time reversal separates AI from AII. -/
theorem AI_not_AII : ¬ (productClass d (.real .AI)).IsProductWithClass (.real .AII) := by
  rintro ⟨p, q, -, -, hφ, -, τ, hτ, F, hF, hp, -⟩
  let g : (productClass d (.real .AI)).sym := (1, reverseAI)
  have hpg : ((p g : CartanLabel.symmetries (.real .AII)) : KleinGroup) = timeReversal := by
    rcases (Sanity.mem_zpowers_klein timeReversal _).1 (p g).2 with h | h
    · have h' := hφ g
      rw [h] at h'
      exact absurd h' (by simp [g, timeReversal])
    · exact h
  let x : Sanity.Model (CartanLabel.symmetries (.real .AI)) 1 1 := ⟨reverseAI, 1⟩
  let e : (productClass d (.real .AI)).extension.carrier := (1, x)
  have hsq : x * x = Sanity.Model.incl (signCircle 1) :=
    Sanity.timeReversal_square _ 1 1 reverseAI rfl x rfl
  have hee : e * e = (productClass d (.real .AI)).extension.ext.inl (signCircle 1) :=
    Prod.ext (one_mul 1) hsq
  have h₁ := hτ.2.1 (p g) (-1) rfl hpg (F e) (hp e)
  rw [← map_mul, hee, hF] at h₁
  exact absurd (Sanity.signCircle_injective (τ.ext.inl_injective h₁)) (by decide)

/-- A product with class AII has an antiunitary symmetry all of whose lifts have square `-1`. -/
theorem product_AII_square {σ : LatticeSymmetry d} :
    σ.IsProductWithClass (.real .AII) →
      ∃ g, σ.antiunitary g = -1 ∧ σ.extension.HasLiftSquare g (-1) := by
  rintro ⟨p, q, hpq, -, hφ, -, τ, hτ, F, hF, hp, -⟩
  obtain ⟨g, hg⟩ := hpq.2 (1, ⟨timeReversal, Subgroup.mem_zpowers _⟩)
  have hpg : p g = ⟨timeReversal, Subgroup.mem_zpowers _⟩ := congrArg Prod.snd hg
  have hgg : g * g = 1 := hpq.1 <| by
    refine Prod.ext ?_ ?_
    · show q (g * g) = q 1
      rw [map_mul, show q g = 1 from congrArg Prod.fst hg, mul_one, map_one]
    · show p (g * g) = p 1
      rw [map_mul, map_one, hpg]
      exact Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _))
  refine ⟨g, ?_, fun e he => ?_⟩
  · rw [hφ, hpg]
    simp [timeReversal]
  · obtain ⟨z, hz⟩ := σ.extension.exists_mul_self_eq_inl he hgg
    have h₁ := hτ.2.1 (p g) (-1) rfl (congrArg Subtype.val hpg) (F e) ((hp e).trans (by rw [he]))
    rw [← map_mul, hz, hF] at h₁
    rw [hz, τ.ext.inl_injective h₁]

/-- In a product with a class the signs of the elements of square one are the symmetries of the
class, and the lifts of such elements have its squares. -/
theorem product_squares {σ : LatticeSymmetry d} {L : CartanLabel} (h : σ.IsProductWithClass L) :
    (∀ k, k ∈ L.symmetries ↔ ∃ g, g * g = 1 ∧ (σ.antiunitary g, σ.hamiltonian g) = k) ∧
      ∀ g, g * g = 1 →
        ((σ.antiunitary g, σ.hamiltonian g) = timeReversal →
          ∀ ε ∈ L.timeReversalSquare, σ.extension.HasLiftSquare g ε) ∧
        ((σ.antiunitary g, σ.hamiltonian g) = particleHole →
          ∀ ε ∈ L.particleHoleSquare, σ.extension.HasLiftSquare g ε) := by
  obtain ⟨p, q, hpq, -, hφ, hc, τ, hτ, F, hF, hp, -⟩ := h
  have hs (g) : (σ.antiunitary g, σ.hamiltonian g) = (p g : KleinGroup) :=
    Prod.ext (hφ g) (hc g)
  have hlift {g ε} (hg : g * g = 1) (h : τ.HasLiftSquare (p g) ε) :
      σ.extension.HasLiftSquare g ε := fun e he => by
    obtain ⟨z, hz⟩ := σ.extension.exists_mul_self_eq_inl he hg
    have h₁ := h (F e) ((hp e).trans (by rw [he]))
    rw [← map_mul, hz, hF] at h₁
    rw [hz, τ.ext.inl_injective h₁]
  refine ⟨fun k => ⟨fun hk => ?_, fun ⟨g, _, hg⟩ => hg ▸ hs g ▸ (p g).2⟩, fun g hg =>
    ⟨fun h ε hε => hlift hg (hτ.2.1 _ ε hε ((hs g).symm.trans h)),
      fun h ε hε => hlift hg (hτ.2.2 _ ε hε ((hs g).symm.trans h))⟩⟩
  obtain ⟨g, hg⟩ := hpq.2 (1, ⟨k, hk⟩)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hg
  refine ⟨g, hpq.1 (Prod.ext ?_ ?_), (hs g).trans (congrArg Subtype.val h₂)⟩
  · show q (g * g) = q 1
    rw [map_mul, show q g = 1 from h₁, mul_one, map_one]
  · show p (g * g) = p 1
    rw [map_mul, map_one]
    exact Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _))

/-- **A symmetry is the product of its lattice with at most one of the ten classes.** -/
theorem isProductWithClass_unique {σ : LatticeSymmetry d} {L L' : CartanLabel}
    (h : σ.IsProductWithClass L) (h' : σ.IsProductWithClass L') : L = L' := by
  obtain ⟨hL, hs⟩ := product_squares h
  obtain ⟨hL', hs'⟩ := product_squares h'
  have hA (k) : k ∈ L.symmetries ↔ k ∈ L'.symmetries := (hL k).trans (hL' k).symm
  have hsq {a b : Option ℤˣ} (k : KleinGroup) (ha : k ∈ L.symmetries ↔ a.isSome)
      (hb : k ∈ L'.symmetries ↔ b.isSome)
      (h : ∀ g, g * g = 1 → (σ.antiunitary g, σ.hamiltonian g) = k →
        (∀ ε ∈ a, σ.extension.HasLiftSquare g ε) ∧ ∀ ε ∈ b, σ.extension.HasLiftSquare g ε) :
      a = b := by
    by_cases hk : k ∈ L.symmetries
    · obtain ⟨g, hg, hgk⟩ := (hL k).1 hk
      obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (ha.1 hk)
      obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (hb.1 ((hA k).1 hk))
      exact congrArg some
        (Sanity.liftSquare_unique _ g ((h g hg hgk).1 x rfl) ((h g hg hgk).2 y rfl))
    · rw [Option.not_isSome_iff_eq_none.1 (mt ha.2 hk),
        Option.not_isSome_iff_eq_none.1 (mt hb.2 (mt (hA k).2 hk))]
  have hT := hsq timeReversal (Sanity.mem_symmetries L).1 (Sanity.mem_symmetries L').1
    fun g hg hk => ⟨(hs g hg).1 hk, (hs' g hg).1 hk⟩
  have hC := hsq particleHole (Sanity.mem_symmetries L).2 (Sanity.mem_symmetries L').2
    fun g hg hk => ⟨(hs g hg).2 hk, (hs' g hg).2 hk⟩
  have hAIII (h : chiral ∈ CartanLabel.symmetries .AIII ↔ chiral ∈ CartanLabel.symmetries .A) :
      False := absurd (Subgroup.mem_bot.1 (h.1 (Subgroup.mem_zpowers _))) (by decide)
  obtain h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ L L' : CartanLabel,
    L.timeReversalSquare = L'.timeReversalSquare → L.particleHoleSquare = L'.particleHoleSquare →
      L = L' ∨ L = .A ∧ L' = .AIII ∨ L = .AIII ∧ L' = .A) L L' hT hC
  exacts [h, (hAIII (hA _).symm).elim, (hAIII (hA _)).elim]

end Classes

/-! ### Actions of a lattice symmetry -/

section Actions

/-- An isometry that adds one vector to every point. -/
def IsTranslation (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ v, ∀ x, f x = x + v

variable (σ : LatticeSymmetry d)
  (f : σ.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
  {V : σ.translations → EuclideanSpace ℝ (Fin d)}

/-- A lattice symmetry whose translations act as a lattice of translations, which holds those by
elements without signs. -/
def ofLattice (hV : ∀ (n : σ.translations) x, f n x = x + V n)
    (hb : LinearIndependent ℝ fun j : Fin d => V (σ.basis (Multiplicative.ofAdd (Pi.single j 1))))
    (hT : ∀ g v, (∀ x, f g x = x + v) → σ.antiunitary g = 1 → σ.hamiltonian g = 1 →
      ∃ n, V n = v) : CrystallographicSymmetry d :=
  have := σ.finiteIndex
  { lattice := σ
    isometry := f
    finite_ker := LatticeAction.finite_ker hV hb
    discrete_range := LatticeAction.finite_range hV hb
    cocompact_range := LatticeAction.exists_near hV hb
    vector := V
    isometry_translation := hV
    linearIndependent_vector := hb
    exists_vector_eq := hT }

/-- **What has to be checked.** A cocompact action of a lattice symmetry by isometries is a
crystallographic symmetry exactly if its lattice acts by translations, and any other element without
signs that does so moves space as one of the lattice. -/
theorem crystal_iff :
    (∃ C : CrystallographicSymmetry d, (⟨C.lattice, C.isometry⟩ : Σ τ : LatticeSymmetry d,
        τ.sym →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) = ⟨σ, f⟩) ↔
      (∃ R : ℝ, ∀ x, ∃ g, dist x (f g 0) ≤ R) ∧ (∀ n ∈ σ.translations, IsTranslation (f n)) ∧
        ∀ g, IsTranslation (f g) → σ.antiunitary g = 1 → σ.hamiltonian g = 1 →
          ∃ n ∈ σ.translations, f n = f g := by
  constructor
  · rintro ⟨C, h⟩
    cases h
    refine ⟨C.cocompact_range, fun n hn => ⟨_, C.isometry_translation ⟨n, hn⟩⟩,
      fun g ⟨v, hv⟩ hφ hc => ?_⟩
    obtain ⟨n, rfl⟩ := C.exists_vector_eq g v hv hφ hc
    exact ⟨n, n.2, IsometryEquiv.ext fun x => (C.isometry_translation n x).trans (hv x).symm⟩
  · rintro ⟨hcc, hn, hT⟩
    choose V hV using fun n : σ.translations => hn n n.2
    have := σ.finiteIndex
    refine ⟨ofLattice σ f hV (LatticeAction.linearIndependent_vector hV hcc)
      fun g v hv hφ hc => ?_, rfl⟩
    obtain ⟨n, hn, h⟩ := hT g ⟨v, hv⟩ hφ hc
    exact ⟨⟨n, hn⟩, add_left_cancel (a := (0 : EuclideanSpace ℝ (Fin d)))
      (by rw [← hV, ← hv, ← h])⟩

end Actions

/-! ### Cubic lattices -/

section Cubic

/-- The vector of a lattice point. -/
def latticeVector (n : Multiplicative (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => (n.toAdd j : ℝ)

theorem latticeVector_mul (m n : Multiplicative (Fin d → ℤ)) :
    latticeVector (m * n) = latticeVector m + latticeVector n := by
  ext j
  simp [latticeVector]

theorem latticeVector_basis :
    (fun j : Fin d => latticeVector (Multiplicative.ofAdd (Pi.single j 1))) =
      EuclideanSpace.basisFun (Fin d) ℝ := by
  funext j
  ext i
  rcases eq_or_ne i j with rfl | h <;> simp [latticeVector, *]

/-- A sign times the identity followed by a translation. -/
def affine (s : ℤˣ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) where
  toFun x := ((s : ℤ) : ℝ) • x + v
  invFun x := ((s : ℤ) : ℝ) • (x - v)
  left_inv x := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  right_inv x := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [dist_eq_norm, ← norm_neg (x - y), neg_add_eq_sub]

theorem affine_apply (s : ℤˣ) (v x : EuclideanSpace ℝ (Fin d)) :
    affine s v x = ((s : ℤ) : ℝ) • x + v := rfl

/-- The inversion of the lattice. -/
def inversionAut (d : ℕ) : ℤˣ →* MulAut (Multiplicative (Fin d → ℤ)) :=
  BandSanity.signHom (MulEquiv.inv _) (MulEquiv.ext fun n => inv_inv n)

theorem latticeVector_inversion (s : ℤˣ) (n : Multiplicative (Fin d → ℤ)) :
    latticeVector (inversionAut d s n) = ((s : ℤ) : ℝ) • latticeVector n := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> ext j <;>
    simp [inversionAut, BandSanity.signHom, latticeVector]

/-- The group of the cubic lattice with inversion. -/
abbrev InversionGroup (d : ℕ) : Type := Multiplicative (Fin d → ℤ) ⋊[inversionAut d] ℤˣ

/-- The cubic lattice with inversion, acting linearly. -/
abbrev inversion (d : ℕ) : LatticeSymmetry d where
  sym := InversionGroup d
  antiunitary := 1
  hamiltonian := 1
  translations := SemidirectProduct.rightHom.ker
  normal := MonoidHom.normal_ker _
  finiteIndex := Subgroup.finiteIndex_ker _
  basis :=
    { toFun := fun n => ⟨SemidirectProduct.inl n, SemidirectProduct.rightHom_inl n⟩
      invFun := fun g => g.1.left
      left_inv := fun n => rfl
      right_inv := fun g => Subtype.ext (SemidirectProduct.ext rfl g.2.symm)
      map_mul' := fun m n => Subtype.ext (map_mul SemidirectProduct.inl m n) }
  antiunitary_translation _ _ := rfl
  hamiltonian_translation _ _ := rfl
  extension :=
    { carrier := Circle × InversionGroup d
      ext :=
        { inl := MonoidHom.inl Circle (InversionGroup d)
          rightHom := MonoidHom.snd Circle (InversionGroup d)
          inl_injective := fun z w h => congrArg Prod.fst h
          range_inl_eq_ker_rightHom := by
            ext ⟨z, g⟩
            constructor
            · rintro ⟨w, hw⟩
              exact (congrArg Prod.snd hw).symm
            · intro h
              exact ⟨z, Prod.ext rfl (Eq.symm h)⟩
          rightHom_surjective := fun g => ⟨(1, g), rfl⟩ }
      conj_inl := fun e z => by
        refine Prod.ext ?_ ?_
        · show e.1 * z * e.1⁻¹ = signAct 1 z
          simp [signAct]
        · show e.2 * 1 * e.2⁻¹ = 1
          simp }
  splitting := (MonoidHom.inr Circle (InversionGroup d)).comp (Subgroup.subtype _)
  rightHom_splitting _ := rfl
  conj_splitting e n := by
    refine Prod.ext ?_ rfl
    show e.1 * 1 * e.1⁻¹ = 1
    simp

/-- Inversion reverses momentum although it is unitary. -/
theorem inversion_momentumAct (χ : (inversion d).Torus) (n : (inversion d).translations) :
    (inversion d).momentumAct (SemidirectProduct.inr (-1 : ℤˣ)) χ n = (χ n)⁻¹ := by
  have h : (inversion d).conjTranslation (SemidirectProduct.inr (-1 : ℤˣ))⁻¹ n = n⁻¹ := by
    obtain ⟨m, rfl⟩ := (inversion d).basis.surjective n
    refine Subtype.ext ?_
    show (SemidirectProduct.inr (-1 : ℤˣ))⁻¹ * SemidirectProduct.inl m *
      ((SemidirectProduct.inr (-1 : ℤˣ))⁻¹)⁻¹ = (SemidirectProduct.inl m : InversionGroup d)⁻¹
    simp only [← map_inv]
    rw [← SemidirectProduct.inl_aut]
    simp [inversionAut, BandSanity.signHom]
  rw [LatticeSymmetry.momentumAct_apply, h]
  show signAct 1 _ = _
  rw [show χ n⁻¹ = (χ n)⁻¹ from MonoidHom.map_inv (χ : _ →* Circle) n]
  simp [signAct]

/-- The isometries of the cubic lattice with inversion. -/
def inversionIsometry (d : ℕ) :
    InversionGroup d →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) where
  toFun g := affine g.right (latticeVector g.left)
  map_one' := IsometryEquiv.ext fun x => by
    rw [affine_apply]
    simp [latticeVector]
    rfl
  map_mul' g h := IsometryEquiv.ext fun x => by
    rw [IsometryEquiv.mul_apply, affine_apply, affine_apply, affine_apply,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right, latticeVector_mul,
      latticeVector_inversion, Units.val_mul, Int.cast_mul, mul_smul, smul_add]
    abel

theorem inversionIsometry_translation (n : (inversion d).translations) (x) :
    inversionIsometry d n x = x + latticeVector n.1.left := by
  show affine n.1.right (latticeVector n.1.left) x = _
  rw [show n.1.right = 1 from n.2, affine_apply]
  simp

/-- Inversion followed by a translation is no translation in positive dimension. -/
theorem inversionIsometry_right {g : InversionGroup d} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ x, inversionIsometry d g x = x + v) (j : Fin d) : g.right = 1 := by
  rcases Int.units_eq_one_or g.right with h | h
  · exact h
  · exfalso
    have h₁ := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) (hv 0)
    have h₂ := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z j) (hv (WithLp.toLp 2 fun _ => 1))
    change (affine _ (latticeVector _) 0) j = (0 + v) j at h₁
    change (affine _ (latticeVector _) (WithLp.toLp 2 fun _ => 1)) j = _ at h₂
    simp [affine_apply, h] at h₁ h₂
    linarith

/-- The cubic crystal with inversion. -/
def inversionCrystal (d : ℕ) : CrystallographicSymmetry d :=
  ofLattice (inversion d) (inversionIsometry d) inversionIsometry_translation (by
    show LinearIndependent ℝ fun j : Fin d => latticeVector (Multiplicative.ofAdd (Pi.single j 1))
    rw [latticeVector_basis]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent)
    fun g v hv _ _ => by
      rcases isEmpty_or_nonempty (Fin d) with _ | ⟨⟨j⟩⟩
      · exact ⟨1, Subsingleton.elim _ _⟩
      · have hg : g ∈ (inversion d).translations := inversionIsometry_right hv j
        exact ⟨⟨g, hg⟩, add_left_cancel (a := (0 : EuclideanSpace ℝ (Fin d)))
          ((inversionIsometry_translation ⟨g, hg⟩ 0).symm.trans (hv 0))⟩

theorem crystal_exists : Nonempty (CrystallographicSymmetry 1) := ⟨inversionCrystal 1⟩

/-- A symmetry outside the lattice may turn space, such as inversion. -/
theorem exists_inversion (d : ℕ) :
    ∃ C : CrystallographicSymmetry d, ∃ g, ∀ x, C.isometry g x = -x :=
  ⟨inversionCrystal d, SemidirectProduct.inr (-1), fun x => by
    show affine (-1) (latticeVector 1) x = -x
    rw [affine_apply, show latticeVector (1 : Multiplicative (Fin d → ℤ)) = 0 by
      ext j; simp [latticeVector]]
    simp⟩

/-- The symmorphic structure of the cubic lattice with inversion. -/
def inversionSymmorphic (d : ℕ) : (inversion d).Symmorphic where
  point := ℤˣ
  proj := SemidirectProduct.rightHom
  sec := SemidirectProduct.inr
  proj_sec g := rfl
  ker_proj := rfl
  antiunitary := 1
  hamiltonian := 1
  antiunitary_proj _ := rfl
  hamiltonian_proj _ := rfl
  extension :=
    { carrier := Circle × ℤˣ
      ext :=
        { inl := MonoidHom.inl Circle ℤˣ
          rightHom := MonoidHom.snd Circle ℤˣ
          inl_injective := fun z w h => congrArg Prod.fst h
          range_inl_eq_ker_rightHom := by
            ext ⟨z, g⟩
            constructor
            · rintro ⟨w, hw⟩
              exact (congrArg Prod.snd hw).symm
            · intro h
              exact ⟨z, Prod.ext rfl (Eq.symm h)⟩
          rightHom_surjective := fun g => ⟨(1, g), rfl⟩ }
      conj_inl := fun e z => by
        refine Prod.ext ?_ ?_
        · show e.1 * z * e.1⁻¹ = signAct 1 z
          simp [signAct]
        · show e.2 * 1 * e.2⁻¹ = 1
          simp }
  map := (MonoidHom.id Circle).prodMap SemidirectProduct.rightHom
  map_inl z := Prod.ext rfl rfl
  rightHom_map e := rfl
  map_splitting n := Prod.ext rfl n.2

theorem inversion_twist_act (χ : (inversion d).Torus) (n : (inversion d).translations) :
    BrillouinTorus.eval n ((inversionSymmorphic d).twist.act (-1 : ℤˣ) χ) = (χ n)⁻¹ :=
  inversion_momentumAct χ n

end Cubic

/-! ### Laws -/

section Laws

/-- Different translations of the lattice have different vectors. -/
theorem vector_injective (C : CrystallographicSymmetry d) : Function.Injective C.vector :=
  LatticeAction.vector_injective C.isometry_translation C.linearIndependent_vector

/-- A translation of the lattice moves every point. -/
theorem translation_moves (C : CrystallographicSymmetry d) {n : C.lattice.translations} (hn : n ≠ 1)
    (x : EuclideanSpace ℝ (Fin d)) : C.isometry n x ≠ x := by
  intro h
  rw [C.isometry_translation, add_eq_left] at h
  refine hn (vector_injective C (h.trans (add_left_cancel (a := x) ?_)))
  rw [← C.isometry_translation, add_zero]
  exact (congrArg (· x) (map_one C.isometry)).symm

variable {σ : LatticeSymmetry d} (s : σ.Symmorphic)

/-- Every element is a translation times a point-group element, uniquely. -/
theorem symmorphic_decomposition (g : σ.sym) :
    ∃! p : σ.translations × s.point, g = p.1 * s.sec p.2 := by
  have h : g * (s.sec (s.proj g))⁻¹ ∈ σ.translations := by
    rw [← s.ker_proj, MonoidHom.mem_ker, map_mul, map_inv, s.proj_sec, mul_inv_cancel]
  refine ⟨(⟨_, h⟩, s.proj g), (inv_mul_cancel_right g _).symm, fun ⟨n, k⟩ hp => ?_⟩
  have hn : s.proj n = 1 := by
    rw [← MonoidHom.mem_ker, s.ker_proj]
    exact n.2
  subst hp
  refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [hn, s.proj_sec]

include s in
/-- A symmetry group without elements of finite order is symmorphic only if it consists of
translations. -/
theorem translations_eq_top (h : ∀ g : σ.sym, IsOfFinOrder g → g = 1) : σ.translations = ⊤ := by
  have : Finite s.point := by
    have : σ.translations.FiniteIndex := σ.finiteIndex
    have : s.proj.ker.FiniteIndex := s.ker_proj.symm ▸ this
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective s.proj
      fun k => ⟨s.sec k, s.proj_sec k⟩).toEquiv
  rw [← s.ker_proj, eq_top_iff]
  intro g _
  rw [MonoidHom.mem_ker, ← s.proj_sec (s.proj g),
    h _ (s.sec.isOfFinOrder (isOfFinOrder_of_finite _)), map_one]

/-- The action on the torus does not depend on the section. -/
theorem symmorphic_act_proj (g : σ.sym) (χ : σ.Torus) :
    s.twist.act (s.proj g) χ = σ.momentumAct g χ := by
  have h : g * (s.sec (s.proj g))⁻¹ ∈ σ.translations := by
    rw [← s.ker_proj, MonoidHom.mem_ker, map_mul, map_inv, s.proj_sec, mul_inv_cancel]
  show σ.momentumAct (s.sec (s.proj g)) χ = _
  conv_rhs => rw [← inv_mul_cancel_right g (s.sec (s.proj g)), σ.momentumAct_mul,
    σ.momentumAct_translation _ h]

theorem symmorphic_signs (g : σ.sym) :
    s.twist.antilinearSign (s.proj g) = σ.antiunitary g ∧
      s.twist.paritySign (s.proj g) = σ.hamiltonian g :=
  ⟨(s.antiunitary_proj g).symm, (s.hamiltonian_proj g).symm⟩

/-- The morphism of extensions commutes with conjugation of phases. -/
theorem symmorphic_map_conj (e : σ.extension.carrier) (z : Circle) :
    s.map e * s.extension.ext.inl z * (s.map e)⁻¹ =
      s.extension.ext.inl (signAct (σ.antiunitary (σ.extension.ext.rightHom e)) z) := by
  rw [← s.map_inl, ← s.map_inl, ← map_inv, ← map_mul, ← map_mul, σ.extension.conj_inl]

/-- The kernel of the morphism of extensions consists of the lifted translations. -/
theorem symmorphic_ker_map : s.map.ker = σ.splitting.range := by
  ext e
  refine ⟨fun he => ?_, ?_⟩
  · have h1 : σ.extension.ext.rightHom e ∈ σ.translations := by
      rw [← s.ker_proj, MonoidHom.mem_ker, ← s.rightHom_map, MonoidHom.mem_ker.1 he, map_one]
    obtain ⟨z, hz⟩ : e * (σ.splitting ⟨_, h1⟩)⁻¹ ∈ σ.extension.ext.inl.range := by
      rw [σ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        σ.rightHom_splitting, mul_inv_cancel]
    have h2 := congrArg s.map hz
    rw [s.map_inl, map_mul, map_inv, s.map_splitting, MonoidHom.mem_ker.1 he, inv_one, mul_one,
      ← map_one s.extension.ext.inl] at h2
    rw [s.extension.ext.inl_injective h2, map_one, eq_comm, mul_inv_eq_one] at hz
    exact ⟨_, hz.symm⟩
  · rintro ⟨n, rfl⟩
    exact s.map_splitting n

theorem symmorphic_map_over (e : σ.extension.carrier) (χ : σ.Torus) :
    s.twist.act (s.extension.ext.rightHom (s.map e)) χ =
      σ.momentumAct (σ.extension.ext.rightHom e) χ := by
  rw [s.rightHom_map, symmorphic_act_proj]

theorem symmorphic_twist_kernel (n : s.twist.kernel) : (n : s.twist.sym) = 1 :=
  Subgroup.mem_bot.1 n.2

/-- **Restriction along the section exists.** -/
theorem restriction_exists (T : GradedTwistedBundle σ.twist (.trivial _)) :
    ∃ T' : GradedTwistedBundle s.twist (.trivial _), s.IsRestriction T T' :=
  ⟨_, s.isRestriction_toPoint T⟩

/-- **All restrictions of one bundle have one class**, so the restricted class is well defined. -/
theorem restriction_unique_class {T : GradedTwistedBundle σ.twist (.trivial _)}
    {T' T'' : GradedTwistedBundle s.twist (.trivial _)} (h : s.IsRestriction T T')
    (h' : s.IsRestriction T T'') :
    FreedMooreK.mk T' = FreedMooreK.mk T'' :=
  FreedMooreK.mk_iso ((s.iso_toPoint_of_isRestriction h).trans
    (s.iso_toPoint_of_isRestriction h').symm)

/-- **Restriction keeps eigenvalues**: where a lift over the section fixes a momentum and acts
there by a number, its image acts by the same number. -/
theorem restriction_eigenvalue : ∀ {d : ℕ} {σ : LatticeSymmetry d} (s : σ.Symmorphic)
    (T : GradedTwistedBundle σ.twist (.trivial _)) (T' : GradedTwistedBundle s.twist (.trivial _)),
    s.IsRestriction T T' →
      ∀ (e : σ.extension.carrier) (g : s.point), σ.extension.ext.rightHom e = s.sec g →
        ∀ {x : s.twist.space} (h' : x = s.twist.act (s.extension.ext.rightHom (s.map e)) x)
          (a : ℂ),
          (∀ {y : σ.twist.space} (h : y = σ.twist.act (σ.extension.ext.rightHom e) y),
            ∀ v, T.toTwistedBundle.op e h v = a • v) →
            ∀ v, T'.toTwistedBundle.op (s.map e) h' v = a • v := by
  intro d σ s T T' hr e g hg x h' a ha v
  obtain ⟨f, -, -, -, he⟩ := hr
  let ξ : Bundle.ComplexVectorBundle σ.Torus := T.toTwistedBundle.bundle
  let ξ' : Bundle.ComplexVectorBundle σ.Torus := T'.toTwistedBundle.bundle
  let χ : σ.Torus := x
  let k : ξ'.E χ ≃ₗ[ℂ] ξ.E χ := f χ
  refine k.injective ?_
  refine Eq.trans ?_ (k.map_smul a v).symm
  have h : χ = σ.momentumAct (σ.extension.ext.rightHom e) χ :=
    Eq.trans (h' : χ = _) (symmorphic_map_over s e χ)
  exact (he e g hg h h' v).trans (ha h _)

/-- **Restriction keeps the difference of even and odd bands** at every momentum. -/
theorem restriction_trace : ∀ {d : ℕ} {σ : LatticeSymmetry d} (s : σ.Symmorphic)
    (T : GradedTwistedBundle σ.twist (.trivial _)) (T' : GradedTwistedBundle s.twist (.trivial _)),
    s.IsRestriction T T' →
      ∀ χ : σ.Torus,
        (fun x : s.twist.space =>
          LinearMap.trace ℂ (T'.toTwistedBundle.bundle.E x) (T'.grading.toFun x)) χ =
        (fun x : σ.twist.space =>
          LinearMap.trace ℂ (T.toTwistedBundle.bundle.E x) (T.grading.toFun x)) χ := by
  intro d σ s T T' h χ
  obtain ⟨f, -, -, hg, -⟩ := h
  let ξ : Bundle.ComplexVectorBundle σ.Torus := T.toTwistedBundle.bundle
  let ξ' : Bundle.ComplexVectorBundle σ.Torus := T'.toTwistedBundle.bundle
  let η : ξ'.E χ →ₗ[ℂ] ξ'.E χ := T'.grading.toFun χ
  let g : ξ'.E χ ≃ₗ[ℂ] ξ.E χ := f χ
  refine Eq.trans (LinearMap.trace_conj' η g).symm ?_
  refine congrArg _ (LinearMap.ext fun v => ?_)
  show g (η (g.symm v)) = _
  refine (hg χ _).trans ?_
  exact congrArg _ (g.apply_symm_apply v)

end Laws

/-! ### Groups of isometries with signs -/

section SpaceGroups

/-- An isometry conjugates a translation to a translation. -/
theorem IsTranslation.conj {f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)}
    (h : IsTranslation f) (g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    IsTranslation (g * f * g⁻¹) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨g.toRealAffineIsometryEquiv.linearIsometryEquiv v, fun x => ?_⟩
  have h₁ := g.toRealAffineIsometryEquiv.map_vadd (g⁻¹ x) v
  simp only [vadd_eq_add, IsometryEquiv.coeFn_toRealAffineIsometryEquiv] at h₁
  rw [IsometryEquiv.apply_inv_self, add_comm v, add_comm (_ : EuclideanSpace ℝ (Fin d)) x] at h₁
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hv]
  exact h₁

variable {G : Type} [Group G]

/-- A group with signs and a normal lattice of finite index on which they are trivial, with the
split extension. -/
abbrev latticeData (φ c : G →* ℤˣ) (N : Subgroup G) (hn : N.Normal) (hf : N.FiniteIndex)
    (b : Multiplicative (Fin d → ℤ) ≃* N) (hφ : ∀ n ∈ N, φ n = 1) (hc : ∀ n ∈ N, c n = 1) :
    LatticeSymmetry d where
  sym := G
  antiunitary := φ
  hamiltonian := c
  translations := N
  normal := hn
  finiteIndex := hf
  basis := b
  antiunitary_translation := hφ
  hamiltonian_translation := hc
  extension := KTheory.TwistedSanity.splitExtension φ
  splitting := SemidirectProduct.inr.comp N.subtype
  rightHom_splitting _ := rfl
  conj_splitting e n := by
    obtain ⟨z, g⟩ := e
    refine mul_inv_eq_iff_eq_mul.2 (SemidirectProduct.ext ?_ ?_)
    · show z * KTheory.TwistedSanity.signAut φ g 1 =
        1 * KTheory.TwistedSanity.signAut φ (g * n * g⁻¹) z
      rw [map_one, mul_one, one_mul]
      show z = signAct (φ (g * n * g⁻¹)) z
      simp [hφ n n.2, signAct]
    · show g * n = g * n * g⁻¹ * g
      simp

/-- **The lattice is no choice.** If no element but the unit acts trivially on space without signs,
the lattice consists of the elements without signs that act by translations. -/
theorem mem_translations_iff (C : CrystallographicSymmetry d) (h : ∀ g, C.isometry g = 1 →
      C.lattice.antiunitary g = 1 → C.lattice.hamiltonian g = 1 → g = 1) (g : C.lattice.sym) :
    g ∈ C.lattice.translations ↔ IsTranslation (C.isometry g) ∧
      C.lattice.antiunitary g = 1 ∧ C.lattice.hamiltonian g = 1 := by
  refine ⟨fun hg => ⟨⟨_, C.isometry_translation ⟨g, hg⟩⟩, C.lattice.antiunitary_translation g hg,
    C.lattice.hamiltonian_translation g hg⟩, fun ⟨⟨v, hv⟩, hφ, hc⟩ => ?_⟩
  obtain ⟨n, rfl⟩ := C.exists_vector_eq g v hv hφ hc
  have hn : C.isometry n = C.isometry g :=
    IsometryEquiv.ext fun x => (C.isometry_translation n x).trans (hv x).symm
  have h₁ := h (g * (n : C.lattice.sym)⁻¹) (by rw [map_mul, map_inv, hn, mul_inv_cancel])
    (by rw [map_mul, map_inv, hφ, C.lattice.antiunitary_translation n n.2, inv_one, one_mul])
    (by rw [map_mul, map_inv, hc, C.lattice.hamiltonian_translation n n.2, inv_one, one_mul])
  rw [mul_inv_eq_one.1 h₁]
  exact n.2

/-- **Groups of isometries with signs**, such as the space groups and the magnetic ones.  The
isometries are discrete and cocompact exactly if the group is that of a crystal. -/
theorem signedGroup_iff
    (Γ : Subgroup ((EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) × ℤˣ × ℤˣ)) :
    ((∀ R : ℝ, {f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) |
        f ∈ Γ.map (MonoidHom.fst _ _) ∧ dist (f 0) 0 ≤ R}.Finite) ∧
        ∃ R : ℝ, ∀ x, ∃ p ∈ Γ, dist x (p.1 0) ≤ R) ↔
      ∃ (C : CrystallographicSymmetry d) (e : C.lattice.sym ≃* Γ), ∀ g,
        (e g).1 = (C.isometry g, C.lattice.antiunitary g, C.lattice.hamiltonian g) := by
  let F : Γ →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :=
    (MonoidHom.fst _ _).comp Γ.subtype
  let s : Γ →* ℤˣ × ℤˣ := (MonoidHom.snd _ _).comp Γ.subtype
  constructor
  · rintro ⟨hdisc, hcc⟩
    -- the isometries without signs are discrete and cocompact, so they hold a lattice
    have hF : F.range = Γ.map (MonoidHom.fst _ _) := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype]
    have hccF : ∃ R : ℝ, ∀ x, ∃ g, dist x (F g 0) ≤ R :=
      hcc.imp fun R h x => (h x).elim fun p hp => ⟨⟨p, hp.1⟩, hp.2⟩
    obtain ⟨b, hb, hT⟩ := exists_translationLattice (Γ := Γ.comap (MonoidHom.inl _ _))
      (fun R => (hdisc R).subset fun f hf => ⟨⟨_, hf.1, rfl⟩, hf.2⟩)
      ((exists_near_of_finiteIndex s.ker hccF).imp fun R h x => by
        obtain ⟨g, hg, h⟩ := h x
        have hg : g.1 = (g.1.1, 1) := Prod.ext rfl (MonoidHom.mem_ker.1 hg)
        exact ⟨g.1.1, (hg ▸ g.2 : (g.1.1, 1) ∈ Γ), h⟩)
    let V : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun k => ∑ j, (k j : ℝ) • b j
    let τ : Multiplicative (Fin d → ℤ) →* Γ :=
      { toFun := fun k => ⟨(IsometryEquiv.addRight (V k.toAdd), 1), (hT _).2 ⟨k.toAdd, rfl⟩⟩
        map_one' := Subtype.ext (Prod.ext (IsometryEquiv.ext fun x => by
          show x + V 0 = x
          simp [V]) rfl)
        map_mul' := fun k l => Subtype.ext (Prod.ext (IsometryEquiv.ext fun x => by
          show x + V (k.toAdd + l.toAdd) = x + V l.toAdd + V k.toAdd
          simp [V, add_smul, Finset.sum_add_distrib]
          abel) (mul_one 1).symm) }
    have hτ : Function.Injective τ := fun k l h => by
      have h₁ : V k.toAdd = V l.toAdd := by
        have h' := congrArg (fun p : Γ => p.1.1 0) h
        change (0 : EuclideanSpace ℝ (Fin d)) + _ = 0 + _ at h'
        simpa using h'
      exact Multiplicative.toAdd.injective (funext fun j => Int.cast_inj.1
        (Fintype.linearIndependent_iffₛ.1 hb (fun j => (k.toAdd j : ℝ))
          (fun j => (l.toAdd j : ℝ)) h₁ j))
    have hmem (g : Γ) : g ∈ τ.range ↔ IsTranslation g.1.1 ∧ g.1.2 = 1 :=
      ⟨fun ⟨k, hk⟩ => ⟨⟨V k.toAdd, fun x => by rw [← hk]; rfl⟩, by rw [← hk]; rfl⟩,
        fun ⟨⟨v, hv⟩, hs⟩ => by
          have hg : g.1 = (IsometryEquiv.addRight v, 1) := Prod.ext (IsometryEquiv.ext hv) hs
          obtain ⟨k, hk⟩ := (hT v).1 (show (_, _) ∈ Γ from hg ▸ g.2)
          exact ⟨Multiplicative.ofAdd k, Subtype.ext (by rw [hg, hk]; rfl)⟩⟩
    have hn : τ.range.Normal := ⟨fun t ht g => (hmem _).2 ⟨((hmem t).1 ht).1.conj g.1.1, by
      show g.1.2 * t.1.2 * g.1.2⁻¹ = 1
      rw [((hmem t).1 ht).2, mul_one, mul_inv_cancel]⟩⟩
    have hf : τ.range.FiniteIndex := by
      have := finiteIndex_ker_rotationPart (Γ := F.range) (fun R => hF ▸ hdisc R)
        (hccF.imp fun R h x => (h x).elim fun g hg => ⟨F g, ⟨g, rfl⟩, hg⟩)
      have : ((rotationPart F.range).ker.comap F.rangeRestrict).FiniteIndex :=
        ⟨by
          rw [Subgroup.index_comap]
          exact Subgroup.isFiniteRelIndex_of_finiteIndex.relIndex_ne_zero⟩
      exact Subgroup.finiteIndex_of_le
        (H := s.ker ⊓ (rotationPart F.range).ker.comap F.rangeRestrict) fun g hg =>
          (hmem g).2 ⟨⟨g.1.1 0, fun x => congrArg (· x) (eq_addRight_of_mem_ker hg.2)⟩, hg.1⟩
    have hV (n : τ.range) (x) : F n x = x + V ((MonoidHom.ofInjective hτ).symm n).toAdd := by
      obtain ⟨k, rfl⟩ := (MonoidHom.ofInjective hτ).surjective n
      simp only [MulEquiv.symm_apply_apply]
      rfl
    refine ⟨ofLattice (latticeData ((MonoidHom.fst _ _).comp s) ((MonoidHom.snd _ _).comp s) τ.range
      hn hf (MonoidHom.ofInjective hτ) (fun n h => congrArg Prod.fst ((hmem n).1 h).2)
      fun n h => congrArg Prod.snd ((hmem n).1 h).2) F hV ?_
      fun g v hg hφ hc => ⟨⟨g, (hmem g).2 ⟨⟨v, hg⟩, Prod.ext hφ hc⟩⟩,
        add_left_cancel ((hV ⟨g, _⟩ 0).symm.trans (hg 0))⟩,
      MulEquiv.refl _, fun g => rfl⟩
    simp [V, Pi.single_apply, Finset.sum_ite_eq', hb]
  · rintro ⟨C, e, he⟩
    have h (p) (hp : p ∈ Γ) : C.isometry (e.symm ⟨p, hp⟩) = p.1 :=
      (congrArg Prod.fst (he _)).symm.trans (by rw [e.apply_symm_apply])
    refine ⟨fun R => (C.discrete_range R).subset ?_, C.cocompact_range.imp fun R hR x =>
      (hR x).elim fun g hg => ⟨(e g).1, (e g).2, by rwa [he]⟩⟩
    rintro _ ⟨⟨p, hp, rfl⟩, hR⟩
    exact ⟨⟨_, h p hp⟩, hR⟩

/-- **Space groups.** The discrete cocompact groups of isometries are the images of the faithful
crystallographic symmetries without signs. -/
theorem spaceGroup_iff (Γ : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))) :
    ((∀ R : ℝ, {f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) |
        f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite) ∧ ∃ R : ℝ, ∀ x, ∃ f ∈ Γ, dist x (f 0) ≤ R) ↔
      ∃ C : CrystallographicSymmetry d, C.isometry.range = Γ ∧ Function.Injective C.isometry ∧
        C.lattice.antiunitary = 1 ∧ C.lattice.hamiltonian = 1 := by
  refine ⟨fun ⟨hdisc, hcc⟩ => ?_, ?_⟩
  · obtain ⟨C, e, he⟩ := (signedGroup_iff (Γ.map (MonoidHom.inl _ _))).1
      ⟨fun R => (hdisc R).subset (by
        rintro _ ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, h⟩
        exact ⟨hf, h⟩), hcc.imp fun R h x => (h x).elim fun f hf => ⟨_, ⟨f, hf.1, rfl⟩, hf.2⟩⟩
    have h (g) : C.isometry g ∈ Γ ∧ C.lattice.antiunitary g = 1 ∧ C.lattice.hamiltonian g = 1 := by
      obtain ⟨f, hf, h⟩ := (e g).2
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (h.trans (he g))
      exact ⟨(show f = C.isometry g from h₁) ▸ hf, (congrArg Prod.fst h₂).symm,
        (congrArg Prod.snd h₂).symm⟩
    refine ⟨C, le_antisymm ?_ fun f hf => ⟨e.symm ⟨_, f, hf, rfl⟩, ?_⟩, fun g k hgk => ?_,
      MonoidHom.ext fun g => (h g).2.1, MonoidHom.ext fun g => (h g).2.2⟩
    · rintro _ ⟨g, rfl⟩
      exact (h g).1
    · refine e.injective (Subtype.ext ?_)
      rw [he, he, hgk, (h g).2.1, (h g).2.2, (h k).2.1, (h k).2.2]
    · exact (congrArg Prod.fst (he _)).symm.trans (by rw [e.apply_symm_apply]; rfl)
  · rintro ⟨C, rfl, -⟩
    exact ⟨C.discrete_range, C.cocompact_range.imp fun R h x =>
      (h x).elim fun g hg => ⟨_, ⟨g, rfl⟩, hg⟩⟩

/-- In the cubic crystal with inversion of positive dimension the lattice holds all the
translations of the image. -/
theorem inversion_translations (g : (inversionCrystal (d + 1)).lattice.sym) :
    g ∈ (inversionCrystal (d + 1)).lattice.translations ↔
      IsTranslation ((inversionCrystal (d + 1)).isometry g) := by
  exact ⟨fun h => ⟨_, inversionIsometry_translation ⟨g, h⟩⟩,
    fun ⟨_, hv⟩ => inversionIsometry_right hv 0⟩

end SpaceGroups

/-! ### Internal symmetries and arbitrary lattices -/

section Examples

/-- The translations by the vectors of the integral points. -/
def translate (W : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d)) :
    Multiplicative (Fin d → ℤ) →* (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) where
  toFun n := IsometryEquiv.addRight (W n.toAdd)
  map_one' := IsometryEquiv.ext fun x => by
    show x + W 0 = x
    rw [map_zero, add_zero]
  map_mul' m n := IsometryEquiv.ext fun x => by
    show x + W (m.toAdd + n.toAdd) = x + W n.toAdd + W m.toAdd
    rw [map_add, add_assoc, add_comm (W _)]

/-- The cubic lattice as a homomorphism. -/
def cubicVector (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) :=
  AddMonoidHom.mk' (fun n => latticeVector (Multiplicative.ofAdd n)) fun _ _ =>
    latticeVector_mul _ _

theorem cubicVector_linearIndependent :
    LinearIndependent ℝ fun j : Fin d => cubicVector d (Pi.single j 1) := by
  show LinearIndependent ℝ fun j : Fin d => latticeVector (Multiplicative.ofAdd (Pi.single j 1))
  rw [latticeVector_basis]
  exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent

/-- The cubic lattice times a finite group that acts trivially on space. -/
def internalCrystal (d : ℕ) {A : Type} [Group A] [Finite A] (φ c : A →* ℤˣ)
    (τ : TwistedExtension φ) : CrystallographicSymmetry d :=
  ofLattice (product d φ c τ) ((translate (cubicVector d)).comp (MonoidHom.fst _ _))
    (V := fun n => cubicVector d n.1.1.toAdd) (fun _ _ => rfl) cubicVector_linearIndependent
    fun g _ hg _ _ => ⟨⟨(g.1, 1), rfl⟩, add_left_cancel (hg 0)⟩

/-- **Internal symmetries.** Any finite group, whatever its signs and extension, may act trivially
on space. -/
theorem internalCrystal_ker {A : Type} [Group A] [Finite A] (φ c : A →* ℤˣ)
    (τ : TwistedExtension φ) (g : (internalCrystal d φ c τ).lattice.sym) :
    g ∈ (internalCrystal d φ c τ).isometry.ker ↔ (g : Multiplicative (Fin d → ℤ) × A).1 = 1 := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have h : (0 : EuclideanSpace ℝ (Fin d)) +
        cubicVector d (g : Multiplicative (Fin d → ℤ) × A).1.toAdd = 0 := congrArg (· 0) hg
    refine Multiplicative.toAdd.injective (funext fun j => ?_)
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j) h
    rw [zero_add] at hj
    exact Int.cast_eq_zero.1 (hj : (((g : Multiplicative (Fin d → ℤ) × A).1.toAdd j : ℤ) : ℝ) = 0)
  · exact (congrArg (translate (cubicVector d)) hg).trans (map_one _)

/-- **The ten classes.** A crystal whose internal symmetries are those of the class. -/
theorem exists_class_crystal (d : ℕ) (L : CartanLabel) :
    ∃ C : CrystallographicSymmetry d, C.lattice.IsProductWithClass L ∧
      Nonempty (C.isometry.ker ≃* L.symmetries) :=
  ⟨internalCrystal d _ (classParity L) (classExtension L), productClass_isProduct L, ⟨MulEquiv.mk
    { toFun := fun g => (g.1 : (productClass d L).sym).2
      invFun := fun a => ⟨(1, a), (internalCrystal_ker _ _ _ _).2 rfl⟩
      left_inv := fun ⟨g, hg⟩ =>
        Subtype.ext (Prod.ext ((internalCrystal_ker _ _ _ g).1 hg).symm rfl)
      right_inv := fun _ => rfl } fun _ _ => rfl⟩⟩

/-- An internal symmetry may have no sign, like a rotation of spins. -/
theorem exists_unitary_internal : ∃ C : CrystallographicSymmetry 1, ∃ g ≠ 1,
    C.lattice.antiunitary g = 1 ∧ C.lattice.hamiltonian g = 1 ∧ C.isometry g = 1 :=
  ⟨internalCrystal 1 (1 : ℤˣ →* ℤˣ) 1 (KTheory.TwistedSanity.splitExtension 1), (1, -1),
    fun h => absurd (congrArg Prod.snd h) (by decide), rfl, rfl,
    (internalCrystal_ker _ _ _ _).2 rfl⟩

/-- **Every lattice of space** is that of a crystal. -/
theorem exists_crystal_basis (b : Fin d → EuclideanSpace ℝ (Fin d)) (hb : LinearIndependent ℝ b) :
    ∃ C : CrystallographicSymmetry d, ∀ v, IsometryEquiv.addRight v ∈ C.isometry.range ↔
      ∃ k : Fin d → ℤ, v = ∑ j, (k j : ℝ) • b j := by
  let W : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) :=
    AddMonoidHom.mk' (fun k => ∑ j, (k j : ℝ) • b j) fun k l => by
      simp [add_smul, Finset.sum_add_distrib]
  refine ⟨ofLattice (latticeData 1 1 ⊤ inferInstance inferInstance Subgroup.topEquiv.symm
    (fun _ _ => rfl) fun _ _ => rfl) (translate W) (V := fun n => W n.1.toAdd) (fun _ _ => rfl) ?_
    fun g _ hg _ _ => ⟨⟨g, trivial⟩, add_left_cancel (hg 0)⟩, fun v => ?_⟩
  · show LinearIndependent ℝ fun j : Fin d => ∑ i, ((Pi.single j 1 : Fin d → ℤ) i : ℝ) • b i
    simpa [Pi.single_apply] using hb
  · constructor
    · rintro ⟨n, hn⟩
      refine ⟨(n : Multiplicative (Fin d → ℤ)).toAdd, ?_⟩
      have h : (0 : EuclideanSpace ℝ (Fin d)) + W (n : Multiplicative (Fin d → ℤ)).toAdd = 0 + v :=
        congrArg (· 0) hn
      rwa [zero_add, zero_add, eq_comm] at h
    · rintro ⟨k, rfl⟩
      exact ⟨Multiplicative.ofAdd k, rfl⟩

end Examples

/-! ### Data that are no crystal -/

section NonExamples

/-- A group fixing every point is no crystal of the line. -/
theorem fixed_not_crystal : ¬ ∃ C : CrystallographicSymmetry 1, ∀ g x, C.isometry g x = x :=
  fun ⟨C, h⟩ => C.linearIndependent_vector.ne_zero 0
    (add_eq_left.1 ((C.isometry_translation _ 0).symm.trans (h _ 0)))

/-- Translations along one axis are no crystal of the plane. -/
theorem axis_not_crystal : ¬ ∃ C : CrystallographicSymmetry 2,
    ∀ g v, (∀ x, C.isometry g x = x + v) → v 1 = 0 := by
  rintro ⟨C, h⟩
  have hle : Submodule.span ℝ (Set.range fun j : Fin 2 =>
      C.vector (C.lattice.basis (Multiplicative.ofAdd (Pi.single j 1)))) ≤
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h _ _ (C.isometry_translation _)
  rw [C.linearIndependent_vector.span_eq_top_of_card_eq_finrank' (by simp)] at hle
  have h₁ := hle (Submodule.mem_top (x := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simp at h₁

/-- On the line the vectors of the lattice are the integral multiples of one. -/
theorem exists_vector_eq_smul (C : CrystallographicSymmetry 1) (n : C.lattice.translations) :
    ∃ k : ℤ, C.vector n =
      (k : ℝ) • C.vector (C.lattice.basis (Multiplicative.ofAdd (Pi.single 0 1))) := by
  obtain ⟨k, rfl⟩ := C.lattice.basis.surjective n
  refine ⟨k.toAdd 0, ?_⟩
  rw [← ofAdd_toAdd k, LatticeAction.vector_eq C.isometry_translation, Fin.sum_univ_one,
    toAdd_ofAdd]

/-- Translations of the line by `v` and `√2 v`, which are dense, are in no crystal. -/
theorem dense_not_crystal : ¬ ∃ C : CrystallographicSymmetry 1, ∃ g h : C.lattice.sym, ∃ v,
    v ≠ 0 ∧ (∀ x, C.isometry g x = x + v) ∧ ∀ x, C.isometry h x = x + √2 • v := by
  rintro ⟨C, g, h, v, hv, hg, hh⟩
  -- the squares have no signs
  have hsq (k : C.lattice.sym) (w) (hk : ∀ x, C.isometry k x = x + w) :
      ∃ n, C.vector n = (2 : ℝ) • w :=
    C.exists_vector_eq (k * k) _ (fun x => by
      rw [map_mul, IsometryEquiv.mul_apply, hk, hk, add_assoc, two_smul])
      (by rw [map_mul, Int.units_mul_self]) (by rw [map_mul, Int.units_mul_self])
  obtain ⟨m, hm⟩ := hsq g v hg
  obtain ⟨n, hn⟩ := hsq h _ hh
  obtain ⟨k, hk⟩ := exists_vector_eq_smul C m
  obtain ⟨l, hl⟩ := exists_vector_eq_smul C n
  rw [smul_comm, ← hm, hk, hl, smul_smul] at hn
  have h₁ := smul_left_injective ℝ (C.linearIndependent_vector.ne_zero 0) hn
  have h₂ : k ≠ 0 := fun h => hv <| by
    rw [hk, h, Int.cast_zero, zero_smul, eq_comm] at hm
    exact (smul_eq_zero_iff_right two_ne_zero).1 hm
  exact (irrational_sqrt_two.mul_intCast h₂).ne_int l h₁.symm

end NonExamples

/-! ### A half translation without a section -/

section HalfTranslation

/-- Without a section there is no symmorphic structure. -/
theorem halfShift_not_symmorphic : IsEmpty halfShift.Symmorphic := by
  refine ⟨fun s => ?_⟩
  let g : halfShift.sym := Multiplicative.ofAdd (1 : ℤ)
  obtain ⟨⟨n, k⟩, hk, -⟩ := symmorphic_decomposition s g
  have h₂ : s.proj g * s.proj g = 1 := by
    rw [← map_mul, ← MonoidHom.mem_ker, s.ker_proj]
    exact (mem_evenShifts _).2 ⟨1, rfl⟩
  have hkg : k = s.proj g := by
    have hn : s.proj n = 1 := by
      rw [← MonoidHom.mem_ker, s.ker_proj]
      exact n.2
    rw [hk, map_mul, hn, one_mul, s.proj_sec]
  have h₃ : s.sec k * s.sec k = 1 := by rw [← map_mul, hkg, h₂, map_one]
  obtain ⟨a, ha⟩ : ∃ a : ℤ, s.sec k = Multiplicative.ofAdd a := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := (mem_evenShifts _).1 n.2
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (n : halfShift.sym) = Multiplicative.ofAdd b := ⟨_, rfl⟩
  rw [ha] at h₃ hk
  rw [hb] at hk hi
  have h₄ : a + a = 0 := congrArg Multiplicative.toAdd h₃
  have h₆ : (1 : ℤ) = b + a := congrArg Multiplicative.toAdd hk
  change b = i + i at hi
  omega

/-- The half shift is a product with none of the ten classes. -/
theorem halfShift_not_product (L : CartanLabel) : ¬ halfShift.IsProductWithClass L := by
  rintro ⟨p, q, -, hq, -⟩
  let g : halfShift.sym := Multiplicative.ofAdd (1 : ℤ)
  have hg : g * g ∈ evenShifts := (mem_evenShifts _).2 ⟨1, rfl⟩
  have h₁ : q g * q g = ⟨g * g, hg⟩ := (map_mul q g g).symm.trans (hq ⟨g * g, hg⟩).1
  obtain ⟨i, hi⟩ := (mem_evenShifts _).1 (q g).2
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ((q g : halfShift.translations) : halfShift.sym) =
      Multiplicative.ofAdd b := ⟨_, rfl⟩
  have h₂ := congrArg Subtype.val h₁
  rw [Subgroup.coe_mul, hb] at h₂
  rw [hb] at hi
  have h₃ : b + b = 1 + 1 := congrArg Multiplicative.toAdd h₂
  change b = i + i at hi
  omega

/-- An integer as a vector of the line. -/
def line (g : Multiplicative ℤ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (g.toAdd : ℝ)

theorem line_apply (g : Multiplicative ℤ) : line g 0 = (g.toAdd : ℝ) := rfl

/-- The translation of the line by an integer. -/
def shift : Multiplicative ℤ →* (EuclideanSpace ℝ (Fin 1) ≃ᵢ EuclideanSpace ℝ (Fin 1)) where
  toFun g := IsometryEquiv.addRight (line g)
  map_one' := IsometryEquiv.ext fun x => by
    ext j; simp [line]
  map_mul' g h := IsometryEquiv.ext fun x => by
    ext j; simp [line]; ring

theorem shift_apply (g : Multiplicative ℤ) (x : EuclideanSpace ℝ (Fin 1)) :
    shift g x = x + line g := rfl

theorem line_linearIndependent : LinearIndependent ℝ fun j : Fin 1 =>
    line (halfShift.basis (Multiplicative.ofAdd (Pi.single j 1))).1 :=
  LinearIndependent.of_subsingleton 0 fun h => by
    have h0 : line (Multiplicative.ofAdd (2 * (Pi.single 0 1 : Fin 1 → ℤ) 0)) 0 = 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
    rw [line_apply] at h0
    simp at h0

end HalfTranslation

/-! ### Translations with signs -/

section Signs

theorem zpowersHom_even (a : ℤˣ) {n : Multiplicative ℤ} (hn : n ∈ evenShifts) :
    zpowersHom ℤˣ a n = 1 := by
  obtain ⟨k, hk⟩ := (mem_evenShifts n).1 hn
  rw [zpowersHom_apply, hk, zpow_add, ← mul_zpow, Int.units_mul_self, one_zpow]

/-- The integers over the even numbers, with given signs on the odd ones. -/
abbrev alternating (a b : ℤˣ) : LatticeSymmetry 1 :=
  latticeData (zpowersHom ℤˣ a) (zpowersHom ℤˣ b) evenShifts inferInstance halfShift.finiteIndex
    halfShift.basis (fun _ => zpowersHom_even a) fun _ => zpowersHom_even b

/-- If some odd number has a sign, those without signs are even. -/
theorem mem_evenShifts_of_signs {a b : ℤˣ} (h : (a, b) ≠ (1, 1)) {n : Multiplicative ℤ}
    (ha : zpowersHom ℤˣ a n = 1) (hb : zpowersHom ℤˣ b n = 1) : n ∈ evenShifts := by
  rw [mem_evenShifts]
  by_contra hn
  obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 hn
  have hodd (c : ℤˣ) : zpowersHom ℤˣ c n = c := by
    rw [zpowersHom_apply, hk, zpow_add, two_mul, zpow_add, Int.units_mul_self, one_mul, zpow_one]
  exact h (Prod.ext ((hodd a).symm.trans ha) ((hodd b).symm.trans hb))

/-- **Half translations.** A translation outside the lattice has a sign, and it may have any: it may
reverse time, as in a chain of alternating spins, or reverse the Hamiltonian, or do both. -/
theorem half_translation_iff (a b : ℤˣ) :
    (∃ C : CrystallographicSymmetry 1, ∃ g v, (∀ x, C.isometry g x = x + v) ∧
      C.lattice.antiunitary g = a ∧ C.lattice.hamiltonian g = b ∧ ∀ n, C.vector n ≠ v) ↔
      (a, b) ≠ (1, 1) := by
  constructor
  · rintro ⟨C, g, v, hv, rfl, rfl, hn⟩ h
    exact (C.exists_vector_eq g v hv (congrArg Prod.fst h) (congrArg Prod.snd h)).elim hn
  · intro h
    refine ⟨ofLattice (alternating a b) shift (fun n x => shift_apply n x) line_linearIndependent
        fun g v hg hφ hc => ⟨⟨g, mem_evenShifts_of_signs h hφ hc⟩, add_left_cancel (hg 0)⟩,
      Multiplicative.ofAdd (1 : ℤ), _, shift_apply _, zpow_one _, zpow_one _, fun n h => ?_⟩
    have h₁ : (Multiplicative.toAdd (α := ℤ) n.1 : ℝ) = ((1 : ℤ) : ℝ) :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h
    exact Int.not_even_one (Int.cast_injective h₁ ▸ (mem_evenShifts _).1 n.2)

/-- An antiunitary element is outside the lattice, whatever it does to space. -/
theorem antiunitary_not_translation (C : CrystallographicSymmetry d) (g : C.lattice.sym)
    (h : C.lattice.antiunitary g = -1) : g ∉ C.lattice.translations :=
  fun hg => absurd (h.symm.trans (C.lattice.antiunitary_translation g hg)) (by decide)

theorem antiferromagnet_not_symmorphic : IsEmpty (alternating (-1) 1).Symmorphic := by
  refine ⟨fun s => ?_⟩
  have h : evenShifts = ⊤ := translations_eq_top s fun g hg =>
    (isOfFinOrder_iff_eq_one (G := Multiplicative ℤ) g).1 hg
  have h₁ : Multiplicative.ofAdd (1 : ℤ) ∈ evenShifts := h ▸ Subgroup.mem_top _
  exact Int.not_even_one ((mem_evenShifts _).1 h₁)

end Signs

/-! ### A glide reflection -/

section Glide

/-- The sign of `a` reflections. -/
def flip (a : ℤ) : ℤ := ((-1 : ℤˣ) ^ a : ℤˣ)

theorem flip_mul_self (a : ℤ) : flip a * flip a = 1 := Int.units_coe_mul_self _

theorem flip_add (a b : ℤ) : flip (a + b) = flip a * flip b := by
  rw [flip, zpow_add, Units.val_mul, flip, flip]

/-- Translation along the first axis by `a` and across it by `n`, after `a` reflections in it. -/
def glide (a n : ℤ) : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[x 0 + a, flip a * x 1 + n]
  invFun x := !₂[x 0 - a, flip a * (x 1 - n)]
  left_inv x := by
    ext i
    fin_cases i
    · simp
    · simp [← mul_assoc, ← Int.cast_mul, flip_mul_self]
  right_inv x := by
    ext i
    fin_cases i
    · simp
    · simp [← mul_assoc, ← Int.cast_mul, flip_mul_self]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have h : (flip a : ℝ) * flip a = 1 := by rw [← Int.cast_mul, flip_mul_self, Int.cast_one]
    have h₁ : (flip a * x 1 - flip a * y 1) ^ 2 = (x 1 - y 1) ^ 2 := by
      linear_combination (x 1 - y 1) ^ 2 * h
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, h₁]

theorem glide_apply (a n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    glide a n x = !₂[x 0 + a, flip a * x 1 + n] := rfl

theorem glide_mul (a n b m : ℤ) : glide a n * glide b m = glide (a + b) (flip a * m + n) := by
  refine IsometryEquiv.ext fun x => ?_
  rw [IsometryEquiv.mul_apply, glide_apply, glide_apply, glide_apply, flip_add]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring

theorem glide_injective {a n b m : ℤ} (h : glide a n = glide b m) : a = b ∧ n = m := by
  have h₁ : glide a n 0 = glide b m 0 := congrArg (· 0) h
  rw [glide_apply, glide_apply] at h₁
  constructor
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h₁
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h₁

theorem glide_zero : glide 0 0 = 1 := by
  refine IsometryEquiv.ext fun x => ?_
  rw [glide_apply]
  ext i
  fin_cases i <;> simp [flip]

/-- The group of the glide reflection and the translations across the axis. -/
def glideGroup : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) where
  carrier := {f | ∃ a n, f = glide a n}
  mul_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    exact ⟨_, _, glide_mul a n b m⟩
  one_mem' := ⟨0, 0, glide_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨a, n, rfl⟩
    refine ⟨-a, -(flip a * n), inv_eq_of_mul_eq_one_right ?_⟩
    rw [glide_mul, add_neg_cancel, mul_neg, ← mul_assoc, flip_mul_self, one_mul, neg_add_cancel,
      glide_zero]

/-- Only the unit has finite order. -/
theorem glideGroup_torsionFree {f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)}
    (hf : f ∈ glideGroup) (h : IsOfFinOrder f) : f = 1 := by
  obtain ⟨a, n, rfl⟩ := hf
  obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hpow (j : ℕ) : ∃ m, glide a n ^ j = glide (j * a) m := by
    induction j with
    | zero => exact ⟨0, by simp [glide_zero]⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨_, by rw [pow_succ, hm, glide_mul, Nat.cast_succ, add_one_mul]⟩
  obtain ⟨m, hm⟩ := hpow k
  obtain rfl : a = 0 := by
    have h₁ := (glide_injective (hm.symm.trans (h.trans glide_zero.symm))).1
    exact (mul_eq_zero.1 h₁).resolve_left (by omega)
  have hpow' (j : ℕ) : glide 0 n ^ j = glide 0 (j * n) := by
    induction j with
    | zero => simp [glide_zero]
    | succ j ih =>
      rw [pow_succ, ih, glide_mul, zero_add, Nat.cast_succ]
      congr 1
      simp [flip]
      ring
  have h₁ := (glide_injective ((hpow' k).symm.trans (h.trans glide_zero.symm))).2
  rw [(mul_eq_zero.1 h₁).resolve_left (by omega), glide_zero]

/-- **A glide reflection.** A crystal of the plane without signs whose symmetries are the
translations and the glide reflections is not symmorphic. -/
theorem exists_glide : ∃ C : CrystallographicSymmetry 2, C.isometry.range = glideGroup ∧
    Function.Injective C.isometry ∧ C.lattice.antiunitary = 1 ∧ C.lattice.hamiltonian = 1 ∧
      IsEmpty C.lattice.Symmorphic := by
  have hdisc (R : ℝ) : {f : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) |
      f ∈ glideGroup ∧ dist (f 0) 0 ≤ R}.Finite := by
    refine (((Set.finite_Icc (-⌈R⌉) ⌈R⌉).prod (Set.finite_Icc (-⌈R⌉) ⌈R⌉)).image
      fun p => glide p.1 p.2).subset ?_
    rintro _ ⟨⟨a, n, rfl⟩, h⟩
    rw [dist_zero_right, glide_apply] at h
    have h₀ := (PiLp.norm_apply_le _ 0).trans h
    have h₁ := (PiLp.norm_apply_le _ 1).trans h
    simp only [PiLp.zero_apply, zero_add, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, ← Int.cast_abs] at h₀ h₁
    have hle {k : ℤ} (hk : ((|k| : ℤ) : ℝ) ≤ R) : k ∈ Set.Icc (-⌈R⌉) ⌈R⌉ :=
      abs_le.1 (Int.cast_le.1 (hk.trans (Int.le_ceil R)))
    exact ⟨(a, n), ⟨hle h₀, hle h₁⟩, rfl⟩
  have hcc : ∃ R : ℝ, ∀ x, ∃ f ∈ glideGroup, dist x (f 0) ≤ R := by
    refine ⟨2, fun x => ⟨_, ⟨⌊x 0⌋, ⌊x 1⌋, rfl⟩, ?_⟩⟩
    rw [glide_apply, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨two_pos.le, ?_⟩
    simp only [PiLp.zero_apply, zero_add, mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs, Int.self_sub_floor]
    nlinarith [Int.fract_nonneg (x 0), Int.fract_lt_one (x 0), Int.fract_nonneg (x 1),
      Int.fract_lt_one (x 1)]
  obtain ⟨C, hC, hinj, hφ, hc⟩ := (spaceGroup_iff glideGroup).1 ⟨hdisc, hcc⟩
  refine ⟨C, hC, hinj, hφ, hc, ⟨fun s => ?_⟩⟩
  have h := translations_eq_top s fun g hg => hinj <| by
    rw [map_one]
    exact glideGroup_torsionFree (hC ▸ ⟨g, rfl⟩) (C.isometry.isOfFinOrder hg)
  obtain ⟨g, hg⟩ : glide 1 0 ∈ C.isometry.range := hC ▸ ⟨1, 0, rfl⟩
  have hV (x) : glide 1 0 x = x + _ :=
    hg ▸ C.isometry_translation ⟨g, h ▸ Subgroup.mem_top g⟩ x
  have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (hV 0)
  have h₂ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (hV !₂[0, 1])
  simp [glide_apply, flip] at h₁ h₂
  linarith

end Glide

/-! ### Restriction computed on the crystal with inversion -/

section Restriction

open Bundle

theorem trivialLine_isInducing (X : Type) [TopologicalSpace X] :
    Topology.IsInducing fun p : TotalSpace ℂ (ComplexVectorBundle.trivial 1 :
      ComplexVectorBundle X).E => (p.proj, (p.snd : Fin 1 → ℂ)) :=
  (Trivial.isInducing_toProd X (Fin 1 → ℂ)).comp (Topology.IsInducing.induced
    fun p : TotalSpace ℂ (ComplexVectorBundle.trivial 1 : ComplexVectorBundle X).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ))))

/-- Multiplication of the trivial line by a function, over a map of the base, is continuous. -/
theorem trivialLine_continuous {X : Type} [TopologicalSpace X] (F : C(X, X)) (a : C(X, ℂ)) :
    Continuous fun p : TotalSpace ℂ (ComplexVectorBundle.trivial 1 : ComplexVectorBundle X).E =>
      (⟨F p.proj, a (F p.proj) • (p.snd : Fin 1 → ℂ)⟩ :
        TotalSpace ℂ (ComplexVectorBundle.trivial 1 : ComplexVectorBundle X).E) :=
  (trivialLine_isInducing X).continuous_iff.2 ((F.continuous.comp (continuous_fst.comp
    (trivialLine_isInducing X).continuous)).prodMk
      ((a.continuous.comp (F.continuous.comp (continuous_fst.comp
        (trivialLine_isInducing X).continuous))).smul
          (continuous_snd.comp (trivialLine_isInducing X).continuous)))

/-- A sign as a complex number. -/
def signValue (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

theorem signValue_mul (s t : ℤˣ) : signValue (s * t) = signValue s * signValue t := by
  simp [signValue]

theorem signValue_injective : Function.Injective signValue :=
  fun _ _ h => Units.ext (Int.cast_inj.1 h)

variable (d)

/-- Conjugating a translation by an element carries momenta along. -/
theorem inversion_transport (g : InversionGroup d) (m : Multiplicative (Fin d → ℤ))
    (χ : (inversion d).Torus) :
    (inversion d).momentumAct g χ ((inversion d).basis (inversionAut d g.right m)) =
      χ ((inversion d).basis m) := by
  rw [LatticeSymmetry.momentumAct_apply]
  show signAct 1 _ = _
  rw [show (inversion d).conjTranslation g⁻¹ ((inversion d).basis (inversionAut d g.right m)) =
    (inversion d).basis m from Subtype.ext ?_]
  · simp [signAct]
  · show g⁻¹ * SemidirectProduct.inl (inversionAut d g.right m) * g⁻¹⁻¹ = SemidirectProduct.inl m
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
    exact SemidirectProduct.ext (by simp [mul_comm]) (by simp)

/-- The phase at the momentum `χ` of an element over `(n, s)` on the line whose inversion has the
eigenvalue `ρ s`: the scalar, that sign and `χ n`. -/
def linePhase (ρ : ℤˣ →* ℤˣ) (e : Circle × InversionGroup d) :
    C((inversion d).Torus, ℂ) :=
  ⟨fun χ => (e.1 : ℂ) * signValue (ρ e.2.right) * (χ ((inversion d).basis e.2.left) : Circle),
    continuous_const.mul (continuous_subtype_val.comp
      (BrillouinTorus.eval ((inversion d).basis e.2.left)).continuous)⟩

theorem linePhase_mul (ρ : ℤˣ →* ℤˣ) (e e' : Circle × InversionGroup d) {y z : (inversion d).Torus}
    (h : z = (inversion d).momentumAct e.2 y) :
    linePhase d ρ (e * e') z = linePhase d ρ e z * linePhase d ρ e' y := by
  have ht := inversion_transport d e.2 e'.2.left y
  rw [← h] at ht
  show ((e.1 * e'.1 : Circle) : ℂ) * signValue (ρ (e.2 * e'.2).right) *
      ((z ((inversion d).basis (e.2 * e'.2).left) : Circle) : ℂ) = _
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul ρ, signValue_mul,
    map_mul (inversion d).basis,
    show z (_ * _) = _ from MonoidHom.map_mul (z : _ →* Circle) _ _, Circle.coe_mul,
    Circle.coe_mul]
  erw [ht]
  have hc : ∀ a b s t u v : ℂ, a * b * (s * t) * (u * v) = (a * s * u) * (b * t * v) :=
    fun a b s t u v => by ring
  exact hc _ _ _ _ _ _

/-- The line over the torus of the lattice with inversion: a translation acts by its character,
inversion by `ρ (-1)`, and the gradation is the sign `η`. -/
def parityLine (ρ : ℤˣ →* ℤˣ) (η : ℤˣ) : GradedTwistedBundle (inversion d).twist (.trivial _) :=
  .ofGradation (E :=
   { bundle := ComplexVectorBundle.trivial 1
     op := fun e {x y} _ =>
       { toFun := fun v : Fin 1 → ℂ => linePhase d ρ e y • v
         map_add' := fun v w : Fin 1 → ℂ => smul_add _ v w
         map_smul' := fun a (v : Fin 1 → ℂ) => by
           show linePhase d ρ e y • (a • v) = signConj 1 a • (linePhase d ρ e y • v)
           rw [show signConj 1 a = a by simp [signConj], smul_comm] }
     op_mul := fun e e' {x y z} _ h' _ (v : Fin 1 → ℂ) =>
       (congrArg (· • v) (linePhase_mul d ρ e e' h')).trans (mul_smul _ _ v)
     op_inl := fun z {x} _ (v : Fin 1 → ℂ) => by
       show linePhase d ρ (z, 1) x • v = (z : ℂ) • v
       refine congrArg (· • v) ?_
       let χ : (inversion d).Torus := x
       show (z : ℂ) * signValue (ρ 1) * ((χ ((inversion d).basis 1) : Circle) : ℂ) = z
       rw [map_one, map_one, show χ 1 = 1 from MonoidHom.map_one (χ : _ →* Circle)]
       simp [signValue]
     op_lift := fun n {x} _ (v : Fin 1 → ℂ) => by
       let n' : (inversion d).translations := n
       let χ : (inversion d).Torus := x
       show linePhase d ρ (1, n'.1) χ • v = ((χ n' : Circle) : ℂ) • v
       refine congrArg (· • v) ?_
       show ((1 : Circle) : ℂ) * signValue (ρ n'.1.right) *
         ((χ ((inversion d).basis ((inversion d).basis.symm n')) : Circle) : ℂ) = _
       rw [show n'.1.right = 1 from n'.2, map_one, MulEquiv.apply_symm_apply]
       simp [signValue]
     continuous_op := fun e => trivialLine_continuous ((inversion d).momentumAct _) _ })
   { toFun := fun _ => signValue η • LinearMap.id
     toFun_toFun := fun _ (v : Fin 1 → ℂ) => by
       show signValue η • signValue η • v = v
       rw [smul_smul, ← signValue_mul, Int.units_mul_self]
       simp [signValue]
     continuous_toFun := trivialLine_continuous (ContinuousMap.id _) (.const _ (signValue η))
     op_toFun := fun e {x y} _ (v : Fin 1 → ℂ) => by
       show linePhase d ρ e y • (signValue η • v) =
         (((1 : ℤˣ) : ℤ) : ℂ) • (signValue η • (linePhase d ρ e y • v))
       rw [smul_comm]
       simp }

/-- The line for the point group: inversion acts by `ρ (-1)`, the gradation is `η`. -/
def pointParityLine (ρ : ℤˣ →* ℤˣ) (η : ℤˣ) :
    GradedTwistedBundle (inversionSymmorphic d).twist (.trivial _) :=
  .ofGradation (E :=
   { bundle := ComplexVectorBundle.trivial 1
     op := fun (e : Circle × ℤˣ) {x y} _ =>
       { toFun := fun v : Fin 1 → ℂ => ((e.1 : ℂ) * signValue (ρ e.2)) • v
         map_add' := fun v w : Fin 1 → ℂ => smul_add _ v w
         map_smul' := fun a (v : Fin 1 → ℂ) => by
           show _ • (a • v) = signConj 1 a • _
           rw [show signConj 1 a = a by simp [signConj], smul_comm] }
     op_mul := fun (e e' : Circle × ℤˣ) {x y z} _ _ _ (v : Fin 1 → ℂ) => by
       show (((e.1 * e'.1 : Circle) : ℂ) * signValue (ρ (e.2 * e'.2))) • v =
         ((e.1 : ℂ) * signValue (ρ e.2)) • (((e'.1 : ℂ) * signValue (ρ e'.2)) • v)
       rw [smul_smul, map_mul, signValue_mul, Circle.coe_mul, mul_mul_mul_comm]
     op_inl := fun z {x} _ (v : Fin 1 → ℂ) => by
       show ((z : ℂ) * signValue (ρ 1)) • v = (z : ℂ) • v
       simp [signValue]
     op_lift := fun n {x} _ (v : Fin 1 → ℂ) => by
       show (((1 : Circle) : ℂ) * signValue (ρ 1)) • v = ((1 : Circle) : ℂ) • v
       simp [signValue]
     continuous_op := fun e => trivialLine_continuous ((inversion d).momentumAct _) (.const _ _) })
   { toFun := fun _ => signValue η • LinearMap.id
     toFun_toFun := fun _ (v : Fin 1 → ℂ) => by
       show signValue η • signValue η • v = v
       rw [smul_smul, ← signValue_mul, Int.units_mul_self]
       simp [signValue]
     continuous_toFun := trivialLine_continuous (ContinuousMap.id _) (.const _ (signValue η))
     op_toFun := fun (e : Circle × ℤˣ) {x y} _ (v : Fin 1 → ℂ) => by
       show ((e.1 : ℂ) * signValue (ρ e.2)) • (signValue η • v) =
         (((1 : ℤˣ) : ℤ) : ℂ) • (signValue η • (((e.1 : ℂ) * signValue (ρ e.2)) • v))
       rw [smul_comm]
       simp }

/-- **Value: the restriction of a line of parity `ρ` and degree `η`.** -/
theorem inversion_restriction : ∀ (d : ℕ) (ρ : ℤˣ →* ℤˣ) (η : ℤˣ),
    (inversionSymmorphic d).IsRestriction (parityLine d ρ η) (pointParityLine d ρ η) := by
  intro d ρ η
  refine ⟨fun _ => LinearEquiv.refl ℂ (Fin 1 → ℂ), ?_, ?_, fun _ _ => rfl,
    fun (e : Circle × InversionGroup d) g he {x y} _ _ (v : Fin 1 → ℂ) => ?_⟩
  · exact @continuous_id _ (ComplexVectorBundle.trivial 1 :
      ComplexVectorBundle (inversion d).Torus).totalSpace
  · exact @continuous_id _ (ComplexVectorBundle.trivial 1 :
      ComplexVectorBundle (inversion d).Torus).totalSpace
  · show ((e.1 : ℂ) * signValue (ρ e.2.right)) • v = linePhase d ρ e y • v
    refine congrArg (· • v) ?_
    show _ = (e.1 : ℂ) * signValue (ρ e.2.right) * ((y ((inversion d).basis e.2.left) : Circle) : ℂ)
    rw [show e.2.left = 1 from congrArg SemidirectProduct.left
      (show e.2 = SemidirectProduct.inr g from he), map_one,
      show y 1 = 1 from MonoidHom.map_one (y : _ →* Circle)]
    simp

/-- **Pairs that fail**: a line restricts to no line of the other parity or the other degree. -/
theorem inversion_not_restriction : ∀ (d : ℕ) (ρ ρ' : ℤˣ →* ℤˣ) (η η' : ℤˣ),
    (inversionSymmorphic d).IsRestriction (parityLine d ρ η) (pointParityLine d ρ' η') →
      ρ' = ρ ∧ η' = η := by
  intro d ρ ρ' η η' ⟨f, _, _, hg, he⟩
  let x : (inversion d).Torus := (1 : (inversion d).translations →* Circle)
  let f₀ : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin 1 → ℂ) := f x
  let v : Fin 1 → ℂ := fun _ => 1
  have hv : f₀ v ≠ 0 := fun h => absurd (congrFun ((f₀.map_eq_zero_iff).1 h) 0) one_ne_zero
  have hη : η' = η := by
    have h : f₀ (signValue η' • v) = signValue η • f₀ v := hg x v
    rw [map_smul] at h
    exact signValue_injective (smul_left_injective ℂ hv h)
  refine ⟨MonoidHom.ext fun s => ?_, hη⟩
  have hx : x = (inversion d).momentumAct (SemidirectProduct.inr s) x :=
    DFunLike.ext (F := (inversion d).Torus) _ _ fun n => by
      rw [LatticeSymmetry.momentumAct_apply]
      show (1 : Circle) = signAct 1 1
      simp [signAct]
  have h : f₀ ((((1 : Circle) : ℂ) * signValue (ρ' s)) • v) =
      (((1 : Circle) : ℂ) * signValue (ρ s) * ((1 : Circle) : ℂ)) • f₀ v :=
    he ((1, SemidirectProduct.inr s) : Circle × InversionGroup d) s rfl hx hx v
  rw [map_smul] at h
  have h₁ := smul_left_injective ℂ hv h
  simp at h₁
  exact signValue_injective h₁

/-- The even and the odd inversion eigenvalue at the same degree do not restrict to each other. -/
theorem inversion_parity_not_restriction :
    ¬ (inversionSymmorphic 1).IsRestriction (parityLine 1 (MonoidHom.id _) 1)
      (pointParityLine 1 1 1) :=
  fun h => absurd (DFunLike.congr_fun (inversion_not_restriction _ _ _ _ _ h).1 (-1)) (by decide)

end Restriction

end AltlandZirnbauer.CrystallineSanity

end
