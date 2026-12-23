/-
Residual fields read in coordinates of dual bases.
-/
import Canon.FieldTheory.BVBFV.ResidualPushforward
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex

/-!
# Coordinates on residual fields

Dual bases make the residual fields of a polarised manifold, and of two of them together, a space
of coordinates.  The coordinate of a field is its pairing with the conjugate basis vector, so the
expansion in the basis turns the BV pairing into `BVBFV.coordinatePairing` and a compatible
identification into `BVBFV.identificationMatrix`.

## Main definitions

* `BVBFV.ResidualBases.coordinateVector`, `BVBFV.ResidualBases.coordinateRead`: one manifold.
* `BVBFV.pairVector`, `BVBFV.pairRead`: two manifolds.
* `BVBFV.componentCoordinates`: a field in one component.

## Main results

* `BVBFV.sum_pairRead_smul`: the expansion.
* `BVBFV.coordinatePairing_componentCoordinates`: the pairing.
* `BVBFV.identificationMatrix_eq`: the matrix of an identification.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- The sign of the pairing of two conjugate coordinates squares to one. -/
theorem coordinateSign_mul_self (n p : ℕ) :
    koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (p : ℤ))) * koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (p : ℤ))) =
      1 :=
  koszulSign_mul_self _ _

/-- The sign of the pairing of two conjugate coordinates is that of the residual pairing. -/
theorem coordinateSign_eq (n p : ℕ) :
    koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (p : ℤ))) = (-1) ^ (1 + n * (1 + p)) := by
  rw [koszulSign, one_mul, show 1 + (n : ℤ) * (1 - p) = ((1 + n * (1 + p) : ℕ) : ℤ) +
    -(2 * ((n : ℤ) * p)) by push_cast; ring, Int.negOnePow_add, Int.negOnePow_neg,
    Int.negOnePow_two_mul, mul_one, ← zpow_natCast, Int.coe_negOnePow_natCast]
  push_cast
  rfl

namespace ResidualBases

variable (c : ResidualBases gf)

/-- The basis vector of a coordinate. -/
def coordinateVector : Bool × c.gaugeData.Res → Σ g, ResidualFields P g
  | (true, ⟨p, j⟩) => ⟨1 - ((p : ℕ) : ℤ), residualA P p (c.basisA p j)⟩
  | (false, ⟨p, j⟩) =>
      ⟨(n : ℤ) - 1 - ((n + 1 - (p : ℕ) : ℕ) : ℤ), residualB P (n + 1 - p) (c.basisB p j)⟩

/-- The degree of a basis vector. -/
theorem coordinateVector_degree {ι : Type} (i : ι) (y : Bool × c.gaugeData.Res) :
    coordinateDegree c.gaugeData.deg (y.1, i, y.2) = (c.coordinateVector y).1 := by
  obtain ⟨_ | _, p, j⟩ := y
  · have := p.isLt
    show ((p : ℕ) : ℤ) - 2 = (n : ℤ) - 1 - ((n + 1 - (p : ℕ) : ℕ) : ℤ)
    omega
  · rfl

/-- A coordinate: the pairing with the conjugate basis vector, with its sign. -/
def coordinateRead (b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ)
    (y : Bool × c.gaugeData.Res) (g : ℤ) : ResidualFields P g →ₗ[ℝ] ℝ :=
  koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg y.2 : ℤ))) •
    (b g (c.coordinateVector (!y.1, y.2)).1).flip (c.coordinateVector (!y.1, y.2)).2

theorem coordinateRead_apply (y : Bool × c.gaugeData.Res) {g : ℤ} (v : ResidualFields P g) :
    c.coordinateRead b y g v = koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg y.2 : ℤ))) *
      b g (c.coordinateVector (!y.1, y.2)).1 v (c.coordinateVector (!y.1, y.2)).2 :=
  rfl

variable {c}

/-- A coordinate sees one degree. -/
theorem coordinateRead_eq_zero (hb : IsResidualPairing P b) {y : Bool × c.gaugeData.Res} {g : ℤ}
    (h : (c.coordinateVector y).1 ≠ g) : c.coordinateRead b y g = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [coordinateRead_apply, hb.2.1 _ _ ?_]
  · simp
  · obtain ⟨_ | _, p, j⟩ := y <;> have := p.isLt <;>
      simp only [coordinateVector, Bool.not_true, Bool.not_false] at h ⊢ <;> omega

open Classical in
/-- Dual bases give dual coordinates. -/
theorem coordinateRead_coordinateVector (hb : IsResidualPairing P b)
    (y y' : Bool × c.gaugeData.Res) :
    c.coordinateRead b y (c.coordinateVector y').1 (c.coordinateVector y').2 =
      if y = y' then 1 else 0 := by
  have key₀ : ∀ (p : Fin (n + 2)) (j : Fin (c.rank p)) (p' : Fin (n + 2)) (j' : Fin (c.rank p')),
      b ((n : ℤ) - 1 - ((n + 1 - (p : ℕ) : ℕ) : ℤ)) (1 - ((p' : ℕ) : ℤ))
        (residualB P (n + 1 - p) (c.basisB p j)) (residualA P p' (c.basisA p' j')) =
      if (⟨p, j⟩ : Σ p, Fin (c.rank p)) = ⟨p', j'⟩ then
        koszulSign ℝ 1 (1 + (n : ℤ) * (1 - ((p : ℕ) : ℤ))) else 0 := by
    intro p j p' j'
    rw [coordinateSign_eq, hb.apply_classes]
    by_cases hp : p = p'
    · subst hp
      have hd : classPairing P p (n + 1 - p) (c.basisB p j) (c.basisA p j') =
          if j = j' then 1 else 0 := by
        rw [← c.duality p j j', ← classPairing_apply, gf.classB_repB, gf.classA_repA]
      rw [hd]
      by_cases hj : j = j' <;> simp [hj]
    · have := p.isLt
      have := p'.isLt
      have : (p : ℕ) ≠ p' := fun h => hp (Fin.ext h)
      have hz : classPairing P p' (n + 1 - p) = 0 := classPairing_eq_zero P (by omega)
      rw [hz, if_neg (fun h => hp (congrArg Sigma.fst h))]
      simp
  have key : ∀ r r' : c.gaugeData.Res,
      b (c.coordinateVector (false, r)).1 (c.coordinateVector (true, r')).1
        (c.coordinateVector (false, r)).2 (c.coordinateVector (true, r')).2 =
      if r = r' then koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) else 0 :=
    fun r r' => (key₀ r.1 r.2 r'.1 r'.2).trans (if_congr Iff.rfl rfl rfl)
  obtain ⟨_ | _, r⟩ := y <;> obtain ⟨_ | _, r'⟩ := y' <;> rw [coordinateRead_apply]
  · show _ * b _ _ (c.coordinateVector (false, r')).2 (c.coordinateVector (true, r)).2 = _
    rw [key r' r]
    by_cases h : r' = r
    · subst h; simp [coordinateSign_mul_self]
    · simp [h, Ne.symm h]
  · rw [if_neg (fun h => Bool.false_ne_true (congrArg Prod.fst h))]
    exact mul_eq_zero_of_right _ (hb.2.2.1 _ _ _ _)
  · rw [if_neg (fun h => Bool.false_ne_true (congrArg Prod.fst h).symm)]
    exact mul_eq_zero_of_right _ (hb.2.2.2.1 _ _ _ _)
  · rw [Bool.not_true, hb.1, key r r']
    by_cases h : r = r'
    · subst h; simp [coordinateSign_mul_self]
    · simp [h]

/-- **Expansion in the basis**, read by linear maps. -/
theorem sum_coordinateRead_smul (hb : IsResidualPairing P b) {X : Type*} [AddCommGroup X]
    [Module ℝ X] (Λ : ∀ g, ResidualFields P g →ₗ[ℝ] X) {g : ℤ} (v : ResidualFields P g) :
    Λ g v = ∑ y : Bool × c.gaugeData.Res,
      c.coordinateRead b y g v • Λ (c.coordinateVector y).1 (c.coordinateVector y).2 := by
  classical
  let Λ' : ∀ g, ResidualFields P g →ₗ[ℝ] X := fun g => ∑ y : Bool × c.gaugeData.Res,
    (c.coordinateRead b y g).smulRight (Λ (c.coordinateVector y).1 (c.coordinateVector y).2)
  have hv : ∀ y : Bool × c.gaugeData.Res,
      Λ (c.coordinateVector y).1 (c.coordinateVector y).2 =
        Λ' (c.coordinateVector y).1 (c.coordinateVector y).2 := fun y => by
    simp [Λ', coordinateRead_coordinateVector hb]
  have e : Λ = Λ' := residual_ext P (fun p x => ?_) fun q x => ?_
  · conv_lhs => rw [e]
    simp [Λ']
  · by_cases hp : p ≤ n + 1
    · have h := (c.basisA ⟨p, by omega⟩).ext (f₁ := (Λ _).comp (residualA P p))
        (f₂ := (Λ' _).comp (residualA P p)) fun j => hv (true, ⟨⟨p, by omega⟩, j⟩)
      exact LinearMap.congr_fun h x
    · simp [P.cohomologyA_eq_zero (by omega) x]
  · by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p < n + 2 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      have h := (c.basisB ⟨p, hp⟩).ext (f₁ := (Λ _).comp (residualB P (n + 1 - p)))
        (f₂ := (Λ' _).comp (residualB P (n + 1 - p))) fun j => hv (false, ⟨⟨p, hp⟩, j⟩)
      exact LinearMap.congr_fun h x
    · simp [P.cohomologyB_eq_zero (by omega) x]

/-- An `a`-coordinate is the coordinate of that component. -/
theorem coordinateRead_true (hb : IsResidualPairing P b) (p : Fin (n + 2)) (j : Fin (c.rank p))
    {g : ℤ} (v : ResidualFields P g) :
    c.coordinateRead b (true, ⟨p, j⟩) g v = (c.basisA p).repr (compA P g p v) j := by
  classical
  have h : (c.basisA p).repr (compA P g p v) j = _ :=
    sum_coordinateRead_smul (c := c) hb (fun g => ((c.basisA p).coord j).comp (compA P g p)) v
  have e : ∀ y : Bool × c.gaugeData.Res,
      ((c.basisA p).coord j).comp (compA P (c.coordinateVector y).1 p)
        (c.coordinateVector y).2 = if y = (true, ⟨p, j⟩) then (1 : ℝ) else 0 := by
    rintro ⟨_ | _, p', j'⟩
    · show (c.basisA p).repr (compA P _ p (residualB P (n + 1 - p') (c.basisB p' j'))) j = _
      rw [compA_residualB, if_neg (fun h => Bool.false_ne_true (congrArg Prod.fst h))]
      simp
    · show (c.basisA p).repr (compA P _ p (residualA P p' (c.basisA p' j'))) j = _
      by_cases hp : p' = p
      · subst hp
        rw [compA_residualA_self, Basis.repr_self, Finsupp.single_apply]
        exact if_congr ⟨fun h => by subst h; rfl,
          fun h => eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2⟩ rfl rfl
      · rw [compA_residualA_of_ne P (fun h => hp (Fin.ext h).symm)]
        refine Eq.trans ?_ (if_neg fun h => hp (Sigma.mk.inj (Prod.mk.inj h).2).1).symm
        simp
  rw [h]
  simp [e]

/-- A `b`-coordinate is the coordinate of that component. -/
theorem coordinateRead_false (hb : IsResidualPairing P b) (p : Fin (n + 2)) (j : Fin (c.rank p))
    {g : ℤ} (v : ResidualFields P g) :
    c.coordinateRead b (false, ⟨p, j⟩) g v =
      (c.basisB p).repr (compB P g (n + 1 - p) v) j := by
  classical
  have h : (c.basisB p).repr (compB P g (n + 1 - p) v) j = _ :=
    sum_coordinateRead_smul (c := c) hb
      (fun g => ((c.basisB p).coord j).comp (compB P g (n + 1 - p))) v
  have e : ∀ y : Bool × c.gaugeData.Res,
      ((c.basisB p).coord j).comp (compB P (c.coordinateVector y).1 (n + 1 - p))
        (c.coordinateVector y).2 = if y = (false, ⟨p, j⟩) then (1 : ℝ) else 0 := by
    rintro ⟨_ | _, p', j'⟩
    · show (c.basisB p).repr (compB P _ (n + 1 - p) (residualB P (n + 1 - p') (c.basisB p' j'))) j
        = _
      by_cases hp : p' = p
      · subst hp
        rw [compB_residualB_self, Basis.repr_self, Finsupp.single_apply]
        exact if_congr ⟨fun h => by subst h; rfl,
          fun h => eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2⟩ rfl rfl
      · have := p.isLt
        have := p'.isLt
        have : (p : ℕ) ≠ p' := fun h => hp (Fin.ext h).symm
        rw [compB_residualB_of_ne P (show n + 1 - (p : ℕ) ≠ n + 1 - p' by omega)]
        refine Eq.trans ?_ (if_neg fun h => hp (Sigma.mk.inj (Prod.mk.inj h).2).1).symm
        simp
    · show (c.basisB p).repr (compB P _ (n + 1 - p) (residualA P p' (c.basisA p' j'))) j = _
      rw [compB_residualA, if_neg (fun h => Bool.false_ne_true (congrArg Prod.fst h).symm)]
      simp
  rw [h]
  simp [e]

/-- **The pairing in coordinates**, on one manifold. -/
theorem sum_coordinateRead_mul (hb : IsResidualPairing P b) {g h : ℤ} (v : ResidualFields P g)
    (w : ResidualFields P h) :
    b g h v w = ∑ r, koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) *
      (c.coordinateRead b (false, r) g v * c.coordinateRead b (true, r) h w +
        c.coordinateRead b (true, r) g v * c.coordinateRead b (false, r) h w) := by
  have hb' : ∀ a r, b (c.coordinateVector (a, r)).1 h (c.coordinateVector (a, r)).2 w =
      koszulSign ℝ 1 (1 + (n : ℤ) * (1 - (c.gaugeData.deg r : ℤ))) *
        c.coordinateRead b (!a, r) h w := fun a r => by
    rw [coordinateRead_apply, Bool.not_not, ← mul_assoc, coordinateSign_mul_self, one_mul, hb.1]
  rw [show b g h v w = _ from sum_coordinateRead_smul (c := c) hb (fun g => (b g h).flip w) v,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [LinearMap.flip_apply, smul_eq_mul, hb', Bool.not_true, Bool.not_false]
  ring

/-- An `a`-coordinate of a field in the degree of that kind and form degree. -/
theorem coordinateRead_true_dite (hb : IsResidualPairing P b) (p p' : Fin (n + 2))
    (j' : Fin (c.rank p')) (v : ResidualFields P (1 - (p : ℕ))) :
    c.coordinateRead b (true, ⟨p', j'⟩) (1 - (p : ℕ)) v =
      if h : p' = p then (c.basisA p).repr (componentA P p v) (Fin.cast (by rw [h]) j') else 0 := by
  rw [coordinateRead_true hb]
  by_cases h : p' = p
  · subst h
    rw [dif_pos rfl, compA_apply (show ((p' : ℕ) : ℤ) = 1 - (1 - ((p' : ℕ) : ℤ)) by ring)]
    rfl
  · rw [dif_neg h, compA, dif_neg fun e => h (Fin.ext (by omega))]
    simp

/-- A `b`-coordinate of a field in the degree of that kind and form degree. -/
theorem coordinateRead_false_dite (hb : IsResidualPairing P b) (p p' : Fin (n + 2))
    (j' : Fin (c.rank p'))
    (v : ResidualFields P ((n : ℤ) - 1 - ((n + 1 - (p : ℕ) : ℕ) : ℤ))) :
    c.coordinateRead b (false, ⟨p', j'⟩) ((n : ℤ) - 1 - ((n + 1 - (p : ℕ) : ℕ) : ℤ)) v =
      if h : p' = p then
        (c.basisB p).repr (componentB P (n + 1 - p) v) (Fin.cast (by rw [h]) j') else 0 := by
  rw [coordinateRead_false hb]
  by_cases h : p' = p
  · subst h
    rw [dif_pos rfl, compB_apply (show ((n + 1 - (p' : ℕ) : ℕ) : ℤ) =
      (n : ℤ) - 1 - ((n : ℤ) - 1 - ((n + 1 - (p' : ℕ) : ℕ) : ℤ)) by ring)]
    rfl
  · have := p.isLt
    have := p'.isLt
    rw [dif_neg h, compB, dif_neg fun e => h (Fin.ext (by omega))]
    simp

end ResidualBases

section Pair

variable {P₁ P₂ : PolarisedManifold n} {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}

/-- The basis vector of a coordinate of two manifolds together. -/
def pairVector : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → Σ g, PairResidual P₁ P₂ g
  | (inA, Sum.inl r) => ⟨(c₁.coordinateVector (inA, r)).1, ((c₁.coordinateVector (inA, r)).2, 0)⟩
  | (inA, Sum.inr r) => ⟨(c₂.coordinateVector (inA, r)).1, (0, (c₂.coordinateVector (inA, r)).2)⟩

/-- A coordinate of two manifolds together. -/
def pairRead (b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ) :
    Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] ℝ
  | (inA, Sum.inl r), g => (c₁.coordinateRead b₁ (inA, r) g).comp (LinearMap.fst ℝ _ _)
  | (inA, Sum.inr r), g => (c₂.coordinateRead b₂ (inA, r) g).comp (LinearMap.snd ℝ _ _)

/-- The degree of a basis vector. -/
theorem pairVector_degree {ι : Type} (i : ι)
    (y : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (y.1, i, y.2) =
      (pairVector c₁ c₂ y).1 := by
  obtain ⟨inA, r | r⟩ := y
  · exact c₁.coordinateVector_degree i (inA, r)
  · exact c₂.coordinateVector_degree i (inA, r)

variable {c₁ c₂}

/-- A coordinate sees one degree. -/
theorem pairRead_eq_zero (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {y : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)} {g : ℤ}
    (h : (pairVector c₁ c₂ y).1 ≠ g) : pairRead c₁ c₂ b₁ b₂ y g = 0 := by
  obtain ⟨inA, r | r⟩ := y
  · rw [pairRead, c₁.coordinateRead_eq_zero hb₁ h, LinearMap.zero_comp]
  · rw [pairRead, c₂.coordinateRead_eq_zero hb₂ h, LinearMap.zero_comp]

open Classical in
/-- The coordinates of a basis vector. -/
theorem pairRead_pairVector (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (y y' : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    pairRead c₁ c₂ b₁ b₂ y (pairVector c₁ c₂ y').1 (pairVector c₁ c₂ y').2 =
      if y = y' then 1 else 0 := by
  obtain ⟨inA, r | r⟩ := y <;> obtain ⟨inA', r' | r'⟩ := y'
  · refine (ResidualBases.coordinateRead_coordinateVector hb₁ (inA, r) (inA', r')).trans ?_
    simp [Prod.ext_iff]
  · simp [pairRead, pairVector]
    show c₁.coordinateRead b₁ (inA, r) (c₂.coordinateVector (inA', r')).1 0 = 0
    exact map_zero _
  · simp [pairRead, pairVector]
    show c₂.coordinateRead b₂ (inA, r) (c₁.coordinateVector (inA', r')).1 0 = 0
    exact map_zero _
  · refine (ResidualBases.coordinateRead_coordinateVector hb₂ (inA, r) (inA', r')).trans ?_
    simp [Prod.ext_iff]

/-- **Expansion in the basis of two manifolds**, read by linear maps. -/
theorem sum_pairRead_smul (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {X : Type*} [AddCommGroup X] [Module ℝ X] (Λ : ∀ g, PairResidual P₁ P₂ g →ₗ[ℝ] X) {g : ℤ}
    (v : PairResidual P₁ P₂ g) :
    Λ g v = ∑ y, pairRead c₁ c₂ b₁ b₂ y g v •
      Λ (pairVector c₁ c₂ y).1 (pairVector c₁ c₂ y).2 := by
  obtain ⟨v₁, v₂⟩ := v
  rw [show (v₁, v₂) = ((v₁, 0) : PairResidual P₁ P₂ g) + (0, v₂) by simp, map_add,
    show Λ g (v₁, 0) = _ from ResidualBases.sum_coordinateRead_smul (c := c₁) hb₁
      (fun g => (Λ g).comp (LinearMap.inl ℝ _ _)) v₁,
    show Λ g (0, v₂) = _ from ResidualBases.sum_coordinateRead_smul (c := c₂) hb₂
      (fun g => (Λ g).comp (LinearMap.inr ℝ _ _)) v₂]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp [pairRead, pairVector]
  abel

variable {ι : Type}

open Classical in
/-- A field in one component, in coordinates. -/
def componentCoordinates (b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ)
    (b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ) (i : ι) (g : ℤ) :
    PairResidual P₁ P₂ g →ₗ[ℝ] (Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :=
  LinearMap.pi fun y => if y.2.1 = i then pairRead c₁ c₂ b₁ b₂ (y.1, y.2.2) g else 0

open Classical in
theorem componentCoordinates_apply (i : ι) {g : ℤ} (v : PairResidual P₁ P₂ g)
    (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    componentCoordinates b₁ b₂ i g v y =
      if y.2.1 = i then pairRead c₁ c₂ b₁ b₂ (y.1, y.2.2) g v else 0 := by
  simp only [componentCoordinates, LinearMap.pi_apply]
  split <;> rfl

/-- The coordinates of a homogeneous field have its degree. -/
theorem componentCoordinates_eq_zero (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (i : ι) {g : ℤ} (v : PairResidual P₁ P₂ g)
    (y : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res))
    (h : coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ g) :
    componentCoordinates b₁ b₂ i g v y = 0 := by
  classical
  rw [componentCoordinates_apply]
  split_ifs
  · rw [pairRead_eq_zero hb₁ hb₂ (by rwa [← pairVector_degree c₁ c₂ y.2.1]), LinearMap.zero_apply]
  · rfl

/-- A sum against the coordinates of a field in one component. -/
theorem sum_componentCoordinates_mul [Fintype ι] (i : ι) {g : ℤ} (v : PairResidual P₁ P₂ g)
    (F : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ) :
    ∑ y, componentCoordinates b₁ b₂ i g v y * F y =
      ∑ z, pairRead c₁ c₂ b₁ b₂ z g v * F (z.1, i, z.2) := by
  classical
  simp only [Fintype.sum_prod_type, componentCoordinates_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

open Classical in
/-- A bilinear form in coordinates. -/
theorem sum_componentCoordinates [Fintype ι] (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂)
    (B : ∀ g h, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ h →ₗ[ℝ] ℝ) (i : ι) {g : ℤ}
    (v : PairResidual P₁ P₂ g) (j : ι) {h : ℤ} (w : PairResidual P₁ P₂ h) :
    ∑ y, ∑ y', componentCoordinates (c₁ := c₁) (c₂ := c₂) b₁ b₂ i g v y *
      componentCoordinates (c₁ := c₁) (c₂ := c₂) b₁ b₂ j h w y' *
      (if y.2.1 = y'.2.1 then B (pairVector c₁ c₂ (y.1, y.2.2)).1
        (pairVector c₁ c₂ (y'.1, y'.2.2)).1 (pairVector c₁ c₂ (y.1, y.2.2)).2
        (pairVector c₁ c₂ (y'.1, y'.2.2)).2 else 0) = if i = j then B g h v w else 0 := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_componentCoordinates_mul]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [show B g h v w = _ from sum_pairRead_smul (c₁ := c₁) (c₂ := c₂) hb₁ hb₂
      (fun g => (B g h).flip w) v]
    simp only [LinearMap.flip_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
    exact (sum_pairRead_smul (c₁ := c₁) (c₂ := c₂) hb₁ hb₂
      (fun h => B (pairVector c₁ c₂ z).1 h (pairVector c₁ c₂ z).2) w).symm
  · simp [hij]

/-- **The pairing in coordinates.** -/
theorem coordinatePairing_componentCoordinates [Fintype ι] [DecidableEq ι]
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (i j : ι) {g h : ℤ}
    (v : PairResidual P₁ P₂ g) (w : PairResidual P₁ P₂ h) :
    coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      (componentCoordinates b₁ b₂ i g v) (componentCoordinates b₁ b₂ j h w) =
        if i = j then pairForm b₁ b₂ g h v w else 0 := by
  classical
  simp only [coordinatePairing, componentCoordinates_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp), if_pos rfl, pairForm_apply,
      ResidualBases.sum_coordinateRead_mul (c := c₁) hb₁,
      ResidualBases.sum_coordinateRead_mul (c := c₂) hb₂, Fintype.sum_sum_type]
    simp [pairRead]
  · simp only [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases hk : k = i
    · subst hk; simp [hij]
    · simp [hk]

open Classical in
/-- A unit vector of the coordinate space. -/
theorem componentCoordinates_pairVector (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (i : ι) (z : Bool × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    componentCoordinates b₁ b₂ i (pairVector c₁ c₂ z).1 (pairVector c₁ c₂ z).2 =
      Pi.single (z.1, i, z.2) 1 := by
  funext y
  rw [componentCoordinates_apply, pairRead_pairVector hb₁ hb₂, Pi.single_apply]
  obtain ⟨a, k, r⟩ := y
  obtain ⟨a', r'⟩ := z
  simp only [Prod.mk.injEq]
  by_cases hk : k = i <;> simp [hk]

variable {gf : GaugeFixing P} {c : ResidualBases gf} {G : BoundaryGluing P₁ P₂ P}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}

/-- **The matrix of a compatible identification** has the coordinates of the images of the basis
vectors as rows. -/
theorem identificationMatrix_eq (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) (x : Bool × ι × c.gaugeData.Res) :
    identificationMatrix c₁ c₂ c ι Φ x = componentCoordinates b₁ b₂ x.2.1
      (c.coordinateVector (x.1, x.2.2)).1
      (Φ _ (c.coordinateVector (x.1, x.2.2)).2) := by
  classical
  have key : ∀ {A B C : Prop} [Decidable A] [Decidable B] [Decidable C], (A ↔ C) → ∀ f : B → ℝ,
      (if h : A ∧ B then f h.2 else 0) = if C then (if h : B then f h else 0) else 0 := by
    intro A B C _ _ _ hAC f
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB, ← hAC]
  funext y
  rw [componentCoordinates_apply]
  obtain ⟨a, i, p, j⟩ := x
  obtain ⟨a', i', r'⟩ := y
  rcases a with _ | _ <;> rcases a' with _ | _ <;> rcases r' with ⟨p', j'⟩ | ⟨p', j'⟩
  · refine Eq.trans ?_ (if_congr Iff.rfl
      (ResidualBases.coordinateRead_false_dite hb₁ p p' j' _).symm rfl)
    exact key eq_comm fun h => (c₁.basisB p).repr _ (Fin.cast (by rw [h]) j')
  · refine Eq.trans ?_ (if_congr Iff.rfl
      (ResidualBases.coordinateRead_false_dite hb₂ p p' j' _).symm rfl)
    exact key eq_comm fun h => (c₂.basisB p).repr _ (Fin.cast (by rw [h]) j')
  · refine ((if_congr Iff.rfl (?_ : c₁.coordinateRead b₁ _ _ _ = 0) rfl).trans (ite_self 0)).symm
    rw [ResidualBases.coordinateRead_true hb₁, compA_eq_zero, map_zero, Finsupp.zero_apply]
    exact (hΦ.2.2.1 _ _ rfl).1
  · refine ((if_congr Iff.rfl (?_ : c₂.coordinateRead b₂ _ _ _ = 0) rfl).trans (ite_self 0)).symm
    rw [ResidualBases.coordinateRead_true hb₂, compA_eq_zero, map_zero, Finsupp.zero_apply]
    exact (hΦ.2.2.1 _ _ rfl).2
  · refine ((if_congr Iff.rfl (?_ : c₁.coordinateRead b₁ _ _ _ = 0) rfl).trans (ite_self 0)).symm
    rw [ResidualBases.coordinateRead_false hb₁, compB_eq_zero, map_zero, Finsupp.zero_apply]
    exact (hΦ.2.1 _ _ rfl).1
  · refine ((if_congr Iff.rfl (?_ : c₂.coordinateRead b₂ _ _ _ = 0) rfl).trans (ite_self 0)).symm
    rw [ResidualBases.coordinateRead_false hb₂, compB_eq_zero, map_zero, Finsupp.zero_apply]
    exact (hΦ.2.1 _ _ rfl).2
  · refine Eq.trans ?_ (if_congr Iff.rfl
      (ResidualBases.coordinateRead_true_dite hb₁ p p' j' _).symm rfl)
    exact key eq_comm fun h => (c₁.basisA p).repr _ (Fin.cast (by rw [h]) j')
  · refine Eq.trans ?_ (if_congr Iff.rfl
      (ResidualBases.coordinateRead_true_dite hb₂ p p' j' _).symm rfl)
    exact key eq_comm fun h => (c₂.basisA p).repr _ (Fin.cast (by rw [h]) j')

end Pair

end BVBFV
