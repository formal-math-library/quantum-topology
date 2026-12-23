/-
Fibre integrals with a quadratic exponent, for a number in the place of Planck's constant.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Pushforward
import Canon.Lemmas.FurtherNotions.BVBFV.FibreStokes
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward

/-!
# Fibre integrals with a quadratic exponent

* Over a Lagrangian on which the exponent is nondegenerate the fibre integral of a half-density
  exists, is unique and is a half-density, and it commutes with the Laplacians.
* The fibre integral of `exp (i/ħ (a x²/2 + c x y))` over the line of `x` is the Gaussian factor
  times `exp (-i c² y² / 2aħ)`.
* The fibre integral over nothing is the identity.
-/

namespace Supplements.QuadraticFibre

noncomputable section

open BVBFV BVBFV.GaussianPushforwardSanity Module
open OddSymplecticSanity (pair form standard)

/-- The zero space. -/
abbrev Zero (_ : ℤ) : Type := PUnit

/-- The inclusion of the zero space. -/
def zeroMap (g : ℤ) : Zero g →ₗ[ℝ] pair g := 0

section Fibre

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)} {ħ : ℝ}
  (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
  (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)

/-- On `L` the quadratic function `S` is `i/ħ` times the form `Q`, graded symmetric and
nondegenerate there. -/
def IsWeight (L : ∀ g, Submodule ℝ (V g)) (Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (ħ : ℝ)
    (S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ) : Prop :=
  (S ∈ formalFunctionals _ ℂ ∧ HasDegree 0 S ∧ ∀ l, l.length ≠ 2 → S l = 0) ∧
    (∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ)) ∧
    (∀ g h x y, Q g h x y ≠ 0 → Even (g + h)) ∧
    (∀ g h x y, Q g h x y = koszulSign ℝ g h * Q h g y x) ∧
    ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0

include hb hb₀ hΦ in
/-- **The fibre integral of a half-density `T exp S`** over a Lagrangian on which `S` is
nondegenerate exists, is unique and is a half-density. -/
theorem existsUnique_isFixedFrameIntegral
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, IsHalfDensity Ψ₀ ∧ ∀ Ψ, IsPushforward b Φ L (fun g h x y => Q g h x y) ħ
      (fun v => T v • exp S) Ψ ↔ Ψ = Ψ₀ := by
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, heven, hsymm, hnd⟩ := hS
  have hQ : IsEvenForm fun g h x y => Q g h x y :=
    ⟨Q, fun _ _ _ _ => rfl, fun g h x y => ⟨hsymm g h x y, heven g h x y⟩⟩
  have hΨ : IsHalfDensity fun v => T v • exp S := fun v w =>
    (congrArg (· • exp S) (hT v w)).trans (smul_assoc _ _ _)
  obtain ⟨Ψ₀, h⟩ := exists_isPushforward_exp (Q := fun g h x y => Q g h x y) hb hb₀ hΦ hL
    hħ hmem hdeg h2 hQS hnd hQ hΨ T fun _ => rfl
  exact ⟨Ψ₀, h.isHalfDensity, fun Ψ => ⟨h.unique, fun h' => h' ▸ h⟩⟩

include hb hb₀ hΦ in
/-- **The fibre integral is a chain map**: for a polynomial `P` the integral of the Laplacian of
`T exp S P` is the Laplacian of the integral of `T exp S P`. -/
theorem exists_isFixedFrameIntegral_laplacian
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
    {S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : IsWeight L Q ħ S)
    (hP : P ∈ formalFunctionals _ ℂ) {n : ℕ} (hn : ∀ l, n < l.length → P l = 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    ∃ Ψ₀, ∀ Ψ,
      (IsPushforward b Φ L (fun g h x y => Q g h x y) ħ (fun v => T v • mul (exp S) P) Ψ ↔
        Ψ = Ψ₀) ∧
      (IsPushforward b Φ L (fun g h x y => Q g h x y) ħ
        (fun v => laplacian b (T v • mul (exp S) P)) Ψ ↔ Ψ = fun u => laplacian b₀ (Ψ₀ u)) := by
  obtain ⟨⟨hmem, hdeg, h2⟩, hQS, heven, hsymm, hnd⟩ := hS
  have hQ : IsEvenForm fun g h x y => Q g h x y :=
    ⟨Q, fun _ _ _ _ => rfl, fun g h x y => ⟨hsymm g h x y, heven g h x y⟩⟩
  obtain ⟨Ψ₀, h⟩ := FurtherNotions.FibreStokes.exists_isPushforward_exp_mul
    (Q := fun g h x y => Q g h x y) (T := T) hb hb₀ hΦ hL hħ hmem hdeg h2 hQS hP hn hQ hT hnd
  have h' := FurtherNotions.FibreStokes.isPushforward_laplacian hb hb₀ hΦ hL hħ hmem hdeg h2
    hQS hP hn h
  simp only [laplacian_smul hb] at h' ⊢
  exact ⟨Ψ₀, fun Ψ => ⟨⟨h.unique, fun e => e ▸ h⟩, h'.unique, fun e => e ▸ h'⟩⟩

/-- **An integral in fixed frames is the fibre integral**, for a number `ħ`. -/
theorem isBVPushforward_iff_eq (hħ : 0 < ħ) {Q : ∀ g h, V g → V h → ℝ}
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    {Ψ₀ Ψ₁ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) :
    IsBVPushforward b Φ L Q (√ħ : ℂ) Ψ Ψ₁ ↔ Ψ₁ = Ψ₀ :=
  ⟨fun h' => h'.unique (h.isBVPushforward hħ), fun h' => h' ▸ h.isBVPushforward hħ⟩

end Fibre

/-! ### Completing the square -/

/-- The parameter `y`. -/
@[reducible] def parameter : GradedSpace.{0} := lineSpace fun _ : Unit => (0 : ℤ)

/-- The coordinates `(x, y)` of a point: that of degree zero and the parameter. -/
def coordinates : ((GradedSpace.ofDegrees pair).prod parameter).Point → ℝ × ℝ
  | ⟨Sum.inl g, v⟩ => (if g.down = 0 then ∑ i, (show pair g.down from v) i else 0, 0)
  | ⟨Sum.inr _, y⟩ => (0, (show ℝ from y))

/-- The exponent `i/ħ (a x² / 2 + c x y)`. -/
def exponent (a c ħ : ℝ) : List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ
  | [p, q] => Complex.I / ħ * ((a * (coordinates p).1 * (coordinates q).1 +
      c * ((coordinates p).1 * (coordinates q).2 + (coordinates p).2 * (coordinates q).1) : ℝ) : ℂ)
  | _ => 0

/-- The half-density `√(dx dξ) exp (i/ħ (a x² / 2 + c x y))`. -/
def density (a c ħ : ℝ) (v : GradedBasis pair) :
    List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ :=
  ((|berezinian standard v| ^ (1 / 2 : ℝ) : ℝ) : ℂ) • exp (exponent a c ħ)

/-- The coefficient of the quadratic form on the line. -/
def weight (a : ℝ) (g h : ℤ) : pair g →ₗ[ℝ] pair h →ₗ[ℝ] ℝ :=
  if g = 0 ∧ h = 0 then
    a • LinearMap.mk₂ ℝ (fun v w => (∑ i, v i) * ∑ j, w j)
      (fun v v' w => by simp [Finset.sum_add_distrib, add_mul])
      (fun c v w => by simp [← Finset.mul_sum, mul_assoc])
      (fun v w w' => by simp [Finset.sum_add_distrib, mul_add])
      (fun c v w => by simp [← Finset.mul_sum, mul_left_comm])
  else 0

/-- The value of the parameter. -/
def parameterValue : ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℝ
  | ⟨Sum.inl _, _⟩ => 0
  | ⟨Sum.inr _, y⟩ => (show ℝ from y)

/-- The exponent `-i c² y² / 2aħ` left on the parameter. -/
def effective (a c ħ : ℝ) : List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ
  | [p, q] => -(Complex.I / ħ) * ((c ^ 2 / a * (parameterValue p * parameterValue q) : ℝ) : ℂ)
  | _ => 0

/-- The Gaussian factor times the exponential of the effective exponent. -/
def integrated (a c ħ : ℝ) (_ : GradedBasis Zero) :
    List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ :=
  gaussianNormalisation ![0] !![a] ħ • exp (effective a c ħ)

/-- The coordinates add. -/
theorem coordinates_add (i : ((GradedSpace.ofDegrees pair).prod parameter).Index)
    (v w : ((GradedSpace.ofDegrees pair).prod parameter).space i) :
    coordinates ⟨i, v + w⟩ = coordinates ⟨i, v⟩ + coordinates ⟨i, w⟩ := by
  match i with
  | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp [coordinates, hg]
        exact Finset.sum_add_distrib
      · simp [coordinates, hg]
  | Sum.inr _ => exact Prod.ext (add_zero (0 : ℝ)).symm rfl

/-- The coordinates are homogeneous. -/
theorem coordinates_smul (i : ((GradedSpace.ofDegrees pair).prod parameter).Index) (r : ℝ)
    (v : ((GradedSpace.ofDegrees pair).prod parameter).space i) :
    coordinates ⟨i, r • v⟩ = r • coordinates ⟨i, v⟩ := by
  match i with
  | Sum.inl ⟨g⟩ =>
      by_cases hg : g = 0
      · simp [coordinates, hg]
        exact (Finset.mul_sum _ _ _).symm
      · simp [coordinates, hg]
  | Sum.inr _ => exact Prod.ext (mul_zero r).symm rfl

/-- A point with a coordinate has degree zero. -/
theorem degree_eq_zero (p : ((GradedSpace.ofDegrees pair).prod parameter).Point)
    (h : coordinates p ≠ 0) : ((GradedSpace.ofDegrees pair).prod parameter).degree p.1 = 0 := by
  obtain ⟨⟨g⟩ | i, v⟩ := p
  · by_contra hg
    exact h (Prod.ext (if_neg hg) rfl)
  · rfl

/-- The exponent is a formal function. -/
theorem exponent_mem (a c ħ : ℝ) : exponent a c ħ ∈
    formalFunctionals ((GradedSpace.ofDegrees pair).prod parameter) ℂ := by
  refine ⟨fun pre post i v w => ?_, fun pre post i r v => ?_, fun pre post x y => ?_⟩
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [exponent, coordinates_add] <;> ring
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, _ | ⟨q', post⟩⟩ <;>
      simp [exponent, coordinates_smul] <;> ring
  · rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
      simp [exponent]
    by_cases h : coordinates x = 0
    · simp [h]
    · rw [degree_eq_zero x h, koszulSign_zero_left, one_mul]
      ring

/-- The exponent is even. -/
theorem twist_exponent (a c ħ : ℝ) (b : ℤ) : twist b (exponent a c ħ) = exponent a c ħ := by
  funext l
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨z, l⟩⟩⟩
  · simp [twist, exponent]
  · simp [twist, exponent]
  · by_cases hp : coordinates p = 0
    · simp [twist, exponent, hp]
    by_cases hq : coordinates q = 0
    · simp [twist, exponent, hq]
    simp [twist, GradedSpace.listDegree, degree_eq_zero p hp, degree_eq_zero q hq]
  · simp [twist, exponent]

/-- The exponent is quadratic. -/
theorem exponent_of_length_ne (a c ħ : ℝ)
    (l : List ((GradedSpace.ofDegrees pair).prod parameter).Point) (hl : l.length ≠ 2) :
    exponent a c ħ l = 0 := by
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [_, _] => simp at hl

/-- The unit vector of a degree. -/
def unit (g : ℤ) : Σ g, pair g := ⟨g, fun _ => 1⟩

/-- The standard vectors are the unit vectors. -/
theorem standard_apply (k : ℤ) (i : Fin (finrank ℝ (pair k))) : standard k i = fun _ => 1 := by
  funext j
  have : Subsingleton (Fin (OddSymplecticSanity.dim k)) :=
    Fin.subsingleton_iff_le_one.2 (by unfold OddSymplecticSanity.dim; split_ifs <;> omega)
  simp [standard, Subsingleton.elim (Fin.cast (finrank_fin_fun ℝ) i) j]

/-- The image of a parameter in the pair and the parameter. -/
theorem fibreInclusion_apply_parameter (p : ((GradedSpace.ofDegrees Zero).prod parameter).Point) :
    ∃ p', coordinates p' = (0, parameterValue p) ∧
      (fibreInclusion (B := parameter) zeroMap ![unit 0]).apply
        (parameterPoint (fun r => ((![unit 0] : Fin 1 → Σ g, pair g) r).1) _ p) = [p'] := by
  obtain ⟨⟨g⟩ | i, v⟩ := p
  · exact ⟨⟨Sum.inl g, zeroMap g.down v⟩, Prod.ext
      (by simp [coordinates, zeroMap]; exact fun _ => Finset.sum_eq_zero fun _ _ => rfl) rfl, rfl⟩
  · exact ⟨⟨Sum.inr i, v⟩, rfl, rfl⟩

/-- The Berezinian of a basis to itself is one. -/
theorem berezinian_standard : berezinian standard standard = 1 := by
  rw [OddSymplecticSanity.berezinian_eq, Basis.det_self, Basis.det_self]
  norm_num

/-- The pair restricts to an odd symplectic form on the zero space. -/
theorem isOddSymplectic_zero :
    IsOddSymplectic fun g h => (form g h).compl₁₂ (zeroMap g) (zeroMap h) :=
  ⟨fun _ => inferInstance, Set.finite_empty.subset fun _ h => not_nontrivial PUnit h,
    fun g h _ => LinearMap.ext₂ fun v w => by simp [zeroMap], fun g h v w => by simp [zeroMap],
    fun g v _ => Subsingleton.elim _ _⟩

/-- The line of degree zero is Lagrangian in the orthogonal of the zero space. -/
theorem isLagrangianIn_orthogonal_zeroMap :
    IsLagrangianIn form zeroLine (orthogonal form fun k => LinearMap.range (zeroMap k)) := by
  rw [show (fun g => LinearMap.range (zeroMap g)) = fun _ => ⊥ from
    funext fun g => LinearMap.range_zero, orthogonal_bot]
  exact isLagrangianIn_zeroLine

/-- The quadratic form is even and symmetric. -/
theorem isEvenForm_weight (a : ℝ) : IsEvenForm fun g h x y => weight a g h x y := by
  refine ⟨weight a, fun _ _ _ _ => rfl, fun g h x y => ⟨?_, fun hne => ?_⟩⟩
  · by_cases hgh : g = 0 ∧ h = 0
    · obtain ⟨rfl, rfl⟩ := hgh
      simp [weight, mul_comm]
    · simp [weight, hgh, mt And.symm hgh]
  · by_cases hgh : g = 0 ∧ h = 0
    · simp [hgh.1, hgh.2]
    · simp [weight, hgh] at hne

/-- The integrand is a half-density. -/
theorem isHalfDensity_density (a c ħ : ℝ) : IsHalfDensity (density a c ħ) := by
  intro v w
  funext l
  simp only [density, Pi.smul_apply, smul_eq_mul, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  rw [show |berezinian standard w| ^ (1 / 2 : ℝ) = |berezinian v w| ^ (1 / 2 : ℝ) *
    |berezinian standard v| ^ (1 / 2 : ℝ) from OddSymplecticSanity.isHalfDensity_sqrt v w]

/-- **Completing the square is the fibre integral.** -/
theorem isFixedFrameIntegral_density {a c ħ : ℝ} (ha : a ≠ 0) (hħ : ħ ≠ 0) :
    IsPushforward form zeroMap zeroLine (fun g h x y => weight a g h x y) ħ (density a c ħ)
      (integrated a c ħ) := by
  refine ⟨OddSymplecticSanity.isOddSymplectic_pair, isOddSymplectic_zero,
    isLagrangianIn_orthogonal_zeroMap, isEvenForm_weight a, isHalfDensity_density a c ħ,
    fun v => Submodule.smul_mem _ _ (exp_mem (exponent_mem a c ħ)), fun u => ?_⟩
  set e : Fin 1 → Σ g, pair g := ![unit 0] with he
  set q : Matrix (Fin 1) (Fin 1) ℝ :=
    fun r s => weight a (e r).1 (e s).1 (e r).2 (e s).2 with hq
  have hqa : q = !![a] := by
    ext r s
    fin_cases r; fin_cases s
    show weight a 0 0 (fun _ => 1) (fun _ => 1) = a
    simp [weight]
  have hdet : q.det ≠ 0 := by rw [hqa]; simpa using ha
  obtain ⟨g, hgmem, hg, hfin, hE⟩ := exists_cofactor_exp (B := parameter) (q := q) zeroMap e ħ
    (exponent_mem a c ħ) (twist_exponent a c ħ) (exponent_of_length_ne a c ħ) (fun r s => by
      fin_cases r; fin_cases s
      show exponent a c ħ [leftPoint parameter (g := 0) (fun _ => 1),
        leftPoint parameter (g := 0) (fun _ => 1)] = Complex.I / ħ * (q 0 0 : ℂ)
      simp [hqa, exponent, leftPoint, coordinates]) hdet
    (fun r s _ => by fin_cases r; fin_cases s; simp [he, unit])
    (fun r s => by fin_cases r; fin_cases s; simp [he, unit]) 1
  refine ⟨1, e, ![unit (-1)], standard, g, ?_, ?_, ?_, ?_, ?_, hdet, hgmem, ?_, hfin, ?_⟩
  · intro r
    fin_cases r
    exact trivial
  · intro k
    by_cases hk : k = 0
    · subst hk
      refine le_antisymm le_top fun x _ => ?_
      have hx : x = x ⟨0, Nat.one_pos⟩ • (fun _ => 1 : pair 0) := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i ⟨0, Nat.one_pos⟩]
        simp
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [zeroLine, if_neg hk, Submodule.span_eq_bot]
      rintro x ⟨r, hr⟩
      fin_cases r
      exact absurd (congrArg Sigma.fst hr).symm hk
  · intro r
    rw [show (fun k => LinearMap.range (zeroMap k)) = fun _ => ⊥ from
      funext fun k => LinearMap.range_zero, orthogonal_bot]
    trivial
  · intro r s
    fin_cases r; fin_cases s
    show form 0 (-1) (fun _ => 1) (fun _ => 1) = 1
    simp [form]
  · intro k x
    constructor
    · rintro ⟨i, rfl⟩
      rw [standard_apply]
      by_cases hk : k = 0
      · subst hk
        exact Or.inr (Or.inl ⟨0, rfl⟩)
      · by_cases hk' : k = -1
        · subst hk'
          exact Or.inr (Or.inr ⟨0, rfl⟩)
        · exact (Fin.cast ((finrank_fin_fun ℝ).trans (if_neg (not_or.2 ⟨hk, hk'⟩))) i).elim0
    · rintro (⟨i, -⟩ | ⟨r, hr⟩ | ⟨r, hr⟩)
      · exact (Fin.cast Module.finrank_zero_of_subsingleton i).elim0
      · fin_cases r
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hr
        obtain rfl := eq_of_heq hx
        exact ⟨⟨0, by rw [finrank_fin_fun]; exact Nat.one_pos⟩, standard_apply _ _⟩
      · fin_cases r
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 hr
        obtain rfl := eq_of_heq hx
        exact ⟨⟨0, by rw [finrank_fin_fun]; exact Nat.one_pos⟩, standard_apply _ _⟩
  · rw [← hg, density, berezinian_standard]
    simp
  · rw [integrated, hE, one_smul]
    have hN : gaussianNormalisation (fun r => (e r).1) q ħ =
        gaussianNormalisation ![0] !![a] ħ := by
      rw [show (fun r => (e r).1) = (![0] : Fin 1 → ℤ) from funext fun r => by fin_cases r; rfl,
        hqa]
    refine congrArg₂ (fun z t => z • exp t) hN.symm (funext fun l => ?_)
    set f := comap (fibreInclusion zeroMap e) (exponent a c ħ) -
      lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _ with hf
    set pp :=
      parameterPoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) with hpp
    set line := linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter)
      0 with hline
    have hlen : ∀ l, l.length ≠ 2 → f l = 0 := fun l hl => by
      rw [hf, Pi.sub_apply, comap_of_length_ne _ (exponent_of_length_ne a c ħ) l hl,
        lineQuadratic_of_length_ne _ l hl, sub_zero]
    have hcross : ∀ p, f [line, pp p] = Complex.I / ħ * ((c * parameterValue p : ℝ) : ℂ) := by
      intro p
      obtain ⟨p', hp', hap⟩ := fibreInclusion_apply_parameter p
      rw [hf, Pi.sub_apply, hline, comap_cons, fibreInclusion_apply_linePoint]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons]
      rw [show (fibreInclusion (B := parameter) zeroMap e).apply (pp p) = [p'] from hap]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_nil]
      show exponent a c ħ [leftPoint parameter (e 0).2, p'] - 0 = _
      have h0 : coordinates (leftPoint parameter (e 0).2) = (1, 0) := by
        show coordinates (leftPoint parameter (g := 0) (fun _ => (1 : ℝ))) = _
        simp [coordinates, leftPoint]
      simp [exponent, h0, hp']
    show effective a c ħ l = (f + (Complex.I * ħ / 2) • sourceSquare q f) (l.map pp)
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    erw [sourceSquare_map]
    rcases l with _ | ⟨p, _ | ⟨p₂, _ | ⟨p₃, l⟩⟩⟩
    · simp [effective, mul, splits, twist, hlen]
    · simp [effective, mul, splits, twist, hlen]
    · obtain ⟨x, hx, hax⟩ := fibreInclusion_apply_parameter p
      obtain ⟨y, hy, hay⟩ := fibreInclusion_apply_parameter p₂
      have hpar : f [pp p, pp p₂] = 0 := by
        rw [hf, Pi.sub_apply, comap_cons,
          show (fibreInclusion (B := parameter) zeroMap e).apply (pp p) = [x] from hax]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_cons]
        rw [show (fibreInclusion (B := parameter) zeroMap e).apply (pp p₂) = [y] from hay]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, comap_nil]
        show exponent a c ħ [x, y] - 0 = 0
        simp [exponent, hx, hy]
      have hc :
          ∀ t, f [linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) t,
            pp p] = Complex.I / ħ * ((c * parameterValue p : ℝ) : ℂ) ∧
          f [linePoint (fun r => (e r).1) ((GradedSpace.ofDegrees Zero).prod parameter) t, pp p₂] =
            Complex.I / ħ * ((c * parameterValue p₂ : ℝ) : ℂ) := fun t => by
        obtain rfl : t = 0 := Subsingleton.elim t 0
        exact ⟨hcross p, hcross p₂⟩
      have hd : (e 0).1 = 0 := rfl
      simp only [hpp] at hc hpar
      simp [effective, mul, splits, hlen, hc, hd, hqa, Matrix.inv_subsingleton,
        GradedSpace.listDegree, twist_zero]
      rw [hpp, hpar, zero_add]
      have hk : koszulSign ℂ (((GradedSpace.ofDegrees Zero).prod parameter).degree p.1)
          (((GradedSpace.ofDegrees Zero).prod parameter).degree p₂.1) * (parameterValue p : ℂ) =
            parameterValue p := by
        obtain ⟨g' | i, v⟩ := p
        · exact (mul_zero _).trans (Complex.ofReal_zero).symm
        · exact (congrArg (· * _) (koszulSign_zero_left _)).trans (one_mul _)
      have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      generalize koszulSign ℂ (((GradedSpace.ofDegrees Zero).prod parameter).degree p.1)
        (((GradedSpace.ofDegrees Zero).prod parameter).degree p₂.1) = K at hk ⊢
      field_simp
      linear_combination (-(Complex.I ^ 2 * (c : ℂ) ^ 2 * parameterValue p₂)) * hk +
        (-2 * (c : ℂ) ^ 2 * parameterValue p * parameterValue p₂) * Complex.I_sq
    · have hm : ∀ F G : List ((GradedSpace.ofDegrees Zero).prod parameter).Point → ℂ,
          (∀ k, k.length ≠ 1 → F k = 0) →
          (∀ k, k.length ≠ 1 → G k = 0) → mul F G (p :: p₂ :: p₃ :: l) = 0 := fun F G hF hG =>
        List.sum_eq_zero fun z hz => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
          have := (length_and_degree_of_mem_splits hs).1
          by_cases h1 : s.1.length = 1
          · rw [hG s.2.1 (by simp at this; omega), mul_zero, mul_zero]
          · rw [hF s.1 h1, zero_mul, mul_zero]
      rw [show effective a c ħ (p :: p₂ :: p₃ :: l) = 0 from rfl, hlen _ (by simp),
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_, mul_zero, add_zero]
      exact mul_eq_zero_of_right _ (hm _ _
        (fun k hk => mul_eq_zero_of_right _ (hlen _ (by simpa using hk)))
        fun k hk => hlen _ (by simpa using hk))

/-- Without lines a list of points is read through `Φ = id`. -/
theorem comap_fibreInclusion_id (e : Fin 0 → Σ g, pair g)
    (F : List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ)
    (l : List ((GradedSpace.ofDegrees pair).prod parameter).Point) :
    comap (fibreInclusion (B := parameter) (fun _ => LinearMap.id) e) F
      (l.map fun x => ⟨Sum.inl x.1, x.2⟩) = F l := by
  induction l generalizing F with
  | nil => rw [List.map_nil, comap_nil]
  | cons x l ih =>
    obtain ⟨⟨g⟩ | i, v⟩ := x <;>
    · rw [List.map_cons, comap_cons]
      simp only [GradedMap.apply, fibreInclusion, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      exact ih _

/-- **The fibre integral over nothing is the identity.** -/
theorem isFixedFrameIntegral_id {Q : ∀ g h, pair g → pair h → ℝ} (hQ : IsEvenForm Q) (ħ : ℝ)
    {Ψ : GradedBasis pair → List ((GradedSpace.ofDegrees pair).prod parameter).Point → ℂ}
    (hdens : IsHalfDensity Ψ) (hΨ : ∀ v, Ψ v ∈ formalFunctionals _ ℂ) :
    IsPushforward form (fun _ => LinearMap.id) (fun _ => ⊥) Q ħ Ψ Ψ := by
  have hL : IsLagrangianIn form (fun _ => ⊥)
      (orthogonal form fun k => LinearMap.range (LinearMap.id (R := ℝ) (M := pair k))) := by
    simp only [LinearMap.range_id, funext orthogonal_top]
    exact isLagrangianIn_bot_bot
  refine ⟨OddSymplecticSanity.isOddSymplectic_pair, OddSymplecticSanity.isOddSymplectic_pair, hL,
    hQ, hdens, hΨ, fun u => ?_⟩
  set e : Fin 0 → Σ g, pair g := Fin.elim0 with he
  refine ⟨0, e, e, u, comap (fibreInclusion (fun _ => LinearMap.id) e) (Ψ u), fun r => r.elim0,
    fun k => ?_, fun r => r.elim0, fun r => r.elim0, fun k x => ?_, ?_, comap_mem _ (hΨ u), ?_,
    fun l => ?_, ?_⟩
  · rw [Submodule.span_eq_bot]
    rintro x ⟨r, -⟩
    exact r.elim0
  · exact ⟨fun ⟨i, hi⟩ => Or.inl ⟨i, hi.symm⟩, fun h => h.elim (fun ⟨i, hi⟩ => ⟨i, hi.symm⟩)
      fun h => h.elim (fun ⟨r, _⟩ => r.elim0) fun ⟨r, _⟩ => r.elim0⟩
  · exact Matrix.det_isEmpty.trans_ne one_ne_zero
  · have h0 : lineQuadratic (fun r => (e r).1) (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2)
        (Complex.I / ħ) ((GradedSpace.ofDegrees pair).prod parameter) = 0 := by
      funext l
      match l with
      | [] | [_] | _ :: _ :: _ :: _ => exact lineQuadratic_of_length_ne _ _ (by simp)
      | [⟨Sum.inr r, _⟩, _] => exact r.elim0
      | [⟨Sum.inl _, _⟩, ⟨_, _⟩] => rfl
    erw [h0]
    rw [show exp (0 : List (((GradedSpace.ofDegrees pair).prod parameter).prod
      (lineSpace fun r => (e r).1)).Point → ℂ) = one from (eq_exp
        (fun b => by funext l; simp [twist]) (E := one) (by simp [one]) fun x l => by
          rw [show insertion x (0 : List _ → ℂ) = 0 from rfl, zero_mul']; simp [one]).symm,
      one_mul']
  · refine summable_of_hasFiniteSupport
      ((Set.finite_singleton (0 : ℕ)).subset fun k hk => ?_)
    by_contra hne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact hk (mul_eq_zero_of_right _ (by rw [Function.iterate_succ_apply']; simp [contraction]))
  · funext l
    show Ψ u l = _ * gaussianExpectation _ _ ħ _ _ l
    unfold gaussianExpectation
    rw [tsum_eq_single 0]
    · simp [wickTerm, gaussianNormalisation, Matrix.signature, Matrix.posInertia,
        Matrix.negInertia, comap_fibreInclusion_id]
    · intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      refine mul_eq_zero_of_right _ ?_
      rw [Function.iterate_succ_apply']
      simp [contraction]

end

end Supplements.QuadraticFibre
