/-
Values of Kuperberg's rule on small codes.
-/
import Canon.Kuperberg.HopfObject.Sanity
import Canon.Lemmas.Kuperberg.ObjectCode
import Canon.Lemmas.Kuperberg.ObjectDiagramValue

/-!
# Values of Kuperberg's rule on small codes

The scalars which the rule of `Kuperberg.Integrals.IsDiagramValue` gives to the numbers of diagrams
with one lower and one upper circle. For the Hopf object of a finite-dimensional Hopf algebra they
are the scalars of the rule for Hopf algebras, `Kuperberg.framedContraction`, and for two crossings
they are traces of powers of the antipode.
-/

namespace Kuperberg

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj
open Integrals (IsDiagramValue)
open Integrals.IsDiagramValue (IsCodeValue)

universe v u

section Code

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]

/-- Value. Without circles, the scalars of the rule are those which act as the identity on the
unit object. -/
theorem isCodeValue_empty_iff {c : ℕ} (lower upper : Fin 0 → ℝ × List (Fin c))
    (n t : Fin c → ℤ) (z : k) :
    IsCodeValue P.typed k lower upper n t z ↔ z • 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [P.isCodeValue_typed_iff]
  constructor
  · rintro ⟨-, el, mu, -, -, h⟩
    rw [h]
    exact P.contraction_nil _ t
  · intro h
    exact ⟨by simp, Fin.elim0, Fin.elim0, fun i => i.elim0, fun j => j.elim0,
      h.trans (P.contraction_nil _ t).symm⟩

/-- Value. One lower and one upper circle: the lower circle with the total rotation
`θ = el - 1/2` carries the twisted cointegral of index `el`, and the upper circle with the total
rotation `θ'`, where `-θ' = mu - 1/2`, the twisted integral of index `mu`, both with the lists
of their crossings in the order of travel, which hold the same crossings; a crossing `x` carries the
power `n x + 1` of the antipode. -/
theorem isCodeValue_one_circle_iff (el mu : ℤ) (θ θ' : ℝ) (hθ : (el : ℝ) - 1 / 2 = θ)
    (hθ' : (mu : ℝ) - 1 / 2 = -θ') {c : ℕ} {L U : List (Fin c)} (hLU : L.Perm U) (n t : Fin c → ℤ)
    (z : k) :
    IsCodeValue P.typed k (fun _ : Fin 1 => (θ, L)) (fun _ => (θ', U)) n t z ↔
      z • 𝟙 (𝟙_ C) = Integrals.IsDiagramValue.contraction P [(el, L)] [(mu, U)]
        (fun x => n x + 1) t := by
  rw [P.isCodeValue_typed_iff]
  constructor
  · rintro ⟨-, el', mu', h1, h2, h⟩
    have e1 : el' 0 = el := by
      have h3 : (el' 0 : ℝ) = el := by linarith [h1 0]
      exact_mod_cast h3
    have e2 : mu' 0 = mu := by
      have h3 : (mu' 0 : ℝ) = mu := by linarith [h2 0]
      exact_mod_cast h3
    rw [h, ← e1, ← e2]
    rfl
  · intro h
    exact ⟨by simpa using hLU, fun _ => el, fun _ => mu, fun _ => hθ, fun _ => hθ', h⟩

/-- Value. One lower and one upper circle with one crossing: the twisted cointegral of the
lower circle, the map of the crossing and the twisted integral of the upper circle. -/
theorem isCodeValue_one_crossing_iff (el mu : ℤ) (θ θ' : ℝ) (hθ : (el : ℝ) - 1 / 2 = θ)
    (hθ' : (mu : ℝ) - 1 / 2 = -θ') (n t : Fin 1 → ℤ) (z : k) :
    IsCodeValue P.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)])) (fun _ => (θ', [0])) n t z ↔
      z • 𝟙 (𝟙_ C) =
        P.twistedCointegral el ≫ P.crossing (n 0 + 1) (t 0) ≫ P.twistedIntegral mu := by
  rw [isCodeValue_one_circle_iff P k el mu θ θ' hθ hθ' (.refl _),
    ← P.contraction_one_crossing el mu 0 (fun x => n x + 1) t]

end Code

section FG

open Hopf

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- In the category of finite-dimensional vector spaces a scalar is determined by its action on
the unit object. -/
theorem smul_id_fg_injective :
    Function.Injective fun a : k => a • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  intro a b h
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k) =>
    f.hom.hom (1 : k)) h
  change a • (1 : k) = b • (1 : k) at h1
  simpa using h1

/-- In the category of finite-dimensional vector spaces only the scalar `1` acts as the
identity on the unit object. -/
theorem smul_id_fg_eq_id_iff (z : k) :
    z • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = 𝟙 (𝟙_ (FGModuleCat.{u} k)) ↔ z = 1 :=
  ⟨fun h => smul_id_fg_injective (h.trans (one_smul k _).symm), fun h => h ▸ one_smul k _⟩

/-- Link. For the Hopf object of a finite-dimensional Hopf algebra with the system of integrals
of a normalised pair, the scalar of the rule for one crossing is the scalar
`Kuperberg.framedContraction` of the Hopf algebra for the same code, for all integer exponents
of the antipode and of the tilt. -/
theorem isCodeValue_toIntegrals_one_crossing_iff {J : Type*} [Fintype J]
    (b : Module.Basis J k A) (P₀ : IntegralPair k A) (el mu : ℤ) (θ θ' : ℝ)
    (hθ : (el : ℝ) - 1 / 2 = θ) (hθ' : (mu : ℝ) - 1 / 2 = -θ') (n t : Fin 1 → ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 1)])) (fun _ => (θ', [0])) n
        t z ↔
      z = framedContraction b P₀ [(el, [(0 : Fin 1)])] [(mu, [0])] (fun x => n x + 1) t := by
  rw [isCodeValue_one_circle_iff P₀.toIntegrals k el mu θ θ' hθ hθ' (.refl _)]
  have h : framedContraction b P₀ [(el, [(0 : Fin 1)])] [(mu, [0])] (fun x => n x + 1) t =
      twistedIntegral P₀ mu (crossingMap P₀ (n 0 + 1) (t 0) (twistedCointegral P₀ el)) := by
    simp [framedContraction, contraction_one_crossing]
  rw [h, Integrals.contraction_one_crossing, toIntegrals_twistedCointegral,
    toIntegrals_twistedIntegral, toIntegrals_crossing_int]
  change _ = fgVector _ ≫ fgEnd _ ≫ fgForm _ ↔ _
  rw [fgEnd_comp_fgForm, fgVector_comp_fgForm]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Link. The same with two crossings which both circles meet in the order `0`, `1`: the first
factor of the coproduct goes to the crossing `0`, which the product takes first. -/
theorem isCodeValue_toIntegrals_two_crossings_iff {J : Type*} [Fintype J]
    (b : Module.Basis J k A) (P₀ : IntegralPair k A) (el mu : ℤ) (θ θ' : ℝ)
    (hθ : (el : ℝ) - 1 / 2 = θ) (hθ' : (mu : ℝ) - 1 / 2 = -θ') (n t : Fin 2 → ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(0 : Fin 2), 1]))
        (fun _ => (θ', [0, 1])) n t z ↔
      z = framedContraction b P₀ [(el, [(0 : Fin 2), 1])] [(mu, [0, 1])]
        (fun x => n x + 1) t := by
  rw [isCodeValue_one_circle_iff P₀.toIntegrals k el mu θ θ' hθ hθ' (.refl _)]
  rw [framedContraction_pair, Integrals.contraction_two_crossings,
    toIntegrals_twistedCointegral, toIntegrals_twistedIntegral, toIntegrals_crossing_int,
    toIntegrals_crossing_int]
  have h : fgVector (twistedCointegral P₀ el) ≫ Δ[(fgObject k A).X] ≫
      (fgEnd (crossingMap P₀ (n 0 + 1) (t 0)) ⊗ₘ fgEnd (crossingMap P₀ (n 1 + 1) (t 1))) ≫
      μ[(fgObject k A).X] ≫ fgForm (twistedIntegral P₀ mu) =
      twistedIntegral P₀ mu (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P₀ (n 0 + 1) (t 0)) (crossingMap P₀ (n 1 + 1) (t 1))
          (Coalgebra.comul (twistedCointegral P₀ el)))) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change twistedIntegral P₀ mu (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P₀ (n 0 + 1) (t 0)) (crossingMap P₀ (n 1 + 1) (t 1))
          (Coalgebra.comul ((1 : k) • twistedCointegral P₀ el)))) =
      twistedIntegral P₀ mu (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P₀ (n 0 + 1) (t 0)) (crossingMap P₀ (n 1 + 1) (t 1))
          (Coalgebra.comul (twistedCointegral P₀ el)))) • (1 : k)
    rw [one_smul, smul_eq_mul, mul_one]
  rw [h]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Link. The same with two crossings which the circles meet in opposite orders, the lower one
in the order `1`, `0` and the upper one in the order `0`, `1`: the symmetry of the category
exchanges the two factors of the coproduct before the product. -/
theorem isCodeValue_toIntegrals_pair_swap_iff {J : Type*} [Fintype J]
    (b : Module.Basis J k A) (P₀ : IntegralPair k A) (el mu : ℤ) (θ θ' : ℝ)
    (hθ : (el : ℝ) - 1 / 2 = θ) (hθ' : (mu : ℝ) - 1 / 2 = -θ') (n t : Fin 2 → ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, [(1 : Fin 2), 0]))
        (fun _ => (θ', [0, 1])) n t z ↔
      z = framedContraction b P₀ [(el, [(1 : Fin 2), 0])] [(mu, [0, 1])]
        (fun x => n x + 1) t := by
  rw [isCodeValue_one_circle_iff P₀.toIntegrals k el mu θ θ' hθ hθ' (.swap 0 1 [])]
  rw [Integrals.contraction_crossings_reverse, framedContraction_pair_swap,
    toIntegrals_twistedCointegral, toIntegrals_twistedIntegral, toIntegrals_crossing_int,
    toIntegrals_crossing_int]
  have h : fgVector (twistedCointegral P₀ el) ≫ Δ[(fgObject k A).X] ≫
      (fgEnd (crossingMap P₀ (n 1 + 1) (t 1)) ⊗ₘ fgEnd (crossingMap P₀ (n 0 + 1) (t 0))) ≫
      (β_ (fgObject k A).X (fgObject k A).X).hom ≫ μ[(fgObject k A).X] ≫
      fgForm (twistedIntegral P₀ mu) =
      twistedIntegral P₀ mu (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P₀ (n 0 + 1) (t 0)) (crossingMap P₀ (n 1 + 1) (t 1))
          (TensorProduct.comm k A A (Coalgebra.comul (twistedCointegral P₀ el))))) •
        𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change twistedIntegral P₀ mu (LinearMap.mul' k A (TensorProduct.comm k A A
        (TensorProduct.map (crossingMap P₀ (n 1 + 1) (t 1)) (crossingMap P₀ (n 0 + 1) (t 0))
          (Coalgebra.comul ((1 : k) • twistedCointegral P₀ el))))) =
      twistedIntegral P₀ mu (LinearMap.mul' k A
        (TensorProduct.map (crossingMap P₀ (n 0 + 1) (t 0)) (crossingMap P₀ (n 1 + 1) (t 1))
          (TensorProduct.comm k A A (Coalgebra.comul (twistedCointegral P₀ el))))) • (1 : k)
    rw [one_smul, smul_eq_mul, mul_one, TensorProduct.map_comm]
  rw [h]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Value (no crossing, any indices; the source's formula `μ_R(aⁿ) e_R(αᵏ)` for the product of
the 2-sphere and the circle, p. 34). For the system of integrals of a normalised pair, one lower
circle of total rotation `el - 1/2` and one upper circle of total rotation `1/2 - mu` which do
not meet have the scalar `μ(a ^ mu) α ^ el (e)`: the indices of the two circles are the
exponents of the phase element and of the dual phase element. -/
theorem isCodeValue_toIntegrals_no_crossing_iff {J : Type*} [Fintype J]
    (b : Module.Basis J k A) (P₀ : IntegralPair k A) (el mu : ℤ) (θ θ' : ℝ)
    (hθ : (el : ℝ) - 1 / 2 = θ) (hθ' : (mu : ℝ) - 1 / 2 = -θ') (n t : Fin 0 → ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (θ, ([] : List (Fin 0))))
        (fun _ => (θ', [])) n t z ↔
      z = P₀.integral (phaseElementPow P₀ mu) * dualPhasePow P₀ el P₀.cointegral := by
  rw [isCodeValue_one_circle_iff P₀.toIntegrals k el mu θ θ' hθ hθ' (.refl _)]
  rw [toIntegrals_contraction_no_crossing b, framedContraction_nil_nil]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Value (no crossing; the source's value of the product of the 2-sphere and the circle). For
the Hopf object of every finite-dimensional Hopf algebra, with any system of integrals, one
lower circle of total rotation `-1/2` and one upper circle of total rotation `1/2` which do not
meet have the scalar `ε(e_R) μ_R(1)`, which is the trace of the square of the antipode. -/
theorem isCodeValue_fg_no_crossing_iff (Q : Integrals (Hopf.fgObject k A).X) (n t : Fin 0 → ℤ)
    (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [])) (fun _ => (1 / 2, [])) n t z ↔
      z = LinearMap.trace k A (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isCodeValue_one_circle_iff P₀.toIntegrals k 0 0 (-(1 / 2) : ℝ) (1 / 2 : ℝ) (by norm_num)
    (by norm_num) (.refl _)]
  rw [toIntegrals_contraction_no_crossing (Module.finBasis k A),
    framedContraction_nil_nil_zero_zero]
  exact (smul_id_fg_injective (k := k)).eq_iff

/-- Value (two crossings; the source's value of the real projective space). For the Hopf object
of every finite-dimensional Hopf algebra, with any system of integrals: a lower circle of total
rotation `1/2`, which carries the left cointegral, and an upper circle of total rotation `1/2`,
which carries the right integral, meet two crossings in opposite orders; the first crossing has
`n = 0`, so it carries the antipode, and the second `n = m`, so it carries the power `m + 1` of
the antipode. The scalar is the trace of this power: the trace of the antipode for `m = 0`, the
dimension for `m = -1`. -/
theorem isCodeValue_fg_pair_swap_iff (Q : Integrals (Hopf.fgObject k A).X) (m : ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, m] ![0, 0] z ↔
      z = LinearMap.trace k A ((antipodeEquiv k A ^ (m + 1)).toLinearMap) := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isCodeValue_toIntegrals_pair_swap_iff (Module.finBasis k A) P₀ 1 0 (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num), framedContraction_pair_swap_eq_trace _ _ (by simp) rfl]
  have h : crossingMap P₀ ((![0, m] : Fin 2 → ℤ) 1 + 1) ((![0, 0] : Fin 2 → ℤ) 1) =
      (antipodeEquiv k A ^ (m + 1)).toLinearMap := by
    ext x
    simp [crossingMap]
  rw [h]

/-- Value (the real projective space). With the antipode at both crossings the code of
`Kuperberg.isCodeValue_fg_pair_swap_iff` has the scalar `Tr(S)`, the trace of the antipode: the
value which the source gives to a framing of the real projective space. -/
theorem isCodeValue_fg_pair_swap_antipode_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z ↔
      z = LinearMap.trace k A (HopfAlgebra.antipode k) := by
  rw [isCodeValue_fg_pair_swap_iff Q 0 z, zero_add, zpow_one]
  rfl

/-- Value (two crossings met in the same order; traces). For the Hopf object of every
finite-dimensional Hopf algebra, with any system of integrals: a lower circle of total rotation
`-1/2`, which carries the right cointegral, and an upper circle of total rotation `1/2`, which
carries the right integral, meet two crossings in the same order; the first crossing has
`n = -1`, so it carries the identity, and the second `n = m`. The scalar is the trace of the
power `m + 2` of the antipode: of the antipode itself for `m = -1`, of its inverse for `m = -3`,
and the dimension for `m = -2`. -/
theorem isCodeValue_fg_two_crossings_iff (Q : Integrals (Hopf.fgObject k A).X) (m : ℤ) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
        ![-1, m] ![0, 0] z ↔
      z = LinearMap.trace k A
        ((antipodeEquiv k A ^ (m + 1)).toLinearMap ∘ₗ HopfAlgebra.antipode k) := by
  obtain ⟨P₀, rfl⟩ := integrals_fgObject_eq Q
  rw [isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ 0 0 (-(1 / 2) : ℝ)
    (1 / 2 : ℝ) (by norm_num) (by norm_num),
    framedContraction_pair_eq_trace _ _ (by simp) rfl]
  have h : crossingMap P₀ ((![-1, m] : Fin 2 → ℤ) 1 + 1) ((![0, 0] : Fin 2 → ℤ) 1) =
      (antipodeEquiv k A ^ (m + 1)).toLinearMap := by
    ext x
    simp [crossingMap]
  rw [h]

/-- Value (the real projective space). With the identity at both crossings the code of
`Kuperberg.isCodeValue_fg_two_crossings_iff` has the scalar `Tr(S)`, for every
finite-dimensional Hopf algebra: the value `2` of
`Kuperberg.isCodeValue_sweedler_two_crossings_iff` is the trace of the antipode of Sweedler's
algebra. -/
theorem isCodeValue_fg_two_crossings_antipode_iff (Q : Integrals (Hopf.fgObject k A).X) (z : k) :
    IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1]))
        (fun _ => -1) (fun _ => 0) z ↔
      z = LinearMap.trace k A (HopfAlgebra.antipode k) := by
  have hn : (fun _ => -1 : Fin 2 → ℤ) = ![-1, -1] := by
    funext x
    fin_cases x <;> rfl
  have ht : (fun _ => 0 : Fin 2 → ℤ) = ![0, 0] := by
    funext x
    fin_cases x <;> rfl
  rw [hn, ht, isCodeValue_fg_two_crossings_iff Q (-1) z, neg_add_cancel, zpow_zero]
  rfl

/-- Value (group algebras). For the group algebra of a finite group `G`, with any system of
integrals, the code of `Kuperberg.isCodeValue_fg_pair_swap_antipode_iff` has the scalar
`#{g : g² = 1}`, the number of homomorphisms to `G` from the group with two elements, the
fundamental group of the real projective space; and two circles which do not meet have the
scalar `|G|`, the number of homomorphisms from the infinite cyclic group, the fundamental group
of the product of the 2-sphere and the circle. -/
theorem isCodeValue_monoidAlgebra_iff {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (Q : Integrals (Hopf.fgObject k (MonoidAlgebra k G)).X) (n t : Fin 0 → ℤ) (z : k) :
    (IsCodeValue Q.typed k (fun _ : Fin 1 => (1 / 2, [(1 : Fin 2), 0])) (fun _ => (1 / 2, [0, 1]))
        ![0, 0] ![0, 0] z ↔ z = ((Finset.univ.filter fun g : G => g * g = 1).card : k)) ∧
      (IsCodeValue Q.typed k (fun _ : Fin 1 => (-(1 / 2), [])) (fun _ => (1 / 2, [])) n t z ↔
        z = (Fintype.card G : k)) := by
  rw [isCodeValue_fg_pair_swap_antipode_iff, trace_antipode_groupAlgebra,
    isCodeValue_fg_no_crossing_iff, antipode_comp_antipode_groupAlgebra, LinearMap.trace_id,
    finrank_groupAlgebra]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- On Sweedler's algebra the right integral of a system of integrals is `c` times the
coordinate along `g x` and the right cointegral `c'` times `x - g x`, with `c c' = -1`. -/
theorem exists_rightIntegral_rightCointegral_sweedler
    (Q : Integrals (Hopf.fgObject k (Sweedler k)).X) :
    ∃ c c' : k, Q.rightIntegral = fgForm (c • Sweedler.coeffGXLin) ∧
      Q.rightCointegral = fgVector (c' • (Sweedler.x - Sweedler.gx)) ∧ c * c' = -1 := by
  obtain ⟨c, hc⟩ := rightIntegral_sweedler k Q
  obtain ⟨c', hc'⟩ := rightCointegral_sweedler k Q
  refine ⟨c, c', hc, hc', ?_⟩
  have h := Q.rightCointegral_rightIntegral
  rw [hc, hc', fgVector_comp_fgForm_eq_id_iff] at h
  simp only [LinearMap.smul_apply, Sweedler.coeffGXLin_apply, Sweedler.smul_coeffGX,
    Sweedler.sub_coeffGX, Sweedler.x_coeffGX, Sweedler.gx_coeffGX, smul_eq_mul] at h
  linear_combination -h

/-- Value (the traces of the powers of the tilt). For the system of integrals of a normalised
pair of any finite-dimensional Hopf algebra: the right cointegral and the right integral with
two crossings met in the same order, the crossing `0` with the identity and the crossing `1`
with the inverse of the antipode and the power `j` of the tilt `T` (`n = -2`, `t = j`), have
the scalar `Tr(S⁻¹ ∘ Tʲ ∘ S) = Tr(Tʲ)`: the trace of the tilt `Kuperberg.tilt` of the Hopf
algebra for `j = 1`, and of its inverse `S² ∘ Ad*_{α⁻¹}` for `j = -1`. -/
theorem isCodeValue_toIntegrals_trace_tiltPow_iff (P₀ : IntegralPair k A) (j : ℤ) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k (fun _ : Fin 1 => (-(1 / 2), [(0 : Fin 2), 1]))
        (fun _ => (1 / 2, [0, 1])) ![-1, -2] ![0, j] z ↔
      z = LinearMap.trace k A (tiltPow P₀ j) := by
  rw [isCodeValue_toIntegrals_two_crossings_iff (Module.finBasis k A) P₀ 0 0 (-(1 / 2) : ℝ)
    (1 / 2 : ℝ) (by norm_num) (by norm_num), framedContraction_pair_eq_trace _ _ (by simp) rfl]
  have h : crossingMap P₀ ((![-1, -2] : Fin 2 → ℤ) 1 + 1) ((![0, j] : Fin 2 → ℤ) 1) =
      (antipodeEquiv k A).symm.toLinearMap ∘ₗ tiltPow P₀ j := by
    refine LinearMap.ext fun x => ?_
    simp [crossingMap]
  rw [h, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  have h2 : (tiltPow P₀ j ∘ₗ HopfAlgebra.antipode k) ∘ₗ (antipodeEquiv k A).symm.toLinearMap =
      tiltPow P₀ j := by
    refine LinearMap.ext fun x => ?_
    simp
  rw [h2]

/-- On Nichols' algebra `E(2)` the square of the antipode, which fixes `1`, `c`, `x y`, `c x y`
and negates `x`, `y`, `c x`, `c y`, has the trace `0`. -/
theorem trace_antipode_sq_nicholsTwo :
    LinearMap.trace k (NicholsTwo k) (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace k NicholsTwo.basis, Matrix.trace]
  have hb : ∀ i, (NicholsTwo.basis (R := k)) i =
      ⟨(Pi.single i 1 : Fin 8 → k) 0, (Pi.single i 1 : Fin 8 → k) 1,
        (Pi.single i 1 : Fin 8 → k) 2, (Pi.single i 1 : Fin 8 → k) 3,
        (Pi.single i 1 : Fin 8 → k) 4, (Pi.single i 1 : Fin 8 → k) 5,
        (Pi.single i 1 : Fin 8 → k) 6, (Pi.single i 1 : Fin 8 → k) 7⟩ := by
    intro i
    rw [NicholsTwo.basis, Module.Basis.coe_ofEquivFun]
    rfl
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, NicholsTwo.basis_repr,
    LinearMap.comp_apply, NicholsTwo.antipode_antipode_apply, hb, Fin.sum_univ_eight]
  simp

section Taft

variable (ζ : {ζ : k // ζ ^ 2 + ζ + 1 = 0})

/-- The trace of an endomorphism of the Taft algebra is the sum of its nine diagonal entries on
the monomials `gⁱ xʲ`. -/
theorem trace_taft_eq (f : Taft ζ →ₗ[k] Taft ζ) : LinearMap.trace k (Taft ζ) f =
      (f 1).c0.c0 + (f (Taft.g ζ)).c0.c1 + (f (Taft.g ζ ^ 2)).c0.c2 + (f (Taft.x ζ)).c1.c0 +
        (f (Taft.g ζ * Taft.x ζ)).c1.c1 + (f (Taft.g ζ ^ 2 * Taft.x ζ)).c1.c2 +
        (f (Taft.x ζ ^ 2)).c2.c0 + (f (Taft.g ζ * Taft.x ζ ^ 2)).c2.c1 +
        (f (Taft.g ζ ^ 2 * Taft.x ζ ^ 2)).c2.c2 := by
  let e : Taft ζ ≃ₗ[k] (Fin 9 → k) :=
    { toFun p := ![p.c0.c0, p.c0.c1, p.c0.c2, p.c1.c0, p.c1.c1, p.c1.c2, p.c2.c0, p.c2.c1,
        p.c2.c2]
      invFun v := ⟨⟨v 0, v 1, v 2⟩, ⟨v 3, v 4, v 5⟩, ⟨v 6, v 7, v 8⟩⟩
      map_add' p q := by ext i; fin_cases i <;> rfl
      map_smul' r p := by ext i; fin_cases i <;> rfl
      left_inv _ := rfl
      right_inv v := by ext i; fin_cases i <;> rfl }
  rw [← LinearMap.trace_conj' f e, LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin 9))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have h : ∀ i : Fin 9, e.symm (Pi.single i 1) = ![1, Taft.g ζ, Taft.g ζ ^ 2, Taft.x ζ,
      Taft.g ζ * Taft.x ζ, Taft.g ζ ^ 2 * Taft.x ζ, Taft.x ζ ^ 2, Taft.g ζ * Taft.x ζ ^ 2,
      Taft.g ζ ^ 2 * Taft.x ζ ^ 2] i := by
    intro i
    fin_cases i <;> (change (⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ : Taft ζ) = _) <;>
      ext <;> simp [Taft.g, Taft.x, pow_two]
  simp only [h]
  simp [e]
  simp only [← add_assoc]
  rfl

/-- The trace of the antipode of the Taft algebra: it is diagonal on `1`, `g x`, `g² x²` only,
with the entries `1`, `-ζ²` and `ζ`. -/
theorem trace_antipode_taft :
    LinearMap.trace k (Taft ζ) (HopfAlgebra.antipode k) = 2 * (1 + (ζ : k)) := by
  rw [trace_taft_eq]
  simp only [pow_two, Taft.antipode_mul, Taft.antipode_g, Taft.antipode_x,
    HopfAlgebra.antipode_one]
  simp [Taft.g, Taft.x]
  linear_combination
    (ζ : k) * ((ζ : k) ^ 6 + (ζ : k) ^ 3 + 1) * Taft.root_mul_root_mul_root ζ - ζ.2

/-- The trace of the inverse of the antipode of the Taft algebra, whose diagonal entries are the
inverses `1`, `-ζ` and `ζ²`. -/
theorem trace_antipode_inv_taft :
    LinearMap.trace k (Taft ζ) (antipodeEquiv k (Taft ζ) ^ (-1 : ℤ)).toLinearMap =
      2 * (1 + (ζ : k) ^ 2) := by
  have hinv : ∀ a : Taft ζ, (antipodeEquiv k (Taft ζ) ^ (-1 : ℤ)).toLinearMap a =
      HopfAlgebra.antipode k (Taft.scaleHom ζ 1 ((ζ : k) ^ 2) (one_pow 3) a) := by
    intro a
    rw [zpow_neg_one]
    apply (antipodeEquiv k (Taft ζ)).injective
    rw [LinearEquiv.coe_coe]
    change antipodeEquiv k (Taft ζ) ((antipodeEquiv k (Taft ζ)).symm a) =
      HopfAlgebra.antipode k (HopfAlgebra.antipode k (Taft.scaleHom ζ 1 ((ζ : k) ^ 2) _ a))
    rw [LinearEquiv.apply_symm_apply, Taft.antipode_antipode_eq, Taft.scaleHom_scaleHom]
    have h : (ζ : k) * (ζ : k) ^ 2 = 1 := by
      rw [pow_two]; exact Taft.root_mul_root_mul_root ζ
    exact ((DFunLike.congr_fun (Taft.scaleHom_congr ζ _ (one_mul _) h) a).trans
      (Taft.scaleHom_one_one ζ a)).symm
  simp only [trace_taft_eq, hinv, map_one, map_mul, map_pow, Taft.scaleHom_g, Taft.scaleHom_x,
    one_smul, smul_pow, mul_smul_comm, map_smul]
  simp only [pow_two, Taft.antipode_mul, Taft.antipode_g, Taft.antipode_x,
    HopfAlgebra.antipode_one]
  simp [Taft.g, Taft.x]
  linear_combination
    ((ζ : k) ^ 2 * ((ζ : k) ^ 9 + (ζ : k) ^ 6 + (ζ : k) ^ 3 + 1) - (ζ : k)) *
      Taft.root_mul_root_mul_root ζ - ζ.2

end Taft

/-- The computation of the source's two-point move: `∑ S^{2j+1}(x₁) S^{2j}(x₂) = ε(x) 1`, the
antipode axiom under the algebra automorphism `S^{2j}`. -/
theorem mul_crossingMap_odd_even_comul (P₀ : IntegralPair k A) (j : ℤ) (x : A) :
    LinearMap.mul' k A (TensorProduct.map (crossingMap P₀ (2 * j + 1) 0) (crossingMap P₀ (2 * j) 0)
      (Coalgebra.comul x)) = algebraMap k A (Coalgebra.counit x) := by
  have h1 : crossingMap P₀ (2 * j + 1) 0 =
      (antipodeEquiv k A ^ (2 * j)).toLinearMap ∘ₗ HopfAlgebra.antipode k := by
    rw [add_comm, crossingMap_add_left', crossingMap_one_zero_eq_antipode]
  have h2 : crossingMap P₀ (2 * j) 0 = (antipodeEquiv k A ^ (2 * j)).toLinearMap := by
    have h := crossingMap_add_left' P₀ 0 0 (2 * j)
    rw [zero_add] at h
    rw [h]
    refine LinearMap.ext fun y => ?_
    simp [crossingMap]
  have h3 : ∀ w : TensorProduct k A A,
      LinearMap.mul' k A (TensorProduct.map (crossingMap P₀ (2 * j + 1) 0)
        (crossingMap P₀ (2 * j) 0) w) =
      (antipodeEquiv k A ^ (2 * j)) (LinearMap.mul' k A
        (TensorProduct.map (HopfAlgebra.antipode k) LinearMap.id w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [h1, h2]
      simp [antipodeEquiv_zpow_two_mul_mul]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [h3, ← LinearMap.rTensor_def]
  have h4 := LinearMap.congr_fun (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := A)) x
  simp only [LinearMap.coe_comp, Function.comp_apply] at h4
  rw [h4, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    antipodeEquiv_zpow_one]

/-- Link (every code). For the Hopf object of a finite-dimensional Hopf algebra `A` with the
system of integrals of a normalised pair, and for the numbers of any circles and crossings in
which every crossing stands exactly once on the lower and exactly once on the upper circles, as
in every Heegaard diagram, the scalar of the rule is the scalar `Kuperberg.framedContraction`
of `A` for the same numbers: the two rules are one rule. -/
theorem isCodeValue_toIntegrals_iff {J : Type*} [Fintype J] (b : Module.Basis J k A)
    (P₀ : IntegralPair k A) {g c : ℕ} (lower upper : Fin g → ℝ × List (Fin c))
    (n t : Fin c → ℤ) (el mu : Fin g → ℤ) (hel : ∀ i, (el i : ℝ) - 1 / 2 = (lower i).1)
    (hmu : ∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1)
    (hl : ∀ x, (List.ofFn fun i => (lower i).2).flatten.count x = 1)
    (hu : ∀ x, (List.ofFn fun j => (upper j).2).flatten.count x = 1) (z : k) :
    IsCodeValue P₀.toIntegrals.typed k lower upper n t z ↔
      z = framedContraction b P₀ (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t := by
  have key : Integrals.IsDiagramValue.contraction P₀.toIntegrals
      (List.ofFn fun i => (el i, (lower i).2)) (List.ofFn fun j => (mu j, (upper j).2))
        (fun x => n x + 1) t =
      framedContraction b P₀ (List.ofFn fun i => (el i, (lower i).2))
        (List.ofFn fun j => (mu j, (upper j).2)) (fun x => n x + 1) t •
          𝟙 (𝟙_ (FGModuleCat.{u} k)) :=
    toIntegrals_contraction b P₀ _ _ _ t
      (fun x => by simpa [List.flatMap_def, List.map_ofFn, Function.comp_def] using hl x)
      (fun x => by simpa [List.flatMap_def, List.map_ofFn, Function.comp_def] using hu x)
  rw [P₀.toIntegrals.isCodeValue_typed_iff]
  constructor
  · rintro ⟨-, el', mu', h1, h2, h⟩
    have e1 : el' = el := funext fun i => by
      have h3 : (el' i : ℝ) = el i := by linarith [h1 i, hel i]
      exact_mod_cast h3
    have e2 : mu' = mu := funext fun j => by
      have h3 : (mu' j : ℝ) = mu j := by linarith [h2 j, hmu j]
      exact_mod_cast h3
    rw [e1, e2, key] at h
    exact smul_id_fg_injective h
  · rintro rfl
    exact ⟨List.perm_iff_count.2 fun x => (hl x).trans (hu x).symm, el, mu, hel, hmu, key.symm⟩

end FG

end Kuperberg
