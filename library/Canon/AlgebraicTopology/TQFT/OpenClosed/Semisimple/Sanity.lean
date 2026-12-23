import Canon.AlgebraicTopology.TQFT.OpenClosed.Semisimple
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Jacobson.Semiprimary

open CategoryTheory Module FrobeniusAlgebra SpaceTime

noncomputable section

/-- `H*(ℂP¹) = ℂ[x]/(x²)` is not semisimple (it has the nilpotent `x ≠ 0`). -/
theorem not_isSemisimpleRing_dualNumber : ¬ IsSemisimpleRing (DualNumber ℂ) := by
  intro h
  have := h
  have hn : IsNilpotent (DualNumber.eps : DualNumber ℂ) :=
    ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h0 := congrArg TrivSqZeroExt.snd (IsReduced.eq_zero _ hn)
  simp at h0

instance : Unique (SpaceTime ℂ) := uniqueOfSubsingleton (AlgHom.id ℂ ℂ)

theorem spaceTime_complex_apply (x : SpaceTime ℂ) (z : ℂ) : x z = z := by
  rw [Subsingleton.elim x (AlgHom.id ℂ ℂ)]; rfl

/-- The trace `θ(z) = 4z` on `ℂ`. -/
def theta4 : ℂ →ₗ[ℂ] ℂ := (4 : ℂ) • LinearMap.id

theorem theta4_apply (z : ℂ) : theta4 z = 4 * z := rfl

theorem theta4_nondeg : ((LinearMap.mul ℂ ℂ).compr₂ theta4).Nondegenerate :=
  ⟨fun m hm => by simpa [theta4_apply] using hm 1, fun n hn => by simpa [theta4_apply] using hn 1⟩

/-- The trivial bundle `ℂⁿ` on `Spec ℂ`. -/
def triv (n : ℕ) : Bundle.{0, 0} ℂ := fun _ => FGModuleCat.of ℂ (Fin n → ℂ)

theorem finrank_triv (n : ℕ) (x : SpaceTime ℂ) : finrank ℂ (triv n x) = n :=
  Module.finrank_fin_fun ℂ

/-- The trace `θ(a, b) = 2a + 3b` on `ℂ × ℂ`. -/
def theta23 : ℂ × ℂ →ₗ[ℂ] ℂ := (2 : ℂ) • LinearMap.fst ℂ ℂ ℂ + (3 : ℂ) • LinearMap.snd ℂ ℂ ℂ

theorem fst_ne_snd : (AlgHom.fst ℂ ℂ ℂ : SpaceTime (ℂ × ℂ)) ≠ AlgHom.snd ℂ ℂ ℂ := fun h => by
  have := congrArg (fun f : SpaceTime (ℂ × ℂ) => f ((1 : ℂ), (0 : ℂ))) h
  simp at this

/-- The basis `{1, g}` of `ℂ × ℂ`, `g = (1, -1)`: the group basis of `ℂ[ℤ/2]`, not idempotent. -/
def basisOneG : Basis (Fin 2) ℂ (ℂ × ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![(1, 1), (1, -1)])
    (LinearIndependent.pair_iff.2 fun s t h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩)
    (by simp)

/-- The space-time of `ℂ` is a single point (characters are `ℂ`-linear: conjugation is not one). -/
theorem spaceTime_complex_subsingleton : Subsingleton (SpaceTime ℂ) := inferInstance

/-- The space-time of `ℂ × ℂ` consists of the two projections. -/
theorem spaceTime_prod (y : SpaceTime (ℂ × ℂ)) :
    y = AlgHom.fst ℂ ℂ ℂ ∨ y = AlgHom.snd ℂ ℂ ℂ := by
  have hdec : ∀ p : ℂ × ℂ, y p = p.1 * y ((1 : ℂ), (0 : ℂ)) + p.2 * y ((0 : ℂ), (1 : ℂ)) := by
    intro p
    have hp : p = p.1 • ((1 : ℂ), (0 : ℂ)) + p.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsum : y ((1 : ℂ), (0 : ℂ)) + y ((0 : ℂ), (1 : ℂ)) = 1 := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]; exact map_one y
  have hprod : y ((1 : ℂ), (0 : ℂ)) * y ((0 : ℂ), (1 : ℂ)) = 0 := by
    rw [← map_mul, Prod.mk_mul_mk, mul_zero, zero_mul]; exact map_zero y
  have hb : y ((0 : ℂ), (1 : ℂ)) = 1 - y ((1 : ℂ), (0 : ℂ)) := by linear_combination hsum
  rw [hb] at hprod
  rcases mul_eq_zero.1 hprod with h | h
  · right; ext p; rw [hdec, hb, h]; simp
  · left; ext p; rw [hdec, hb, (sub_eq_zero.1 h).symm]; simp

open Classical in
instance : Fintype (SpaceTime (ℂ × ℂ)) :=
  ⟨{AlgHom.fst ℂ ℂ ℂ, AlgHom.snd ℂ ℂ ℂ}, fun y => by simpa using spaceTime_prod y⟩

open Classical in
theorem univ_spaceTime_prod :
    (Finset.univ : Finset (SpaceTime (ℂ × ℂ))) = {AlgHom.fst ℂ ℂ ℂ, AlgHom.snd ℂ ℂ ℂ} :=
  (Finset.eq_univ_of_forall fun y => by simpa using spaceTime_prod y).symm

theorem basicIdempotent_complex (x : SpaceTime ℂ) : basicIdempotent x = 1 := by
  have hx : ∃ e : ℂ, IsIdempotentElem e ∧ x e = 1 ∧ ∀ y : SpaceTime ℂ, y ≠ x → y e = 0 :=
    ⟨1, IsIdempotentElem.one, map_one x, fun y hy => absurd (Subsingleton.elim y x) hy⟩
  obtain ⟨-, h1, -⟩ := Classical.epsilon_spec hx
  calc basicIdempotent x = x (basicIdempotent x) := (spaceTime_complex_apply _ _).symm
    _ = 1 := h1

/-- The basic idempotent of the first point of `Spec(ℂ × ℂ)` is `(1, 0)`. -/
theorem basicIdempotent_fst : basicIdempotent (AlgHom.fst ℂ ℂ ℂ) = ((1 : ℂ), (0 : ℂ)) := by
  have hx : ∃ e : ℂ × ℂ, IsIdempotentElem e ∧ AlgHom.fst ℂ ℂ ℂ e = 1 ∧
      ∀ y : SpaceTime (ℂ × ℂ), y ≠ AlgHom.fst ℂ ℂ ℂ → y e = 0 := by
    refine ⟨((1 : ℂ), (0 : ℂ)), by simp [IsIdempotentElem], by simp, fun y hy => ?_⟩
    rcases spaceTime_prod y with h | h
    · exact absurd h hy
    · subst h; simp
  obtain ⟨-, h1, h2⟩ := Classical.epsilon_spec hx
  have h3 := h2 (AlgHom.snd ℂ ℂ ℂ) fst_ne_snd.symm
  exact Prod.ext h1 h3

/-- The basic idempotent of the second point of `Spec(ℂ × ℂ)` is `(0, 1)`. -/
theorem basicIdempotent_snd : basicIdempotent (AlgHom.snd ℂ ℂ ℂ) = ((0 : ℂ), (1 : ℂ)) := by
  have hx : ∃ e : ℂ × ℂ, IsIdempotentElem e ∧ AlgHom.snd ℂ ℂ ℂ e = 1 ∧
      ∀ y : SpaceTime (ℂ × ℂ), y ≠ AlgHom.snd ℂ ℂ ℂ → y e = 0 := by
    refine ⟨((0 : ℂ), (1 : ℂ)), by simp [IsIdempotentElem], by simp, fun y hy => ?_⟩
    rcases spaceTime_prod y with h | h
    · subst h; simp
    · exact absurd h hy
  obtain ⟨-, h1, h2⟩ := Classical.epsilon_spec hx
  exact Prod.ext (h2 (AlgHom.fst ℂ ℂ ℂ) fst_ne_snd) h1

/-- The dilaton of `(ℂ × ℂ, 2a + 3b)` at the first point is `2` (in particular `≠ 0`). -/
theorem dilaton_fst : dilaton theta23 (AlgHom.fst ℂ ℂ ℂ) = 2 := by
  rw [dilaton, basicIdempotent_fst]; simp [theta23]

/-- The dilaton of `(ℂ, 4z)` is `4 ≠ 0`. -/
theorem dilaton_complex (x : SpaceTime ℂ) : dilaton theta4 x = 4 ∧ dilaton theta4 x ≠ 0 := by
  rw [dilaton, basicIdempotent_complex, theta4_apply]; norm_num

/-- The root `√θ_x = 2` of the dilaton of `(ℂ, 4z)`. -/
def s4 : SqrtDilaton theta4 := ⟨fun _ => 2, fun x => by rw [(dilaton_complex x).1]; norm_num⟩

/-- Every choice of `√θ_x` for `(ℂ, 4z)` is `2` or `-2`. -/
theorem sqrtDilaton_root_complex (s : SqrtDilaton theta4) (x : SpaceTime ℂ) :
    s.root x = 2 ∨ s.root x = -2 := by
  have h := s.sq_root x
  rw [(dilaton_complex x).1] at h
  have h' : (s.root x - 2) * (s.root x + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h''
  · left; linear_combination h''
  · right; linear_combination h''

/-- In the basis of idempotents of `ℂ²`, `e₀ e₀ = e₀`: `N₀₀⁰ = 1`, `N₀₀¹ = 0`, `N₀₁⁰ = 0`. -/
theorem fusionRules_basisFun :
    fusionRules (Pi.basisFun ℂ (Fin 2)) 0 0 0 = 1 ∧ fusionRules (Pi.basisFun ℂ (Fin 2)) 0 0 1 = 0 ∧
      fusionRules (Pi.basisFun ℂ (Fin 2)) 0 1 0 = 0 := by
  simp [fusionRules]

/-- In the non-idempotent basis `{1, g}` of `ℂ[ℤ/2] ≅ ℂ × ℂ`: `g g = 1`, so `N_gg^1 = 1` and
`N_gg^g = 0`; and `1 g = g`, so `N_1g^g = 1`. -/
theorem fusionRules_basisOneG :
    fusionRules basisOneG 1 1 0 = 1 ∧ fusionRules basisOneG 1 1 1 = 0 ∧
      fusionRules basisOneG 0 1 1 = 1 := by
  have hgg : basisOneG 1 * basisOneG 1 = basisOneG 0 := by simp [basisOneG]
  have h1g : basisOneG 0 * basisOneG 1 = basisOneG 1 := by simp [basisOneG]
  simp [fusionRules, hgg, h1g]

/-- `ι_W` is unital. -/
theorem closedToOpen_one {C : Type} [CommRing C] [Algebra ℂ C] (W : Bundle.{0, 0} C) :
    closedToOpen W 1 = 1 := by
  funext x; simp [closedToOpen]

/-- `ι_W` is multiplicative. -/
theorem closedToOpen_mul {C : Type} [CommRing C] [Algebra ℂ C] (W : Bundle.{0, 0} C) (a b : C) :
    closedToOpen W (a * b) = closedToOpen W a * closedToOpen W b := by
  funext x; simp [closedToOpen]

theorem openTrace_triv_one (n : ℕ) : openTrace s4 (triv n) 1 = 2 * n := by
  simp [openTrace, s4, finrank_triv]

/-- The adjoint relation `θ_W(ι_W(φ) ψ) = θ_C(φ ι^W(ψ))` for `(ℂ, 4z)` and `ℂⁿ`. -/
theorem openTrace_closedToOpen_mul (n : ℕ) (φ : ℂ) (ψ : openAlgebra (triv n)) :
    openTrace s4 (triv n) (closedToOpen (triv n) φ * ψ) =
      theta4 (φ * openToClosed s4 (triv n) ψ) := by
  simp [openTrace, openToClosed, closedToOpen, s4, theta4_apply,
    basicIdempotent_complex, spaceTime_complex_apply, Algebra.algebraMap_eq_smul_one]
  ring

/-- `ι^W(1_W) = Σ_x dim W_x ε_x / √θ_x`: for `(ℂ, 4z)` and `ℂⁿ`, `n / 2`. -/
theorem openToClosed_one_triv (n : ℕ) : openToClosed s4 (triv n) 1 = (n : ℂ) / 2 := by
  simp [openToClosed, s4, basicIdempotent_complex, finrank_triv]
  ring

/-- `π_{W'}^W = ι_{W'} ∘ ι^W` for `(ℂ, 4z)` and trivial bundles. -/
theorem openToOpen_eq_comp (m n : ℕ) (ψ : openAlgebra (triv m)) :
    openToOpen s4 (triv m) (triv n) ψ = closedToOpen (triv n) (openToClosed s4 (triv m) ψ) := by
  funext x
  obtain rfl : x = default := Subsingleton.elim _ _
  simp [openToOpen, openToClosed, closedToOpen, s4, basicIdempotent_complex,
    spaceTime_complex_apply, Algebra.algebraMap_eq_smul_one, smul_smul]

theorem cardyState_triv (n : ℕ) : cardyState s4 (triv n) = (n : ℂ) / 2 := by
  simp [cardyState, s4, basicIdempotent_complex, finrank_triv]

/-- The boundary state of `ℂⁿ` over `(ℂ, 4z)` is the Cardy state `n / √4 = n / 2`. -/
theorem boundaryState_triv (n : ℕ) :
    boundaryState theta4 theta4_nondeg (openTrace s4 (triv n)) (closedToOpen (triv n)) =
      cardyState s4 (triv n) := by
  have key := LinearMap.BilinForm.apply_toDual_symm_apply (hB := theta4_nondeg)
    (openTrace s4 (triv n) ∘ₗ closedToOpen (triv n)) 1
  rw [LinearMap.comp_apply, closedToOpen_one, openTrace_triv_one] at key
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_one, theta4_apply] at key
  rw [cardyState_triv]
  unfold boundaryState
  linear_combination key / 4

/-- The boundary state of the zero trace vanishes (the empty brane). -/
theorem boundaryState_zero {O : Type} [AddCommGroup O] [Module ℂ O] (ιa : ℂ →ₗ[ℂ] O) :
    boundaryState theta4 theta4_nondeg (0 : O →ₗ[ℂ] ℂ) ιa = 0 := by
  simp [boundaryState]

/-- The dilaton-twisted product of Cardy states is the Cardy state of the fibrewise tensor. -/
theorem dilatonTwistedMul_cardy (m n : ℕ) :
    dilatonTwistedMul s4 (cardyState s4 (triv m)) (cardyState s4 (triv n)) =
      cardyState s4 (triv (m * n)) := by
  rw [cardyState_triv, cardyState_triv, cardyState_triv]
  simp [dilatonTwistedMul, s4, basicIdempotent_complex]
  ring

open Classical in
/-- On `(ℂ × ℂ, 2a + 3b)`, the Cardy state of the skyscraper at the first point is `(1/√θ_1, 0)`. -/
theorem cardyState_skyscraper_fst (s : SqrtDilaton theta23) :
    cardyState s (skyscraper (AlgHom.fst ℂ ℂ ℂ)) =
      ((s.root (AlgHom.fst ℂ ℂ ℂ))⁻¹, (0 : ℂ)) := by
  have hf : finrank ℂ (skyscraper (AlgHom.fst ℂ ℂ ℂ) (AlgHom.fst ℂ ℂ ℂ)) = 1 := by
    show finrank ℂ (Fin (if _ then 1 else 0) → ℂ) = 1; simp
  have hs : finrank ℂ (skyscraper (AlgHom.fst ℂ ℂ ℂ) (AlgHom.snd ℂ ℂ ℂ)) = 0 := by
    show finrank ℂ (Fin (if _ then 1 else 0) → ℂ) = 0; simp [fst_ne_snd.symm]
  rw [cardyState, univ_spaceTime_prod, Finset.sum_pair fst_ne_snd, hf, hs,
    basicIdempotent_fst, basicIdempotent_snd]
  simp

open Classical in
/-- On `(ℂ × ℂ, 2a + 3b)`, the Cardy state of the skyscraper at the second point is
`(0, 1/√θ_2)`. -/
theorem cardyState_skyscraper_snd (s : SqrtDilaton theta23) :
    cardyState s (skyscraper (AlgHom.snd ℂ ℂ ℂ)) =
      ((0 : ℂ), (s.root (AlgHom.snd ℂ ℂ ℂ))⁻¹) := by
  have hf : finrank ℂ (skyscraper (AlgHom.snd ℂ ℂ ℂ) (AlgHom.fst ℂ ℂ ℂ)) = 0 := by
    show finrank ℂ (Fin (if _ then 1 else 0) → ℂ) = 0; simp [fst_ne_snd]
  have hs : finrank ℂ (skyscraper (AlgHom.snd ℂ ℂ ℂ) (AlgHom.snd ℂ ℂ ℂ)) = 1 := by
    show finrank ℂ (Fin (if _ then 1 else 0) → ℂ) = 1; simp
  rw [cardyState, univ_spaceTime_prod, Finset.sum_pair fst_ne_snd, hf, hs,
    basicIdempotent_fst, basicIdempotent_snd]
  simp

/-- On the two-point space-time `(ℂ × ℂ, 2a + 3b)`, for every choice of roots `√θ_x`: the twisted
product of the Cardy states of the skyscrapers at the two points is `0` (`a_x ⊗ a_y = 0`), and the
twisted square of the Cardy state of the skyscraper at the first point is itself
(`a_x ⊗ a_x = a_x`; this needs the twist `S = Σ √θ_x ε_x`, as `√θ_x ≠ 1`). -/
theorem dilatonTwistedMul_cardy_skyscraper (s : SqrtDilaton theta23) :
    dilatonTwistedMul s (cardyState s (skyscraper (AlgHom.fst ℂ ℂ ℂ)))
        (cardyState s (skyscraper (AlgHom.snd ℂ ℂ ℂ))) = 0 ∧
      dilatonTwistedMul s (cardyState s (skyscraper (AlgHom.fst ℂ ℂ ℂ)))
        (cardyState s (skyscraper (AlgHom.fst ℂ ℂ ℂ))) =
        cardyState s (skyscraper (AlgHom.fst ℂ ℂ ℂ)) := by
  have hr : s.root (AlgHom.fst ℂ ℂ ℂ) ≠ 0 := fun h => by
    have := s.sq_root (AlgHom.fst ℂ ℂ ℂ)
    rw [h, dilaton_fst] at this; norm_num at this
  classical
  simp only [cardyState_skyscraper_fst, cardyState_skyscraper_snd, dilatonTwistedMul]
  rw [univ_spaceTime_prod, Finset.sum_pair fst_ne_snd, basicIdempotent_fst, basicIdempotent_snd]
  refine ⟨by simp, Prod.ext ?_ (by simp)⟩
  simp
  field_simp

variable {K C : Type*} [Field K] [CommRing C] [Algebra K C] [FiniteDimensional K C]

/-- `θ(χ) = dim C`: one handle on the sphere gives the torus. -/
theorem trace_handleHoleOperator_torus (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) {L : Type*} (B : L → C) :
    θ (handleHoleOperator θ hθ B 1 0) = finrank K C := by
  have h1 : ∀ i, θ (LinearMap.BilinForm.dualBasis _ hθ (Module.finBasis K C) i *
      Module.finBasis K C i) = 1 := fun i => by
    simpa using LinearMap.BilinForm.apply_dualBasis_left hθ (Module.finBasis K C) i i
  simp [handleHoleOperator, LinearMap.eulerElement, h1]

/-- Holes with different labels multiply their boundary states. -/
theorem handleHoleOperator_holes (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) (B : Bool → C) :
    handleHoleOperator θ hθ B 0 (Finsupp.single true 1 + Finsupp.single false 2) =
      B true * B false ^ 2 := by
  rw [handleHoleOperator, pow_zero, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_bool]
  simp

/-- `Z(T²) = dim C`. -/
theorem partitionFunction_torus (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) (B : C) :
    partitionFunction θ hθ B 1 0 = finrank K C := by
  have h1 : ∀ i, θ (LinearMap.BilinForm.dualBasis _ hθ (Module.finBasis K C) i *
      Module.finBasis K C i) = 1 := fun i => by
    simpa using LinearMap.BilinForm.apply_dualBasis_left hθ (Module.finBasis K C) i i
  simp [partitionFunction, LinearMap.eulerElement, h1]

/-- The disc: `Z = θ(B)`. -/
theorem partitionFunction_disc (θ : C →ₗ[K] K)
    (hθ : ((LinearMap.mul K C).compr₂ θ).Nondegenerate) (B : C) :
    partitionFunction θ hθ B 0 1 = θ B := by
  simp [partitionFunction]

open Classical in
/-- `a_x` is a line at `x`. -/
theorem finrank_skyscraper_self {C : Type} [CommRing C] [Algebra ℂ C] (x : SpaceTime C) :
    finrank ℂ (skyscraper x x) = 1 := by
  show finrank ℂ (Fin (if x = x then 1 else 0) → ℂ) = 1
  simp

/-- `a_x` is supported at `x`: `ι_{a_x}(ε_x) = 1`, for the first point of `Spec(ℂ × ℂ)`. -/
theorem closedToOpen_skyscraper_fst :
    closedToOpen (skyscraper (AlgHom.fst ℂ ℂ ℂ)) (basicIdempotent (AlgHom.fst ℂ ℂ ℂ)) = 1 := by
  funext y
  rcases spaceTime_prod y with rfl | rfl
  · simp [closedToOpen, basicIdempotent_fst]
  · classical
    have : Subsingleton (skyscraper (AlgHom.fst ℂ ℂ ℂ) (AlgHom.snd ℂ ℂ ℂ)) := by
      show Subsingleton (Fin (if _ then 1 else 0) → ℂ)
      rw [if_neg fst_ne_snd.symm]; infer_instance
    exact LinearMap.ext fun v => Subsingleton.elim _ _

/-- The trivial B-field (fibre `FDVect` everywhere) exists. -/
theorem bField_trivial_exists (X : Type) : ∃ F : BField.{0, 0} X,
    ∀ x, F.fibre x = FGModuleCat.{0} ℂ :=
  ⟨⟨fun _ => FGModuleCat.{0} ℂ,
    fun _ => ⟨CategoryTheory.Equivalence.refl, ⟨fun _ _ => rfl⟩⟩⟩, fun _ => rfl⟩

/-- On a discrete space-time every B-field is trivial: its category of sections
(boundary conditions), with its pointwise `ℂ`-linear structure, is `ℂ`-linearly equivalent to
vector bundles `X → FDVect`. -/
theorem bField_sections_trivial {X : Type} (F : BField.{0, 0} X) :
    ∃ e : (∀ x, F.fibre x) ≌ (X → FGModuleCat.{0} ℂ), e.functor.Linear ℂ := by
  choose e he using F.locallyTrivial
  exact ⟨Equivalence.pi e, inferInstanceAs ((Functor.pi fun x => (e x).functor).Linear ℂ)⟩

/-- Non-instance: no fibre of a B-field is a category with at most one object (`FDVect` has the
non-isomorphic objects `0` and `ℂ`). -/
theorem bField_fibre_not_subsingleton {X : Type} (F : BField.{0, 0} X) (x : X) :
    ¬ Subsingleton (F.fibre x) := by
  intro hs
  obtain ⟨e, -⟩ := F.locallyTrivial x
  let A := FGModuleCat.of ℂ ℂ
  let Z := FGModuleCat.of ℂ (Fin 0 → ℂ)
  have i : A ≅ Z := e.counitIso.symm.app A ≪≫
    eqToIso (congrArg e.functor.obj (Subsingleton.elim (e.inverse.obj A) (e.inverse.obj Z))) ≪≫
      e.counitIso.app Z
  have h := (FGModuleCat.isoToLinearEquiv i).finrank_eq
  change finrank ℂ ℂ = finrank ℂ (Fin 0 → ℂ) at h
  simp at h

/-- The trace `θ(a, b) = 4a + 9b` on `ℂ × ℂ`: dilaton values `4` and `9`, perfect squares. -/
def theta49 : ℂ × ℂ →ₗ[ℂ] ℂ := (4 : ℂ) • LinearMap.fst ℂ ℂ ℂ + (9 : ℂ) • LinearMap.snd ℂ ℂ ℂ

/-- The dilaton of `(ℂ × ℂ, 4a + 9b)` at the first point is `4`. -/
theorem dilaton49_fst : dilaton theta49 (AlgHom.fst ℂ ℂ ℂ) = 4 := by
  rw [dilaton, basicIdempotent_fst]; simp [theta49]

/-- The dilaton of `(ℂ × ℂ, 4a + 9b)` at the second point is `9`. -/
theorem dilaton49_snd : dilaton theta49 (AlgHom.snd ℂ ℂ ℂ) = 9 := by
  rw [dilaton, basicIdempotent_snd]; simp [theta49]

/-- The square roots `√θ_x = 2, 3` of the dilaton of `(ℂ × ℂ, 4a + 9b)`, written as the character
value `y ↦ 2 y(ε₁) + 3 y(ε₂)` so that no case split on the point is needed. -/
def s49 : SqrtDilaton theta49 where
  root y := 2 * y ((1 : ℂ), (0 : ℂ)) + 3 * y ((0 : ℂ), (1 : ℂ))
  sq_root y := by
    rcases spaceTime_prod y with rfl | rfl
    · rw [dilaton49_fst]; simp; norm_num
    · rw [dilaton49_snd]; simp; norm_num

/-- The chosen roots are `2` at the first point and `3` at the second (distinct). -/
theorem s49_root : s49.root (AlgHom.fst ℂ ℂ ℂ) = 2 ∧ s49.root (AlgHom.snd ℂ ℂ ℂ) = 3 := by
  constructor <;> simp [s49] <;> norm_num

/-- The trivial B-field on a discrete space-time `X`: fibre `FDVect` everywhere, trivialised by
the identity equivalence. -/
def trivialBFieldOC (X : Type) : BField.{0, 0} X :=
  ⟨fun _ => FGModuleCat.{0} ℂ, fun _ => ⟨CategoryTheory.Equivalence.refl, ⟨fun _ _ => rfl⟩⟩⟩

/-- The (necessarily trivial) B-field on the two-point space-time `Spec(ℂ × ℂ)`. -/
def bFieldSpecProd : BField.{0, 0} (SpaceTime (ℂ × ℂ)) := trivialBFieldOC _

theorem bFieldSpecProd_fibre (x : SpaceTime (ℂ × ℂ)) :
    bFieldSpecProd.fibre x = FGModuleCat.{0} ℂ := rfl

/-- The sections of the B-field on `Spec(ℂ × ℂ)` are the vector bundles on it, `ℂ`-linearly
(Moore–Segal §3.2: the boundary conditions are the sections of the B-field). -/
theorem bFieldSpecProd_sections :
    ∃ e : (∀ x, bFieldSpecProd.fibre x) ≌ Bundle.{0, 0} (ℂ × ℂ), e.functor.Linear ℂ :=
  bField_sections_trivial bFieldSpecProd

end
