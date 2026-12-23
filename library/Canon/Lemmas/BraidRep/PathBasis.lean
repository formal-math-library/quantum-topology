/-
The path basis of the morphism spaces into the tensor powers of a self-dual object.
-/
import Canon.Lemmas.BraidRep.TemperleyLieb
import Canon.Lemmas.JonesRep.Joint
import Canon.Lemmas.JonesRep.LastBraid

/-!
# The path basis of `Hom(W ℓ, V^{⊗n})`

Let `V` be an object of a `ℂ`-linear monoidal category with an exact pairing with itself whose
loop is `2 cos(π/r)`, and let `W 1, …, W (r - 1)` be objects with scalar endomorphisms and no
nonzero morphisms between different ones, such that `W 1` is the unit and `V ⊗ W z` decomposes
into `W (z - 1)` and `W (z + 1)` (only one of the two at each end of the line). The main result
`BraidRep.PathBasis.exists_linearEquiv_comp_tl_of_sign`, for the sign `σ = 1`, says that the
morphisms `W ℓ ⟶ V^{⊗(n+1)}` have a basis indexed by the walks of `n + 1` steps from `1` to `ℓ`
on the line with vertices `1, …, r - 1`, in which composition with the cap-cup
`BraidRep.tl V n i` is the matrix `JonesRep.tl r (n + 1) ℓ k` of the path model, where
`k + 1 + i = n`: the walk is read from the innermost tensor factor outwards. When the loop is
`-2 cos(π/r)` the same holds with the opposite matrices (the sign `σ = -1`).

In a folded family `W ℓ` and `W (r - ℓ)` are isomorphic (`r` odd), so that only members whose
indices have the same parity are without morphisms between them (`IsParitySimpleFamily`). The
lemmas are proved for such families, and the path basis then holds for the morphism spaces
`W ℓ ⟶ V^{⊗(n+1)}` with `ℓ + n` even, the parity for which there are walks
(`BraidRep.PathBasis.exists_linearEquiv_comp_tl_of_sign_of_parity`).

## Outline

* `bend`, `unbend`: the adjunction `Hom(V ⊗ X, Z) ≃ Hom(X, V ⊗ Z)` of the pairing (Mathlib's
  `tensorLeftHomEquiv`), and how the cap-cup on the first two factors is written with it
  (`comp_onFirstTwo`).
* `FusionData`: inclusions `inc z a : W a ⟶ V ⊗ W z` and projections. Lowering the strand of an
  inclusion gives a multiple `κ z a` of a projection; the zigzag identities give
  `x z a * κ a z = 1` (`FusionData.x_mul_κ`), the loop value gives a recursion
  (`FusionData.x_mul_κ_add`) whose solution is the sign times the ratio of the weights of the
  path model (`FusionData.x_mul_κ_self`). After rescaling the inclusions (`FusionData.gauge`),
  the cap-cup acts on the last two steps of a fusion tree by the sign times the amplitudes of
  the path model (`FusionData.isNormalized_rescale`).
* `tree`, `vec`, `pathMap`: the fusion tree of a walk, and the linear map from the functions on
  the walks to the morphism space; it intertwines the two Temperley–Lieb actions
  (`pathMap_comp_tl`) and is bijective (`pathMap_bijective_of_hom_eq_zero`), by
  induction on the number of steps: a morphism into `V ⊗ Y` is determined by its two components
  along the inclusions.
-/

namespace BraidRep.PathBasis

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable (V : C) [ExactPairing V V]

/-- Raising a strand: `Hom(V ⊗ X, Z) → Hom(X, V ⊗ Z)`. -/
def bend {X Z : C} (f : V ⊗ X ⟶ Z) : X ⟶ V ⊗ Z :=
  tensorLeftHomEquiv X V V Z f

/-- Lowering a strand: `Hom(X, V ⊗ Z) → Hom(V ⊗ X, Z)`. -/
def unbend {X Z : C} (g : X ⟶ V ⊗ Z) : V ⊗ X ⟶ Z :=
  (tensorLeftHomEquiv X V V Z).symm g

theorem bend_def {X Z : C} (f : V ⊗ X ⟶ Z) :
    bend V f = (λ_ X).inv ≫ η_ V V ▷ X ≫ (α_ V V X).hom ≫ V ◁ f := rfl

theorem unbend_def {X Z : C} (g : X ⟶ V ⊗ Z) :
    unbend V g = V ◁ g ≫ (α_ V V Z).inv ≫ ε_ V V ▷ Z ≫ (λ_ Z).hom := rfl

@[simp]
theorem bend_unbend {X Z : C} (g : X ⟶ V ⊗ Z) : bend V (unbend V g) = g :=
  (tensorLeftHomEquiv X V V Z).apply_symm_apply g

@[simp]
theorem unbend_bend {X Z : C} (f : V ⊗ X ⟶ Z) : unbend V (bend V f) = f :=
  (tensorLeftHomEquiv X V V Z).symm_apply_apply f

theorem bend_comp {X Z Z' : C} (f : V ⊗ X ⟶ Z) (g : Z ⟶ Z') :
    bend V (f ≫ g) = bend V f ≫ V ◁ g :=
  tensorLeftHomEquiv_naturality f g

theorem unbend_comp_whiskerLeft {X Z Z' : C} (h : X ⟶ V ⊗ Z) (g : Z ⟶ Z') :
    unbend V (h ≫ V ◁ g) = unbend V h ≫ g := by
  have h1 : bend V (unbend V h ≫ g) = h ≫ V ◁ g := by rw [bend_comp, bend_unbend]
  rw [← h1, unbend_bend]

theorem bend_eq {X Z : C} (f : V ⊗ X ⟶ Z) : bend V f = bend V (𝟙 (V ⊗ X)) ≫ V ◁ f := by
  rw [← bend_comp, Category.id_comp]

theorem comp_onFirstTwo {X A Z : C} (j : X ⟶ V ⊗ A) (g : A ⟶ V ⊗ Z) :
    (j ≫ V ◁ g) ≫ onFirstTwo V Z (ε_ V V ≫ η_ V V) =
      (j ≫ unbend V g) ≫ bend V (𝟙 (V ⊗ Z)) := by
  simp [onFirstTwo, bend_def, unbend_def]

theorem bend_id_contract (Z : C) :
    bend V (𝟙 (V ⊗ Z)) ≫ (α_ V V Z).inv ≫ ε_ V V ▷ Z ≫ (λ_ Z).hom =
      (λ_ Z).inv ≫ (η_ V V ≫ ε_ V V) ▷ Z ≫ (λ_ Z).hom := by
  simp [bend_def]

theorem comp_whiskerLeft_contract {X A Z : C} (j : X ⟶ V ⊗ A) (g : A ⟶ V ⊗ Z) :
    (j ≫ V ◁ g) ≫ (α_ V V Z).inv ≫ ε_ V V ▷ Z ≫ (λ_ Z).hom = j ≫ unbend V g := by
  simp [unbend_def]

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Semiring k] [Linear k C]
  [MonoidalLinear k C]

theorem unbend_add {X Z : C} (g g' : X ⟶ V ⊗ Z) : unbend V (g + g') = unbend V g + unbend V g' := by
  simp [unbend_def]

theorem unbend_smul {X Z : C} (c : k) (g : X ⟶ V ⊗ Z) : unbend V (c • g) = c • unbend V g := by
  simp [unbend_def]

theorem unbend_zero {X Z : C} : unbend V (0 : X ⟶ V ⊗ Z) = 0 := by
  simp [unbend_def]

end Linear

end Bend

section Fusion

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The scalar by which an endomorphism acts, when it is a scalar multiple of the identity. -/
noncomputable def scal {X : C} (f : X ⟶ X) : ℂ :=
  Classical.epsilon fun c : ℂ => f = c • 𝟙 X

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem scal_spec {X : C} {f : X ⟶ X} (h : ∃ c : ℂ, f = c • 𝟙 X) : f = scal f • 𝟙 X :=
  Classical.epsilon_spec h

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem smul_id_inj {X : C} (hX : 𝟙 X ≠ 0) {c c' : ℂ} (h : c • 𝟙 X = c' • 𝟙 X) : c = c' := by
  by_contra hne
  apply hX
  have h2 : (c - c') • 𝟙 X = 0 := by rw [sub_smul, h, sub_self]
  have h3 := congrArg (fun f => (c - c')⁻¹ • f) h2
  simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hne)] using h3

/-- The vertices `z` and `a` of the line graph with vertices `1, …, r - 1` are neighbours. -/
def Valid (r z a : ℕ) : Prop :=
  0 < z ∧ z < r ∧ 0 < a ∧ a < r ∧ (a + 1 = z ∨ z + 1 = a)

theorem Valid.symm {r z a : ℕ} (h : Valid r z a) : Valid r a z :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩

variable (r : ℕ) (W : ℕ → C)

/-- The objects `W 1, …, W (r - 1)` are not zero, their endomorphisms are scalars and there are
no nonzero morphisms between two different ones whose indices have the same parity. This is
what a folded family satisfies, in which `W ℓ` and `W (r - ℓ)` are isomorphic for an odd `r`. -/
structure IsParitySimpleFamily : Prop where
  end_eq : ∀ ℓ, 0 < ℓ → ℓ < r → ∀ f : W ℓ ⟶ W ℓ, ∃ c : ℂ, f = c • 𝟙 (W ℓ)
  id_ne_zero : ∀ ℓ, 0 < ℓ → ℓ < r → 𝟙 (W ℓ) ≠ 0
  hom_eq_zero : ∀ ℓ ℓ', 0 < ℓ → ℓ < r → 0 < ℓ' → ℓ' < r → ℓ ≠ ℓ' → ℓ % 2 = ℓ' % 2 →
    ∀ f : W ℓ ⟶ W ℓ', f = 0

/-- The objects `W 1, …, W (r - 1)` are not zero, their endomorphisms are scalars and there are
no nonzero morphisms between two different ones. -/
structure IsSimpleFamily : Prop where
  end_eq : ∀ ℓ, 0 < ℓ → ℓ < r → ∀ f : W ℓ ⟶ W ℓ, ∃ c : ℂ, f = c • 𝟙 (W ℓ)
  id_ne_zero : ∀ ℓ, 0 < ℓ → ℓ < r → 𝟙 (W ℓ) ≠ 0
  hom_eq_zero : ∀ ℓ ℓ', 0 < ℓ → ℓ < r → 0 < ℓ' → ℓ' < r → ℓ ≠ ℓ' → ∀ f : W ℓ ⟶ W ℓ', f = 0

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
variable {r W} in
/-- A family without morphisms between different members is one without morphisms between
different members of equal parity. -/
theorem IsSimpleFamily.parity (S : IsSimpleFamily r W) : IsParitySimpleFamily r W :=
  ⟨S.end_eq, S.id_ne_zero, fun ℓ ℓ' h1 h2 h3 h4 h5 _ => S.hom_eq_zero ℓ ℓ' h1 h2 h3 h4 h5⟩

variable (V : C)

/-- Fusion data of Temperley–Lieb type: inclusions `W a ⟶ V ⊗ W z` and projections
`V ⊗ W z ⟶ W a` that decompose `V ⊗ W z` into `W (z - 1)` and `W (z + 1)`, for the vertices
`1, …, r - 1` of the line graph; the inclusions vanish for pairs that are not neighbours. -/
structure FusionData where
  inc : ∀ z a : ℕ, W a ⟶ V ⊗ W z
  prj : ∀ z a : ℕ, V ⊗ W z ⟶ W a
  inc_prj : ∀ z a, Valid r z a → inc z a ≫ prj z a = 𝟙 (W a)
  inc_eq_zero : ∀ z a, ¬ Valid r z a → inc z a = 0
  decomp : ∀ z, 0 < z → z < r →
    prj z (z - 1) ≫ inc z (z - 1) + prj z (z + 1) ≫ inc z (z + 1) = 𝟙 (V ⊗ W z)

variable {r W V}

namespace FusionData

variable (D : FusionData r W V) (S : IsParitySimpleFamily r W)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
theorem comp_prj_comp_inc_eq_zero {z t a : ℕ} (ht0 : 0 < t) (htr : t < r) (hat : a ≠ t)
    (hpar : (t + z) % 2 = 1) (f : W t ⟶ V ⊗ W z) : (f ≫ D.prj z a) ≫ D.inc z a = 0 := by
  by_cases ha : Valid r z a
  · rw [S.hom_eq_zero t a ht0 htr ha.2.2.1 ha.2.2.2.1 (Ne.symm hat)
      (by rcases ha.2.2.2.2 with h | h <;> omega) (f ≫ D.prj z a), Limits.zero_comp]
  · rw [D.inc_eq_zero z a ha, Limits.comp_zero]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
/-- A morphism `W t ⟶ V ⊗ W z` factors through the inclusion, when `t` and `z` have different
parities. -/
theorem hom_eq {z t : ℕ} (hz0 : 0 < z) (hzr : z < r) (ht0 : 0 < t) (htr : t < r)
    (hpar : (t + z) % 2 = 1) (f : W t ⟶ V ⊗ W z) : f = (f ≫ D.prj z t) ≫ D.inc z t := by
  have key : f = (f ≫ D.prj z (z - 1)) ≫ D.inc z (z - 1) +
      (f ≫ D.prj z (z + 1)) ≫ D.inc z (z + 1) := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, D.decomp z hz0 hzr,
      Category.comp_id]
  by_cases h1 : z - 1 = t
  · rw [D.comp_prj_comp_inc_eq_zero S ht0 htr (by omega : z + 1 ≠ t) hpar f, add_zero] at key
    rw [h1] at key
    exact key
  · by_cases h2 : z + 1 = t
    · rw [D.comp_prj_comp_inc_eq_zero S ht0 htr h1 hpar f, zero_add] at key
      rw [h2] at key
      exact key
    · rw [D.comp_prj_comp_inc_eq_zero S ht0 htr h1 hpar f,
        D.comp_prj_comp_inc_eq_zero S ht0 htr h2 hpar f, add_zero] at key
      rw [D.inc_eq_zero z t (fun h => by rcases h.2.2.2.2 with h | h <;> omega),
        Limits.comp_zero]
      exact key

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
theorem hom_eq_smul {z t : ℕ} (hz0 : 0 < z) (hzr : z < r) (ht0 : 0 < t) (htr : t < r)
    (hpar : (t + z) % 2 = 1) (f : W t ⟶ V ⊗ W z) : f = scal (f ≫ D.prj z t) • D.inc z t := by
  conv_lhs => rw [D.hom_eq S hz0 hzr ht0 htr hpar f]
  conv_lhs => rw [scal_spec (S.end_eq t ht0 htr (f ≫ D.prj z t))]
  rw [Linear.smul_comp, Category.id_comp]

variable [ExactPairing V V]

/-- The coefficient of the cup along `W a`. -/
noncomputable def x (z a : ℕ) : ℂ :=
  scal (bend V (D.prj z a) ≫ D.prj a z)

/-- The scalar of the cap of two inclusions. -/
noncomputable def κ (z a : ℕ) : ℂ :=
  scal (D.inc a z ≫ unbend V (D.inc z a))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
theorem bend_prj {z a : ℕ} (hz0 : 0 < z) (hzr : z < r) (ha0 : 0 < a) (har : a < r)
    (hpar : (z + a) % 2 = 1) : bend V (D.prj z a) = D.x z a • D.inc a z :=
  D.hom_eq_smul S ha0 har hz0 hzr hpar _

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
theorem inc_comp_unbend {z : ℕ} (hz0 : 0 < z) (hzr : z < r) (a : ℕ) :
    D.inc a z ≫ unbend V (D.inc z a) = D.κ z a • 𝟙 (W z) :=
  scal_spec (S.end_eq z hz0 hzr _)

omit [MonoidalLinear ℂ C] in
include S in
theorem inc_comp_unbend_eq_zero {z t : ℕ} (hz0 : 0 < z) (hzr : z < r) (ht0 : 0 < t)
    (htr : t < r) (h : t ≠ z) (a : ℕ) : D.inc a t ≫ unbend V (D.inc z a) = 0 := by
  by_cases h1 : Valid r a t
  · by_cases h2 : Valid r z a
    · exact S.hom_eq_zero t z ht0 htr hz0 hzr h
        (by rcases h1.2.2.2.2 with h3 | h3 <;> rcases h2.2.2.2.2 with h4 | h4 <;> omega) _
    · rw [D.inc_eq_zero z a h2, unbend_zero, Limits.comp_zero]
  · rw [D.inc_eq_zero a t h1, Limits.zero_comp]

omit [MonoidalLinear ℂ C] in
include S in
theorem κ_eq_zero {z a : ℕ} (hz0 : 0 < z) (hzr : z < r) (h : ¬ Valid r z a) : D.κ z a = 0 := by
  have h1 := D.inc_comp_unbend S hz0 hzr a
  rw [D.inc_eq_zero z a h, unbend_zero, Limits.comp_zero] at h1
  have h2 : (0 : ℂ) • 𝟙 (W z) = D.κ z a • 𝟙 (W z) := by rw [zero_smul]; exact h1
  exact (smul_id_inj (S.id_ne_zero z hz0 hzr) h2).symm

include S in
/-- The zigzag identity: `x z a * κ a z = 1` for neighbours. -/
theorem x_mul_κ {z a : ℕ} (h : Valid r z a) : D.x z a * D.κ a z = 1 := by
  have ⟨hz0, hzr, ha0, har, _⟩ := h
  have h1 : D.inc z a ≫ unbend V (D.inc a z) = D.κ a z • 𝟙 (W a) :=
    D.inc_comp_unbend S ha0 har z
  have h2 : D.inc z a ≫ unbend V (D.x z a • D.inc a z) = 𝟙 (W a) := by
    rw [← D.bend_prj S hz0 hzr ha0 har (by rcases h.2.2.2.2 with h' | h' <;> omega),
      unbend_bend, D.inc_prj z a h]
  rw [unbend_smul, Linear.comp_smul, h1, smul_smul] at h2
  have h3 : (D.x z a * D.κ a z) • 𝟙 (W a) = (1 : ℂ) • 𝟙 (W a) := by rw [h2, one_smul]
  exact smul_id_inj (S.id_ne_zero a ha0 har) h3

omit [MonoidalLinear ℂ C] in
include S in
/-- The cup on `W z` in terms of the two-step inclusions. -/
theorem cup_eq {z : ℕ} (hz0 : 0 < z) (hzr : z < r) :
    bend V (𝟙 (V ⊗ W z)) = D.x z (z - 1) • (D.inc (z - 1) z ≫ V ◁ D.inc z (z - 1)) +
      D.x z (z + 1) • (D.inc (z + 1) z ≫ V ◁ D.inc z (z + 1)) := by
  have h : ∀ a, (z + a) % 2 = 1 → bend V (D.prj z a) ≫ V ◁ D.inc z a =
      D.x z a • (D.inc a z ≫ V ◁ D.inc z a) := by
    intro a hpar
    by_cases ha : 0 < a ∧ a < r
    · rw [D.bend_prj S hz0 hzr ha.1 ha.2 hpar, Linear.smul_comp]
    · rw [D.inc_eq_zero z a (fun h => ha ⟨h.2.2.1, h.2.2.2.1⟩)]
      simp
  rw [← h (z - 1) (by omega), ← h (z + 1) (by omega), bend_eq V (D.prj z (z - 1)),
    bend_eq V (D.prj z (z + 1)), Category.assoc,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add, D.decomp z hz0 hzr,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

include S in
/-- The loop identity: the diagonal coefficients at a vertex add up to the loop value. -/
theorem x_mul_κ_add {δ : ℂ} (hloop : η_ V V ≫ ε_ V V = δ • 𝟙 (𝟙_ C)) {z : ℕ} (hz0 : 0 < z)
    (hzr : z < r) : D.x z (z - 1) * D.κ z (z - 1) + D.x z (z + 1) * D.κ z (z + 1) = δ := by
  have h1 := congrArg (fun f => f ≫ (α_ V V (W z)).inv ≫ ε_ V V ▷ W z ≫ (λ_ (W z)).hom)
    (D.cup_eq S hz0 hzr)
  rw [bend_id_contract, hloop, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
    comp_whiskerLeft_contract, comp_whiskerLeft_contract, D.inc_comp_unbend S hz0 hzr,
    D.inc_comp_unbend S hz0 hzr, smul_smul, smul_smul, ← add_smul] at h1
  have h2 : (λ_ (W z)).inv ≫ (δ • 𝟙 (𝟙_ C)) ▷ W z ≫ (λ_ (W z)).hom = δ • 𝟙 (W z) := by simp
  rw [h2] at h1
  exact (smul_id_inj (S.id_ne_zero z hz0 hzr) h1).symm

include S in
/-- The diagonal coefficient towards the upper neighbour is the ratio of the weights. -/
theorem x_mul_κ_succ {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C)) :
    ∀ z, 0 < z → z < r → D.x z (z + 1) * D.κ z (z + 1) =
      σ * ((JonesRep.weight r (z + 1) / JonesRep.weight r z : ℝ) : ℂ) := by
  intro z
  induction z with
  | zero => intro h; omega
  | succ z ih =>
    intro _ hzr
    have h1 : D.x (z + 1) z * D.κ (z + 1) z +
        D.x (z + 1) (z + 1 + 1) * D.κ (z + 1) (z + 1 + 1) =
          σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) :=
      D.x_mul_κ_add S hloop (z := z + 1) (by omega) hzr
    have hw := JonesRep.weight_add r z
    have hz1 : JonesRep.weight r (z + 1) ≠ 0 := (JonesRep.weight_pos (by omega) hzr).ne'
    have hz1' : ((JonesRep.weight r (z + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz1
    have e3 : D.x (z + 1) z * D.κ (z + 1) z =
        σ * ((JonesRep.weight r z / JonesRep.weight r (z + 1) : ℝ) : ℂ) := by
      rcases Nat.eq_zero_or_pos z with rfl | hz
      · rw [D.κ_eq_zero S (by omega) hzr (a := 0) (fun h => by have := h.2.2.1; omega),
          mul_zero, JonesRep.weight_zero, zero_div, Complex.ofReal_zero, mul_zero]
      · have ih' := ih hz (by omega)
        have hv : Valid r (z + 1) z := ⟨by omega, hzr, hz, by omega, Or.inl rfl⟩
        have e1 := D.x_mul_κ S hv
        have e2 := D.x_mul_κ S hv.symm
        have hz0 : JonesRep.weight r z ≠ 0 := (JonesRep.weight_pos (by omega) (by omega)).ne'
        have hz0' : ((JonesRep.weight r z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0
        have h2 : (D.x (z + 1) z * D.κ (z + 1) z) * (D.x z (z + 1) * D.κ z (z + 1)) = 1 := by
          linear_combination (D.x (z + 1) z * D.κ z (z + 1)) * e2 + e1
        rw [ih'] at h2
        have h4 : D.x (z + 1) z * D.κ (z + 1) z *
            ((JonesRep.weight r (z + 1) : ℝ) : ℂ) = σ * ((JonesRep.weight r z : ℝ) : ℂ) := by
          push_cast at h2
          field_simp at h2
          linear_combination σ * h2 - D.x (z + 1) z * D.κ (z + 1) z *
            ((JonesRep.weight r (z + 1) : ℝ) : ℂ) * hσ
        push_cast
        field_simp
        linear_combination h4
    have h3 : D.x (z + 1) (z + 1 + 1) * D.κ (z + 1) (z + 1 + 1) =
        σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) - D.x (z + 1) z * D.κ (z + 1) z := by
      linear_combination h1
    rw [h3, e3]
    have hw' : JonesRep.weight r (z + 1 + 1) =
        2 * Real.cos (Real.pi / r) * JonesRep.weight r (z + 1) - JonesRep.weight r z := by
      linarith
    rw [hw']
    push_cast
    field_simp

include S in
/-- The diagonal coefficients are the ratios of the weights. -/
theorem x_mul_κ_self {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    {z a : ℕ} (h : Valid r z a) :
    D.x z a * D.κ z a = σ * ((JonesRep.weight r a / JonesRep.weight r z : ℝ) : ℂ) := by
  have ⟨hz0, hzr, ha0, har, h'⟩ := h
  rcases h' with rfl | rfl
  · -- `z = a + 1`
    have e := D.x_mul_κ_succ S hσ hloop a ha0 har
    have e1 := D.x_mul_κ S h
    have e2 := D.x_mul_κ S h.symm
    have hz0 : JonesRep.weight r a ≠ 0 := (JonesRep.weight_pos (by omega) har).ne'
    have hz0' : ((JonesRep.weight r a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz0
    have hz1 : JonesRep.weight r (a + 1) ≠ 0 := (JonesRep.weight_pos (by omega) hzr).ne'
    have hz1' : ((JonesRep.weight r (a + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz1
    have h2 : (D.x (a + 1) a * D.κ (a + 1) a) * (D.x a (a + 1) * D.κ a (a + 1)) = 1 := by
      linear_combination (D.x (a + 1) a * D.κ a (a + 1)) * e2 + e1
    rw [e] at h2
    have h4 : D.x (a + 1) a * D.κ (a + 1) a *
        ((JonesRep.weight r (a + 1) : ℝ) : ℂ) = σ * ((JonesRep.weight r a : ℝ) : ℂ) := by
      push_cast at h2
      field_simp at h2
      linear_combination σ * h2 - D.x (a + 1) a * D.κ (a + 1) a *
        ((JonesRep.weight r (a + 1) : ℝ) : ℂ) * hσ
    push_cast
    field_simp
    linear_combination h4
  · exact D.x_mul_κ_succ S hσ hloop z hz0 hzr

omit [MonoidalLinear ℂ C] in
include S in
/-- The cap-cup on the last two steps, when the walk returns. -/
theorem loc_comp_tl_self {z : ℕ} (hz0 : 0 < z) (hzr : z < r) (a : ℕ) :
    (D.inc a z ≫ V ◁ D.inc z a) ≫ onFirstTwo V (W z) (ε_ V V ≫ η_ V V) =
      D.κ z a • (D.x z (z - 1) • (D.inc (z - 1) z ≫ V ◁ D.inc z (z - 1)) +
        D.x z (z + 1) • (D.inc (z + 1) z ≫ V ◁ D.inc z (z + 1))) := by
  rw [comp_onFirstTwo, D.inc_comp_unbend S hz0 hzr, Linear.smul_comp, Category.id_comp,
    D.cup_eq S hz0 hzr]

omit [MonoidalLinear ℂ C] in
include S in
/-- The cap-cup on the last two steps vanishes when the walk does not return. -/
theorem loc_comp_tl_of_ne {z t : ℕ} (hz0 : 0 < z) (hzr : z < r) (ht0 : 0 < t) (htr : t < r)
    (h : t ≠ z) (a : ℕ) :
    (D.inc a t ≫ V ◁ D.inc z a) ≫ onFirstTwo V (W z) (ε_ V V ≫ η_ V V) = 0 := by
  rw [comp_onFirstTwo, D.inc_comp_unbend_eq_zero S hz0 hzr ht0 htr h, Limits.zero_comp]

omit [ExactPairing V V] in
/-- Rescaling the inclusions and the projections of fusion data. -/
noncomputable def rescale (c : ℕ → ℕ → ℂ) (hc : ∀ z a, c z a ≠ 0) : FusionData r W V where
  inc z a := c z a • D.inc z a
  prj z a := (c z a)⁻¹ • D.prj z a
  inc_prj z a h := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ (hc z a), one_smul,
      D.inc_prj z a h]
  inc_eq_zero z a h := by rw [D.inc_eq_zero z a h, smul_zero]
  decomp z hz0 hzr := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ (hc _ _), one_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ (hc _ _), one_smul,
      D.decomp z hz0 hzr]

/-- Fusion data are normalised, for the sign `σ`, when the cap-cup on the last two steps of the
fusion trees is given by `σ` times the amplitudes of the path model. -/
def IsNormalized (σ : ℂ) : Prop :=
  ∀ z a t : ℕ, (D.inc a t ≫ V ◁ D.inc z a) ≫ onFirstTwo V (W z) (ε_ V V ≫ η_ V V) =
    ∑ v : Fin r, (σ * ((JonesRep.kern r z v a t : ℝ) : ℂ)) • (D.inc v t ≫ V ◁ D.inc z v)

end FusionData

/-- A sum over the vertices of a function supported on the two neighbours of `z`. -/
theorem sum_fin_eq_add {M : Type*} [AddCommMonoid M] {r : ℕ} (G : ℕ → M) {z : ℕ} (hz0 : 0 < z)
    (h0 : ∀ v, v < r → v ≠ z - 1 → v ≠ z + 1 → G v = 0) (h1 : ¬ z - 1 < r → G (z - 1) = 0)
    (h2 : ¬ z + 1 < r → G (z + 1) = 0) :
    ∑ v : Fin r, G v = G (z - 1) + G (z + 1) := by
  rw [Fin.sum_univ_eq_sum_range G r]
  refine Finset.sum_eq_add (z - 1) (z + 1) (by omega) ?_ ?_ ?_
  · intro c hc hne
    exact h0 c (Finset.mem_range.1 hc) hne.1 hne.2
  · intro h
    exact h1 (fun h' => h (Finset.mem_range.2 h'))
  · intro h
    exact h2 (fun h' => h (Finset.mem_range.2 h'))

/-- `√(a / t) (b / t) = (√(b a) / t) √(b / t)` for positive reals. -/
theorem sqrt_div_mul_div {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (a / t) * (b / t) = Real.sqrt (b * a) / t * Real.sqrt (b / t) := by
  rw [Real.sqrt_div ha.le, Real.sqrt_div hb.le, Real.sqrt_mul hb.le,
    show Real.sqrt b * Real.sqrt a / t * (Real.sqrt b / Real.sqrt t) =
      Real.sqrt a * (Real.sqrt b * Real.sqrt b) / (t * Real.sqrt t) by ring,
    Real.mul_self_sqrt hb.le]
  have : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  field_simp

/-- The amplitude of the path model vanishes when the middle vertex is not a neighbour. -/
theorem kern_eq_zero_of_not_valid {r t a : ℕ} (ht0 : 0 < t) (htr : t < r) (b : ℕ)
    (h : ¬ Valid r t a) :
    JonesRep.kern r t b a t = 0 := by
  unfold JonesRep.kern
  split_ifs with hc
  · obtain ⟨-, -, ha0, hadj⟩ := hc
    have har : a = r := by
      by_contra hne
      apply h
      exact ⟨ht0, htr, Nat.pos_of_ne_zero ha0, by omega, hadj⟩
    rw [har, JonesRep.weight_self, mul_zero, Real.sqrt_zero, zero_div]
  · rfl

namespace FusionData

variable (D : FusionData r W V) (S : IsParitySimpleFamily r W) [ExactPairing V V]

include S in
theorem κ_ne_zero {z a : ℕ} (h : Valid r z a) : D.κ z a ≠ 0 := by
  intro h0
  have h1 := D.x_mul_κ S h.symm
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

open Classical in
/-- The rescaling of the inclusions that normalises fusion data, for the sign `σ`. -/
noncomputable def gauge (σ : ℂ) (z a : ℕ) : ℂ :=
  if Valid r z a ∧ a = z + 1 then
    σ ^ z * ((Real.sqrt (JonesRep.weight r a / JonesRep.weight r z) : ℝ) : ℂ) / D.κ z a
  else 1

include S in
theorem gauge_ne_zero {σ : ℂ} (hσ : σ * σ = 1) (z a : ℕ) : D.gauge σ z a ≠ 0 := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  unfold gauge
  split_ifs with h
  · have hpos : 0 < JonesRep.weight r a / JonesRep.weight r z :=
      div_pos (JonesRep.weight_pos h.1.2.2.1.ne' h.1.2.2.2.1)
        (JonesRep.weight_pos h.1.1.ne' h.1.2.1)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hσ0)
      (by exact_mod_cast (Real.sqrt_pos.2 hpos).ne')) (D.κ_ne_zero S h.1)
  · exact one_ne_zero

include S in
theorem gauge_mul {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    {z a : ℕ} (h : Valid r z a) :
    D.gauge σ a z * D.gauge σ z a * D.κ z a =
      σ ^ z * ((Real.sqrt (JonesRep.weight r a / JonesRep.weight r z) : ℝ) : ℂ) := by
  have ⟨hz0, hzr, ha0, har, h'⟩ := h
  have hwa : 0 < JonesRep.weight r a := JonesRep.weight_pos ha0.ne' har
  have hwz : 0 < JonesRep.weight r z := JonesRep.weight_pos hz0.ne' hzr
  rcases h' with rfl | rfl
  · have g1 : D.gauge σ a (a + 1) =
        σ ^ a * ((Real.sqrt (JonesRep.weight r (a + 1) / JonesRep.weight r a) : ℝ) : ℂ) /
          D.κ a (a + 1) := by
      unfold gauge
      rw [if_pos ⟨h.symm, rfl⟩]
    have g2 : D.gauge σ (a + 1) a = 1 := by
      unfold gauge
      rw [if_neg (fun hh => by have := hh.2; omega)]
    rw [g1, g2, mul_one]
    have e1 := D.x_mul_κ S h.symm
    have e2 := D.x_mul_κ_self S hσ hloop h.symm
    have hκ := D.κ_ne_zero S h.symm
    have hκ' := D.κ_ne_zero S h
    have hs : Real.sqrt (JonesRep.weight r a / JonesRep.weight r (a + 1)) =
        (Real.sqrt (JonesRep.weight r (a + 1) / JonesRep.weight r a))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    have hξ : Real.sqrt (JonesRep.weight r (a + 1) / JonesRep.weight r a) ≠ 0 :=
      (Real.sqrt_pos.2 (div_pos hwz hwa)).ne'
    have hsq : Real.sqrt (JonesRep.weight r (a + 1) / JonesRep.weight r a) ^ 2 =
        JonesRep.weight r (a + 1) / JonesRep.weight r a := Real.sq_sqrt (div_pos hwz hwa).le
    rw [hs]
    generalize Real.sqrt (JonesRep.weight r (a + 1) / JonesRep.weight r a) = ξ at hξ hsq ⊢
    rw [← hsq] at e2
    have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    have e3 : D.κ a (a + 1) = σ * (ξ : ℂ) ^ 2 * D.κ (a + 1) a := by
      have : D.κ a (a + 1) * (D.x a (a + 1) * D.κ (a + 1) a) =
          (D.x a (a + 1) * D.κ a (a + 1)) * D.κ (a + 1) a := by ring
      rw [e1, e2, mul_one] at this
      rw [this]
      push_cast
      ring
    have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσ
    rw [e3, pow_succ]
    push_cast
    field_simp
    linear_combination (-(σ ^ a)) * hσ
  · have g1 : D.gauge σ z (z + 1) =
        σ ^ z * ((Real.sqrt (JonesRep.weight r (z + 1) / JonesRep.weight r z) : ℝ) : ℂ) /
          D.κ z (z + 1) := by
      unfold gauge
      rw [if_pos ⟨h, rfl⟩]
    have g2 : D.gauge σ (z + 1) z = 1 := by
      unfold gauge
      rw [if_neg (fun hh => by have := hh.2; omega)]
    rw [g1, g2, one_mul, div_mul_cancel₀ _ (D.κ_ne_zero S h)]

include S in
/-- The rescaled fusion data are normalised. -/
theorem isNormalized_rescale {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C)) :
    (D.rescale (D.gauge σ) (D.gauge_ne_zero S hσ)).IsNormalized σ := by
  intro z a t
  change ((D.gauge σ a t • D.inc a t) ≫ V ◁ (D.gauge σ z a • D.inc z a)) ≫
      onFirstTwo V (W z) (ε_ V V ≫ η_ V V) =
    ∑ v : Fin r, (σ * ((JonesRep.kern r z v a t : ℝ) : ℂ)) •
      ((D.gauge σ v t • D.inc v t) ≫ V ◁ (D.gauge σ z v • D.inc z v))
  by_cases hz : 0 < z ∧ z < r
  swap
  · have h0 : ∀ b, D.inc z b = 0 := fun b => D.inc_eq_zero z b (fun h => hz ⟨h.1, h.2.1⟩)
    simp [h0]
  by_cases ht : 0 < t ∧ t < r
  swap
  · have h0 : ∀ b, D.inc b t = 0 :=
      fun b => D.inc_eq_zero b t (fun h => ht ⟨h.2.2.1, h.2.2.2.1⟩)
    simp [h0]
  have hL : ∀ b : ℕ, (D.gauge σ b t • D.inc b t) ≫ V ◁ (D.gauge σ z b • D.inc z b) =
      (D.gauge σ b t * D.gauge σ z b) • (D.inc b t ≫ V ◁ D.inc z b) := by
    intro b
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp only [hL]
  rw [Linear.smul_comp]
  by_cases htz : t = z
  swap
  · have hk : ∀ v : Fin r, JonesRep.kern r z v a t = 0 := fun v => by
      unfold JonesRep.kern
      rw [if_neg (fun h => htz h.1.symm)]
    simp only [hk, Complex.ofReal_zero, mul_zero, zero_smul, Finset.sum_const_zero]
    rw [D.loc_comp_tl_of_ne S hz.1 hz.2 ht.1 ht.2 htz, smul_zero]
  subst htz
  rw [D.loc_comp_tl_self S ht.1 ht.2]
  have hsum := sum_fin_eq_add (r := r) (z := t)
    (fun v => (σ * ((JonesRep.kern r t v a t : ℝ) : ℂ)) •
      ((D.gauge σ v t * D.gauge σ t v) • (D.inc v t ≫ V ◁ D.inc t v))) ht.1 ?_ ?_ ?_
  · rw [hsum, smul_add, smul_add]
    have term : ∀ b : ℕ, (b + 1 = t ∨ t + 1 = b) →
        (D.gauge σ a t * D.gauge σ t a) • D.κ t a • D.x t b • (D.inc b t ≫ V ◁ D.inc t b) =
          (σ * ((JonesRep.kern r t b a t : ℝ) : ℂ)) •
            ((D.gauge σ b t * D.gauge σ t b) • (D.inc b t ≫ V ◁ D.inc t b)) := by
      intro b hb
      by_cases hvb : Valid r t b
      swap
      · rw [D.inc_eq_zero t b hvb]
        simp
      by_cases hva : Valid r t a
      swap
      · rw [D.κ_eq_zero S ht.1 ht.2 hva, kern_eq_zero_of_not_valid ht.1 ht.2 b hva]
        simp
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      have hA := D.gauge_mul S hσ hloop hva
      have hB := D.gauge_mul S hσ hloop hvb
      have hX := D.x_mul_κ_self S hσ hloop hvb
      have hκb := D.κ_ne_zero S hvb
      have hwa : 0 < JonesRep.weight r a := JonesRep.weight_pos hva.2.2.1.ne' hva.2.2.2.1
      have hwb : 0 < JonesRep.weight r b := JonesRep.weight_pos hvb.2.2.1.ne' hvb.2.2.2.1
      have hwt : 0 < JonesRep.weight r t := JonesRep.weight_pos ht.1.ne' ht.2
      have hk : JonesRep.kern r t b a t =
          Real.sqrt (JonesRep.weight r b * JonesRep.weight r a) / JonesRep.weight r t := by
        unfold JonesRep.kern
        rw [if_pos ⟨rfl, ⟨hvb.2.2.1.ne', hvb.2.2.2.2⟩, ⟨hva.2.2.1.ne', hva.2.2.2.2⟩⟩]
      have hI := sqrt_div_mul_div hwa hwb hwt
      rw [← hk] at hI
      have hI' : ((Real.sqrt (JonesRep.weight r a / JonesRep.weight r t) : ℝ) : ℂ) *
          ((JonesRep.weight r b / JonesRep.weight r t : ℝ) : ℂ) =
          ((JonesRep.kern r t b a t : ℝ) : ℂ) *
            ((Real.sqrt (JonesRep.weight r b / JonesRep.weight r t) : ℝ) : ℂ) := by
        exact_mod_cast hI
      apply mul_right_cancel₀ hκb
      linear_combination (D.x t b * D.κ t b) * hA +
        σ ^ t * ((Real.sqrt (JonesRep.weight r a / JonesRep.weight r t) : ℝ) : ℂ) * hX -
        σ * ((JonesRep.kern r t b a t : ℝ) : ℂ) * hB + σ ^ t * σ * hI'
    rw [term (t - 1) (Or.inl (by omega)), term (t + 1) (Or.inr rfl)]
  · intro v _ h1 h2
    have hk : JonesRep.kern r t v a t = 0 := by
      unfold JonesRep.kern
      rw [if_neg]
      rintro ⟨-, ⟨-, h3⟩, -⟩
      omega
    rw [hk, Complex.ofReal_zero, mul_zero, zero_smul]
  · intro h
    omega
  · intro h
    rw [D.inc_eq_zero t (t + 1) (fun hv => h hv.2.2.2.1)]
    simp

end FusionData

section Tree

variable (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C)

/-- The fusion tree of a sequence of vertices `q 0, …, q (n - 1)` with last vertex `t`: a
morphism from `W t` to `V^{⊗n}`. -/
def tree : (n : ℕ) → (ℕ → ℕ) → (t : ℕ) → (W t ⟶ tensorPow V n)
  | 0, _, t => start t
  | n + 1, q, t => D.inc (q n) t ≫ V ◁ tree n q (q n)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem tree_succ (n : ℕ) (q : ℕ → ℕ) (t : ℕ) :
    tree D start (n + 1) q t = D.inc (q n) t ≫ V ◁ tree D start n q (q n) := rfl

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusion tree depends only on the first `n` vertices of the sequence. -/
theorem tree_congr : ∀ (n : ℕ) {q q' : ℕ → ℕ} (t : ℕ), (∀ j, j < n → q j = q' j) →
    tree D start n q t = tree D start n q' t
  | 0, _, _, _, _ => rfl
  | n + 1, q, q', t, h => by
    rw [tree_succ, tree_succ, h n (Nat.lt_succ_self n),
      tree_congr n (q' n) fun j hj => h j (Nat.lt_succ_of_lt hj)]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusion tree of a sequence changed before the last vertex. -/
theorem tree_update_of_ne (n : ℕ) (q : ℕ → ℕ) (t : ℕ) {m : ℕ} (hm : n ≠ m) (v : ℕ) :
    tree D start (n + 1) (Function.update q m v) t =
      D.inc (q n) t ≫ V ◁ tree D start n (Function.update q m v) (q n) := by
  rw [tree_succ, Function.update_of_ne hm]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The fusion tree of a sequence changed at the last vertex. -/
theorem tree_update_last (k : ℕ) (q : ℕ → ℕ) (t : ℕ) (v : ℕ) :
    tree D start (k + 1 + 1) (Function.update q (k + 1) v) t =
      D.inc v t ≫ V ◁ (D.inc (q k) v ≫ V ◁ tree D start k q (q k)) := by
  rw [tree_succ, Function.update_self,
    tree_congr D start (k + 1) (q' := q) v fun j hj => Function.update_of_ne (by omega) _ _]
  rfl

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A morphism applied to the first two factors is natural in the others. -/
theorem whiskerLeft_comp_onFirstTwo (X : C) {Y Y' : C} (f : X ⊗ X ⟶ X ⊗ X) (g : Y ⟶ Y') :
    X ◁ X ◁ g ≫ onFirstTwo X Y' f = onFirstTwo X Y f ≫ X ◁ X ◁ g := by
  simp only [onFirstTwo, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem comp_whiskerLeft_comp {X A Y Y' : C} (j : X ⟶ V ⊗ A) (f : A ⟶ Y) (h : Y ⟶ Y') :
    (j ≫ V ◁ f) ≫ V ◁ h = j ≫ V ◁ (f ≫ h) := by
  simp

variable [ExactPairing V V]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The cap-cup on the last two steps of a fusion tree of normalised fusion data. -/
theorem comp_onFirstTwo_of_isNormalized {D : FusionData r W V} {σ : ℂ}
    (hN : D.IsNormalized σ) (z a t : ℕ) {Y : C} (g : W z ⟶ Y) :
    (D.inc a t ≫ V ◁ (D.inc z a ≫ V ◁ g)) ≫ onFirstTwo V Y (ε_ V V ≫ η_ V V) =
      ∑ v : Fin r, (σ * ((JonesRep.kern r z v a t : ℝ) : ℂ)) •
        (D.inc v t ≫ V ◁ (D.inc z v ≫ V ◁ g)) := by
  have h := hN z a t
  have h1 : (D.inc a t ≫ V ◁ (D.inc z a ≫ V ◁ g)) ≫ onFirstTwo V Y (ε_ V V ≫ η_ V V) =
      ((D.inc a t ≫ V ◁ D.inc z a) ≫ onFirstTwo V (W z) (ε_ V V ≫ η_ V V)) ≫
        V ◁ V ◁ g := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_comp_onFirstTwo]
  rw [h1, h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Linear.smul_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The Temperley–Lieb generators act on the fusion trees of normalised fusion data by the
amplitudes of the path model: the generator at the position `i`, counted from the last step,
changes the vertex `k + 1` of the sequence, where `k + 1 + i = n`. -/
theorem tree_comp_tl {σ : ℂ} (hN : D.IsNormalized σ) :
    ∀ (n : ℕ) (i : Fin n) (k : ℕ), k + 1 + i = n →
    ∀ (q : ℕ → ℕ) (t : ℕ), q (n + 1) = t →
      tree D start (n + 1) q t ≫ tl V n i =
        ∑ v : Fin r, (σ * ((JonesRep.kern r (q k) v (q (k + 1)) (q (k + 2)) : ℝ) : ℂ)) •
          tree D start (n + 1) (Function.update q (k + 1) v) t
  | 0, i, _, _, _, _, _ => i.elim0
  | n + 1, i, k, hk, q, t, hq => by
    induction i using Fin.cases with
    | zero =>
      obtain rfl : k = n := by simpa using hk
      subst hq
      refine (comp_onFirstTwo_of_isNormalized hN (q k) (q (k + 1)) (q (k + 1 + 1))
        (tree D start k q (q k))).trans (Finset.sum_congr rfl fun v _ => ?_)
      rw [tree_update_last]
      rfl
    | succ j =>
      have hk' : k + 1 + (j : ℕ) = n := by
        have : ((j.succ : Fin (n + 1)) : ℕ) = j + 1 := rfl
        omega
      refine (comp_whiskerLeft_comp (D.inc (q (n + 1)) t)
        (tree D start (n + 1) q (q (n + 1))) (tl V n j)).trans ?_
      rw [tree_comp_tl hN n j k hk' q (q (n + 1)) rfl, whiskerLeft_sum,
        Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        tree_update_of_ne D start (n + 1) q t (by omega : n + 1 ≠ k + 1)]
      rfl

end Tree

section Paths

open JonesRep

variable (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C)

/-- The fusion tree of a walk. -/
def vec {n ℓ : ℕ} (P : Path r n ℓ) : W ℓ ⟶ tensorPow V n :=
  tree D start n P.vertex ℓ

/-- The sequence of vertices, as natural numbers, of a sequence of `n + 1` vertices. -/
def seq {n : ℕ} (x : Fin (n + 1) → Fin r) : ℕ → ℕ :=
  fun j => if h : j < n + 1 then (x ⟨j, h⟩ : ℕ) else 0

omit [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] in
theorem seq_update {n : ℕ} (x : Fin (n + 1) → Fin r) {m : ℕ} (hm : m < n + 1) (v : Fin r) :
    seq (Function.update x ⟨m, hm⟩ v) = Function.update (seq x) m (v : ℕ) := by
  funext j
  unfold seq
  by_cases hj : j < n + 1
  · rw [dif_pos hj]
    by_cases hjm : j = m
    · subst hjm
      simp
    · rw [Function.update_of_ne hjm, dif_pos hj,
        Function.update_of_ne (by simpa [Fin.ext_iff] using hjm)]
  · rw [dif_neg hj, Function.update_of_ne (by omega), dif_neg hj]

variable [ExactPairing V V]

/-- The Temperley–Lieb generators act on the fusion trees of the walks by the matrices of the
path model. -/
theorem vec_comp_tl {σ : ℂ} (hN : D.IsNormalized σ) {n ℓ : ℕ} (P : Path r (n + 1) ℓ)
    (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) :
    vec D start P ≫ tl V n i = σ • ∑ Q : Path r (n + 1) ℓ,
      ((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩ Q P : ℝ) : ℂ) • vec D start Q := by
  have hk2 : k + 2 ≤ n + 1 := by omega
  rw [vec, tree_comp_tl D start hN n i k hk P.vertex ℓ P.vertex_last]
  simp only [mul_smul]
  rw [← Finset.smul_sum]
  congr 1
  have hF : ∀ x : Fin (n + 2) → Fin r, ¬ IsPath r (n + 1) ℓ x →
      bigTL r (n + 1) k hk2 x P.1 = 0 := by
    intro x hx
    rw [bigTL_symm]
    exact bigTL_isBlock k hk2 ℓ P.1 x P.2 hx
  have h1 : ∑ Q : Path r (n + 1) ℓ,
      ((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩ Q P : ℝ) : ℂ) • vec D start Q =
      ∑ x : Fin (n + 2) → Fin r, ((bigTL r (n + 1) k hk2 x P.1 : ℝ) : ℂ) •
        tree D start (n + 1) (seq x) ℓ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (IsPath r (n + 1) ℓ)
      (fun x => ((bigTL r (n + 1) k hk2 x P.1 : ℝ) : ℂ) • tree D start (n + 1) (seq x) ℓ)]
    have h0 : ∑ x : {x // ¬ IsPath r (n + 1) ℓ x},
        ((bigTL r (n + 1) k hk2 x.1 P.1 : ℝ) : ℂ) • tree D start (n + 1) (seq x.1) ℓ = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hF x.1 x.2, Complex.ofReal_zero, zero_smul]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [tl_apply_eq]
    rfl
  rw [h1, sum_eq_sum_update P.1 ⟨k + 1, by omega⟩]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [bigTL, siteOp_update, seq_update]
    unfold amp
    rw [← P.vertex_eq, ← P.vertex_eq, ← P.vertex_eq]
    rfl
  · intro x hx
    unfold bigTL siteOp
    rw [if_neg hx, Complex.ofReal_zero, zero_smul]

/-- The linear map from the functions on the walks to the morphism space that sends the basis
vector of a walk to its fusion tree. -/
noncomputable def pathMap (n ℓ : ℕ) : (Path r n ℓ → ℂ) →ₗ[ℂ] (W ℓ ⟶ tensorPow V n) :=
  Fintype.linearCombination ℂ (fun P : Path r n ℓ => vec D start P)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
omit [ExactPairing V V] in
theorem pathMap_apply {n ℓ : ℕ} (v : Path r n ℓ → ℂ) :
    pathMap D start n ℓ v = ∑ P, v P • vec D start P :=
  Fintype.linearCombination_apply ℂ _ v

/-- The linear map of the walks intertwines the matrices of the path model with the
Temperley–Lieb generators. -/
theorem pathMap_comp_tl {σ : ℂ} (hN : D.IsNormalized σ) {n ℓ : ℕ} (i : Fin n) (k : ℕ)
    (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ) :
    pathMap D start (n + 1) ℓ v ≫ tl V n i =
      σ • pathMap D start (n + 1) ℓ
        (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v) := by
  rw [pathMap_apply, pathMap_apply, Preadditive.sum_comp]
  simp_rw [Linear.smul_comp, vec_comp_tl D start hN _ i k hk, smul_comm _ σ]
  rw [← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.map_apply, mul_comm]

end Paths

section Bijective

open JonesRep

variable (D : FusionData r W V) (start : ∀ t, W t ⟶ 𝟙_ C) (S : IsParitySimpleFamily r W)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem vec_symm_inl {n ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) (Q : Path r n (ℓ - 1)) :
    vec D start ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inl Q)) =
      D.inc (ℓ - 1) ℓ ≫ V ◁ vec D start Q := by
  unfold vec
  rw [tree_succ, vertex_pathSuccEquiv_symm_inl h0 hr Q]
  congr 2
  exact tree_congr D start n (ℓ - 1) fun j hj => vertex_snoc Q ⟨ℓ, hr⟩ _ (by omega)

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
theorem vec_symm_inr {n ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) (Q : Path r n (ℓ + 1)) :
    vec D start ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inr Q)) =
      D.inc (ℓ + 1) ℓ ≫ V ◁ vec D start Q := by
  unfold vec
  rw [tree_succ, vertex_pathSuccEquiv_symm_inr h0 hr Q]
  congr 2
  exact tree_congr D start n (ℓ + 1) fun j hj => vertex_snoc Q ⟨ℓ, hr⟩ _ (by omega)

/-- The linear map of the walks with one more step, in the decomposition of the walks by their
last step. -/
theorem pathMap_succ {n ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) (v : Path r (n + 1) ℓ → ℂ) :
    pathMap D start (n + 1) ℓ v =
      D.inc (ℓ - 1) ℓ ≫ V ◁ pathMap D start n (ℓ - 1)
          (fun Q => v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inl Q))) +
        D.inc (ℓ + 1) ℓ ≫ V ◁ pathMap D start n (ℓ + 1)
          (fun Q => v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inr Q))) := by
  rw [pathMap_apply, ← Equiv.sum_comp (pathSuccEquiv r n ℓ h0 hr).symm, Fintype.sum_sum_type]
  congr 1
  · rw [pathMap_apply, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, vec_symm_inl]
    rfl
  · rw [pathMap_apply, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, vec_symm_inr]
    rfl

variable [ExactPairing V V]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
include S in
/-- Lowering a strand picks out the component of a morphism along an inclusion. -/
theorem FusionData.inc_comp_unbend_comp {ℓ a : ℕ} (ha0 : 0 < a) (har : a < r) {Y : C}
    (g : W a ⟶ Y) : D.inc ℓ a ≫ unbend V (D.inc a ℓ ≫ V ◁ g) = D.κ a ℓ • g := by
  rw [unbend_comp_whiskerLeft, ← Category.assoc, D.inc_comp_unbend S ha0 har ℓ,
    Linear.smul_comp, Category.id_comp]

omit [MonoidalLinear ℂ C] in
include S in
theorem FusionData.inc_comp_unbend_comp_eq_zero {ℓ a a' : ℕ} (ha0 : 0 < a) (har : a < r)
    (h : a ≠ a') {Y : C} (g : W a' ⟶ Y) : D.inc ℓ a ≫ unbend V (D.inc a' ℓ ≫ V ◁ g) = 0 := by
  by_cases ha' : 0 < a' ∧ a' < r
  · rw [unbend_comp_whiskerLeft, ← Category.assoc,
      D.inc_comp_unbend_eq_zero S ha'.1 ha'.2 ha0 har h ℓ, Limits.zero_comp]
  · rw [D.inc_eq_zero a' ℓ (fun hv => ha' ⟨hv.1, hv.2.1⟩), Limits.zero_comp, unbend_zero,
      Limits.comp_zero]

include S in
/-- Every morphism `W ℓ ⟶ V ⊗ Y` is a combination of the two inclusions followed by morphisms
from the neighbours of `ℓ`. -/
theorem FusionData.eq_inc_comp_add {ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) {Y : C}
    (f : W ℓ ⟶ V ⊗ Y) :
    f = D.inc (ℓ - 1) ℓ ≫ V ◁ (D.x ℓ (ℓ - 1) • (D.inc ℓ (ℓ - 1) ≫ unbend V f)) +
      D.inc (ℓ + 1) ℓ ≫ V ◁ (D.x ℓ (ℓ + 1) • (D.inc ℓ (ℓ + 1) ≫ unbend V f)) := by
  conv_lhs => rw [← bend_unbend V f, bend_eq, D.cup_eq S h0 hr]
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

include S in
/-- The fusion trees of the walks of `n` steps ending at `ℓ` form a basis of the morphism space,
provided there are no nonzero morphisms to `W 1` from the other members of the family whose
index has the parity of `ℓ + n`. -/
theorem pathMap_bijective_of_hom_eq_zero
    (hstart : ∃ s : 𝟙_ C ⟶ W 1, start 1 ≫ s = 𝟙 (W 1) ∧ s ≫ start 1 = 𝟙 (𝟙_ C)) :
    ∀ (n ℓ : ℕ), 0 < ℓ → ℓ < r →
      (∀ ℓ', 0 < ℓ' → ℓ' < r → ℓ' ≠ 1 → ℓ' % 2 = (ℓ + n) % 2 → ∀ f : W ℓ' ⟶ W 1, f = 0) →
      Function.Bijective (pathMap D start n ℓ)
  | 0, ℓ, h0, hr, hbase => by
    obtain ⟨s, hs1, hs2⟩ := hstart
    have hv : ∀ v : Path r 0 ℓ → ℂ, pathMap D start 0 ℓ v = (∑ P, v P) • start ℓ := by
      intro v
      rw [pathMap_apply, Finset.sum_smul]
      rfl
    by_cases hℓ : ℓ = 1
    · subst hℓ
      have hcard := card_path_zero r 1
      rw [if_pos ⟨rfl, hr⟩, Fintype.card_eq_one_iff] at hcard
      obtain ⟨P₀, hP₀⟩ := hcard
      have hsum : ∀ v : Path r 0 1 → ℂ, ∑ P, v P = v P₀ := fun v =>
        Fintype.sum_eq_single P₀ fun P hP => absurd (hP₀ P) hP
      have hne : start 1 ≠ 0 := by
        intro h
        rw [h, Limits.zero_comp] at hs1
        exact S.id_ne_zero 1 h0 hr hs1.symm
      constructor
      · rw [injective_iff_map_eq_zero]
        intro v hv0
        rw [hv, hsum] at hv0
        funext P
        rw [hP₀ P]
        exact (smul_eq_zero.1 hv0).resolve_right hne
      · intro f
        obtain ⟨c, hc⟩ := S.end_eq 1 h0 hr (f ≫ s)
        refine ⟨fun _ => c, ?_⟩
        rw [hv, hsum]
        have : f = (f ≫ s) ≫ start 1 :=
          ((Category.assoc f s (start 1)).trans
            ((congrArg (f ≫ ·) hs2).trans (Category.comp_id f))).symm
        rw [this, hc, Linear.smul_comp, Category.id_comp]
    · have hempty : IsEmpty (Path r 0 ℓ) := by
        rw [← Fintype.card_eq_zero_iff, card_path_zero, if_neg (fun h => hℓ h.1)]
      constructor
      · intro v w _
        funext P
        exact hempty.elim P
      · intro f
        refine ⟨0, ?_⟩
        rw [map_zero]
        have : f = (f ≫ s) ≫ start 1 :=
          ((Category.assoc f s (start 1)).trans
            ((congrArg (f ≫ ·) hs2).trans (Category.comp_id f))).symm
        rw [this, hbase ℓ h0 hr hℓ rfl (f ≫ s), Limits.zero_comp]
        rfl
  | n + 1, ℓ, h0, hr, hbase => by
    have ih : ∀ ℓ', 0 < ℓ' → ℓ' < r → ℓ' % 2 = (ℓ + 1) % 2 →
        Function.Bijective (pathMap D start n ℓ') := fun ℓ' h0' hr' hp =>
      pathMap_bijective_of_hom_eq_zero hstart n ℓ' h0' hr'
        fun ℓ'' h0'' hr'' hne hp' => hbase ℓ'' h0'' hr'' hne (by omega)
    constructor
    · rw [injective_iff_map_eq_zero]
      intro v hv0
      rw [pathMap_succ D start h0 hr] at hv0
      set g₁ := pathMap D start n (ℓ - 1)
        (fun Q => v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inl Q))) with hg₁
      set g₂ := pathMap D start n (ℓ + 1)
        (fun Q => v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inr Q))) with hg₂
      have e1 : ∀ Q : Path r n (ℓ - 1),
          v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inl Q)) = 0 := by
        by_cases hℓ1 : 0 < ℓ - 1
        · have hr1 : ℓ - 1 < r := by omega
          have h1 : D.inc ℓ (ℓ - 1) ≫
              unbend V (D.inc (ℓ - 1) ℓ ≫ V ◁ g₁ + D.inc (ℓ + 1) ℓ ≫ V ◁ g₂) = 0 := by
            refine (congrArg (fun f : W ℓ ⟶ V ⊗ tensorPow V n =>
              D.inc ℓ (ℓ - 1) ≫ unbend V f) hv0).trans ?_
            show D.inc ℓ (ℓ - 1) ≫ unbend V (0 : W ℓ ⟶ V ⊗ tensorPow V n) = 0
            rw [unbend_zero, Limits.comp_zero]
          rw [unbend_add, Preadditive.comp_add] at h1
          rw [D.inc_comp_unbend_comp S hℓ1 hr1,
            D.inc_comp_unbend_comp_eq_zero S hℓ1 hr1 (by omega), add_zero] at h1
          have hκ := D.κ_ne_zero S (z := ℓ - 1) (a := ℓ) ⟨hℓ1, hr1, h0, hr, Or.inr (by omega)⟩
          have h2 : g₁ = 0 := (smul_eq_zero.1 h1).resolve_left hκ
          have h3 := (ih (ℓ - 1) hℓ1 hr1 (by omega)).1 (h2.trans (map_zero _).symm)
          intro Q
          exact congrFun h3 Q
        · intro Q
          have hempty : IsEmpty (Path r n (ℓ - 1)) := by
            rw [← Fintype.card_eq_zero_iff, show ℓ - 1 = 0 by omega, card_path_end_zero]
          exact hempty.elim Q
      have e2 : ∀ Q : Path r n (ℓ + 1),
          v ((pathSuccEquiv r n ℓ h0 hr).symm (Sum.inr Q)) = 0 := by
        by_cases hℓ1 : ℓ + 1 < r
        · have h1 : D.inc ℓ (ℓ + 1) ≫
              unbend V (D.inc (ℓ - 1) ℓ ≫ V ◁ g₁ + D.inc (ℓ + 1) ℓ ≫ V ◁ g₂) = 0 := by
            refine (congrArg (fun f : W ℓ ⟶ V ⊗ tensorPow V n =>
              D.inc ℓ (ℓ + 1) ≫ unbend V f) hv0).trans ?_
            show D.inc ℓ (ℓ + 1) ≫ unbend V (0 : W ℓ ⟶ V ⊗ tensorPow V n) = 0
            rw [unbend_zero, Limits.comp_zero]
          rw [unbend_add, Preadditive.comp_add] at h1
          rw [D.inc_comp_unbend_comp S (by omega) hℓ1,
            D.inc_comp_unbend_comp_eq_zero S (by omega) hℓ1 (by omega), zero_add] at h1
          have hκ := D.κ_ne_zero S (z := ℓ + 1) (a := ℓ)
            ⟨by omega, hℓ1, h0, hr, Or.inl rfl⟩
          have h2 : g₂ = 0 := (smul_eq_zero.1 h1).resolve_left hκ
          have h3 := (ih (ℓ + 1) (by omega) hℓ1 (by omega)).1 (h2.trans (map_zero _).symm)
          intro Q
          exact congrFun h3 Q
        · intro Q
          have hempty : IsEmpty (Path r n (ℓ + 1)) := by
            rw [← Fintype.card_eq_zero_iff]
            exact card_path_of_le n (by omega)
          exact hempty.elim Q
      funext P
      obtain ⟨x, rfl⟩ := (pathSuccEquiv r n ℓ h0 hr).symm.surjective P
      rcases x with Q | Q
      · exact e1 Q
      · exact e2 Q
    · intro f
      have hf := D.eq_inc_comp_add S h0 hr f
      have w1 : ∃ w : Path r n (ℓ - 1) → ℂ,
          D.inc (ℓ - 1) ℓ ≫ V ◁ (D.x ℓ (ℓ - 1) • (D.inc ℓ (ℓ - 1) ≫ unbend V f)) =
            D.inc (ℓ - 1) ℓ ≫ V ◁ pathMap D start n (ℓ - 1) w := by
        by_cases hℓ1 : 0 < ℓ - 1
        · obtain ⟨w, hw⟩ := (ih (ℓ - 1) hℓ1 (by omega) (by omega)).2
            (D.x ℓ (ℓ - 1) • (D.inc ℓ (ℓ - 1) ≫ unbend V f))
          exact ⟨w, by rw [hw]⟩
        · refine ⟨0, ?_⟩
          rw [D.inc_eq_zero (ℓ - 1) ℓ (fun hv => hℓ1 hv.1), Limits.zero_comp, Limits.zero_comp]
      have w2 : ∃ w : Path r n (ℓ + 1) → ℂ,
          D.inc (ℓ + 1) ℓ ≫ V ◁ (D.x ℓ (ℓ + 1) • (D.inc ℓ (ℓ + 1) ≫ unbend V f)) =
            D.inc (ℓ + 1) ℓ ≫ V ◁ pathMap D start n (ℓ + 1) w := by
        by_cases hℓ1 : ℓ + 1 < r
        · obtain ⟨w, hw⟩ := (ih (ℓ + 1) (by omega) hℓ1 (by omega)).2
            (D.x ℓ (ℓ + 1) • (D.inc ℓ (ℓ + 1) ≫ unbend V f))
          exact ⟨w, by rw [hw]⟩
        · refine ⟨0, ?_⟩
          rw [D.inc_eq_zero (ℓ + 1) ℓ (fun hv => hℓ1 hv.2.1), Limits.zero_comp,
            Limits.zero_comp]
      obtain ⟨w₁, hw₁⟩ := w1
      obtain ⟨w₂, hw₂⟩ := w2
      refine ⟨fun P => Sum.elim w₁ w₂ (pathSuccEquiv r n ℓ h0 hr P), ?_⟩
      rw [pathMap_succ D start h0 hr]
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
      rw [hf, hw₁, hw₂]

end Bijective

section Main

open JonesRep

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Fusion data from a decomposition of each `V ⊗ W z` into `W (z - 1)` and `W (z + 1)`. -/
theorem nonempty_fusionData {r : ℕ} {W : ℕ → C} {V : C}
    (hfus : ∀ z, 0 < z → z < r → ∃ (incD : W (z - 1) ⟶ V ⊗ W z) (prjD : V ⊗ W z ⟶ W (z - 1))
      (incU : W (z + 1) ⟶ V ⊗ W z) (prjU : V ⊗ W z ⟶ W (z + 1)),
      (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧
        prjD ≫ incD + prjU ≫ incU = 𝟙 _ ∧ (z = 1 → incD = 0) ∧ (z + 1 = r → incU = 0)) :
    Nonempty (FusionData r W V) := by
  have key : ∀ z, ∃ (inc : ∀ a, W a ⟶ V ⊗ W z) (prj : ∀ a, V ⊗ W z ⟶ W a),
      (∀ a, Valid r z a → inc a ≫ prj a = 𝟙 (W a)) ∧ (∀ a, ¬ Valid r z a → inc a = 0) ∧
        (0 < z → z < r → prj (z - 1) ≫ inc (z - 1) + prj (z + 1) ≫ inc (z + 1) = 𝟙 (V ⊗ W z)) := by
    intro z
    by_cases hz : 0 < z ∧ z < r
    · obtain ⟨incD, prjD, incU, prjU, hD, hU, hsum, hD0, hU0⟩ := hfus z hz.1 hz.2
      let inc : ∀ a, W a ⟶ V ⊗ W z := fun a =>
        if ha : a = z - 1 then eqToHom (by rw [ha]) ≫ incD
        else if ha' : a = z + 1 then eqToHom (by rw [ha']) ≫ incU else 0
      let prj : ∀ a, V ⊗ W z ⟶ W a := fun a =>
        if ha : a = z - 1 then prjD ≫ eqToHom (by rw [ha])
        else if ha' : a = z + 1 then prjU ≫ eqToHom (by rw [ha']) else 0
      have incD_eq : inc (z - 1) = incD := by
        simp only [inc, dif_pos rfl, eqToHom_refl, Category.id_comp]
      have prjD_eq : prj (z - 1) = prjD := by
        simp only [prj, dif_pos rfl, eqToHom_refl, Category.comp_id]
      have hne : z + 1 ≠ z - 1 := by omega
      have incU_eq : inc (z + 1) = incU := by
        simp only [inc, dif_neg hne, dif_pos rfl, eqToHom_refl, Category.id_comp]
      have prjU_eq : prj (z + 1) = prjU := by
        simp only [prj, dif_neg hne, dif_pos rfl, eqToHom_refl, Category.comp_id]
      refine ⟨inc, prj, ?_, ?_, fun _ _ => ?_⟩
      · intro a ha
        rcases ha.2.2.2.2 with h | h
        · obtain rfl : a = z - 1 := by omega
          rw [incD_eq, prjD_eq]
          exact hD (by have := ha.2.2.1; omega)
        · obtain rfl : a = z + 1 := by omega
          rw [incU_eq, prjU_eq]
          exact hU ha.2.2.2.1
      · intro a ha
        by_cases h1 : a = z - 1
        · subst h1
          rw [incD_eq]
          refine hD0 ?_
          by_contra hz1
          exact ha ⟨hz.1, hz.2, by omega, by omega, Or.inl (by omega)⟩
        · by_cases h2 : a = z + 1
          · subst h2
            rw [incU_eq]
            refine hU0 ?_
            by_contra hz1
            exact ha ⟨hz.1, hz.2, by omega, by omega, Or.inr rfl⟩
          · simp only [inc, dif_neg h1, dif_neg h2]
      · rw [incD_eq, prjD_eq, incU_eq, prjU_eq]
        exact hsum
    · exact ⟨fun _ => 0, fun _ => 0, fun a ha => absurd ⟨ha.1, ha.2.1⟩ hz, fun _ _ => rfl,
        fun h0 hr => absurd ⟨h0, hr⟩ hz⟩
  choose inc prj h1 h2 h3 using key
  exact ⟨⟨inc, prj, h1, h2, h3⟩⟩

variable {r : ℕ} {W : ℕ → C} {V : C} [ExactPairing V V]

/-- The path basis of `Hom(W ℓ, V^{⊗(n+1)})` for a family without morphisms between different
members of equal parity, provided there are no nonzero morphisms to `W 1` from the other
members whose index has the parity of `ℓ + n + 1`: composition with the cap-cup on the strands
`i, i + 1` is `σ` times the matrix of the Temperley–Lieb generator of the path model at the
sites `k, k + 1, k + 2`, where `k + 1 + i = n`. -/
theorem exists_linearEquiv_comp_tl_of_sign_of_hom_eq_zero {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    (S : IsParitySimpleFamily r W) (hunit : Nonempty (W 1 ≅ 𝟙_ C))
    (hfus : ∀ z, 0 < z → z < r → ∃ (incD : W (z - 1) ⟶ V ⊗ W z) (prjD : V ⊗ W z ⟶ W (z - 1))
      (incU : W (z + 1) ⟶ V ⊗ W z) (prjU : V ⊗ W z ⟶ W (z + 1)),
      (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧
        prjD ≫ incD + prjU ≫ incU = 𝟙 _ ∧ (z = 1 → incD = 0) ∧ (z + 1 = r → incU = 0))
    (n : ℕ) {ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r)
    (hbase : ∀ ℓ', 0 < ℓ' → ℓ' < r → ℓ' ≠ 1 → ℓ' % 2 = (ℓ + (n + 1)) % 2 →
      ∀ f : W ℓ' ⟶ W 1, f = 0) :
    ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
      ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
        e v ≫ tl V n i =
          σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v) := by
  obtain ⟨D₀⟩ := nonempty_fusionData hfus
  obtain ⟨u⟩ := hunit
  set D := D₀.rescale (D₀.gauge σ) (D₀.gauge_ne_zero S hσ) with hD
  have hN : D.IsNormalized σ := D₀.isNormalized_rescale S hσ hloop
  let start : ∀ t, W t ⟶ 𝟙_ C := fun t => if h : t = 1 then eqToHom (by rw [h]) ≫ u.hom else 0
  have hstart1 : start 1 = u.hom := by
    simp only [start, dif_pos rfl, eqToHom_refl, Category.id_comp]
  have hstart : ∃ s : 𝟙_ C ⟶ W 1, start 1 ≫ s = 𝟙 (W 1) ∧ s ≫ start 1 = 𝟙 (𝟙_ C) :=
    ⟨u.inv, by rw [hstart1, u.hom_inv_id], by rw [hstart1, u.inv_hom_id]⟩
  refine ⟨LinearEquiv.ofBijective (pathMap D start (n + 1) ℓ)
    (pathMap_bijective_of_hom_eq_zero D start S hstart (n + 1) ℓ h0 hr hbase),
    fun i k hk v => ?_⟩
  exact pathMap_comp_tl D start hN i k hk v

/-- **The path basis of a folded family.** Let `V` be a self-dual object of a `ℂ`-linear
monoidal category whose loop is `σ * 2 cos(π/r)` for a sign `σ`, and let `W 1, …, W (r - 1)` be
objects with scalar endomorphisms and no morphisms between different ones of equal parity, such
that `W 1` is the unit and `V ⊗ W z` decomposes into `W (z - 1)` and `W (z + 1)` (only one of
them at the two ends of the line). Then for `ℓ + n` even the morphisms `W ℓ ⟶ V^{⊗(n+1)}` have a
basis indexed by the walks of `n + 1` steps from `1` to `ℓ` on the line, in which composition
with the cap-cup on the strands `i, i + 1` is `σ` times the matrix of the Temperley–Lieb
generator of the path model at the sites `k, k + 1, k + 2`, where `k + 1 + i = n`. -/
theorem exists_linearEquiv_comp_tl_of_sign_of_parity {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    (S : IsParitySimpleFamily r W) (hunit : Nonempty (W 1 ≅ 𝟙_ C))
    (hfus : ∀ z, 0 < z → z < r → ∃ (incD : W (z - 1) ⟶ V ⊗ W z) (prjD : V ⊗ W z ⟶ W (z - 1))
      (incU : W (z + 1) ⟶ V ⊗ W z) (prjU : V ⊗ W z ⟶ W (z + 1)),
      (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧
        prjD ≫ incD + prjU ≫ incU = 𝟙 _ ∧ (z = 1 → incD = 0) ∧ (z + 1 = r → incU = 0))
    (n : ℕ) {ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) (hpar : (ℓ + n) % 2 = 0) :
    ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
      ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
        e v ≫ tl V n i =
          σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v) :=
  exists_linearEquiv_comp_tl_of_sign_of_hom_eq_zero hσ hloop S hunit hfus n h0 hr
    fun ℓ' h0' hr' hne hp => S.hom_eq_zero ℓ' 1 h0' hr' Nat.one_pos (by omega) hne (by omega)

/-- **The path basis.** Let `V` be a self-dual object of a `ℂ`-linear monoidal category whose
loop is `σ * 2 cos(π/r)` for a sign `σ`, and let `W 1, …, W (r - 1)` be objects with scalar
endomorphisms and no morphisms between different ones, such that `W 1` is the unit and `V ⊗ W z`
decomposes into `W (z - 1)` and `W (z + 1)` (only one of them at the two ends of the line). Then
the morphisms `W ℓ ⟶ V^{⊗(n+1)}` have a basis indexed by the walks of `n + 1` steps from `1` to
`ℓ` on the line, in which composition with the cap-cup on the strands `i, i + 1` is `σ` times
the matrix of the Temperley–Lieb generator of the path model at the sites `k, k + 1, k + 2`,
where `k + 1 + i = n`. -/
theorem exists_linearEquiv_comp_tl_of_sign {σ : ℂ} (hσ : σ * σ = 1)
    (hloop : η_ V V ≫ ε_ V V = (σ * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) • 𝟙 (𝟙_ C))
    (S : IsSimpleFamily r W) (hunit : Nonempty (W 1 ≅ 𝟙_ C))
    (hfus : ∀ z, 0 < z → z < r → ∃ (incD : W (z - 1) ⟶ V ⊗ W z) (prjD : V ⊗ W z ⟶ W (z - 1))
      (incU : W (z + 1) ⟶ V ⊗ W z) (prjU : V ⊗ W z ⟶ W (z + 1)),
      (1 < z → incD ≫ prjD = 𝟙 _) ∧ (z + 1 < r → incU ≫ prjU = 𝟙 _) ∧
        prjD ≫ incD + prjU ≫ incU = 𝟙 _ ∧ (z = 1 → incD = 0) ∧ (z + 1 = r → incU = 0))
    (n : ℕ) {ℓ : ℕ} (h0 : 0 < ℓ) (hr : ℓ < r) :
    ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
      ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
        e v ≫ tl V n i =
          σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v) :=
  exists_linearEquiv_comp_tl_of_sign_of_hom_eq_zero hσ hloop S.parity hunit hfus n h0 hr
    fun ℓ' h0' hr' hne _ => S.hom_eq_zero ℓ' 1 h0' hr' Nat.one_pos (by omega) hne

end Main

end Fusion

end BraidRep.PathBasis
