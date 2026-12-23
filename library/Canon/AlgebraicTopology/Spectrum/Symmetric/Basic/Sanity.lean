import Canon.AlgebraicTopology.Spectrum.Symmetric.Basic
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homeomorph.Lemmas

open OnePoint Topology Equiv.Perm SymmetricSpectrum

universe u

namespace SymmetricSpectrum.Sanity

/-- `Σn` permutes the coordinates of a finite point of `Sⁿ`. -/
theorem sphereAct_coe (n : ℕ) (γ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    sphereAct n γ (x : sphere n) = ((fun i => x (γ.symm i) : Fin n → ℝ) : sphere n) :=
  rfl

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (blockSum n m (γ, τ)).symm (Fin.castAdd m j) = Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp [blockSum, Equiv.permCongrHom_coe]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (blockSum n m (γ, τ)).symm (Fin.natAdd n j) = Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp [blockSum, Equiv.permCongrHom_coe]

/-- Concatenating permuted coordinates is permuting by the block sum. -/
theorem append_perm {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) =
      fun k => Fin.append a b ((blockSum n m (γ, τ)).symm k) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, blockSum_symm_castAdd, Fin.append_left]
  · rw [Fin.append_right, blockSum_symm_natAdd, Fin.append_right]

/-- The structure maps `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` of the sphere spectrum. -/
noncomputable def sphereσ (n : ℕ) (x : sphere n) (t : sphere 1) : sphere (n + 1) :=
  sphereSmash n 1 (x, t)

/-- `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere spectrum concatenates coordinates. -/
theorem iter_sphere (n : ℕ) : ∀ (m : ℕ) (a : Fin n → ℝ) (v : Fin m → ℝ),
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m (a : sphere n) (v : sphere m) =
      ((Fin.append a v : Fin (n + m) → ℝ) : sphere (n + m))
  | 0, a, v => congrArg OnePoint.some (funext fun i => (Fin.append_left a v i).symm)
  | m + 1, a, v => by
    show sphereσ (n + m) (iterStructureMap _ sphereσ n m (a : sphere n)
      ((Fin.init v : Fin m → ℝ) : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
    rw [iter_sphere n m a (Fin.init v)]
    show ((Fin.append (Fin.append a (Fin.init v)) (fun _ : Fin 1 => v (Fin.last m)) :
      Fin (n + m + 1) → ℝ) : sphere (n + m + 1)) = _
    rw [Fin.append_right_eq_snoc, ← Fin.append_snoc, Fin.snoc_init_self]

/-- `σᵐ(x, ∞) = ∞` in the sphere spectrum. -/
theorem iter_sphere_infty (n m : ℕ) (x : sphere n) :
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m x ∞ = ∞ := by
  cases m <;> rfl

/-- `σᵐ(∞, p) = ∞` in the sphere spectrum. -/
theorem iter_sphere_base (n : ℕ) : ∀ (m : ℕ) (p : sphere m),
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m ∞ p = ∞
  | 0, p => by cases p <;> rfl
  | m + 1, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show sphereσ (n + m) (iterStructureMap _ sphereσ n m ∞ _) _ = ∞
      rw [iter_sphere_base n m]
      rfl

/-- `Σ1` is the trivial group and `Σ2` is cyclic of order two. -/
theorem symmetricGroup_test :
    Subsingleton (Equiv.Perm (Fin 1)) ∧ IsCyclic (Equiv.Perm (Fin 2)) ∧
      Nat.card (Equiv.Perm (Fin 2)) = 2 := by
  have h2 : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  exact ⟨⟨fun a b => Equiv.ext fun i => Subsingleton.elim _ _⟩, isCyclic_of_prime_card h2, h2⟩

/-- Degenerate case: `Σ0`, the permutations of the empty set, is the trivial group. -/
theorem symmetricGroup_zero : Subsingleton (Equiv.Perm (Fin 0)) :=
  ⟨fun _ _ => Equiv.ext fun i => i.elim0⟩

/-- `S⁰` has exactly two points, `∞` and the origin of `ℝ⁰`. -/
theorem sphere_zero_two_points : ∃ a b : sphere 0, a ≠ b ∧ ∀ c, c = a ∨ c = b :=
  ⟨∞, ((0 : Fin 0 → ℝ) : sphere 0), infty_ne_coe _, fun c => by
    induction c using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe x => exact Or.inr (by rw [Subsingleton.elim x 0])⟩

/-- Agreement: `Sⁿ` is homeomorphic to Hatcher's unit sphere in `ℝⁿ⁺¹`. -/
theorem sphere_homeomorph_unitSphere (n : ℕ) :
    Nonempty (sphere n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨onePointEquivSphereOfFinrankEq (by simp)⟩

/-- The rotation `0 ↦ 1 ↦ 2 ↦ 0` of `Σ3` moves the coordinate in place `0` to place `1`. -/
theorem coordAct_finRotate (x : Fin 3 → ℝ) : coordAct 3 (finRotate 3) x 1 = x 0 := by
  have h : (finRotate 3).symm 1 = 0 := by decide
  show x ((finRotate 3).symm 1) = x 0
  rw [h]

/-- The transposition of `Σ2` swaps the two coordinates of a point of `S²` and fixes `∞`. -/
theorem sphereAct_swap (a b : ℝ) :
    sphereAct 2 (Equiv.swap 0 1) ((![a, b] : Fin 2 → ℝ) : sphere 2) =
      ((![b, a] : Fin 2 → ℝ) : sphere 2) ∧ sphereAct 2 (Equiv.swap 0 1) ∞ = ∞ := by
  refine ⟨congrArg OnePoint.some (funext fun i => ?_), rfl⟩
  fin_cases i <;> rfl

/-- The block sum `Σn × Σm → Σ_{n+m}` is injective. -/
theorem blockSum_injective (n m : ℕ) : Function.Injective (blockSum n m) := by
  intro a b h
  apply sumCongrHom_injective
  exact finSumFinEquiv.permCongrHom.injective h

/-- In `Σ3`: `τ₀₁ + 1 = τ₀₁` and `1 + τ₀₁ = τ₁₂` (the second block is shifted by `n`). -/
theorem blockSum_values :
    blockSum 2 1 (Equiv.swap 0 1, 1) = Equiv.swap 0 1 ∧
      blockSum 1 2 (1, Equiv.swap 0 1) = Equiv.swap 1 2 := by
  decide

/-- `χ_{1,2}` is `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`, and `χ_{2,1}` is the rotation `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem blockShuffle_values :
    (blockShuffle 1 2 0 = 2 ∧ blockShuffle 1 2 1 = 0 ∧ blockShuffle 1 2 2 = 1) ∧
      blockShuffle 2 1 = finRotate 3 := by
  decide

/-- Conjugation by `χ_{1,2}` turns `1 + τ` into `τ + 1` (`τ ∈ Σ2` the transposition). -/
theorem blockShuffle_conj :
    blockShuffle 1 2 * blockSum 1 2 (1, Equiv.swap 0 1) * (blockShuffle 1 2)⁻¹ =
      blockSum 2 1 (Equiv.swap 0 1, 1) := by
  decide

/-- `S¹ ∧ S¹ → S²` keeps the coordinates in order: `(a, b) ↦ (a, b)`. -/
theorem sphereSmash_coords (a b : Fin 1 → ℝ) :
    sphereSmash 1 1 ((a : sphere 1), (b : sphere 1)) = ((![a 0, b 0] : Fin 2 → ℝ) : sphere 2) := by
  show ((Fin.append a b : Fin (1 + 1) → ℝ) : sphere (1 + 1)) = _
  congr 1
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Subsingleton.elim j 0]; rfl
  · rw [Fin.append_right, Subsingleton.elim j 0]; rfl

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` is `Σn × Σm`-equivariant, `Σn × Σm` acting on `Sⁿ⁺ᵐ` by the block sum. -/
theorem sphereSmash_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (p : sphere n) (q : sphere m) :
    sphereSmash n m (sphereAct n γ p, sphereAct m τ q) =
      sphereAct (n + m) (blockSum n m (γ, τ)) (sphereSmash n m (p, q)) := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe a =>
    induction q using OnePoint.rec with
    | infty => rfl
    | coe b =>
      rw [sphereAct_coe, sphereAct_coe]
      show ((Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) : Fin (n + m) → ℝ) :
        sphere (n + m)) = sphereAct (n + m) (blockSum n m (γ, τ))
          ((Fin.append a b : Fin (n + m) → ℝ) : sphere (n + m))
      rw [sphereAct_coe, append_perm]

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` concatenates the coordinates of finite points. -/
theorem sphereSmash_coe (n m : ℕ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    sphereSmash n m ((a : sphere n), (b : sphere m)) =
      ((Fin.append a b : Fin (n + m) → ℝ) : sphere (n + m)) :=
  rfl

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` sends exactly the wedge `Sⁿ ∨ Sᵐ` to `∞`. -/
theorem sphereSmash_eq_infty_iff (n m : ℕ) (p : sphere n) (q : sphere m) :
    sphereSmash n m (p, q) = ∞ ↔ p = ∞ ∨ q = ∞ := by
  induction p using OnePoint.rec with
  | infty => exact iff_of_true rfl (Or.inl rfl)
  | coe a =>
    induction q using OnePoint.rec with
    | infty => exact iff_of_true rfl (Or.inr rfl)
    | coe b =>
      rw [sphereSmash_coe]
      exact iff_of_false (coe_ne_infty _) fun h => h.elim (coe_ne_infty _) (coe_ne_infty _)

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` is surjective. -/
theorem sphereSmash_surjective (n m : ℕ) : Function.Surjective (sphereSmash n m) := by
  intro c
  induction c using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe c =>
    refine ⟨(((fun i => c (Fin.castAdd m i)) : Fin n → ℝ),
      ((fun j => c (Fin.natAdd n j)) : Fin m → ℝ)), ?_⟩
    rw [sphereSmash_coe, Fin.append_castAdd_natAdd]

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` is injective on pairs of finite points. -/
theorem sphereSmash_injective_coe (n m : ℕ) (a a' : Fin n → ℝ) (b b' : Fin m → ℝ)
    (h : sphereSmash n m ((a : sphere n), (b : sphere m)) =
      sphereSmash n m ((a' : sphere n), (b' : sphere m))) : a = a' ∧ b = b' := by
  rw [sphereSmash_coe, sphereSmash_coe] at h
  have h' := coe_injective h
  exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun h' (Fin.castAdd m i),
    funext fun j => by simpa only [Fin.append_right] using congrFun h' (Fin.natAdd n j)⟩

/-- `Sⁿ × Sᵐ → Sⁿ⁺ᵐ` descends to a homeomorphism `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ` out of the smash product
(`SmashProduct`, quotient topology; for the compact Hausdorff spheres it is also the compactly
generated smash product). -/
theorem sphereSmash_homeomorph (n m : ℕ) :
    ∃ e : SmashProduct (∞ : sphere n) (∞ : sphere m) ≃ₜ sphere (n + m),
      ∀ p q, e (SmashProduct.mk _ _ p q) = sphereSmash n m (p, q) := by
  let f : SmashProduct (∞ : sphere n) (∞ : sphere m) → sphere (n + m) :=
    Quot.lift (sphereSmash n m) fun p q h => by
      rw [(sphereSmash_eq_infty_iff n m p.1 p.2).2 h.1,
        (sphereSmash_eq_infty_iff n m q.1 q.2).2 h.2]
  have hf : Continuous f := continuous_quot_lift _ (sphereSmash n m).continuous
  have hinj : Function.Injective f := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ h
    change sphereSmash n m (p, q) = sphereSmash n m (p', q') at h
    by_cases h0 : sphereSmash n m (p, q) = ∞
    · exact Quot.sound ⟨(sphereSmash_eq_infty_iff n m p q).1 h0,
        (sphereSmash_eq_infty_iff n m p' q').1 (h ▸ h0)⟩
    · rw [sphereSmash_eq_infty_iff, not_or] at h0
      have h0' : ¬ (p' = ∞ ∨ q' = ∞) := by
        rw [← sphereSmash_eq_infty_iff, ← h, sphereSmash_eq_infty_iff, not_or]; exact h0
      rw [not_or] at h0'
      obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h0.1
      obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 h0.2
      obtain ⟨a', rfl⟩ := ne_infty_iff_exists.1 h0'.1
      obtain ⟨b', rfl⟩ := ne_infty_iff_exists.1 h0'.2
      obtain ⟨rfl, rfl⟩ := sphereSmash_injective_coe n m a a' b b' h
      rfl
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨pq, h⟩ := sphereSmash_surjective n m c
    exact ⟨Quot.mk _ pq, h⟩
  have : CompactSpace (SmashProduct (∞ : sphere n) (∞ : sphere m)) :=
    inferInstanceAs (CompactSpace (Quot _))
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun _ _ => rfl⟩

/-- The sphere data `Sⁿ`, `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹`, coordinate permutations satisfy the
equivariance law: every `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` is `Σn × Σm`-equivariant. -/
theorem sphere_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : sphere n) (p : sphere m) :
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m (sphereAct n γ x) (sphereAct m τ p) =
      sphereAct (n + m) (blockSum n m (γ, τ))
        (iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m x p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [show sphereAct m τ ∞ = ∞ from rfl, iter_sphere_infty, iter_sphere_infty]
    rfl
  | coe v =>
    induction x using OnePoint.rec with
    | infty =>
      rw [show sphereAct n γ ∞ = ∞ from rfl, iter_sphere_base, iter_sphere_base]
      rfl
    | coe a =>
      rw [sphereAct_coe, sphereAct_coe, iter_sphere, iter_sphere, sphereAct_coe, append_perm]

/-- The sphere spectrum, `Sₙ = Sⁿ` with `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` and `Σn` permuting coordinates,
is a symmetric spectrum. It is the symmetric sphere spectrum `S` of Schwede, *Symmetric spectra*,
Example 1.8 (§1.1, printed page 12, pdf page 13): level `n` is `Sⁿ = OnePoint ℝⁿ` based at `∞`,
`Σn` permutes the coordinates, and `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` concatenates coordinates. The source
defines the sphere spectrum in this way; the fields below record these data and check the
axioms. -/
noncomputable def sphereSpectrum : SymmetricSpectrum.{0} where
  X := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ := sphereσ
  kcont_σ n := Continuous.continuousGeneratedBy (sphereSmash n 1).continuous
  σ_base _ _ := rfl
  σ_infty _ x := by cases x <;> rfl
  equivariant := sphere_equivariant

/-- In any symmetric spectrum, `σ² : X₀ ∧ S² → X₂` commutes with the transposition of `Σ2`
(the `Σm`-half of the equivariance law). -/
theorem iter_zero_two_swap (E : SymmetricSpectrum.{u}) (x : E.X 0) (p : sphere 2) :
    iterStructureMap E.base E.σ 0 2 x (sphereAct 2 (Equiv.swap 0 1) p) =
      E.act 2 (Equiv.swap 0 1) (iterStructureMap E.base E.σ 0 2 x p) := by
  have h := E.equivariant 0 2 1 (Equiv.swap 0 1) x p
  rw [map_one, Homeomorph.one_apply] at h
  rwa [show blockSum 0 2 (1, Equiv.swap 0 1) = Equiv.swap 0 1 by decide] at h

/-- A symmetric ring spectrum whose unit `ι₀(0) ∈ R₀` is the basepoint has one-point levels. -/
theorem ring_trivial_of_unit_base (R : SymmetricRingSpectrum.{u})
    (h : R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0) = R.base 0) (n : ℕ) (x : R.R n) : x = R.base n := by
  rw [← R.μ_unit_right n x, h, R.μ_base_right]

/-- Transport of a point of `Sᵃ` to `Sᵇ` along `a = b`. -/
def sphereCast {a b : ℕ} (h : a = b) (x : sphere a) : sphere b := cast (congrArg sphere h) x

/-- Transport along `a = b` reindexes the coordinates of a finite point by `Fin.cast`. -/
theorem sphereCast_coe {a b : ℕ} (h : a = b) (f : Fin a → ℝ) :
    sphereCast h (f : sphere a) = ((fun i => f (Fin.cast h.symm i) : Fin b → ℝ) : sphere b) := by
  subst h; rfl

/-- Transport along `a = b` fixes `∞`. -/
theorem sphereCast_infty {a b : ℕ} (h : a = b) : sphereCast h (∞ : sphere a) = ∞ := by
  subst h; rfl

/-- The multiplication `μₙ,ₘ : Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ = Sᵏ` of the sphere ring spectrum,
`sphereSmash n m` transported along `n + m = k`. -/
noncomputable def sphereMul (n m k : ℕ) (h : n + m = k) (x : sphere n) (y : sphere m) :
    sphere k :=
  sphereCast h (sphereSmash n m (x, y))

/-- `μₙ,ₘ` concatenates the coordinates of finite points. -/
theorem sphereMul_coe (n m k : ℕ) (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    sphereMul n m k h (a : sphere n) (b : sphere m) =
      ((fun i => Fin.append a b (Fin.cast h.symm i) : Fin k → ℝ) : sphere k) :=
  sphereCast_coe h _

/-- `μₙ,ₘ(∞, y) = ∞`. -/
theorem sphereMul_infty_left (n m k : ℕ) (h : n + m = k) (y : sphere m) :
    sphereMul n m k h ∞ y = ∞ :=
  sphereCast_infty h

/-- `μₙ,ₘ(x, ∞) = ∞`. -/
theorem sphereMul_infty_right (n m k : ℕ) (h : n + m = k) (x : sphere n) :
    sphereMul n m k h x ∞ = ∞ := by
  cases x <;> exact sphereCast_infty h

/-- The sphere ring spectrum, `Rₙ = Sⁿ` with `Σn` permuting coordinates,
`μₙ,ₘ : Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ` (`sphereSmash`) and `ι₀`, `ι₁` the identities, is a symmetric ring
spectrum (Schwede, Symmetric spectra, Example 1.8, §1.1, printed page 12, pdf page 13). The
source describes the ring structure on the sphere spectrum in this way; the fields below record
these data and check the axioms. -/
noncomputable def sphereRingSpectrum : SymmetricRingSpectrum.{0} where
  R := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  μ := sphereMul
  kcont_μ n m k h := by
    subst h
    exact Continuous.continuousGeneratedBy (sphereSmash n m).continuous
  μ_base_left n m k h y := sphereMul_infty_left n m k h y
  μ_base_right n m k h x := sphereMul_infty_right n m k h x
  μ_equivariant n m k h γ τ x y := by
    subst h
    exact sphereSmash_equivariant n m γ τ x y
  ι₀ := ContinuousMap.id _
  ι₁ := ContinuousMap.id _
  ι₀_infty := rfl
  ι₁_infty := rfl
  μ_assoc n m p x y z := by
    induction x using OnePoint.rec with
    | infty => rw [sphereMul_infty_left, sphereMul_infty_left, sphereMul_infty_left]
    | coe a =>
      induction y using OnePoint.rec with
      | infty => rw [sphereMul_infty_right, sphereMul_infty_left, sphereMul_infty_left,
          sphereMul_infty_right]
      | coe b =>
        induction z using OnePoint.rec with
        | infty => rw [sphereMul_infty_right, sphereMul_infty_right, sphereMul_infty_right]
        | coe c =>
          rw [sphereMul_coe, sphereMul_coe, sphereMul_coe, sphereMul_coe]
          congr 1
          funext i
          simp only [Fin.cast_eq_self]
          rw [Fin.append_assoc]
          rfl
  μ_unit_left n x := by
    induction x using OnePoint.rec with
    | infty => exact sphereMul_infty_right _ _ _ _ _
    | coe b =>
      show sphereMul 0 n n _ ((0 : Fin 0 → ℝ) : sphere 0) (b : sphere n) = _
      rw [sphereMul_coe]
      congr 1
      funext i
      rw [Fin.append_left_nil _ _ rfl]
      rfl
  μ_unit_right n x := by
    induction x using OnePoint.rec with
    | infty => exact sphereMul_infty_left _ _ _ _ _
    | coe a =>
      show sphereMul n 0 n rfl (a : sphere n) ((0 : Fin 0 → ℝ) : sphere 0) = _
      rw [sphereMul_coe]
      congr 1
      funext i
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  μ_central n x t := by
    induction x using OnePoint.rec with
    | infty => exact (sphereMul_infty_right _ _ _ _ _).symm
    | coe a =>
      induction t using OnePoint.rec with
      | infty => exact (sphereMul_infty_left _ _ _ _ _).symm
      | coe c =>
        show sphereAct (n + 1) (blockShuffle n 1) (sphereMul n 1 (n + 1) rfl (a : sphere n)
          (c : sphere 1)) = sphereMul 1 n (n + 1) _ (c : sphere 1) (a : sphere n)
        rw [sphereMul_coe, sphereMul_coe, sphereAct_coe]
        congr 1
        funext i
        obtain ⟨j, rfl⟩ := (blockShuffle n 1).surjective i
        rw [Equiv.symm_apply_apply]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply,
            Fin.cast_eq_self, Fin.append_left]
          rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
            (Fin.natAdd 1 j)) = Fin.natAdd 1 j from Fin.ext rfl, Fin.append_right]
        · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply,
            Fin.cast_eq_self, Fin.append_right]
          rw [show Fin.cast (Nat.add_comm 1 n).symm (Fin.cast (Nat.add_comm 1 n)
            (Fin.castAdd n j)) = Fin.castAdd n j from Fin.ext rfl, Fin.append_left]

/-- In `R₂`, `μ₁,₁(ι₁ t, ι₁ s)` is the transposition of `Σ2` applied to `μ₁,₁(ι₁ s, ι₁ t)`. -/
theorem ring_unit_products_commute (R : SymmetricRingSpectrum.{u}) (s t : sphere 1) :
    R.μ 1 1 2 rfl (R.ι₁ t) (R.ι₁ s) =
      R.act 2 (Equiv.swap 0 1) (R.μ 1 1 2 rfl (R.ι₁ s) (R.ι₁ t)) := by
  have h := R.μ_central 1 (R.ι₁ s) t
  rw [show blockShuffle 1 1 = Equiv.swap 0 1 by decide] at h
  exact h.symm

/-- For `x ∈ R₂`, the rotation `0 ↦ 1 ↦ 2 ↦ 0` of `Σ3` carries `μ₂,₁(x, ι₁ t)` to `μ₁,₂(ι₁ t, x)`:
the unit coordinate moves from the last place to the first. -/
theorem ring_central_two (R : SymmetricRingSpectrum.{u}) (x : R.R 2) (t : sphere 1) :
    R.act 3 (finRotate 3) (R.μ 2 1 3 rfl x (R.ι₁ t)) = R.μ 1 2 3 rfl (R.ι₁ t) x := by
  have h := R.μ_central 2 x t
  rw [show blockShuffle 2 1 = finRotate 3 by decide] at h
  exact h

/-- The one-point symmetric spectrum: every level is a single point, which is the basepoint, and
all actions and structure maps are the only possible ones. It is recorded as the degenerate
inhabitant. -/
def trivialSpectrum : SymmetricSpectrum.{0} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := Continuous.continuousGeneratedBy continuous_const
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

/-- The one-point symmetric ring spectrum: every level is a single point, so the unit `ι₀` hits
the basepoint. It is recorded as the degenerate inhabitant. -/
def trivialRingSpectrum : SymmetricRingSpectrum.{0} where
  R _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  μ _ _ _ _ _ _ := PUnit.unit
  kcont_μ _ _ _ _ := Continuous.continuousGeneratedBy continuous_const
  μ_base_left _ _ _ _ _ := rfl
  μ_base_right _ _ _ _ _ := rfl
  μ_equivariant _ _ _ _ _ _ _ _ := rfl
  ι₀ := ContinuousMap.const _ PUnit.unit
  ι₁ := ContinuousMap.const _ PUnit.unit
  ι₀_infty := rfl
  ι₁_infty := rfl
  μ_assoc _ _ _ _ _ _ := rfl
  μ_unit_left _ _ := rfl
  μ_unit_right _ _ := rfl
  μ_central _ _ _ := rfl

/-- Identification (each clause is a projection of the term, by `rfl`; not evidence): the levels
of `S` are the spheres, based at `∞`, with `Σn` permuting
coordinates, and `σₙ` sends `(a, t)` to the concatenated point `(a₁, …, aₙ, t₁)`. -/
theorem sphereSpectrum_ident :
    sphereSpectrum.X = sphere ∧ (∀ n, sphereSpectrum.base n = (∞ : sphere n)) ∧
      (∀ n, sphereSpectrum.act n = sphereAct n) ∧
      ∀ n (a : Fin n → ℝ) (t : Fin 1 → ℝ), sphereSpectrum.σ n (a : sphere n) (t : sphere 1) =
        ((Fin.append a t : Fin (n + 1) → ℝ) : sphere (n + 1)) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Identification (each clause is a projection of the term, by `rfl`; not evidence): the ring
spectrum `S` has the spheres as levels, `ι₀`, `ι₁` the identities, and `μₙ,₁(x, ι₁ t) = σₙ(x, t)`,
the structure map of `sphereSpectrum`. -/
theorem sphereRingSpectrum_ident :
    sphereRingSpectrum.R = sphere ∧ (∀ n, sphereRingSpectrum.base n = (∞ : sphere n)) ∧
      (∀ n, sphereRingSpectrum.act n = sphereAct n) ∧
      (∀ p, sphereRingSpectrum.ι₀ p = p) ∧ (∀ p, sphereRingSpectrum.ι₁ p = p) ∧
      ∀ n x t, sphereRingSpectrum.μ n 1 (n + 1) rfl x (sphereRingSpectrum.ι₁ t) =
        sphereSpectrum.σ n x t :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- At the sphere spectrum `S`, the iterated structure map `σᵐ` is the map `sphereSmash n m`.
This general statement is not in the source; Example 1.8 gives the case `m = 1`, where `σₙ`
concatenates coordinates. That this map induces `Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ` is `sphereSmash_homeomorph`,
not this statement. -/
theorem sphereSpectrum_iter (n m : ℕ) (x : sphere n) (p : sphere m) :
    iterStructureMap sphereSpectrum.base sphereSpectrum.σ n m x p = sphereSmash n m (x, p) := by
  induction p using OnePoint.rec with
  | infty => exact (iter_sphere_infty n m x).trans (by cases x <;> rfl)
  | coe v =>
    induction x using OnePoint.rec with
    | infty => exact iter_sphere_base n m _
    | coe a => exact iter_sphere n m a v

/-- First assertion of Example 1.8 about the ring spectrum `S`: it is commutative, read here as
`χₙ,ₘ · μₙ,ₘ(x, y) = μₘ,ₙ(y, x)` for all `n`, `m`. The source's definition of commutativity
(printed page 10, pdf page 11) is stated by a commutative square, which is not reproduced here.
At `m = 1` this is the field `μ_central`, since `ι₁` is the identity. -/
theorem sphereRingSpectrum_comm (n m : ℕ) (x : sphere n) (y : sphere m) :
    sphereRingSpectrum.act (n + m) (blockShuffle n m)
        (sphereRingSpectrum.μ n m (n + m) rfl x y) =
      sphereRingSpectrum.μ m n (n + m) (Nat.add_comm m n) y x := by
  induction x using OnePoint.rec with
  | infty => exact (sphereMul_infty_right m n (n + m) (Nat.add_comm m n) y).symm
  | coe a =>
    induction y using OnePoint.rec with
    | infty => exact (sphereMul_infty_left m n (n + m) (Nat.add_comm m n) _).symm
    | coe c =>
      show sphereAct (n + m) (blockShuffle n m) (sphereMul n m (n + m) rfl (a : sphere n)
        (c : sphere m)) = sphereMul m n (n + m) (Nat.add_comm m n) (c : sphere m) (a : sphere n)
      rw [sphereMul_coe, sphereMul_coe, sphereAct_coe]
      congr 1
      funext i
      obtain ⟨j, rfl⟩ := (blockShuffle n m).surjective i
      rw [Equiv.symm_apply_apply]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply,
          Fin.cast_eq_self, Fin.append_left]
        rw [show Fin.cast (Nat.add_comm m n).symm (Fin.cast (Nat.add_comm m n)
          (Fin.natAdd m j)) = Fin.natAdd m j from Fin.ext rfl, Fin.append_right]
      · simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply,
          Fin.cast_eq_self, Fin.append_right]
        rw [show Fin.cast (Nat.add_comm m n).symm (Fin.cast (Nat.add_comm m n)
          (Fin.castAdd n j)) = Fin.castAdd n j from Fin.ext rfl, Fin.append_left]

/-- At `S`, the iterated structure map `σᵐ` itself descends to a homeomorphism
`Sⁿ ∧ Sᵐ ≅ Sⁿ⁺ᵐ` out of the smash product. This extends the case `m = 1` of Example 1.8,
where the source describes `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` as concatenation of coordinates. -/
theorem sphereSpectrum_iter_homeomorph (n m : ℕ) :
    ∃ e : SmashProduct (∞ : sphere n) (∞ : sphere m) ≃ₜ sphere (n + m),
      ∀ x p, e (SmashProduct.mk _ _ x p) =
        iterStructureMap sphereSpectrum.base sphereSpectrum.σ n m x p := by
  obtain ⟨e, he⟩ := sphereSmash_homeomorph n m
  exact ⟨e, fun x p => (he x p).trans (sphereSpectrum_iter n m x p).symm⟩

/-- Separation: every structure map of the one-point spectrum is constant at the basepoint and
every `Σn` acts trivially on it, while `σ₀ : S⁰ ∧ S¹ → S¹` of the sphere spectrum is not constant
(it sends `(0, t)` to the finite point `t`), and the transposition of `Σ2` moves a point in the
image of `σ²`. -/
theorem sphereSpectrum_separation :
    (∀ n x t, trivialSpectrum.σ n x t = trivialSpectrum.base (n + 1)) ∧
      (∀ n γ x, trivialSpectrum.act n γ x = x) ∧
      (¬ ∀ n x t, sphereSpectrum.σ n x t = sphereSpectrum.base (n + 1)) ∧
      sphereSpectrum.act 2 (Equiv.swap 0 1) (iterStructureMap sphereSpectrum.base
        sphereSpectrum.σ 0 2 ((0 : Fin 0 → ℝ) : sphere 0) ((![0, 1] : Fin 2 → ℝ) : sphere 2)) ≠
        iterStructureMap sphereSpectrum.base sphereSpectrum.σ 0 2 ((0 : Fin 0 → ℝ) : sphere 0)
          ((![0, 1] : Fin 2 → ℝ) : sphere 2) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun h => ?_, fun h => ?_⟩
  · exact coe_ne_infty _ (h 0 ((0 : Fin 0 → ℝ) : sphere 0) ((0 : Fin 1 → ℝ) : sphere 1))
  · rw [sphereSpectrum_iter] at h
    exact one_ne_zero (congrFun (coe_injective h) 0 : (1 : ℝ) = 0)

/-- Separation: the unit `ι₀(0) ∈ R₀` of the one-point ring spectrum is the basepoint (which by
`ring_trivial_of_unit_base` forces one-point levels), while in the sphere ring spectrum it is
the non-base point of `S⁰`; and `μ₁,₁(ι₁ s, ι₁ t) ≠ μ₁,₁(ι₁ t, ι₁ s)` at `s = 0`, `t = 1`, so the
shuffle in `μ_central` is not idle. -/
theorem sphereRingSpectrum_separation :
    trivialRingSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0) = trivialRingSpectrum.base 0 ∧
      sphereRingSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0) ≠ sphereRingSpectrum.base 0 ∧
      sphereRingSpectrum.μ 1 1 2 rfl (sphereRingSpectrum.ι₁ ((![0] : Fin 1 → ℝ) : sphere 1))
          (sphereRingSpectrum.ι₁ ((![1] : Fin 1 → ℝ) : sphere 1)) ≠
        sphereRingSpectrum.μ 1 1 2 rfl (sphereRingSpectrum.ι₁ ((![1] : Fin 1 → ℝ) : sphere 1))
          (sphereRingSpectrum.ι₁ ((![0] : Fin 1 → ℝ) : sphere 1)) := by
  refine ⟨rfl, coe_ne_infty _, fun h => ?_⟩
  exact zero_ne_one (congrFun (coe_injective h) 0 : (0 : ℝ) = 1)

end SymmetricSpectrum.Sanity

