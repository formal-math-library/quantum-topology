import Canon.AlgebraicGeometry.Shimura.Connected
import Canon.NT.Witnesses.AlgebraicGeometry.Shimura.Variety
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

noncomputable section

open Matrix.GeneralLinearGroup Matrix.GeneralLinearGroup.AlgebraicSubgroup
open scoped Pointwise Quaternion Topology MatrixGroups Matrix

namespace ConnectedShimuraSanity

/-- `GL_n` as an algebraic subgroup of itself: no equations. -/
def glAll (n : ℕ) : AlgebraicSubgroup n where
  equations := ∅
  one_mem := by intros; simp [zeroLocus]
  mul_mem := by intros; simp [zeroLocus]
  inv_mem := by intros; simp [zeroLocus]

theorem mem_glAll {n : ℕ} {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin n) A) :
    g ∈ (glAll n).points A := by
  show g ∈ zeroLocus ∅ A
  simp [zeroLocus]

/-- The equations `X₀₀ - 1`, `X₁₁ - 1`, `X₁₀` of the unipotent upper triangular group. -/
def unipotentEquations : Set (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  {MvPolynomial.X (0, 0) - 1, MvPolynomial.X (1, 1) - 1, MvPolynomial.X (1, 0)}

theorem mem_unipotent_iff {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A) :
    g ∈ zeroLocus unipotentEquations A ↔ (g : Matrix (Fin 2) (Fin 2) A) 0 0 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
  simp [zeroLocus, unipotentEquations, sub_eq_zero]

/-- The unipotent group `U = {(1, t; 0, 1)} ⊆ GL_2`. -/
def unipotent : AlgebraicSubgroup 2 where
  equations := unipotentEquations
  one_mem := by intros; rw [mem_unipotent_iff]; simp
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_unipotent_iff] at hg hh ⊢
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨h1, h2, h3⟩ := hh
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, g1, g2, g3, h1, h2, h3]
  inv_mem := by
    intro A _ _ g hg
    rw [mem_unipotent_iff] at hg ⊢
    obtain ⟨g1, g2, g3⟩ := hg
    have e : ((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) * g = 1 := g.inv_mul
    generalize ((g⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) = M at e ⊢
    have e00 := congrFun (congrFun e 0) 0
    have e10 := congrFun (congrFun e 1) 0
    have e11 := congrFun (congrFun e 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, g1, g3] at e00 e10
    simp [Matrix.mul_apply, Fin.sum_univ_two, g2, e10] at e11
    exact ⟨e00, e11, e10⟩

/-- The unipotent matrix `u(t) = (1, t; 0, 1)`. -/
def unip {R : Type} [CommRing R] (t : R) : GL (Fin 2) R :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem unip_apply {R : Type} [CommRing R] (t : R) :
    (unip t : Matrix (Fin 2) (Fin 2) R) = !![1, t; 0, 1] := rfl

theorem unip_zero {R : Type} [CommRing R] : unip (0 : R) = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [unip_apply]

theorem unip_mem {A : Type} [CommRing A] [Algebra ℚ A] (t : A) : unip t ∈ unipotent.points A := by
  show unip t ∈ zeroLocus unipotentEquations A
  rw [mem_unipotent_iff, unip_apply]
  simp

theorem map_unip {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) :
    Matrix.GeneralLinearGroup.map f (unip t) = unip (f t) :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, unip_apply]

theorem unip_mem_principalCongruenceSubgroup (k : ℤ) (N : ℕ) :
    unip ((k * N : ℤ) : ℚ) ∈ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 2 N :=
  ⟨unip (k * N), MonoidHom.mem_ker.2 (by rw [map_unip]; simp [unip_zero]), by rw [map_unip]; simp⟩

theorem realPlus_le_points {n : ℕ} (G : AlgebraicSubgroup n) : G.realPlus ≤ G.points ℝ := by
  rintro _ ⟨c, -, rfl⟩
  exact c.2

/-- `GL_1(ℚ) ∩ Γ(3) = {1}`: an integral `1 × 1` unit `≡ 1 mod 3` is `1`. -/
theorem eq_one_of_mem_principalCongruenceSubgroup_three {g : GL (Fin 1) ℚ}
    (hg : g ∈ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 1 3) : g = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  have h3 : (((γ : Matrix (Fin 1) (Fin 1) ℤ) 0 0 : ℤ) : ZMod 3) = 1 := by
    have := congrArg (fun M : GL (Fin 1) (ZMod 3) => (M : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 0)
      (MonoidHom.mem_ker.1 hγ)
    simpa [Matrix.GeneralLinearGroup.map] using this
  have hu : (γ : Matrix (Fin 1) (Fin 1) ℤ) *
      ((γ⁻¹ : GL (Fin 1) ℤ) : Matrix (Fin 1) (Fin 1) ℤ) = 1 :=
    γ.mul_inv
  have hu' := congrFun (congrFun hu 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hu'
  have h1 : (γ : Matrix (Fin 1) (Fin 1) ℤ) 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hu' with h | h
    · exact h
    · rw [h] at h3
      exact absurd h3 (by decide)
  have : γ = 1 := Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i; fin_cases j; simpa using h1
  rw [this, map_one]

theorem isCongruenceSubgroup_three (G : AlgebraicSubgroup 1) : G.IsCongruenceSubgroup
    (G.points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 1 3) :=
  ⟨inf_le_left, 3, by norm_num, le_rfl, by rw [Subgroup.relIndex_self]; exact one_ne_zero⟩

/-- For `G = GL_1` (`𝔾_m`) the topology defined by the congruence subgroups is discrete:
`GL_1(ℤ) = {±1}` and `-1 ≢ 1 mod 3`, so `Γ(3) = {1}` and every singleton `{x} = x Γ(3)` is open.
Catalogue: nt-def-topology-on-g-ad-q. -/
theorem congruenceImageTopology_gl_one_eq_bot :
    (glAll 1).congruenceImageTopology ((glAll 1).points ℚ).subtype = ⊥ := by
  refine eq_bot_of_singletons_open fun x => TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨x, (glAll 1).points ℚ ⊓ Matrix.GeneralLinearGroup.principalCongruenceSubgroup 1 3,
      isCongruenceSubgroup_three _, ?_⟩
  ext y
  rw [Set.mem_singleton_iff, Set.mem_smul_set_iff_inv_smul_mem, Subgroup.subgroupOf_map_subtype,
    SetLike.mem_coe, smul_eq_mul]
  constructor
  · rintro rfl
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  · intro h
    exact (inv_mul_eq_one.1 (eq_one_of_mem_principalCongruenceSubgroup_three h.1.2)).symm

/-- For the unipotent group `U ≅ 𝔾_a` the topology is not discrete: `{1}` is not open, since every
`U ∩ Γ(N)` contains `u(N) ≠ 1`.
Catalogue: nt-def-topology-on-g-ad-q. -/
theorem not_isOpen_one_congruenceImageTopology_unipotent :
    ¬ IsOpen[unipotent.congruenceImageTopology (unipotent.points ℚ).subtype]
      ({1} : Set (GL (Fin 2) ℚ)) := by
  intro h
  have key : ∀ s : Set (GL (Fin 2) ℚ),
      IsOpen[unipotent.congruenceImageTopology (unipotent.points ℚ).subtype] s →
      (1 : GL (Fin 2) ℚ) ∈ s → ∃ N : ℕ, 0 < N ∧ ∀ k : ℤ, unip ((k * N : ℤ) : ℚ) ∈ s := by
    intro s hs
    have hs' : TopologicalSpace.GenerateOpen {U : Set (GL (Fin 2) ℚ) |
        ∃ (h : GL (Fin 2) ℚ) (Γ : Subgroup (GL (Fin 2) ℚ)), unipotent.IsCongruenceSubgroup Γ ∧
          U = h • (((Γ.subgroupOf (unipotent.points ℚ)).map (unipotent.points ℚ).subtype :
            Subgroup (GL (Fin 2) ℚ)) : Set (GL (Fin 2) ℚ))} s := hs
    clear hs
    induction hs' with
    | basic u hu =>
      obtain ⟨g, Γ, hΓ, rfl⟩ := hu
      obtain ⟨-, N, hN, hle, -⟩ := hΓ
      intro h1
      refine ⟨N, hN, fun k => ?_⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.subgroupOf_map_subtype, SetLike.mem_coe,
        smul_eq_mul] at h1 ⊢
      rw [mul_one] at h1
      exact Subgroup.mul_mem _ h1
        ⟨hle ⟨unip_mem _, unip_mem_principalCongruenceSubgroup k N⟩, unip_mem _⟩
    | univ => exact fun _ => ⟨1, one_pos, fun _ => Set.mem_univ _⟩
    | inter s t _ _ ihs iht =>
      rintro ⟨h1s, h1t⟩
      obtain ⟨N, hN, hs⟩ := ihs h1s
      obtain ⟨M, hM, ht⟩ := iht h1t
      refine ⟨N * M, Nat.mul_pos hN hM, fun k => ⟨?_, ?_⟩⟩
      · have e : (k * ((N * M : ℕ) : ℤ) : ℤ) = k * M * N := by push_cast; ring
        rw [e]
        exact hs _
      · have e : (k * ((N * M : ℕ) : ℤ) : ℤ) = k * N * M := by push_cast; ring
        rw [e]
        exact ht _
    | sUnion S _ ih =>
      rintro ⟨t, htS, h1t⟩
      obtain ⟨N, hN, ht⟩ := ih t htS h1t
      exact ⟨N, hN, fun k => ⟨t, htS, ht k⟩⟩
  obtain ⟨N, hN, hs⟩ := key _ h (Set.mem_singleton 1)
  have := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
    (Set.mem_singleton_iff.1 (hs 1))
  simp [unip_apply] at this
  omega

/-- The equation `X₀₀² - 1` of `μ₂ ⊆ GL_1`. -/
def muTwoEquations : Set (MvPolynomial (Fin 1 × Fin 1) ℚ) := {MvPolynomial.X (0, 0) ^ 2 - 1}

theorem mem_muTwo_iff {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 1) A) :
    g ∈ zeroLocus muTwoEquations A ↔ (g : Matrix (Fin 1) (Fin 1) A) 0 0 ^ 2 = 1 := by
  simp [zeroLocus, muTwoEquations, sub_eq_zero]

/-- The group `μ₂ = {±1} ⊆ GL_1`. -/
def muTwo : AlgebraicSubgroup 1 where
  equations := muTwoEquations
  one_mem := by intros; rw [mem_muTwo_iff]; simp
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_muTwo_iff] at hg hh ⊢
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, mul_pow, hg, hh, one_mul]
  inv_mem := by
    intro A _ _ g hg
    rw [mem_muTwo_iff] at hg ⊢
    have e := congrFun (congrFun g.inv_mul 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at e
    calc _ = (((g⁻¹ : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) 0 0 *
          (g : Matrix (Fin 1) (Fin 1) A) 0 0) ^ 2 := by rw [mul_pow, hg, mul_one]
      _ = 1 := by rw [e, one_pow]

/-- The equation `X₀₀ - 1` of the trivial group `1 ⊆ GL_1`. -/
def trivEquations : Set (MvPolynomial (Fin 1 × Fin 1) ℚ) := {MvPolynomial.X (0, 0) - 1}

theorem mem_triv_iff {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 1) A) :
    g ∈ zeroLocus trivEquations A ↔ g = 1 := by
  have e : g ∈ zeroLocus trivEquations A ↔ (g : Matrix (Fin 1) (Fin 1) A) 0 0 = 1 := by
    simp [zeroLocus, trivEquations, sub_eq_zero]
  rw [e]
  constructor
  · intro h
    exact Matrix.GeneralLinearGroup.ext fun i j => by fin_cases i; fin_cases j; simpa using h
  · rintro rfl
    simp

/-- The trivial group `1 ⊆ GL_1`. -/
def trivOne : AlgebraicSubgroup 1 where
  equations := trivEquations
  one_mem A _ _ := (mem_triv_iff 1).2 rfl
  mul_mem A _ _ g h hg hh := by
    rw [mem_triv_iff] at *
    rw [hg, hh, one_mul]
  inv_mem A _ _ g hg := by
    rw [mem_triv_iff] at *
    rw [hg, inv_one]

instance : Subsingleton trivOne.realPlus :=
  ⟨fun a b => Subtype.ext (((mem_triv_iff _).1 (realPlus_le_points _ a.2)).trans
    ((mem_triv_iff _).1 (realPlus_le_points _ b.2)).symm)⟩

instance : Subsingleton (trivOne.points ℚ ⊓ integralSubgroup 1 : Subgroup (GL (Fin 1) ℚ)) :=
  ⟨fun a b => Subtype.ext (((mem_triv_iff _).1 a.2.1).trans ((mem_triv_iff _).1 b.2.1).symm)⟩

/-- `μ₂(ℂ)` is commutative: its centre is all of `μ₂(ℂ)`. -/
theorem center_muTwo : Subgroup.center (muTwo.points ℂ) = ⊤ :=
  eq_top_iff.2 fun z _ => Subgroup.mem_center_iff.2 fun g => Subtype.ext <|
    Matrix.GeneralLinearGroup.ext fun i j => by
      fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]

/-- The one-point domain `D = ℂ⁰`. -/
abbrev pointDomain : TopologicalSpace.Opens (Fin 0 → ℂ) := ⟨Set.univ, isOpen_univ⟩

/-- `ℂ⁰` is a bounded symmetric domain. -/
theorem isBoundedSymmetricDomain_point :
    IsBoundedSymmetricDomain (pointDomain : Set (Fin 0 → ℂ)) :=
  ⟨⟨isOpen_univ, ⟨⟨0, trivial⟩, Set.subsingleton_of_subsingleton.isPreconnected⟩,
    fun _ _ => ⟨1, one_mem _, Subsingleton.elim _ _⟩,
    ⟨⟨0, trivial⟩, 1, one_mem _, mul_one 1, rfl,
      Filter.Eventually.of_forall fun _ _ => Subsingleton.elim _ _⟩⟩,
    (Set.toFinite _).isBounded⟩

/-- `ad : μ₂ → 1`, the adjoint quotient of the commutative group `μ₂`. -/
abbrev muTwoAd : ∀ (A : Type) [CommRing A] [Algebra ℚ A], muTwo.points A →* trivOne.points A :=
  fun _ _ _ => 1

/-- `1(ℝ)⁺` acting (trivially) on `ℂ⁰`. -/
abbrev pointAct : trivOne.realPlus →* Equiv.Perm pointDomain := 1

/-- `μ₂` is (vacuously) of noncompact type: `μ₂(ℂ) = {±1}` is finite, so no subgroup of `μ₂` has
infinitely many `ℂ`-points. -/
theorem isNoncompactType_muTwo : muTwo.IsNoncompactType := by
  intro H hle _ hinf _
  refine hinf ((((Set.toFinite ({1, -1} : Set ℂ))).preimage fun g _ h _ hgh =>
    Matrix.GeneralLinearGroup.ext fun i j => by fin_cases i; fin_cases j; exact hgh).subset ?_)
  intro g hg
  have h2 := (mem_muTwo_iff g).1 (hle ℂ hg)
  rw [sq, mul_self_eq_one_iff] at h2
  exact h2

/-- For `μ₂ → 1` acting (trivially) on the point `ℂ⁰`, the trivial group is a level: `ad_ℂ` is onto
`1` with kernel `μ₂(ℂ)`, its centre; `μ₂` is vacuously of noncompact type (`μ₂(ℂ)` is finite); `⊥`
is arithmetic and contains the image of the congruence subgroup `μ₂(ℚ) ∩ Γ(3) = {1}`.
Catalogue: nt-def-connected-shimura-variety. -/
theorem isConnectedShimuraLevel_bot_point : IsConnectedShimuraLevel muTwoAd pointAct ⊥ where
  ad_natural _ _ _ _ _ _ _ _ _ _ := by simp
  surjective_ad y := ⟨1, Subtype.ext ((mem_triv_iff _).1 y.2).symm⟩
  ker_ad := by rw [center_muTwo]; exact MonoidHom.ker_one
  isNoncompactType := isNoncompactType_muTwo
  isBoundedSymmetricDomain := isBoundedSymmetricDomain_point
  continuous_act := continuous_snd
  range_le := by rintro _ ⟨g, rfl⟩; exact one_mem _
  relIndex_ne_zero := by
    rw [Subgroup.relIndex_eq_one.2 fun x _ => MonoidHom.mem_range.2 ⟨1, Subsingleton.elim _ _⟩]
    exact one_ne_zero
  isCompact_ker := Set.subsingleton_of_subsingleton.isCompact
  le_rationalPlus := bot_le
  isArithmetic := ⟨bot_le, by rw [Subgroup.relIndex_bot_left]; exact Nat.card_pos.ne',
    by rw [Subgroup.relIndex_bot_right]; exact one_ne_zero⟩
  exists_congruence := ⟨_, isCongruenceSubgroup_three muTwo,
    fun g hg => (eq_one_of_mem_principalCongruenceSubgroup_three hg.2).symm ▸ one_mem _,
    fun _ _ => by simp⟩
  torsionFree γ hγ _ := by simpa [levelImage] using hγ

section SLTwo

-- `slTwo` here is the one of the witnesses, not `AlgebraicSubgroup.slTwo`.
export NT.Witnesses.AlgebraicGeometry.Shimura.Variety (slTwo mem_slTwo_points)

open NT.Witnesses.AlgebraicGeometry.Shimura.Variety UpperHalfPlane

theorem map_mem_slTwo {q : GL (Fin 2) ℚ} (hq : q ∈ slTwo.points ℚ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q ∈ slTwo.points ℝ := by
  rw [mem_slTwo_points] at hq ⊢
  have e : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = (q : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ) := rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hq, map_one]

/-- The Gram matrix `J` of `2q`, `q(a, b, c) = a² + bc = -det (a, b; c, -a)` on `sl₂`. -/
def formJ (R : Type) [CommRing R] : Matrix (Fin 3) (Fin 3) R := !![2, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The matrix of entry variables `(X_{ij})`. -/
def entryX : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The matrix `Xᵀ J X - J` of polynomials. -/
def formEquations : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  entryXᵀ * formJ _ * entryX - formJ _

/-- The equations `det X = 1`, `Xᵀ J X = J` of `SO(q) ⊆ GL₃`. -/
def soEquations : Set (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  insert (entryX.det - 1) (Set.range fun ij : Fin 3 × Fin 3 => formEquations ij.1 ij.2)

theorem mapMatrix_entryX {A : Type} [CommRing A] [Algebra ℚ A] (g : Matrix (Fin 3) (Fin 3) A) :
    (MvPolynomial.aeval fun ij : Fin 3 × Fin 3 => g ij.1 ij.2).mapMatrix entryX = g := by
  ext i j; simp [entryX]

theorem mapMatrix_formJ {A : Type} [CommRing A] [Algebra ℚ A]
    (f : MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] A) :
    f.mapMatrix (formJ _) = formJ A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [formJ, map_ofNat]

theorem mem_so_iff {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 3) A) :
    g ∈ zeroLocus soEquations A ↔ (g : Matrix (Fin 3) (Fin 3) A).det = 1 ∧
      (g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g = formJ A := by
  set f := MvPolynomial.aeval (R := ℚ) fun ij : Fin 3 × Fin 3 =>
    (g : Matrix (Fin 3) (Fin 3) A) ij.1 ij.2
  have hdet : f (entryX.det - 1) = (g : Matrix (Fin 3) (Fin 3) A).det - 1 := by
    rw [map_sub, map_one, AlgHom.map_det, mapMatrix_entryX]
  have hform : ∀ i j, f (formEquations i j) =
      ((g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g - formJ A) i j := by
    intro i j
    have e : f.mapMatrix formEquations =
        (g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g - formJ A := by
      rw [formEquations, map_sub, map_mul, map_mul, mapMatrix_formJ, AlgHom.mapMatrix_apply
        (M := entryXᵀ), Matrix.transpose_map, ← AlgHom.mapMatrix_apply, mapMatrix_entryX]
    exact congrFun (congrFun e i) j
  simp only [zeroLocus, soEquations, Set.mem_ofPred_eq, Set.forall_mem_insert,
    Set.forall_mem_range, Prod.forall]
  change f _ = 0 ∧ (∀ i j, f (formEquations i j) = 0) ↔ _
  simp only [hdet, hform, Matrix.sub_apply, sub_eq_zero]
  exact and_congr_right fun _ => Matrix.ext_iff

/-- `PGL₂ ≅ SO(q) ⊆ GL₃`, `q(a, b, c) = a² + bc`: the group of `g` with `det g = 1` and
`gᵀ J g = J`, acting on `sl₂ = {(a, b; c, -a)}` in the basis `(1, 0; 0, -1)`, `E₁₂`, `E₂₁`. -/
def pglTwo : AlgebraicSubgroup 3 where
  equations := soEquations
  one_mem A _ _ := (mem_so_iff 1).2 (by simp)
  mul_mem A _ _ g h hg hh := by
    rw [mem_so_iff] at *
    refine ⟨by rw [Units.val_mul, Matrix.det_mul, hg.1, hh.1, one_mul], ?_⟩
    rw [Units.val_mul]
    calc _ = (h : Matrix (Fin 3) (Fin 3) A)ᵀ * ((g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g) *
          h := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = formJ A := by rw [hg.2, hh.2]
  inv_mem A _ _ g hg := by
    rw [mem_so_iff] at *
    have e : ((g⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) * g = 1 := g.inv_mul
    refine ⟨?_, ?_⟩
    · have := congrArg Matrix.det e
      rwa [Matrix.det_mul, hg.1, mul_one, Matrix.det_one] at this
    · have e' : (g : Matrix (Fin 3) (Fin 3) A) * ((g⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A)
          = 1 := g.mul_inv
      generalize ((g⁻¹ : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) = M at e e' ⊢
      calc _ = Mᵀ * ((g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g) * M := by rw [hg.2]
        _ = ((g : Matrix (Fin 3) (Fin 3) A) * M)ᵀ * formJ A *
            ((g : Matrix (Fin 3) (Fin 3) A) * M) :=
            by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = formJ A := by rw [e']; simp

theorem mem_pglTwo_points {A : Type} [CommRing A] [Algebra ℚ A] (g : GL (Fin 3) A) :
    g ∈ pglTwo.points A ↔ (g : Matrix (Fin 3) (Fin 3) A).det = 1 ∧
      (g : Matrix (Fin 3) (Fin 3) A)ᵀ * formJ A * g = formJ A :=
  mem_so_iff g

/-- `M ↦ (X ↦ M X adj M)` on `sl₂`, in coordinates `X = (a, b; c, -a)`; for `det M = 1` this is
the conjugation `X ↦ M X M⁻¹`. -/
def adMat {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0 * M 1 1 + M 0 1 * M 1 0, -(M 0 0 * M 1 0), M 0 1 * M 1 1;
    -(2 * M 0 0 * M 0 1), M 0 0 ^ 2, -(M 0 1 ^ 2);
    2 * M 1 0 * M 1 1, -(M 1 0 ^ 2), M 1 1 ^ 2]

theorem adMat_mul {R : Type} [CommRing R] (M N : Matrix (Fin 2) (Fin 2) R) :
    adMat (M * N) = adMat M * adMat N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMat, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem adMat_one {R : Type} [CommRing R] : adMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMat]

theorem det_adMat {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (adMat M).det = M.det ^ 3 := by
  simp [adMat, Matrix.det_fin_three, Matrix.det_fin_two]; ring

theorem adMat_form {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (adMat M)ᵀ * formJ R * adMat M = M.det ^ 2 • formJ R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adMat, formJ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.det_fin_two] <;> ring

/-- `Ad : GL₂(R) → GL₃(R)`, `g ↦ (X ↦ g X adj g)`. -/
def adGL (R : Type) [CommRing R] : GL (Fin 2) R →* GL (Fin 3) R where
  toFun g := ⟨adMat g, adMat (g⁻¹ : GL (Fin 2) R), by rw [← adMat_mul, g.mul_inv, adMat_one],
    by rw [← adMat_mul, g.inv_mul, adMat_one]⟩
  map_one' := Units.ext adMat_one
  map_mul' g h := Units.ext (adMat_mul _ _)

theorem adGL_val {R : Type} [CommRing R] (g : GL (Fin 2) R) :
    ((adGL R g : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = adMat g := rfl

theorem adGL_mem {A : Type} [CommRing A] [Algebra ℚ A] (g : slTwo.points A) :
    adGL A g ∈ pglTwo.points A := by
  have hg := (mem_slTwo_points A _).1 g.2
  rw [mem_pglTwo_points, adGL_val, det_adMat, adMat_form, hg]
  simp

/-- `ad : SL₂ → PGL₂ = SO(q)`, the conjugation action of `SL₂` on `sl₂`. -/
def pglTwoAd (A : Type) [CommRing A] [Algebra ℚ A] : slTwo.points A →* pglTwo.points A :=
  ((adGL A).comp (slTwo.points A).subtype).codRestrict _ adGL_mem

theorem pglTwoAd_val {A : Type} [CommRing A] [Algebra ℚ A] (g : slTwo.points A) :
    ((pglTwoAd A g : GL (Fin 3) A) : Matrix (Fin 3) (Fin 3) A) = adMat (g : GL (Fin 2) A) := rfl

theorem map_adGL {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin 2) R) :
    Matrix.GeneralLinearGroup.map f (adGL R g) = adGL S (Matrix.GeneralLinearGroup.map f g) :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, adGL_val, adMat, map_ofNat]

theorem pglTwoAd_natural (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (g : slTwo.points A) (g' : slTwo.points B)
    (h : (g' : GL (Fin 2) B) = Matrix.GeneralLinearGroup.map (f : A →+* B) g) :
    (pglTwoAd B g' : GL (Fin 3) B) =
      Matrix.GeneralLinearGroup.map (f : A →+* B) (pglTwoAd A g) := by
  show adGL B g' = _
  rw [h, ← map_adGL]
  rfl

/-- `ad = id : SL₂ → SL₂`: not the adjoint quotient (`not_isConnectedShimuraLevel_slTwo_id`). -/
abbrev slTwoAd : ∀ (A : Type) [CommRing A] [Algebra ℚ A], slTwo.points A →* slTwo.points A :=
  fun A _ _ => MonoidHom.id (slTwo.points A)

/-- `SL₂(ℝ)⁺ = SL₂(ℝ)` acting on the disc `D` by Möbius maps read through the Cayley transform. -/
def slTwoAct : slTwo.realPlus →* Equiv.Perm disc := discAction.comp slTwo.realPlus.subtype

/-- `γ ∈ SL₂(ℤ)` in `GL₂(ℚ)`. -/
abbrev toGLQ (γ : SL(2, ℤ)) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) (Matrix.SpecialLinearGroup.toGL γ)

theorem map_toGLQ (γ : SL(2, ℤ)) : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (toGLQ γ) =
    Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) :=
  Matrix.GeneralLinearGroup.ext fun i j => by simp [Matrix.GeneralLinearGroup.map]

theorem toGLQ_mem_slTwo (γ : SL(2, ℤ)) : toGLQ γ ∈ slTwo.points ℚ := by
  rw [mem_slTwo_points]
  have e : ((toGLQ γ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) := rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, γ.2, map_one]

theorem mem_gammaThree_iff (q : GL (Fin 2) ℚ) :
    q ∈ gammaThree ↔ ∃ γ ∈ CongruenceSubgroup.Gamma 3, toGLQ γ = q := by
  constructor
  · rintro ⟨hq, M, hM, rfl⟩
    have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      have := (mem_slTwo_points ℚ _).1 hq
      have e : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) M : GL (Fin 2) ℚ) :
          Matrix (Fin 2) (Fin 2) ℚ) = (M : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) :=
        rfl
      rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast] at this
      exact_mod_cast this
    refine ⟨(⟨M, hdet⟩ : SL(2, ℤ)), ?_, Matrix.GeneralLinearGroup.ext fun i j => rfl⟩
    refine CongruenceSubgroup.Gamma_mem'.2 ?_
    ext i j
    have := congrArg (fun g : GL (Fin 2) (ZMod 3) => (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j)
      (MonoidHom.mem_ker.1 hM)
    simp only [Matrix.GeneralLinearGroup.map] at this
    exact this
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨toGLQ_mem_slTwo γ, Matrix.SpecialLinearGroup.toGL γ, ?_, rfl⟩
    refine MonoidHom.mem_ker.2 ?_
    rw [CongruenceSubgroup.Gamma_mem'] at hγ
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    have := congrArg (fun g : SL(2, ZMod 3) => (g : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j) hγ
    simpa [Matrix.GeneralLinearGroup.map] using this

/-- The Cayley transform `ℍ ≃ₜ D`. -/
def cayleyHomeomorph : ℍ ≃ₜ disc where
  toEquiv := cayleyEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_coe.sub continuous_const).div (continuous_coe.add continuous_const)
      fun z => add_I_ne_zero z.im_pos
  continuous_invFun := by
    refine Continuous.upperHalfPlaneMk ?_ _
    have hz : Continuous fun w : disc => (w : ℂ) := continuous_subtype_val
    exact (continuous_const.mul (continuous_const.add hz)).div (continuous_const.sub hz)
      fun w => one_sub_ne_zero w.2

theorem discAction_cayley (g : GL (Fin 2) ℝ) (z : ℍ) :
    discAction g (cayleyHomeomorph z) = cayleyHomeomorph (g • z) := by
  show cayleyEquiv (g • cayleyEquiv.symm (cayleyEquiv z)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- `i` and `2i` are not `Γ(3)`-equivalent: `Im(γ i) = 1/(c² + d²) ≠ 2`. -/
theorem mk_I_ne_mk_two_I : (Quotient.mk'' I : MulAction.orbitRel.Quotient
    (CongruenceSubgroup.Gamma 3) ℍ) ≠ Quotient.mk'' (⟨2 * Complex.I, by simp⟩ : ℍ) := by
  intro h
  obtain ⟨γ, hγ⟩ := Quotient.eq''.1 h.symm
  have hγ' : (γ : SL(2, ℤ)) • I = (⟨2 * Complex.I, by simp⟩ : ℍ) := hγ
  have him := congrArg UpperHalfPlane.im hγ'
  rw [ModularGroup.sl_moeb, UpperHalfPlane.im_smul_eq_div_normSq] at him
  simp [UpperHalfPlane.denom, Complex.normSq_apply] at him
  generalize ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = d at him
  generalize ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c at him
  have h2 : ((2 * (d * d + c * c) : ℤ) : ℝ) = 1 := by
    push_cast
    rw [inv_eq_iff_eq_inv.1 him]
    norm_num
  have := congrArg (· % 2) (by exact_mod_cast h2 : (2 * (d * d + c * c) : ℤ) = 1)
  simp at this

/-- `w = Ad(diag(1, -1)) = diag(1, -1, -1) ∈ PGL₂`. -/
def wMat (R : Type) [CommRing R] : GL (Fin 3) R :=
  ⟨!![1, 0, 0; 0, -1, 0; 0, 0, -1], !![1, 0, 0; 0, -1, 0; 0, 0, -1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]⟩

theorem wMat_mem (A : Type) [CommRing A] [Algebra ℚ A] : wMat A ∈ pglTwo.points A := by
  rw [mem_pglTwo_points]
  refine ⟨by simp [wMat, Matrix.det_fin_three], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wMat, formJ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem map_wMat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Matrix.GeneralLinearGroup.map f (wMat R) = wMat S :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map, wMat]

/-- For `g ∈ SO(q)(ℝ)`, `g` maps `v = (0, -1, 1)` (`i ∈ ℍ`, `q(v) = -1`) to a vector with nonzero
last coordinate: `q(g v) = -1` forbids `(g v)₂ = 0`. -/
theorem sheet_ne_zero (g : pglTwo.points ℝ) :
    ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 -
      ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ≠ 0 := by
  have h := ((mem_pglTwo_points _).1 g.2).2
  have e11 := congrFun (congrFun h 1) 1
  have e22 := congrFun (congrFun h 2) 2
  have e12 := congrFun (congrFun h 1) 2
  simp [formJ, Matrix.mul_apply, Fin.sum_univ_succ] at e11 e22 e12
  generalize ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = M at e11 e22 e12 ⊢
  intro h0
  have hq : (M 0 2 - M 0 1) ^ 2 + (M 1 2 - M 1 1) * (M 2 2 - M 2 1) = -1 := by
    linear_combination (e11 + e22) / 2 - e12
  rw [h0, mul_zero, add_zero] at hq
  nlinarith [sq_nonneg (M 0 2 - M 0 1)]

/-- `w ∉ PGL₂(ℝ)⁺`: `w` exchanges the two sheets of `q = -1` (`w v = -v`), the identity component
does not (`sheet_ne_zero`). -/
theorem wMat_not_mem_realPlus : wMat ℝ ∉ pglTwo.realPlus := by
  rintro ⟨c, hc, hcw⟩
  set f : pglTwo.points ℝ → ℝ := fun g => ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 -
    ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 1
  have hf : Continuous f :=
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 2 2).sub
      ((Units.continuous_val.comp continuous_subtype_val).matrix_elem 2 1)
  have himg : IsPreconnected (f '' connectedComponent 1) :=
    isPreconnected_connectedComponent.image f hf.continuousOn
  have h1 : (1 : ℝ) ∈ f '' connectedComponent 1 := ⟨1, mem_connectedComponent, by simp [f]⟩
  have hw : (-1 : ℝ) ∈ f '' connectedComponent 1 := ⟨c, hc, by
    have hcw' : (c : GL (Fin 3) ℝ) = wMat ℝ := hcw
    simp [f, hcw', wMat]⟩
  obtain ⟨s, -, hs⟩ := (isPreconnected_iff_ordConnected.1 himg).out hw h1
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1) 1)
  exact sheet_ne_zero s hs

/-- `PGL₂(ℤ) = PGL₂(ℚ) ∩ GL₃(ℤ)` (arithmetic, containing the congruence subgroup `Ad Γ(3)`) is not a
level of `(SL₂, D)` with `G^ad = PGL₂`, whatever the action on `D`: it contains `w`, whose
determinant `-1` class is not in `PGL₂(ℝ)⁺` (Milne's `Γ ⊆ G^ad(ℚ)⁺`).
Catalogue: nt-def-connected-shimura-variety. -/
theorem not_isConnectedShimuraLevel_pglTwo_integral (actD : pglTwo.realPlus →* Equiv.Perm disc) :
    ¬ IsConnectedShimuraLevel pglTwoAd actD (pglTwo.points ℚ ⊓ integralSubgroup 3) := by
  intro h
  have hw : wMat ℚ ∈ pglTwo.points ℚ ⊓ integralSubgroup 3 := ⟨wMat_mem ℚ, wMat ℤ, map_wMat _⟩
  have hR : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (wMat ℚ) ∈ pglTwo.realPlus :=
    (h.le_rationalPlus hw).2
  rw [map_wMat] at hR
  exact wMat_not_mem_realPlus hR

/-- `Ad(Γ) ⊆ PGL₂(ℚ)` for `Γ ⊆ GL₂(ℚ)` (through `Γ ∩ SL₂(ℚ)`), as a subgroup of `GL₃(ℚ)`. -/
def adImage (Γ : Subgroup (GL (Fin 2) ℚ)) : Subgroup (GL (Fin 3) ℚ) :=
  ((Γ.subgroupOf (slTwo.points ℚ)).map (pglTwoAd ℚ)).map (pglTwo.points ℚ).subtype

theorem mem_adImage {Γ : Subgroup (GL (Fin 2) ℚ)} {y : GL (Fin 3) ℚ} : y ∈ adImage Γ ↔
    ∃ γ : slTwo.points ℚ, (γ : GL (Fin 2) ℚ) ∈ Γ ∧ (pglTwoAd ℚ γ : GL (Fin 3) ℚ) = y := by
  simp only [adImage, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩

/-- An action of `PGL₂(ℝ)⁺` on `D` is the Möbius action: `Ad(h)` acts as `h ∈ SL₂(ℝ)` does. -/
def IsMoebius (actD : pglTwo.realPlus →* Equiv.Perm disc) : Prop :=
  ∀ (h : slTwo.points ℝ) (hh : (pglTwoAd ℝ h : GL (Fin 3) ℝ) ∈ pglTwo.realPlus),
    actD ⟨_, hh⟩ = discAction (h : GL (Fin 2) ℝ)

theorem IsMoebius.apply {actD : pglTwo.realPlus →* Equiv.Perm disc} (hc : IsMoebius actD)
    (x : pglTwo.realPlus) (h : slTwo.points ℝ) (e : (x : GL (Fin 3) ℝ) = pglTwoAd ℝ h) :
    actD x = discAction (h : GL (Fin 2) ℝ) := by
  obtain ⟨x, hx⟩ := x
  change x = _ at e
  subst e
  exact hc h hx

/-- `γ ∈ SL₂(ℚ)` in `SL₂(ℝ)`. -/
def realSL (γ : slTwo.points ℚ) : slTwo.points ℝ := ⟨_, map_mem_slTwo γ.2⟩

theorem map_pglTwoAd (γ : slTwo.points ℚ) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (pglTwoAd ℚ γ : GL (Fin 3) ℚ) =
      pglTwoAd ℝ (realSL γ) :=
  (pglTwoAd_natural ℚ ℝ (Algebra.ofId ℚ ℝ) γ (realSL γ) rfl).symm

/-- For a Möbius action and `Ad Γ ⊆ PGL₂(ℚ)⁺`, the image `N` of `Ad Γ` in `Perm D` is the set of
Möbius maps of `Γ ∩ SL₂(ℚ)`. -/
theorem mem_levelImage_iff {actD : pglTwo.realPlus →* Equiv.Perm disc} (hc : IsMoebius actD)
    {Γ : Subgroup (GL (Fin 2) ℚ)} (hΓ : adImage Γ ≤ pglTwo.rationalPlus) (n : Equiv.Perm disc) :
    n ∈ levelImage actD (adImage Γ) ↔ ∃ γ : slTwo.points ℚ, (γ : GL (Fin 2) ℚ) ∈ Γ ∧
      discAction (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (γ : GL (Fin 2) ℚ)) = n := by
  constructor
  · rintro ⟨x, ⟨y, hy, hyx⟩, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_adImage.1 hy
    exact ⟨γ, hγ, (hc.apply x (realSL γ) (hyx.symm.trans (map_pglTwoAd γ))).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hy : (pglTwoAd ℚ γ : GL (Fin 3) ℚ) ∈ adImage Γ := mem_adImage.2 ⟨γ, hγ, rfl⟩
    refine ⟨⟨_, (hΓ hy).2⟩, ⟨_, hy, rfl⟩, ?_⟩
    exact hc.apply _ (realSL γ) (map_pglTwoAd γ)

/-- `SL₂(ℤ)` gives no level of `(SL₂, D)` with `G^ad = PGL₂` and a Möbius action: `Ad S` acts on
`D` by `z ↦ -z`, a nontrivial element of order `2` of the image `N`.
Catalogue: nt-def-connected-shimura-variety. -/
theorem not_isConnectedShimuraLevel_of_torsion (actD : pglTwo.realPlus →* Equiv.Perm disc)
    (hc : IsMoebius actD) :
    ¬ IsConnectedShimuraLevel pglTwoAd actD (adImage (slTwo.points ℚ ⊓ integralSubgroup 2)) := by
  intro h
  have hS : discAction (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
      (Int.castRingHom ℝ) ModularGroup.S)) ∈
        levelImage actD (adImage (slTwo.points ℚ ⊓ integralSubgroup 2)) := by
    rw [mem_levelImage_iff hc h.le_rationalPlus, ← map_toGLQ]
    exact ⟨⟨_, toGLQ_mem_slTwo _⟩, ⟨toGLQ_mem_slTwo _, _, rfl⟩, rfl⟩
  have hfin : IsOfFinOrder (discAction (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S))) := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow]
    have : ModularGroup.S ^ 4 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_succ, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, map_one, map_one, map_one]
  have h1 := h.torsionFree _ hS hfin
  have hdet : ((Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
      ModularGroup.S) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    simp [ModularGroup.coe_S, Matrix.det_fin_two]
  rcases eq_one_or_neg_one_of_discAction hdet h1 with e | e
  · have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) e
    simp [ModularGroup.coe_S] at this
  · have := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) e
    simp [ModularGroup.coe_S] at this

theorem exists_of_mem_levelImage {actD : pglTwo.realPlus →* Equiv.Perm disc}
    (hc : IsMoebius actD) (hΓ : adImage gammaThree ≤ pglTwo.rationalPlus) {n : Equiv.Perm disc}
    (hn : n ∈ levelImage actD (adImage gammaThree)) :
    ∃ γ ∈ CongruenceSubgroup.Gamma 3, discAction (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) = n := by
  obtain ⟨q, hq, rfl⟩ := (mem_levelImage_iff hc hΓ n).1 hn
  obtain ⟨γ, hγ, hγq⟩ := (mem_gammaThree_iff _).1 hq
  refine ⟨γ, hγ, ?_⟩
  rw [← map_toGLQ, hγq]

theorem discAction_mem_levelImage {actD : pglTwo.realPlus →* Equiv.Perm disc}
    (hc : IsMoebius actD) (hΓ : adImage gammaThree ≤ pglTwo.rationalPlus) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) : discAction (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) ∈
        levelImage actD (adImage gammaThree) := by
  rw [mem_levelImage_iff hc hΓ, ← map_toGLQ]
  exact ⟨⟨_, toGLQ_mem_slTwo γ⟩, (mem_gammaThree_iff _).2 ⟨γ, hγ, rfl⟩, rfl⟩

/-- `D(Ad Γ(3)) ≃ₜ Γ(3)\ℍ`, induced by the Cayley transform, for a Möbius action. -/
def gammaThreeHomeomorph (actD : pglTwo.realPlus →* Equiv.Perm disc) (hc : IsMoebius actD)
    (hΓ : adImage gammaThree ≤ pglTwo.rationalPlus) :
    MulAction.orbitRel.Quotient (levelImage actD (adImage gammaThree)) disc ≃ₜ
      MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma 3) ℍ where
  toFun := Quotient.map' cayleyHomeomorph.symm fun a b ⟨n, hn⟩ => by
    obtain ⟨γ, hγ, hγn⟩ := exists_of_mem_levelImage hc hΓ n.2
    refine ⟨⟨γ, hγ⟩, cayleyHomeomorph.injective ?_⟩
    change cayleyHomeomorph (γ • cayleyHomeomorph.symm b) =
      cayleyHomeomorph (cayleyHomeomorph.symm a)
    rw [Homeomorph.apply_symm_apply, ModularGroup.sl_moeb, ← discAction_cayley,
      Homeomorph.apply_symm_apply, hγn]
    exact hn
  invFun := Quotient.map' cayleyHomeomorph fun x y ⟨γ, hγ⟩ => by
    refine ⟨⟨_, discAction_mem_levelImage hc hΓ γ.2⟩, ?_⟩
    change discAction _ (cayleyHomeomorph y) = cayleyHomeomorph x
    rw [discAction_cayley, ← ModularGroup.sl_moeb]
    exact congrArg cayleyHomeomorph hγ
  left_inv q := Quotient.inductionOn' q fun x =>
    congrArg Quotient.mk'' (cayleyHomeomorph.apply_symm_apply x)
  right_inv q := Quotient.inductionOn' q fun x =>
    congrArg Quotient.mk'' (cayleyHomeomorph.symm_apply_apply x)
  continuous_toFun := cayleyHomeomorph.symm.continuous.quotient_map' _
  continuous_invFun := cayleyHomeomorph.continuous.quotient_map' _

/-- Test, the modular-curve half (Milne, Example 4.14(a)): for `(SL₂, D)` with `G^ad = PGL₂`,
`ad` the conjugation action and any Möbius action of `PGL₂(ℝ)⁺` on `D`, if `Ad Γ(3)` is a level then
`D(Ad Γ(3)) ≃ₜ Γ(3)\ℍ` for Mathlib's action of `SL(2, ℤ)` on `ℍ`: the modular curve `Y(3)`.
Catalogue: nt-def-connected-shimura-variety. -/
theorem connectedShimuraVariety_pglTwo_gammaThree_of_isMoebius
    (actD : pglTwo.realPlus →* Equiv.Perm disc) (hc : IsMoebius actD)
    (h : IsConnectedShimuraLevel pglTwoAd actD (adImage gammaThree)) :
    Nonempty ((connectedShimuraVariety pglTwoAd actD).obj ⟨adImage gammaThree, h⟩ ≃ₜ
      MulAction.orbitRel.Quotient (CongruenceSubgroup.Gamma 3) ℍ) :=
  ⟨gammaThreeHomeomorph actD hc h.le_rationalPlus⟩

/-- `D(Ad Γ(3))` is not a point, although `PGL₂(ℝ)⁺` acts transitively on `D`: `D(Γ)` is the
quotient by the image `N` of `Γ`, not by `G^ad(ℝ)⁺`.
Catalogue: nt-def-connected-shimura-variety. -/
theorem nontrivial_connectedShimuraVariety_pglTwo_gammaThree
    (actD : pglTwo.realPlus →* Equiv.Perm disc) (hc : IsMoebius actD)
    (h : IsConnectedShimuraLevel pglTwoAd actD (adImage gammaThree)) :
    Nontrivial ((connectedShimuraVariety pglTwoAd actD).obj ⟨adImage gammaThree, h⟩) :=
  ⟨⟨(gammaThreeHomeomorph actD hc h.le_rationalPlus).symm (Quotient.mk'' I),
    (gammaThreeHomeomorph actD hc h.le_rationalPlus).symm (Quotient.mk'' ⟨2 * Complex.I, by simp⟩),
    fun e => mk_I_ne_mk_two_I ((gammaThreeHomeomorph actD hc h.le_rationalPlus).symm.injective e)⟩⟩

/-- `(SL₂, SL₂, id)` has no level at all: `ad = id` is not the adjoint quotient, since
`-1 ∈ Z(SL₂(ℂ))` but `ker ad_ℂ = 1`.
Catalogue: nt-def-connected-shimura-variety. -/
theorem not_isConnectedShimuraLevel_slTwo_id (Γ : Subgroup (GL (Fin 2) ℚ)) :
    ¬ IsConnectedShimuraLevel slTwoAd slTwoAct Γ := by
  intro h
  have hneg : (-1 : GL (Fin 2) ℂ) ∈ slTwo.points ℂ := by
    rw [mem_slTwo_points]
    simp [Matrix.det_fin_two]
  have hz : (⟨-1, hneg⟩ : slTwo.points ℂ) ∈ Subgroup.center (slTwo.points ℂ) :=
    Subgroup.mem_center_iff.2 fun g => Subtype.ext (by simp)
  rw [← h.ker_ad, MonoidHom.mem_ker] at hz
  have := congrArg
    (fun g : slTwo.points ℂ => ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hz
  norm_num at this

theorem fin2_eq {R : Type} {a b c d a' b' c' d' : R} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  subst ha hb hc hd; rfl

/-- `f(u(X))` for a polynomial `f` in the matrix entries. -/
noncomputable def unipPoly (f : MvPolynomial (Fin 2 × Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 =>
    (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ij.1 ij.2) f

theorem aeval_unip {A : Type} [CommRing A] [Algebra ℚ A] (t : A)
    (f : MvPolynomial (Fin 2 × Fin 2) ℚ) :
    MvPolynomial.aeval (fun ij : Fin 2 × Fin 2 => (unip t : Matrix (Fin 2) (Fin 2) A) ij.1 ij.2) f
      = Polynomial.aeval t (unipPoly f) := by
  have e : (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 =>
      (unip t : Matrix (Fin 2) (Fin 2) A) ij.1 ij.2) =
      (Polynomial.aeval t).comp (MvPolynomial.aeval fun ij : Fin 2 × Fin 2 =>
        (!![1, Polynomial.X; 0, 1] : Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) ij.1 ij.2) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [unip_apply]
  rw [e]; rfl

/-- A `2 × 2` matrix of determinant `1` as an element of `GL₂`, with inverse its adjugate. -/
def slGL {R : Type} [CommRing R] (P : Matrix (Fin 2) (Fin 2) R) (hP : P.det = 1) :
    GL (Fin 2) R :=
  ⟨P, P.adjugate, by rw [Matrix.mul_adjugate, hP, one_smul],
    by rw [Matrix.adjugate_mul, hP, one_smul]⟩

/-- `SL₂` is of noncompact type. A normal `H ⊆ SL₂` with `H(ℂ)` infinite contains a noncentral
element, hence (conjugating to upper triangular form and taking a commutator or a square) some
`u(s)`, `s ≠ 0`, and so `u(k² s)` for every `k ≥ 1`; each equation of `H` then vanishes at `u(t)`
for infinitely many `t`, hence for all `t`, so `H(ℝ) ∋ u(t)` is unbounded.
Catalogue: nt-def-connected-shimura-variety. -/
theorem isNoncompactType_slTwo : slTwo.IsNoncompactType := by
  intro H hle hnorm hinf hcpt
  set S : Set (Matrix (Fin 2) (Fin 2) ℂ) := {M | ∃ g ∈ H.points ℂ, (g : Matrix _ _ ℂ) = M}
    with hSdef
  have hdet : ∀ M ∈ S, M.det = 1 := by
    rintro _ ⟨g, hg, rfl⟩
    exact (mem_slTwo_points ℂ g).1 (hle ℂ hg)
  have hconj : ∀ M ∈ S, ∀ P : Matrix (Fin 2) (Fin 2) ℂ, P.det = 1 → P * M * P.adjugate ∈ S := by
    rintro _ ⟨g, hg, rfl⟩ P hP
    exact ⟨_, hnorm ℂ (slGL P hP) ((mem_slTwo_points ℂ _).2 hP) g hg, rfl⟩
  have hmul : ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact ⟨g * h, (H.points ℂ).mul_mem hg hh, rfl⟩
  have hinv : ∀ M ∈ S, M.adjugate ∈ S := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g⁻¹, (H.points ℂ).inv_mem hg, ?_⟩
    have h1 := (mem_slTwo_points ℂ g).1 (hle ℂ hg)
    rw [Matrix.coe_units_inv, Matrix.inv_def, h1, Ring.inverse_one, one_smul]
  obtain ⟨M, hMS, hM1, hM2⟩ : ∃ M ∈ S, M ≠ 1 ∧ M ≠ -1 := by
    by_contra hc
    push Not at hc
    refine hinf ((Set.toFinite ({1, -1} : Set (GL (Fin 2) ℂ))).subset fun g hg => ?_)
    by_cases h : (g : Matrix (Fin 2) (Fin 2) ℂ) = 1
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext (by rw [hc _ ⟨g, hg, rfl⟩ h, Units.val_neg, Units.val_one]))
  rw [Matrix.eta_fin_two M] at hMS hM1 hM2
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set d := M 1 1
  obtain ⟨α, β, δ, hN, hne⟩ : ∃ α β δ : ℂ, !![α, β; 0, δ] ∈ S ∧ (β ≠ 0 ∨ α ≠ δ) := by
    by_cases hb : b = 0
    · have hW := hconj _ hMS !![0, -1; 1, 0] (by simp [Matrix.det_fin_two_of])
      rw [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two] at hW
      refine ⟨d, -c, a, ?_, ?_⟩
      · convert hW using 1
        exact fin2_eq (by ring) (by ring) (by rw [hb]; ring) (by ring)
      · by_contra h
        push Not at h
        have hc0 : c = 0 := neg_eq_zero.1 h.1
        have had : d * d = 1 := by
          have := hdet _ hMS
          rw [Matrix.det_fin_two_of, hb, hc0, ← h.2] at this
          linear_combination this
        rcases mul_self_eq_one_iff.1 had with h1 | h1
        · exact hM1 (by rw [hb, hc0, ← h.2, h1]; exact (Matrix.one_fin_two).symm)
        · refine hM2 ?_
          rw [hb, hc0, ← h.2, h1]
          ext i j; fin_cases i <;> fin_cases j <;> simp
    · obtain ⟨t, ht⟩ := exists_quadratic_eq_zero (neg_ne_zero.2 hb)
        (IsAlgClosed.exists_eq_mul_self (discrim (-b) (a - d) c))
      have hL := hconj _ hMS !![1, 0; t, 1] (by simp [Matrix.det_fin_two_of])
      rw [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two] at hL
      refine ⟨a - t * b, b, t * b + d, ?_, Or.inl hb⟩
      convert hL using 1
      exact fin2_eq (by ring) (by ring) (by linear_combination -ht) (by ring)
  have hαδ : α * δ = 1 := by
    have := hdet _ hN
    rw [Matrix.det_fin_two_of] at this
    linear_combination this
  have hα : α ≠ 0 := left_ne_zero_of_mul_eq_one hαδ
  obtain ⟨s, hs, hU⟩ : ∃ s : ℂ, s ≠ 0 ∧ !![1, s; 0, 1] ∈ S := by
    by_cases hδ : α = δ
    · have hβ : β ≠ 0 := hne.resolve_right (not_not.2 hδ)
      have h2 := hmul _ hN _ hN
      rw [Matrix.mul_fin_two] at h2
      refine ⟨α * β + β * δ, ?_, ?_⟩
      · rw [← hδ, show α * β + β * α = 2 * α * β by ring]
        exact mul_ne_zero (mul_ne_zero two_ne_zero hα) hβ
      · convert h2 using 1
        have hαα : α * α = 1 := by rw [← hδ] at hαδ; exact hαδ
        exact fin2_eq (by linear_combination -hαα) (by ring) (by ring)
          (by linear_combination -hαα + (α + δ) * hδ)
    · have hC := hmul _ hN _ (hconj _ (hinv _ hN) !![1, 1; 0, 1] (by simp [Matrix.det_fin_two_of]))
      rw [Matrix.adjugate_fin_two_of, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two,
        Matrix.mul_fin_two, Matrix.mul_fin_two] at hC
      refine ⟨α * (α - δ), mul_ne_zero hα (sub_ne_zero.2 hδ), ?_⟩
      convert hC using 1
      exact fin2_eq (by linear_combination -hαδ) (by ring) (by ring) (by linear_combination -hαδ)
  have hT : ∀ k : ℕ, unip (((k : ℂ) + 1) ^ 2 * s) ∈ H.points ℂ := by
    intro k
    have hk : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have hD := hconj _ hU !![(k : ℂ) + 1, 0; 0, ((k : ℂ) + 1)⁻¹]
      (by simp [Matrix.det_fin_two_of, hk])
    rw [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two] at hD
    obtain ⟨g, hg, hgD⟩ := hD
    convert hg using 1
    refine Units.ext ?_
    rw [hgD, unip_apply]
    exact fin2_eq (by field_simp; ring) (by field_simp; ring) (by ring)
      (by field_simp; ring)
  have hzero : ∀ f ∈ H.equations, unipPoly f = 0 := by
    intro f hf
    apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [Polynomial.map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k : ℂ) + 1) ^ 2 * s)
      (fun k m hkm => ?_) fun k => ?_
    · have h1 : (((k + 1) ^ 2 : ℕ) : ℂ) = (((m + 1) ^ 2 : ℕ) : ℂ) := by
        push_cast; exact mul_right_cancel₀ hs hkm
      have h2 := Nat.pow_left_injective two_ne_zero (Nat.cast_injective h1)
      simpa using h2
    · have h0 := hT k f hf
      change MvPolynomial.aeval _ f = 0 at h0
      rw [aeval_unip] at h0
      change Polynomial.eval _ _ = 0
      rw [Polynomial.eval_map_algebraMap]
      exact h0
  have hall : ∀ t : ℝ, unip t ∈ H.points ℝ := by
    intro t f hf
    rw [aeval_unip, hzero f hf, map_zero]
  have hcont : Continuous fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 :=
    Units.continuous_val.matrix_elem 0 1
  obtain ⟨B, hB⟩ := (hcpt.image hcont).bddAbove
  have := hB (Set.mem_image_of_mem _ (hall (|B| + 1)))
  simp only [unip_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at this
  linarith [le_abs_self B]

end SLTwo

/-- The equations of `SO(2) ⊆ GL₂`. -/
def soTwoEquations : Set (MvPolynomial (Fin 2 × Fin 2) ℚ) :=
  {MvPolynomial.X (0, 0) - MvPolynomial.X (1, 1), MvPolynomial.X (0, 1) + MvPolynomial.X (1, 0),
    MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (1, 0) ^ 2 - 1}

theorem mem_soTwo_iff {A : Type} [CommRing A] [Algebra ℚ A] {g : GL (Fin 2) A} :
    g ∈ zeroLocus soTwoEquations A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 - (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) A) 1 0 ^ 2 - 1 = 0 := by
  simp only [zeroLocus, soTwoEquations, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub, map_add, map_pow, map_one,
    MvPolynomial.aeval_X]

/-- `SO(2) ⊆ GL₂`, the rotations `(a, -b; b, a)`, `a² + b² = 1`: `SO(2)(ℝ)` is the circle. -/
def soTwo : AlgebraicSubgroup 2 where
  equations := soTwoEquations
  one_mem := by intro A _ _; rw [mem_soTwo_iff]; simp
  mul_mem := by
    intro A _ _ g h hg hh
    rw [mem_soTwo_iff] at hg hh ⊢
    obtain ⟨g1, g2, g3⟩ := hg
    obtain ⟨h1, h2, h3⟩ := hh
    have e1 : (g : Matrix (Fin 2) (Fin 2) A) 1 1 = (g : Matrix (Fin 2) (Fin 2) A) 0 0 :=
      (sub_eq_zero.1 g1).symm
    have e2 : (g : Matrix (Fin 2) (Fin 2) A) 0 1 = -(g : Matrix (Fin 2) (Fin 2) A) 1 0 :=
      eq_neg_of_add_eq_zero_left g2
    have f1 : (h : Matrix (Fin 2) (Fin 2) A) 1 1 = (h : Matrix (Fin 2) (Fin 2) A) 0 0 :=
      (sub_eq_zero.1 h1).symm
    have f2 : (h : Matrix (Fin 2) (Fin 2) A) 0 1 = -(h : Matrix (Fin 2) (Fin 2) A) 1 0 :=
      eq_neg_of_add_eq_zero_left h2
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [e1, e2, f1, f2]
    refine ⟨by ring, by ring, ?_⟩
    linear_combination ((h : Matrix (Fin 2) (Fin 2) A) 0 0 ^ 2 +
      (h : Matrix (Fin 2) (Fin 2) A) 1 0 ^ 2) * g3 + h3
  inv_mem := by
    intro A _ _ g hg
    rw [mem_soTwo_iff] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    have hdet : (g : Matrix (Fin 2) (Fin 2) A).det = 1 := by
      rw [Matrix.det_fin_two]
      linear_combination h3 - (g : Matrix (Fin 2) (Fin 2) A) 0 0 * h1 -
        (g : Matrix (Fin 2) (Fin 2) A) 1 0 * h2
    rw [Matrix.coe_units_inv, Matrix.inv_def, hdet, Ring.inverse_one, one_smul,
      Matrix.adjugate_fin_two]
    change (g : Matrix (Fin 2) (Fin 2) A) 1 1 - (g : Matrix (Fin 2) (Fin 2) A) 0 0 = 0 ∧
      -(g : Matrix (Fin 2) (Fin 2) A) 0 1 + -(g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) A) 1 1 ^ 2 + (-(g : Matrix (Fin 2) (Fin 2) A) 1 0) ^ 2 - 1 = 0
    refine ⟨by linear_combination -h1, by linear_combination -h2, ?_⟩
    linear_combination h3 - ((g : Matrix (Fin 2) (Fin 2) A) 0 0 +
      (g : Matrix (Fin 2) (Fin 2) A) 1 1) * h1

/-- The rotation `(a, -b; b, a)` for `a² + b² = 1`, with inverse `(a, b; -b, a)`. -/
def rotation {A : Type} [CommRing A] (a b : A) (h : a ^ 2 + b ^ 2 = 1) : GL (Fin 2) A :=
  ⟨!![a, -b; b, a], !![a, b; -b, a], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h⟩

theorem rotation_mem {A : Type} [CommRing A] [Algebra ℚ A] (a b : A) (h : a ^ 2 + b ^ 2 = 1) :
    rotation a b h ∈ soTwo.points A := by
  show _ ∈ zeroLocus soTwoEquations A
  rw [mem_soTwo_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rotation]
  linear_combination h

/-- `SO(2)` is of compact type: `SO(2)(ℝ)` is the image of the unit circle. -/
theorem isCompactType_soTwo : soTwo.IsCompactType := by
  have hS : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_Icc ((-1 : ℝ), (-1 : ℝ)) (1, 1)).subset fun p hp => ?_
    have hp : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩,
      ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.1]⟩⟩
  have : CompactSpace {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := isCompact_iff_compactSpace.1 hS
  have hset : (soTwo.points ℝ : Set (GL (Fin 2) ℝ)) =
      Set.range fun p : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} => rotation p.1.1 p.1.2 p.2 := by
    ext g
    constructor
    · intro hg
      obtain ⟨h1, h2, h3⟩ := mem_soTwo_iff.1 hg
      refine ⟨⟨((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0),
        (by linear_combination h3 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 = 1)⟩, ?_⟩
      refine Matrix.GeneralLinearGroup.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [rotation] <;>
        first | linear_combination h2 | linear_combination -h2 | linear_combination h1
    · rintro ⟨p, rfl⟩
      exact rotation_mem _ _ _
  rw [IsCompactType, hset]
  refine isCompact_range (Units.continuous_iff.2 ⟨?_, ?_⟩) <;>
    refine continuous_matrix fun i j => ?_ <;>
    fin_cases i <;> fin_cases j <;> simp [rotation] <;> fun_prop

/-- `SO(2)` is not of noncompact type: it is a normal subgroup of itself, of positive dimension
(`SO(2)(ℂ)` is infinite), whose real points are compact. -/
theorem not_isNoncompactType_soTwo : ¬ soTwo.IsNoncompactType := by
  intro h
  have hinj : Set.InjOn (fun θ : ℝ => rotation (Real.cos θ : ℂ) (Real.sin θ : ℂ)
      (by exact_mod_cast Real.cos_sq_add_sin_sq θ)) (Set.Icc 0 Real.pi) := by
    intro x hx y hy hxy
    have := congrArg (fun g : GL (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hxy
    simp [rotation] at this
    exact Real.injOn_cos hx hy (by exact_mod_cast this)
  have hinf : (soTwo.points ℂ : Set (GL (Fin 2) ℂ)).Infinite := by
    refine (Set.Infinite.image hinj (Set.Icc_infinite Real.pi_pos)).mono ?_
    rintro _ ⟨θ, -, rfl⟩
    exact rotation_mem _ _ _
  refine h soTwo (fun _ _ _ => le_rfl) ?_ hinf isCompactType_soTwo
  intro A _ _ g hg k hk
  exact (soTwo.points A).mul_mem ((soTwo.points A).mul_mem hg hk) ((soTwo.points A).inv_mem hg)

/-- Non-instance: a datum whose group is of compact type has no level, whatever `G^ad`, `ad`, `D`
and the action. For `G = SO(2)`, `G^ad = 1`, `ad` trivial and `D = ℂ⁰` every other condition
holds at `Γ = ⊥` (as for `isConnectedShimuraLevel_bot_point`: `SO(2)(ℂ)` is commutative,
`1(ℝ)` is compact, `Hol(ℂ⁰)` is trivial), so without SU3 `Sh°` would be a one-point system; Milne
excludes it (Prop. 4.8, first bullet; Remark 4.6(b)).
Catalogue: nt-def-connected-shimura-variety. -/
theorem not_isConnectedShimuraLevel_compactType {m : ℕ} {Gad : AlgebraicSubgroup m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : TopologicalSpace.Opens E}
    (ad : ∀ (A : Type) [CommRing A] [Algebra ℚ A], soTwo.points A →* Gad.points A)
    (actD : Gad.realPlus →* Equiv.Perm D) (Γ : Subgroup (GL (Fin m) ℚ)) :
    ¬ IsConnectedShimuraLevel ad actD Γ := fun h =>
  not_isNoncompactType_soTwo h.isNoncompactType

/-- The compact-type datum `(SO(2), 1, ad = 1, ℂ⁰)` in particular has no level. -/
theorem not_isConnectedShimuraLevel_soTwo_point (Γ : Subgroup (GL (Fin 1) ℚ)) :
    ¬ IsConnectedShimuraLevel (fun _ _ _ => (1 : soTwo.points _ →* trivOne.points _)) pointAct Γ :=
  not_isConnectedShimuraLevel_compactType _ _ Γ

/-- Hamilton's quaternions `ℍ[ℚ,-1,-1]` are ramified at the real place of `ℚ`.
Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove. -/
theorem not_mem_splitPlaces_hamilton (v : ℚ →+* ℝ) :
    v ∉ QuaternionAlgebra.splitPlaces (-1 : ℚ) (-1) := by
  simp [QuaternionAlgebra.splitPlaces]

/-- There is no connected Shimura datum for `ℍ[ℚ,-1,-1]`: `G(ℝ)` is compact (`G` is not of
noncompact type).
Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove. -/
theorem not_hamilton (S : QuaternionicShimuraDatum ℚ) : ¬(S.a = -1 ∧ S.b = -1) := by
  rintro ⟨ha, hb⟩
  obtain ⟨v, hv⟩ := S.split_nonempty
  rw [ha, hb] at hv
  exact not_mem_splitPlaces_hamilton v hv

/-- `ℍ[ℚ,1,-1] ≅ M₂(ℚ)` splits at the real place (`ℍ[ℝ,1,-1] ≅ M₂(ℝ)` although `-1 < 0`).
Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove. -/
theorem mem_splitPlaces_one_neg_one (v : ℚ →+* ℝ) :
    v ∈ QuaternionAlgebra.splitPlaces (1 : ℚ) (-1) ∧
      v ∉ QuaternionAlgebra.ramifiedPlaces (1 : ℚ) (-1) := by
  simp [QuaternionAlgebra.splitPlaces, QuaternionAlgebra.ramifiedPlaces]

/-- `i ∈ ℍ[ℚ,-1,-1]` has `Nm(i) = i ī = -i² = 1`, so `i ∈ G(ℚ)`.
Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove. -/
theorem i_mem_points_hamilton :
    QuaternionAlgebra.mk 0 1 0 0 ∈ QuaternionicShimuraDatum.points (F := ℚ) (-1) (-1) ℚ := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext <;>
    simp [-Algebra.TensorProduct.includeRight_apply]

/-- `i ∈ ℍ[ℚ,1,1]` is a unit (`i² = 1`) with `Nm(i) = -1`, so `i ∉ G(ℚ)`.
Catalogue: nt-con-connected-shimura-datum-attached-to-a-quaternion-algebra-ove. -/
theorem i_not_mem_points_split :
    QuaternionAlgebra.mk 0 1 0 0 ∉ QuaternionicShimuraDatum.points (F := ℚ) 1 1 ℚ := by
  intro h
  have h2 := congrArg (fun x => Algebra.TensorProduct.lid ℚ ℚ x.re)
    (Unitary.star_mul_self_of_mem h)
  norm_num at h2

end ConnectedShimuraSanity
