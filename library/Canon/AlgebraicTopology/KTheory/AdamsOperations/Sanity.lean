import Canon.AlgebraicTopology.KTheory.AdamsOperations
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory DualNumber

attribute [local instance] starRingOfComm

namespace KTheory.AdamsOperationsSanity

/-- The constant functor at `KU⁰(S²) ≅ ℤ[H]/(H - 1)² = ℤ[ε]`, `ε = H - 1`. -/
abbrev kuS2 : (Discrete PUnit.{1})ᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of (DualNumber ℤ))

/-- The class `H = 1 + ε` of the Hopf line bundle. -/
def hopfLine : ∀ X, Set (kuS2.obj X) := fun _ => {(1 + ε : DualNumber ℤ)}

/-- The point of the one-object category. -/
abbrev pt : (Discrete PUnit.{1})ᵒᵖ := Opposite.op ⟨PUnit.unit⟩

/-- `(1 + x) ^ q = 1 + q x` when `x² = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [CommRing R] (x : R) (hx : x * x = 0)
    (q : ℕ) : (1 + x) ^ q = 1 + q * x := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ, ih]; push_cast; linear_combination (q : R) * hx

/-- The automorphism of `n` in `O(R)` given by `a ∈ O_n(R)`. -/
abbrev oHom {R : Type} [CommRing R] {n : ℕ} (a : Matrix.orthogonalGroup (Fin n) R) :
    (⟨n, SingleObj.star _⟩ : OrthogonalGroupoid R) ⟶ ⟨n, SingleObj.star _⟩ :=
  Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.orthogonalGroup (Fin n) R))
    (X := SingleObj.star _) (Y := SingleObj.star _) a

/-- Test (`ψ^q = q` on `K̃U(S²)`, general form): if `L` is a line class with `(L - 1)² = 0`,
then `ψ^q(L - 1) = q (L - 1)`. -/
theorem adamsOperation_app_sub_one {C : Type*} [Category C] {K : Cᵒᵖ ⥤ CommRingCat}
    {line : ∀ X, Set (K.obj X)} {q : ℕ} (ψ : AdamsOperation K line q) (X : Cᵒᵖ) (L : K.obj X)
    (hL : L ∈ line X) (h2 : (L - 1) * (L - 1) = 0) :
    (ψ.hom.app X).hom (L - 1) = q * (L - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, L = 1 + x := ⟨L - 1, by ring⟩
  have hx : x * x = 0 := by simpa using h2
  rw [map_sub, map_one, ψ.app_line X _ hL, one_add_pow_of_mul_self_eq_zero x hx]
  ring

/-- Every `ψ^q` on `KU⁰(S²) = ℤ[ε]` with `ψ^q H = H^q` is multiplication by `q` on
`K̃U(S²) = ℤ ε`. -/
theorem adamsOperation_kuS2_eps (q : ℕ) (ψ : AdamsOperation kuS2 hopfLine q) :
    (ψ.hom.app pt).hom (ε : DualNumber ℤ) = (q : DualNumber ℤ) * ε := by
  simpa using adamsOperation_app_sub_one ψ pt (1 + ε) rfl (by simp [eps_mul_eps])

/-- `ψ^q` exists on the model `KU⁰(S²) = ℤ[ε]`: `a + b ε ↦ a + q b ε` is a ring map with
`H ↦ H^q`. -/
theorem nonempty_adamsOperation_kuS2 (q : ℕ) : Nonempty (AdamsOperation kuS2 hopfLine q) :=
  ⟨{ hom := (Functor.const _).map
        (CommRingCat.ofHom (TrivSqZeroExt.map ((q : ℤ) • LinearMap.id)).toRingHom)
     app_line := fun X L hL => by
        have hL' : L = 1 + ε := hL
        subst hL'
        show TrivSqZeroExt.map ((q : ℤ) • LinearMap.id) (1 + ε) = (1 + ε) ^ q
        rw [one_add_pow_of_mul_self_eq_zero _ eps_mul_eps]
        ext <;> simp }⟩

/-- Non-instance: the identity of `KU⁰(S²)` is not `ψ²` (`H² = 1 + 2ε ≠ H`). -/
theorem adamsOperation_two_ne_id (ψ : AdamsOperation kuS2 hopfLine 2) : ψ.hom ≠ 𝟙 _ := by
  intro h
  have e := adamsOperation_kuS2_eps 2 ψ
  rw [h] at e
  have := congrArg TrivSqZeroExt.snd e
  simp [-Nat.cast_ofNat, TrivSqZeroExt.fst_natCast] at this

/-- Degenerate case `q = 1`: the identity is an Adams operation `ψ¹`. -/
theorem nonempty_adamsOperation_one {C : Type*} [Category C] (K : Cᵒᵖ ⥤ CommRingCat)
    (line : ∀ X, Set (K.obj X)) : Nonempty (AdamsOperation K line 1) :=
  ⟨⟨𝟙 K, fun X L _ => by simp⟩⟩

/-- Non-instance through complexification: with `c = 𝟙` on `KU⁰(S²) = ℤ[ε]` and no real line
classes, the identity is not the real part of a real `ψ²` (`c ∘ ψ² = ψ² ∘ c` forces it to be the
complex `ψ²`, which is not the identity). -/
theorem realAdamsOperation_two_ne_id
    (ψ : RealAdamsOperation kuS2 kuS2 (fun _ => ∅) hopfLine (𝟙 _) 2) : ψ.hom ≠ 𝟙 _ := by
  intro h
  have hc := ψ.hom_comp
  rw [h, Category.id_comp, Category.id_comp] at hc
  exact adamsOperation_two_ne_id ψ.complex hc.symm

/-- Test (`ψ^q = q` on `K̃O(S¹) = ℤ/2 · (M - 1)`): for a real line class `M` with `M² = 1`
and `2 (M - 1) = 0`, `ψ^q(M - 1) = q (M - 1)`. -/
theorem realAdamsOperation_app_sub_one {C : Type*} [Category C] {KO KU : Cᵒᵖ ⥤ CommRingCat}
    {lineO : ∀ X, Set (KO.obj X)} {lineU : ∀ X, Set (KU.obj X)} {c : KO ⟶ KU} {q : ℕ}
    (ψ : RealAdamsOperation KO KU lineO lineU c q) (X : Cᵒᵖ) (M : KO.obj X) (hM : M ∈ lineO X)
    (hMM : M * M = 1) (h2 : 2 * (M - 1) = 0) :
    (ψ.hom.app X).hom (M - 1) = q * (M - 1) :=
  adamsOperation_app_sub_one ψ.toAdamsOperation X M hM (by linear_combination hMM - h2)

/-- The Frobenius functor `φ_q`, `q = p ^ k`, sends `A` to the matrix of `q`-th powers of its
entries. -/
theorem gl_frobenius_map_homMk (K : Type) [CommRing K] (p k : ℕ) [ExpChar K p] {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) K) :
    ∃ B : Matrix.GeneralLinearGroup (Fin m) K,
      (GLGroupoid.frobenius K p k).map (GLGroupoid.homMk A) = GLGroupoid.homMk B ∧
        ∀ i j, (B : Matrix (Fin m) (Fin m) K) i j = (A : Matrix (Fin m) (Fin m) K) i j ^ p ^ k :=
  ⟨_, rfl, fun _ _ => rfl⟩

/-- Degenerate case `k = 0`: the Frobenius functor `φ_1` (`q = ℓ ^ 0`) is the identity of
`GL(K)`. -/
theorem gl_frobenius_zero (K : Type) [CommRing K] (ℓ : ℕ) [ExpChar K ℓ] :
    GLGroupoid.frobenius K ℓ 0 = 𝟭 _ := by
  simp only [GLGroupoid.frobenius, iterateFrobenius_zero]
  refine Functor.hext (fun X => rfl) (fun X Y f => ?_)
  cases f
  exact heq_of_eq rfl

/-- The Frobenius functors on `O(K)` and `GL(K)` (e.g. `K = F̄_p`) commute with the inclusion
`O ⥤ GL`. -/
theorem toGL_frobenius (K : Type) [CommRing K] (p k : ℕ) [ExpChar K p] {n : ℕ}
    (g : (⟨n, SingleObj.star _⟩ : OrthogonalGroupoid K) ⟶ ⟨n, SingleObj.star _⟩) :
    (OrthogonalGroupoid.toGL K).map ((OrthogonalGroupoid.frobenius K p k).map g) =
      (GLGroupoid.frobenius K p k).map ((OrthogonalGroupoid.toGL K).map g) := by
  obtain ⟨a⟩ := g
  exact congrArg (Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) K))
    (X := SingleObj.star _) (Y := SingleObj.star _)) (Units.ext rfl)

/-- The inclusion `O(R) ⥤ GL(R)` sends the automorphism `a ∈ O_n(R)` to the same matrix `a`
in `GL_n(R)`, and that matrix is orthogonal, `a aᵀ = 1`. -/
theorem orthogonalGroupoid_toGL_orthogonal (R : Type) [CommRing R] {n : ℕ}
    (a : Matrix.orthogonalGroup (Fin n) R) :
    (OrthogonalGroupoid.toGL R).map (oHom a) = GLGroupoid.homMk (Unitary.toUnits a) ∧
      (Unitary.toUnits a : Matrix (Fin n) (Fin n) R) *
        Matrix.transpose (Unitary.toUnits a : Matrix (Fin n) (Fin n) R) = 1 :=
  ⟨rfl, (Matrix.mem_orthogonalGroup_iff ..).1 a.2⟩

/-- The inclusion `O(R) ⥤ GL(R)` commutes with `⊕` and `⊗`: it sends `a ⊕ b` and `a ⊗ b` in
`O(R)` to the block sum and Kronecker product of `a` and `b` in `GL(R)`. -/
theorem orthogonalGroupoid_toGL_sumHom_tensorHom (R : Type) [CommRing R] {m n : ℕ}
    (a : Matrix.orthogonalGroup (Fin m) R) (b : Matrix.orthogonalGroup (Fin n) R) :
    (OrthogonalGroupoid.toGL R).map (oHom (OrthogonalGroupoid.sumHom a b)) =
        GLGroupoid.homMk (GLGroupoid.sumHom (Unitary.toUnits a) (Unitary.toUnits b)) ∧
      (OrthogonalGroupoid.toGL R).map (oHom (OrthogonalGroupoid.tensorHom a b)) =
        GLGroupoid.homMk (GLGroupoid.tensorHom (Unitary.toUnits a) (Unitary.toUnits b)) :=
  ⟨congrArg (Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) R))
      (X := SingleObj.star _) (Y := SingleObj.star _)) (Units.ext rfl),
    congrArg (Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) R))
      (X := SingleObj.star _) (Y := SingleObj.star _)) (Units.ext rfl)⟩

/-- The `1 × 1` matrix `-1` is an automorphism of `1` in `O(R)` (it is not in `SO₁(R)` when
`2 ≠ 0`). -/
theorem neg_one_mem_orthogonalGroupoid (R : Type) [CommRing R] :
    ∃ g : (⟨1, SingleObj.star _⟩ : OrthogonalGroupoid R) ⟶ ⟨1, SingleObj.star _⟩,
      (OrthogonalGroupoid.toGL R).map g =
        GLGroupoid.homMk (-1 : Matrix.GeneralLinearGroup (Fin 1) R) := by
  refine ⟨Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.orthogonalGroup (Fin n) R))
    (X := SingleObj.star _) (Y := SingleObj.star _)
    (⟨-1, (Matrix.mem_orthogonalGroup_iff ..).2 (by simp)⟩ : Matrix.orthogonalGroup (Fin 1) R), ?_⟩
  exact congrArg (Sigma.SigmaHom.mk (C := fun n => SingleObj (Matrix.GeneralLinearGroup (Fin n) R))
    (X := SingleObj.star _) (Y := SingleObj.star _)) (Units.ext (by rfl))

/-- `⊕` on `1 × 1` matrices is the diagonal matrix `diag(a, b)`. -/
theorem sumHom_fin_one (R : Type) [CommRing R] (A B : Matrix.GeneralLinearGroup (Fin 1) R) :
    (GLGroupoid.sumHom A B : Matrix (Fin 2) (Fin 2) R) =
      !![(A : Matrix (Fin 1) (Fin 1) R) 0 0, 0; 0, (B : Matrix (Fin 1) (Fin 1) R) 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `⊗` on `1 × 1` matrices is multiplication: `[a] ⊗ [b] = [ab]`. -/
theorem tensorHom_fin_one (R : Type) [CommRing R] (A B : Matrix.GeneralLinearGroup (Fin 1) R) :
    (GLGroupoid.tensorHom A B : Matrix (Fin 1) (Fin 1) R) 0 0 =
      (A : Matrix (Fin 1) (Fin 1) R) 0 0 * (B : Matrix (Fin 1) (Fin 1) R) 0 0 :=
  rfl

/-- The matrix `A ∈ GL_n(R)` of an automorphism of `n` in `GL(R)`. -/
def glAut {R : Type} [CommRing R] {n : ℕ} :
    ((⟨n, SingleObj.star _⟩ : GLGroupoid R) ⟶ ⟨n, SingleObj.star _⟩) →
      Matrix.GeneralLinearGroup (Fin n) R
  | ⟨g⟩ => g

/-- The unipotent matrix `!![1, 1; 0, 1] ∈ GL_2(R)` (inverse `!![1, -1; 0, 1]`); it is not
orthogonal, so its contragredient `(A⁻¹)ᵀ = !![1, 0; -1, 1]` differs from it. -/
def unipotentGL {R : Type} [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The functor `GL(ℤ) ⥤ GL(𝔽₃)` of reduction mod 3 applies the ring map to the entries of
`!![1, 1; 0, 1]`: the `(0, 1)` entry of the image is `1`. Catches a `GLGroupoid.map` that uses
the contragredient `A ↦ f((A⁻¹)ᵀ)` (which agrees on orthogonal matrices, but has `(0, 1)`
entry `0` here) or forgets the matrix.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
theorem gl_map_unipotent_zero_one :
    (glAut ((GLGroupoid.map (Int.castRingHom (ZMod 3))).map (GLGroupoid.homMk unipotentGL)) :
      Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 1 :=
  rfl

/-- The Frobenius functor `φ_3` on `GL(𝔽₃)` fixes the entries of `!![1, 1; 0, 1]` (`x ^ 3 = x`
on `𝔽₃`): the `(0, 1)` entry of the image is `1`. Catches a functor of ring maps using the
contragredient `A ↦ f((A⁻¹)ᵀ)`, which sends this matrix to `!![1, 0; -1, 1]`.
Catalogue: ht-con-bipermutative-categories-gl-f-bar-q-and-o-f-bar-q-and-the-fr. -/
theorem gl_frobenius_unipotent_zero_one :
    (glAut ((GLGroupoid.frobenius (ZMod 3) 3 1).map (GLGroupoid.homMk unipotentGL)) :
      Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 1 :=
  rfl

/-- The complex Adams operation `ψ^q` on `KU⁰(S²) = ℤ[ε]` (Hopf line class `H = 1 + ε`):
`a + b ε ↦ a + q b ε`, so `ψ^q H = 1 + q ε = H^q`.
Catalogue: ht-def-adams-operations. -/
def adamsOperationKuS2Prep (q : ℕ) : AdamsOperation kuS2 hopfLine q where
  hom := (Functor.const _).map
    (CommRingCat.ofHom (TrivSqZeroExt.map ((q : ℤ) • LinearMap.id)).toRingHom)
  app_line X L hL := by
    have hL' : L = 1 + ε := hL
    subst hL'
    show TrivSqZeroExt.map ((q : ℤ) • LinearMap.id) (1 + ε) = (1 + ε) ^ q
    rw [one_add_pow_of_mul_self_eq_zero _ eps_mul_eps]
    ext <;> simp

/-- Inhabitant: the complex Adams operation `ψ²` on `KU⁰(S²) = ℤ[ε]`, `a + b ε ↦ a + 2 b ε`,
`ψ² H = 1 + 2ε = H²` for the Hopf class `H`; it is not the identity
(`adamsOperation_two_ne_id`).
Catalogue: ht-def-adams-operations. -/
def adamsTwoKuS2_prepWitness : AdamsOperation kuS2 hopfLine 2 :=
  adamsOperationKuS2Prep 2

/-- `ℤᵐᵒᵖ` acts on `ℤ/2` through `ℤ` (needed for the ring `ℤ ⊕ ℤ/2 · x`). -/
def moduleIntMopZModTwoPrep : Module ℤᵐᵒᵖ (ZMod 2) :=
  Module.compHom (ZMod 2) (RingEquiv.toOpposite ℤ).symm.toRingHom

attribute [local instance] moduleIntMopZModTwoPrep

/-- The two actions of `ℤ` on `ℤ/2` agree. -/
theorem isCentralScalarIntZModTwoPrep : IsCentralScalar ℤ (ZMod 2) :=
  ⟨fun _ _ => rfl⟩

attribute [local instance] isCentralScalarIntZModTwoPrep

/-- `KO⁰(S¹) = ℤ ⊕ ℤ/2 · x`, `x = M - 1`, as the trivial square-zero extension. -/
abbrev KOS1RingPrep : Type := TrivSqZeroExt ℤ (ZMod 2)

/-- The Möbius class `M = 1 + x` in `KO⁰(S¹)`. -/
def mobiusPrep : KOS1RingPrep := 1 + TrivSqZeroExt.inr 1

/-- The constant functor at `KO⁰(S¹)` on the one-point category. -/
abbrev koS1Prep : (Discrete PUnit.{1})ᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of KOS1RingPrep)

/-- The constant functor at `KU⁰(S¹) = ℤ` on the one-point category. -/
abbrev kuS1Prep : (Discrete PUnit.{1})ᵒᵖ ⥤ CommRingCat.{0} :=
  (Functor.const _).obj (CommRingCat.of ℤ)

/-- Real line-bundle classes on `S¹`: the trivial bundle `1` and the Möbius bundle `M`. -/
def realLineS1Prep : ∀ X, Set (koS1Prep.obj X) := fun _ => {1, mobiusPrep}

/-- Complex line-bundle classes on `S¹`: only the trivial bundle `1`. -/
def complexLineS1Prep : ∀ X, Set (kuS1Prep.obj X) := fun _ => {1}

/-- Complexification `c : KO⁰(S¹) → KU⁰(S¹)`, the rank `a + b x ↦ a`. -/
def complexifyS1Prep : koS1Prep ⟶ kuS1Prep :=
  (Functor.const _).map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2)).toRingHom)

/-- `M ^ q = 1 + q x` in `KO⁰(S¹)`. -/
theorem mobiusPrep_pow (q : ℕ) :
    mobiusPrep ^ q = 1 + TrivSqZeroExt.inr ((q : ℤ) • (1 : ZMod 2)) := by
  rw [mobiusPrep, one_add_pow_of_mul_self_eq_zero _ (TrivSqZeroExt.inr_mul_inr _ _ _)]
  ext <;> simp

/-- The real Adams operation `ψ^q` on `KO⁰(S¹)`, `a + b x ↦ a + q b x`, over the complex `ψ^q`
(the identity) on `KU⁰(S¹) = ℤ`, commuting with complexification.
Catalogue: ht-def-adams-operations. -/
def realAdamsOperationS1Prep (q : ℕ) :
    RealAdamsOperation koS1Prep kuS1Prep realLineS1Prep complexLineS1Prep complexifyS1Prep q where
  hom := (Functor.const _).map
    (CommRingCat.ofHom (TrivSqZeroExt.map ((q : ℤ) • LinearMap.id)).toRingHom)
  app_line X L hL := by
    rcases hL with rfl | rfl
    · simp
    · show TrivSqZeroExt.map ((q : ℤ) • LinearMap.id) mobiusPrep = mobiusPrep ^ q
      rw [mobiusPrep_pow, mobiusPrep]
      ext <;> simp
  complex := ⟨𝟙 _, fun X L hL => by
    have hL' : L = 1 := hL
    subst hL'
    simp⟩
  hom_comp := by
    ext X x
    simp [complexifyS1Prep]

/-- Inhabitant: the real Adams operation `ψ²` on `KO⁰(S¹) = ℤ ⊕ ℤ/2 · (M - 1)`,
`a + b x ↦ a + 2 b x = a` (so `ψ² M = M² = 1`), over the complex `ψ²` on `KU⁰(S¹) = ℤ`,
compatible with complexification. It is not the identity: it kills the Möbius class
(`realTwoS1_prepWitness_mobius`).
Catalogue: ht-def-adams-operations. -/
def realTwoS1_prepWitness :
    RealAdamsOperation koS1Prep kuS1Prep realLineS1Prep complexLineS1Prep complexifyS1Prep 2 :=
  realAdamsOperationS1Prep 2

/-- The real `ψ²` of `realTwoS1_prepWitness` sends the Möbius class `M ≠ 1` to
`M² = 1`, so it is not the identity of `KO⁰(S¹)`.
Catalogue: ht-def-adams-operations. -/
theorem realTwoS1_prepWitness_mobius :
    (realTwoS1_prepWitness.hom.app pt).hom mobiusPrep = 1 ∧ mobiusPrep ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · refine ((realTwoS1_prepWitness.app_line pt mobiusPrep (Or.inr rfl)).trans
      (mobiusPrep_pow 2)).trans ?_
    show (1 + TrivSqZeroExt.inr (((2 : ℕ) : ℤ) • (1 : ZMod 2)) : KOS1RingPrep) = 1
    ext <;> simp <;> decide
  · have := congrArg TrivSqZeroExt.snd h
    simp [mobiusPrep] at this

end KTheory.AdamsOperationsSanity

