import Canon.Algebra.Lie.TangentialDerivation
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝐗" => FreeLieAlgebra.of ℚ (0 : Fin 2)
local notation "𝐘" => FreeLieAlgebra.of ℚ (1 : Fin 2)
local notation "𝐱" => FreeAlgebra.ι ℚ (0 : Fin 2)
local notation "𝐲" => FreeAlgebra.ι ℚ (1 : Fin 2)

namespace AlekseevTorossian

/-- `L × L` with `⁅(a, b), (c, d)⁆ = (⁅a, c⁆, ⁅a, d⁆ + ⁅b, c⁆)`: `L` over the dual numbers, the
device that builds a derivation of a free Lie algebra from its values on the generators. -/
def DualLie (L : Type*) : Type _ := L × L

section DualLie

variable {L : Type*} [LieRing L]

/-- The pair `(a, b)` in `DualLie L`. -/
def DualLie.mk (a b : L) : DualLie L := (a, b)

/-- The additive group of `L × L`. -/
instance : AddCommGroup (DualLie L) := inferInstanceAs (AddCommGroup (L × L))

/-- The bracket of `L` over the dual numbers. -/
instance : LieRing (DualLie L) where
  bracket p q := ((⁅p.1, q.1⁆ : L), (⁅p.1, q.2⁆ + ⁅p.2, q.1⁆ : L))
  add_lie p q r := by
    refine Prod.ext ?_ ?_
    · exact add_lie p.1 q.1 r.1
    · change ⁅p.1 + q.1, r.2⁆ + ⁅p.2 + q.2, r.1⁆ =
        ⁅p.1, r.2⁆ + ⁅p.2, r.1⁆ + (⁅q.1, r.2⁆ + ⁅q.2, r.1⁆)
      rw [add_lie, add_lie]; abel
  lie_add p q r := by
    refine Prod.ext ?_ ?_
    · exact lie_add p.1 q.1 r.1
    · change ⁅p.1, q.2 + r.2⁆ + ⁅p.2, q.1 + r.1⁆ =
        ⁅p.1, q.2⁆ + ⁅p.2, q.1⁆ + (⁅p.1, r.2⁆ + ⁅p.2, r.1⁆)
      rw [lie_add, lie_add]; abel
  lie_self p := by
    refine Prod.ext ?_ ?_
    · exact lie_self p.1
    · change ⁅p.1, p.2⁆ + ⁅p.2, p.1⁆ = 0
      rw [← lie_skew p.1 p.2]; abel
  leibniz_lie p q r := by
    refine Prod.ext ?_ ?_
    · exact leibniz_lie p.1 q.1 r.1
    · change ⁅p.1, ⁅q.1, r.2⁆ + ⁅q.2, r.1⁆⁆ + ⁅p.2, ⁅q.1, r.1⁆⁆ = ⁅⁅p.1, q.1⁆, r.2⁆ +
        ⁅⁅p.1, q.2⁆ + ⁅p.2, q.1⁆, r.1⁆ + (⁅q.1, ⁅p.1, r.2⁆ + ⁅p.2, r.1⁆⁆ + ⁅q.2, ⁅p.1, r.1⁆⁆)
      rw [lie_add, add_lie, lie_add, leibniz_lie p.1 q.1 r.2, leibniz_lie p.1 q.2 r.1,
        leibniz_lie p.2 q.1 r.1]
      abel

variable (R : Type*) [CommRing R] [LieAlgebra R L]

/-- The module structure of `L × L`. -/
instance : Module R (DualLie L) := inferInstanceAs (Module R (L × L))

/-- `DualLie L` is a Lie algebra over `R`. -/
instance : LieAlgebra R (DualLie L) where
  lie_smul t p q := by
    refine Prod.ext ?_ ?_
    · exact lie_smul t p.1 q.1
    · change ⁅p.1, t • q.2⁆ + ⁅p.2, t • q.1⁆ = t • (⁅p.1, q.2⁆ + ⁅p.2, q.1⁆)
      rw [lie_smul, lie_smul, smul_add]

/-- The first projection, a Lie algebra map. -/
def DualLie.fstHom : DualLie L →ₗ⁅R⁆ L where
  toFun p := p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

end DualLie

section Derivation

variable {R : Type*} [CommRing R] {X : Type*}

/-- The Lie algebra map `lie(X) → DualLie (lie(X))` with `x ↦ (x, d x)`. -/
def liftDual (d : X → FreeLieAlgebra R X) :
    FreeLieAlgebra R X →ₗ⁅R⁆ DualLie (FreeLieAlgebra R X) :=
  FreeLieAlgebra.lift R fun i => DualLie.mk (FreeLieAlgebra.of R i) (d i)

/-- The first component of `liftDual d u` is `u` (the free Lie algebra's maps agree on the
generators). -/
theorem fst_liftDual (d : X → FreeLieAlgebra R X) (u : FreeLieAlgebra R X) :
    (liftDual d u).1 = u := by
  have h : (DualLie.fstHom R (L := FreeLieAlgebra R X)).comp (liftDual d) = LieHom.id :=
    FreeLieAlgebra.hom_ext fun i => by
      change (liftDual d (FreeLieAlgebra.of R i)).1 = FreeLieAlgebra.of R i
      simp only [liftDual, FreeLieAlgebra.lift_of_apply]
      rfl
  exact LieHom.congr_fun h u

/-- The derivation of `lie(X)` with values `d` on the generators (not in Mathlib). -/
def derivationOfGenerators (d : X → FreeLieAlgebra R X) :
    LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X) where
  toFun u := (liftDual d u).2
  map_add' u v := congrArg Prod.snd (map_add (liftDual d) u v)
  map_smul' t u := congrArg Prod.snd (map_smul (liftDual d) t u)
  leibniz' a b := by
    change (liftDual d ⁅a, b⁆).2 = ⁅a, (liftDual d b).2⁆ - ⁅b, (liftDual d a).2⁆
    rw [LieHom.map_lie]
    change ⁅(liftDual d a).1, (liftDual d b).2⁆ + ⁅(liftDual d a).2, (liftDual d b).1⁆ = _
    rw [fst_liftDual, fst_liftDual, ← lie_skew b, sub_neg_eq_add]

/-- `derivationOfGenerators d` takes the value `d i` on the generator `i`. -/
theorem derivationOfGenerators_of (d : X → FreeLieAlgebra R X) (i : X) :
    derivationOfGenerators d (FreeLieAlgebra.of R i) = d i := by
  change (liftDual d (FreeLieAlgebra.of R i)).2 = d i
  simp only [liftDual, FreeLieAlgebra.lift_of_apply]
  rfl

/-- The Lie algebra map `u ↦ (u, D u)` into the dual numbers, for a derivation `D`. -/
def graphHom {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
    (D : LieDerivation R L L) : L →ₗ⁅R⁆ DualLie L where
  toFun u := DualLie.mk u (D u)
  map_add' u v := Prod.ext rfl (map_add D u v)
  map_smul' t u := Prod.ext rfl (map_smul D t u)
  map_lie' {u v} := by
    refine Prod.ext rfl ?_
    change D ⁅u, v⁆ = ⁅u, D v⁆ + ⁅D u, v⁆
    rw [LieDerivation.apply_lie_eq_add, add_comm]

/-- Two derivations of `lie(X)` that agree on the generators are equal (through `graphHom` and
`FreeLieAlgebra.hom_ext`). -/
theorem derivation_ext_of {R : Type*} [CommRing R] {X : Type*}
    (D E : LieDerivation R (FreeLieAlgebra R X) (FreeLieAlgebra R X))
    (h : ∀ i, D (FreeLieAlgebra.of R i) = E (FreeLieAlgebra.of R i)) : D = E := by
  have key : graphHom D = graphHom E := FreeLieAlgebra.hom_ext fun i => by
    change DualLie.mk _ (D _) = DualLie.mk _ (E _)
    rw [h i]
  ext u
  exact congrArg Prod.snd (LieHom.congr_fun key u)

end Derivation

section Words

variable (R : Type*) [CommRing R] (n : ℕ)

/-- A letter `x_k` has no constant term: it lies in `Ass_n^+`. -/
theorem ι_mem (k : Fin n) :
    FreeAlgebra.ι R k ∈ (FreeAlgebra.augmentationIdeal R (Fin n)).restrictScalars R := by
  rw [Submodule.restrictScalars_mem]
  exact RingHom.mem_ker.2 (by simp [FreeAlgebra.algebraMapInv])

/-- `u x_k` lies in `Ass_n^+` for every `u`. -/
theorem mul_ι_mem (u : FreeAlgebra R (Fin n)) (k : Fin n) :
    u * FreeAlgebra.ι R k ∈ (FreeAlgebra.augmentationIdeal R (Fin n)).restrictScalars R := by
  have h := ι_mem R n k
  rw [Submodule.restrictScalars_mem] at h ⊢
  exact Ideal.mul_mem_left _ _ h

/-- The basis vector of a word `w` of `FreeAlgebra R X` is the product of its letters. -/
theorem basisFreeMonoid_eq_prod (X : Type*) (w : FreeMonoid X) :
    FreeAlgebra.basisFreeMonoid R X w = ((FreeMonoid.toList w).map (FreeAlgebra.ι R)).prod := by
  rw [← FreeMonoid.lift_apply]
  simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
    MonoidAlgebra.lift_single]

/-- `∂_k` of a word `l` followed by the letter `x_j` is the word `l` if `j = k`, else `0`. -/
theorem dropLastLetter_prod_mul_ι (k j : Fin n) (l : List (Fin n)) :
    dropLastLetter R n k ((l.map (FreeAlgebra.ι R)).prod * FreeAlgebra.ι R j) =
      if j = k then (l.map (FreeAlgebra.ι R)).prod else 0 := by
  have h : (l.map (FreeAlgebra.ι R)).prod * FreeAlgebra.ι R j =
      FreeAlgebra.basisFreeMonoid R (Fin n) (FreeMonoid.ofList (l ++ [j])) := by
    rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_ofList, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
  rw [h, dropLastLetter, Module.Basis.constr_basis, FreeMonoid.toList_ofList]
  simp

/-- `tr` of equal representatives, whatever the membership proofs. -/
theorem cyclicTrace_congr {u v : FreeAlgebra R (Fin n)} (hu hv) (h : u = v) :
    cyclicTrace R n ⟨u, hu⟩ = cyclicTrace R n ⟨v, hv⟩ := by
  subst h; rfl

/-- `div a` as the trace of one element, `∑ k, (∂_k a_k) x_k`. -/
theorem divergence_eq (a : Fin n → FreeLieAlgebra R (Fin n)) :
    divergence R n a = cyclicTrace R n
      ⟨∑ k, dropLastLetter R n k (FreeLieAlgebra.lift R (FreeAlgebra.ι R) (a k)) *
        FreeAlgebra.ι R k, Submodule.sum_mem _ fun k _ => mul_ι_mem R n _ k⟩ := by
  rw [divergence, ← map_sum]
  congr 1
  apply Subtype.ext
  simp

/-- `⁅x_i, x_j⁆` read in `Ass_n` is `x_i x_j - x_j x_i`. -/
theorem lift_ι_lie (i j : Fin n) :
    FreeLieAlgebra.lift R (FreeAlgebra.ι R) ⁅FreeLieAlgebra.of R i, FreeLieAlgebra.of R j⁆ =
      FreeAlgebra.ι R i * FreeAlgebra.ι R j - FreeAlgebra.ι R j * FreeAlgebra.ι R i := by
  rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply,
    LieRing.of_associative_ring_bracket]

end Words

/-- The linear form `tr_n → ℚ`, `tr u ↦ trace (ρ u)`, `ρ : Ass_n → M_m(ℚ)` the algebra map with
`x_i ↦ X i`; it descends because the trace of matrices is cyclic. -/
def traceForm {n m : ℕ} (X : Fin n → Matrix (Fin m) (Fin m) ℚ) : CyclicWords ℚ n →ₗ[ℚ] ℚ :=
  Submodule.liftQ _ (Matrix.traceLinearMap _ ℚ ℚ ∘ₗ (FreeAlgebra.lift ℚ X).toLinearMap ∘ₗ
    Submodule.subtype _) (by
    rw [Submodule.span_le]
    rintro z ⟨i, l, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, hz]
    simp only [AlgHom.toLinearMap_apply, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, map_sub, map_mul,
      Matrix.traceLinearMap_apply]
    rw [Matrix.trace_mul_comm, sub_self])

/-- `traceForm X (tr z)` is the trace of the image of `z` under `x_i ↦ X i`. -/
theorem traceForm_cyclicTrace {n m : ℕ} (X : Fin n → Matrix (Fin m) (Fin m) ℚ) (z) :
    traceForm X (cyclicTrace ℚ n z) =
      Matrix.trace (FreeAlgebra.lift ℚ X (z : FreeAlgebra ℚ (Fin n))) :=
  rfl

/-- Test (printed, pdf p. 22): `D` with `x ↦ 0`, `y ↦ ⁅y, ⁅x, y⁆⁆` is tangential
(`a_x = 0`, `a_y = ⁅x, y⁆`). -/
theorem derivationOfGenerators_mem_tder :
    derivationOfGenerators ![0, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆] ∈ FreeLieAlgebra.tangentialDerivations ℚ 2 := by
  rw [FreeLieAlgebra.tangentialDerivations, LieDerivation.mem_tangential]
  intro i
  fin_cases i
  · exact ⟨0, by rw [derivationOfGenerators_of]; simp⟩
  · exact ⟨⁅𝐗, 𝐘⁆, by rw [derivationOfGenerators_of]; simp⟩

/-- Non-instance of the one-`a` reading: no single `a` serves both letters for that `D` (it is no
inner derivation). Witness: `x ↦ E₁₂`, `y ↦ E₂₁` in `gl₂(ℚ)`. -/
theorem not_exists_common_of_derivationOfGenerators :
    ¬ ∃ a, ∀ i, derivationOfGenerators ![0, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆] (FreeLieAlgebra.of ℚ i) =
      ⁅FreeLieAlgebra.of ℚ i, a⁆ := by
  rintro ⟨a, ha⟩
  have h0 := congrArg (FreeLieAlgebra.lift ℚ ![!![(0 : ℚ), 1; 0, 0], !![0, 0; 1, 0]]) (ha 0)
  have h1 := congrArg (FreeLieAlgebra.lift ℚ ![!![(0 : ℚ), 1; 0, 0], !![0, 0; 1, 0]]) (ha 1)
  rw [derivationOfGenerators_of] at h0 h1
  simp only [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, map_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, LieRing.of_associative_ring_bracket] at h0 h1
  have e0 := congrFun (congrFun h0 0) 1
  have e1 := congrFun (congrFun h1 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at e0 e1
  linarith

/-- Test (Definition 3.17, ): `tder_2` holds a derivation whose
`a_i` cannot be chosen equal, namely `x ↦ 0`, `y ↦ ⁅y, ⁅x, y⁆⁆`; a common `a` is not required. -/
theorem exists_mem_tder_not_exists_common :
    ∃ D ∈ FreeLieAlgebra.tangentialDerivations ℚ 2,
      ¬ ∃ a, ∀ i, D (FreeLieAlgebra.of ℚ i) = ⁅FreeLieAlgebra.of ℚ i, a⁆ :=
  ⟨_, derivationOfGenerators_mem_tder, not_exists_common_of_derivationOfGenerators⟩

/-- Non-instance: `x ↦ y`, `y ↦ 0` is not tangential (`y = ⁅x, a⁆` fails in the abelian
quotient `x ↦ 0`, `y ↦ 1` to `ℚ`). -/
theorem derivationOfGenerators_not_mem_tder :
    derivationOfGenerators ![𝐘, 0] ∉ FreeLieAlgebra.tangentialDerivations ℚ 2 := by
  rw [FreeLieAlgebra.tangentialDerivations, LieDerivation.mem_tangential]
  intro h
  obtain ⟨a, ha⟩ := h 0
  rw [derivationOfGenerators_of] at ha
  have h1 := congrArg (FreeLieAlgebra.lift ℚ ![(0 : ℚ), 1]) ha
  simp [FreeLieAlgebra.lift_of_apply] at h1

/-- Definition 3.17: every tuple `a` is the tuple of exactly one `D ∈ tder_n`, `D (x_i) = ⁅x_i, a_i⁆`, over any
commutative ring. -/
theorem existsUnique_mem_tder_of_tuple (R : Type*) [CommRing R] (n : ℕ)
    (a : Fin n → FreeLieAlgebra R (Fin n)) :
    ∃! D : LieDerivation R (FreeLieAlgebra R (Fin n)) (FreeLieAlgebra R (Fin n)),
      D ∈ FreeLieAlgebra.tangentialDerivations R n ∧
        ∀ i, D (FreeLieAlgebra.of R i) = ⁅FreeLieAlgebra.of R i, a i⁆ :=
  ⟨derivationOfGenerators fun i => ⁅FreeLieAlgebra.of R i, a i⁆,
    ⟨(LieDerivation.mem_tangential R _ _).2 fun i => ⟨a i, derivationOfGenerators_of _ i⟩,
      fun i => derivationOfGenerators_of _ i⟩,
    fun E hE => derivation_ext_of _ _ fun i => by
      rw [hE.2 i, derivationOfGenerators_of]⟩

/-- Degenerate case: with no letters every derivation is tangential, `tder_0 = der_0`. -/
theorem tangentialDerivations_zero_eq_top (R : Type*) [CommRing R] :
    FreeLieAlgebra.tangentialDerivations R 0 = ⊤ := by
  ext D
  simp only [FreeLieAlgebra.tangentialDerivations, LieDerivation.mem_tangential,
    LieSubalgebra.mem_top, iff_true]
  exact fun i => i.elim0

end AlekseevTorossian

namespace LieDerivation

/-- Characterisation (printed, proof of Proposition 3.19, pdf p. 23; general, so it is not the
`R8` row of `tangential`, which is `lie_derivationOfGenerators_mem_tder`): for `D`, `E`
tangential with
`D (x i) = ⁅x i, a⁆`, `E (x i) = ⁅x i, b⁆`, the bracket is tangential and
`⁅D, E⁆ (x i) = ⁅x i, D b - E a + ⁅a, b⁆⁆`; and at every letter `x j` the tangentiality of `D` and
`E` supplies `a_j`, `b_j` with `D (x j) = ⁅x j, a_j⁆`, `E (x j) = ⁅x j, b_j⁆`, and then
`⁅D, E⁆ (x j) = ⁅x j, D b_j - E a_j + ⁅a_j, b_j⁆⁆` (the `a_j`, `b_j` are read off the carrier). -/
theorem lie_mem_tangential_apply {R M ι : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    (x : ι → M) {D E : LieDerivation R M M} (hD : D ∈ tangential R x) (hE : E ∈ tangential R x)
    (i : ι) (a b : M) (ha : D (x i) = ⁅x i, a⁆) (hb : E (x i) = ⁅x i, b⁆) :
    ⁅D, E⁆ ∈ tangential R x ∧ ⁅D, E⁆ (x i) = ⁅x i, D b - E a + ⁅a, b⁆⁆ ∧
      ∀ j, ∃ a' b', D (x j) = ⁅x j, a'⁆ ∧ E (x j) = ⁅x j, b'⁆ ∧
        ⁅D, E⁆ (x j) = ⁅x j, D b' - E a' + ⁅a', b'⁆⁆ := by
  have key : ∀ j a b, D (x j) = ⁅x j, a⁆ → E (x j) = ⁅x j, b⁆ →
      ⁅D, E⁆ (x j) = ⁅x j, D b - E a + ⁅a, b⁆⁆ := by
    intro j a b ha hb
    rw [commutator_apply, hb, ha, apply_lie_eq_add D (x j) b, apply_lie_eq_add E (x j) a, ha,
      hb, lie_add, lie_sub, leibniz_lie (x j) a b, ← lie_skew a ⁅x j, b⁆]
    abel
  refine ⟨LieSubalgebra.lie_mem _ hD hE, key i a b ha hb, fun j => ?_⟩
  obtain ⟨a', ha'⟩ := (mem_tangential R x D).1 hD j
  obtain ⟨b', hb'⟩ := (mem_tangential R x E).1 hE j
  exact ⟨a', b', ha', hb', key j a' b' ha' hb'⟩

/-- Agreement: inner derivations are tangential, `ad a (x i) = ⁅x i, -a⁆`. -/
theorem ad_mem_tangential {R M ι : Type*} [CommRing R] [LieRing M] [LieAlgebra R M]
    (x : ι → M) (a : M) : ad R M a ∈ tangential R x := by
  rw [mem_tangential]
  intro i
  exact ⟨-a, by rw [lie_neg, lie_skew]; simp⟩

end LieDerivation

namespace AlekseevTorossian

/-- Test (`lie_mem_tangential_apply` at explicit tangential derivations of `lie_2`): for
`D : x ↦ 0, y ↦ ⁅y, ⁅x, y⁆⁆` and `E : x ↦ ⁅x, y⁆, y ↦ 0`, the bracket `⁅D, E⁆` is in `tder_2`, with
`⁅D, E⁆ (x) = ⁅x, ⁅y, ⁅x, y⁆⁆⁆` and `⁅D, E⁆ (y) = ⁅y, ⁅y, ⁅x, y⁆⁆⁆`. -/
theorem lie_derivationOfGenerators_mem_tder :
    ⁅derivationOfGenerators ![0, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆], derivationOfGenerators ![⁅𝐗, 𝐘⁆, 0]⁆ ∈
        FreeLieAlgebra.tangentialDerivations ℚ 2 ∧
      ⁅derivationOfGenerators ![0, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆], derivationOfGenerators ![⁅𝐗, 𝐘⁆, 0]⁆ 𝐗 =
        ⁅𝐗, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆⁆ ∧
      ⁅derivationOfGenerators ![0, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆], derivationOfGenerators ![⁅𝐗, 𝐘⁆, 0]⁆ 𝐘 =
        ⁅𝐘, ⁅𝐘, ⁅𝐗, 𝐘⁆⁆⁆ := by
  have hE : derivationOfGenerators ![⁅𝐗, 𝐘⁆, 0] ∈ FreeLieAlgebra.tangentialDerivations ℚ 2 := by
    rw [FreeLieAlgebra.tangentialDerivations, LieDerivation.mem_tangential]
    intro i
    fin_cases i
    · exact ⟨𝐘, by rw [derivationOfGenerators_of]; simp⟩
    · exact ⟨0, by rw [derivationOfGenerators_of]; simp⟩
  have h0 := LieDerivation.lie_mem_tangential_apply (FreeLieAlgebra.of ℚ)
    derivationOfGenerators_mem_tder hE 0 0 𝐘
    (by rw [derivationOfGenerators_of]; simp) (by rw [derivationOfGenerators_of]; simp)
  have h1 := LieDerivation.lie_mem_tangential_apply (FreeLieAlgebra.of ℚ)
    derivationOfGenerators_mem_tder hE 1 ⁅𝐗, 𝐘⁆ 0
    (by rw [derivationOfGenerators_of]; simp) (by rw [derivationOfGenerators_of]; simp)
  refine ⟨h0.1, ?_, ?_⟩
  · rw [h0.2.1, derivationOfGenerators_of]
    simp
  · rw [h1.2.1, LieDerivation.apply_lie_eq_sub, derivationOfGenerators_of,
      derivationOfGenerators_of]
    simp only [map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, lie_zero, zero_sub, neg_neg,
      add_zero]

/-- `tr (xy) = tr (yx)`, and `tr (xy) ≠ 0` (trace `3` under `x ↦ [[1,1],[0,1]]`,
`y ↦ [[1,0],[1,1]]`). -/
theorem cyclicTrace_xy_eq_yx_ne_zero :
    cyclicTrace ℚ 2 ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ = cyclicTrace ℚ 2 ⟨𝐲 * 𝐱, mul_ι_mem ℚ 2 _ _⟩ ∧
      cyclicTrace ℚ 2 ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [cyclicTrace_apply, cyclicTrace_apply, Submodule.Quotient.eq]
    refine Submodule.subset_span ?_
    rw [Set.mem_ofPred_eq]
    exact ⟨0, [1], by simp⟩
  · have := congrArg (traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
    rw [traceForm_cyclicTrace, map_zero] at this
    norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of] at this

/-- Test (beside `cyclicTrace_congr`, which needs equal representatives): `tr (xyy) = tr (yyx)`
though `xyy ≠ yyx` in `Ass_2` (`(0, 0)` entries `3` and `1` under `x ↦ [[1,1],[0,1]]`,
`y ↦ [[1,0],[1,1]]`), and `tr (xyy) ≠ 0` (trace `4`). -/
theorem cyclicTrace_xyy_eq_yyx_ne_zero :
    cyclicTrace ℚ 2 ⟨𝐱 * 𝐲 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ =
        cyclicTrace ℚ 2 ⟨𝐲 * 𝐲 * 𝐱, mul_ι_mem ℚ 2 _ _⟩ ∧
      𝐱 * 𝐲 * 𝐲 ≠ 𝐲 * 𝐲 * 𝐱 ∧ cyclicTrace ℚ 2 ⟨𝐱 * 𝐲 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ ≠ 0 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [cyclicTrace_apply, cyclicTrace_apply, Submodule.Quotient.eq]
    refine Submodule.subset_span ⟨0, [1, 1], ?_⟩
    simp [mul_assoc]
  · have := congrArg (FreeAlgebra.lift ℚ ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
    have e := congrFun (congrFun this 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e
  · have := congrArg (traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
    rw [traceForm_cyclicTrace, map_zero] at this
    norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of] at this

/-- `tr (xyxy) ≠ tr (xxyy)` (traces `7` and `6`); a two-sided ideal would identify them. -/
theorem cyclicTrace_xyxy_ne_xxyy :
    cyclicTrace ℚ 2 ⟨𝐱 * 𝐲 * 𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ ≠
      cyclicTrace ℚ 2 ⟨𝐱 * 𝐱 * 𝐲 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ := by
  intro h
  have := congrArg (traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
  rw [traceForm_cyclicTrace, traceForm_cyclicTrace] at this
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of] at this

/-- A degree-3 rotation, `tr (xyx) = tr (xxy)` (`x · (xy) = (xy) · x`, `w` of length 2). -/
theorem cyclicTrace_eq_of_xyx_xxy :
    ∀ u v : ↥((FreeAlgebra.augmentationIdeal ℚ (Fin 2)).restrictScalars ℚ),
      (u : FreeAlgebra ℚ (Fin 2)) = 𝐱 * 𝐲 * 𝐱 → (v : FreeAlgebra ℚ (Fin 2)) = 𝐱 * 𝐱 * 𝐲 →
        cyclicTrace ℚ 2 u = cyclicTrace ℚ 2 v := by
  intro u v hu hv
  symm
  rw [cyclicTrace_apply, cyclicTrace_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨0, [0, 1], ?_⟩
  rw [Submodule.coe_sub, hu, hv]
  simp [mul_assoc]

/-- `tr (xyxy) ≠ tr (xxyy)`, for any representatives in `Ass_2^+` (the letters of a cyclic
word do not commute). -/
theorem cyclicTrace_ne_of_xyxy_xxyy :
    ∀ u v : ↥((FreeAlgebra.augmentationIdeal ℚ (Fin 2)).restrictScalars ℚ),
      (u : FreeAlgebra ℚ (Fin 2)) = 𝐱 * 𝐲 * 𝐱 * 𝐲 → (v : FreeAlgebra ℚ (Fin 2)) = 𝐱 * 𝐱 * 𝐲 * 𝐲 →
        cyclicTrace ℚ 2 u ≠ cyclicTrace ℚ 2 v := by
  intro u v hu hv
  obtain rfl : u = ⟨_, mul_ι_mem ℚ 2 (𝐱 * 𝐲 * 𝐱) 1⟩ := Subtype.ext hu
  obtain rfl : v = ⟨_, mul_ι_mem ℚ 2 (𝐱 * 𝐱 * 𝐲) 1⟩ := Subtype.ext hv
  exact cyclicTrace_xyxy_ne_xxyy

/-- The non-empty counterpart of the empty alphabet (where every `p` is
`algebraMap (algebraMapInv p)` and `tr_0 = 0`): over two letters, `p = 3 + xy` has constant term
`algebraMapInv p = 3`, and its part of positive degree `p - 3 = xy` has a class in `tr_2` of
trace `3` under `x ↦ [[1,1],[0,1]]`, `y ↦ [[1,0],[1,1]]`. -/
theorem traceForm_cyclicTrace_sub_algebraMapInv_three_add_xy :
    FreeAlgebra.algebraMapInv (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) 3 + 𝐱 * 𝐲) = 3 ∧
      ∀ u : ↥((FreeAlgebra.augmentationIdeal ℚ (Fin 2)).restrictScalars ℚ),
        (u : FreeAlgebra ℚ (Fin 2)) = algebraMap ℚ _ 3 + 𝐱 * 𝐲 - algebraMap ℚ _
          (FreeAlgebra.algebraMapInv (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) 3 + 𝐱 * 𝐲)) →
        traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]] (cyclicTrace ℚ 2 u) = 3 := by
  have h3 : FreeAlgebra.algebraMapInv (algebraMap ℚ (FreeAlgebra ℚ (Fin 2)) 3 + 𝐱 * 𝐲) = 3 := by
    simp [FreeAlgebra.algebraMapInv]
  refine ⟨h3, fun u hu => ?_⟩
  rw [traceForm_cyclicTrace, hu, h3, add_sub_cancel_left]
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of]

/-- Degenerate case: with no letters `tr_0 = 0` (the empty word is not a cyclic word). -/
theorem subsingleton_cyclicWords_zero (R : Type*) [CommRing R] :
    Subsingleton (CyclicWords R 0) := by
  have hP : ∀ z : ↥((FreeAlgebra.augmentationIdeal R (Fin 0)).restrictScalars R), z = 0 := by
    intro z
    apply Subtype.ext
    have hz := RingHom.mem_ker.1 ((Submodule.restrictScalars_mem _ _ _).1 z.2)
    have he : ∀ p : FreeAlgebra R (Fin 0), p = algebraMap R _ (FreeAlgebra.algebraMapInv p) := by
      intro p
      induction p using FreeAlgebra.induction with
      | grade0 r => rw [FreeAlgebra.algebraMap_leftInverse r]
      | grade1 x => exact isEmptyElim x
      | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
    rw [he (z : FreeAlgebra R (Fin 0)), hz, map_zero]
    rfl
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [hP a, hP b]

/-- Non-instance: `1 ∉ Ass_n^+`, so the empty word has no class in `tr_n`; the shortest cyclic
words, the letters, have classes, and distinct ones: `tr (x) ≠ tr (y)` (traces `1` and `0` under
`x ↦ [[1]]`, `y ↦ [[0]]`). -/
theorem one_not_mem_augmentationIdeal :
    (1 : FreeAlgebra ℚ (Fin 2)) ∉ (FreeAlgebra.augmentationIdeal ℚ (Fin 2)).restrictScalars ℚ ∧
      cyclicTrace ℚ 2 ⟨𝐱, ι_mem ℚ 2 _⟩ ≠ cyclicTrace ℚ 2 ⟨𝐲, ι_mem ℚ 2 _⟩ := by
  refine ⟨?_, fun h => ?_⟩
  · rw [Submodule.restrictScalars_mem, RingHom.mem_ker, map_one]
    exact one_ne_zero
  · have := congrArg (traceForm ![!![(1 : ℚ)], !![0]]) h
    rw [traceForm_cyclicTrace, traceForm_cyclicTrace] at this
    norm_num [Matrix.trace_fin_one] at this

/-- Characterisation of `∂_k`: `∂_k (u x_j) = u` if `j = k`, else `0`. -/
theorem dropLastLetter_mul_ι (R : Type*) [CommRing R] (n : ℕ) (k j : Fin n)
    (u : FreeAlgebra R (Fin n)) :
    dropLastLetter R n k (u * FreeAlgebra.ι R j) = if j = k then u else 0 := by
  have key : dropLastLetter R n k ∘ₗ LinearMap.mulRight R (FreeAlgebra.ι R j) =
      if j = k then LinearMap.id else 0 :=
    (FreeAlgebra.basisFreeMonoid R (Fin n)).ext fun w => by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, basisFreeMonoid_eq_prod,
        dropLastLetter_prod_mul_ι]
      split_ifs <;> rfl
  have := LinearMap.congr_fun key u
  rw [LinearMap.comp_apply, LinearMap.mulRight_apply] at this
  rw [this]
  split_ifs <;> rfl

/-- Characterisation, the value the module decides as ours: `∂_k 1 = 0` (the empty word ends in no
letter). -/
theorem dropLastLetter_one (R : Type*) [CommRing R] (n : ℕ) (k : Fin n) :
    dropLastLetter R n k 1 = 0 := by
  have h : FreeAlgebra.basisFreeMonoid R (Fin n) 1 = 1 := by
    rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_one, List.map_nil, List.prod_nil]
  rw [← h, dropLastLetter, Module.Basis.constr_basis, FreeMonoid.toList_one]
  simp

/-- `∂_y (xy) = x` and `∂_x (xy) = 0` (last letters, not first letters). -/
theorem dropLastLetter_xy :
    dropLastLetter ℚ 2 1 (𝐱 * 𝐲) = 𝐱 ∧ dropLastLetter ℚ 2 0 (𝐱 * 𝐲) = 0 := by
  simp [dropLastLetter_mul_ι]

/-- Test (beside `basisFreeMonoid_eq_prod`): the basis word `[x, y, y]` of `Ass_2` is `xyy`,
`∂_y` of it is `xy` and `∂_x` of it is `0`. -/
theorem dropLastLetter_basisFreeMonoid_xyy :
    FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList [0, 1, 1]) = 𝐱 * 𝐲 * 𝐲 ∧
      dropLastLetter ℚ 2 1 (FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList [0, 1, 1])) =
        𝐱 * 𝐲 ∧
      dropLastLetter ℚ 2 0 (FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList [0, 1, 1])) =
        0 := by
  have h : FreeAlgebra.basisFreeMonoid ℚ (Fin 2) (FreeMonoid.ofList [0, 1, 1]) = 𝐱 * 𝐲 * 𝐲 := by
    rw [basisFreeMonoid_eq_prod, FreeMonoid.toList_ofList]
    simp [mul_assoc]
  refine ⟨h, ?_, ?_⟩ <;> rw [h, dropLastLetter_mul_ι] <;> simp

/-- Test (beside `lift_ι_lie`): `⁅x, y⁆` read in `Ass_2` is `xy - yx`, so `∂_y` of it is `x` and
`∂_x` of it is `-y`. -/
theorem dropLastLetter_lift_lie :
    dropLastLetter ℚ 2 1 (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ) ⁅𝐗, 𝐘⁆) = 𝐱 ∧
      dropLastLetter ℚ 2 0 (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ) ⁅𝐗, 𝐘⁆) = -𝐲 := by
  rw [lift_ι_lie, map_sub, map_sub, dropLastLetter_mul_ι, dropLastLetter_mul_ι,
    dropLastLetter_mul_ι, dropLastLetter_mul_ι]
  simp

/-- `div (⁅x, y⁆, 0) = -tr (xy)`, nonzero by `cyclicTrace_xy_eq_yx_ne_zero`. -/
theorem divergence_lie_zero :
    divergence ℚ 2 ![⁅𝐗, 𝐘⁆, 0] = -cyclicTrace ℚ 2 ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ := by
  rw [divergence_eq, ← map_neg, cyclicTrace_apply, cyclicTrace_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq]
  refine ⟨0, [1], ?_⟩
  simp [Fin.sum_univ_two, LieRing.of_associative_ring_bracket, dropLastLetter_mul_ι]
  abel

/-- `div (0, ⁅x, y⁆) = tr (xy)`. -/
theorem divergence_zero_lie :
    divergence ℚ 2 ![0, ⁅𝐗, 𝐘⁆] = cyclicTrace ℚ 2 ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ := by
  rw [divergence_eq]
  apply cyclicTrace_congr
  simp [Fin.sum_univ_two, LieRing.of_associative_ring_bracket, dropLastLetter_mul_ι]

/-- `div (x, 0) = tr (x) ≠ 0`, though `(x, 0)` represents the zero derivation. -/
theorem divergence_x_zero :
    divergence ℚ 2 ![𝐗, 0] = cyclicTrace ℚ 2 ⟨𝐱, ι_mem ℚ 2 _⟩ ∧
      cyclicTrace ℚ 2 ⟨𝐱, ι_mem ℚ 2 _⟩ ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [divergence_eq]
    apply cyclicTrace_congr
    have h1 := dropLastLetter_mul_ι ℚ 2 0 0 1
    rw [one_mul] at h1
    simp [Fin.sum_univ_two, h1]
  · have := congrArg (traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
    rw [traceForm_cyclicTrace, map_zero] at this
    norm_num [Matrix.trace_fin_two_of] at this

/-- `div (y, 0) = tr ((∂_x y) x) = 0`: the `k`-th entry is read by `∂_k` and `x_k` only. -/
theorem divergence_y_zero :
    divergence ℚ 2 ![𝐘, 0] = 0 := by
  rw [divergence_eq]
  convert map_zero (cyclicTrace ℚ 2)
  have h1 := dropLastLetter_mul_ι ℚ 2 0 1 1
  rw [one_mul] at h1
  simp [Fin.sum_univ_two, h1]

/-- `div (a, a) = tr (a) = 0` for `a = ⁅x, y⁆`. -/
theorem divergence_lie_lie :
    divergence ℚ 2 ![⁅𝐗, 𝐘⁆, ⁅𝐗, 𝐘⁆] = 0 := by
  rw [divergence_eq, cyclicTrace_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ?_
  rw [Set.mem_ofPred_eq]
  refine ⟨0, [1], ?_⟩
  simp [Fin.sum_univ_two, LieRing.of_associative_ring_bracket, dropLastLetter_mul_ι]
  abel

/-- Definition 3.18, last sentence: the trace `tr : Ass_n^+ → tr_n` is `tder_n`-equivariant,
`tr (D · z) = D · tr (z)`. -/
theorem cyclicTrace_tderActionAugmentationIdeal (R : Type*) [CommRing R] (n : ℕ)
    (D : FreeLieAlgebra.tangentialDerivations R n)
    (z : ↥((FreeAlgebra.augmentationIdeal R (Fin n)).restrictScalars R)) :
    cyclicTrace R n (tderActionAugmentationIdeal R n D z) =
      tderActionCyclicWords R n D (cyclicTrace R n z) :=
  rfl

/-- Characterisation: the action on `Ass_n` extends `D` on `lie_n`, `D · ū = (D u)‾` for `u ∈ lie_n`
read in `Ass_n` (both sides are the second component of a Lie algebra map to the dual numbers that
agree on the letters). -/
theorem tderActionFreeAlgebra_lift (R : Type*) [CommRing R] (n : ℕ)
    (D : FreeLieAlgebra.tangentialDerivations R n) (u : FreeLieAlgebra R (Fin n)) :
    tderActionFreeAlgebra R n D (FreeLieAlgebra.lift R (FreeAlgebra.ι R) u) =
      FreeLieAlgebra.lift R (FreeAlgebra.ι R) ((D : LieDerivation R _ _) u) := by
  let ψ₁ : FreeLieAlgebra R (Fin n) →ₗ⁅R⁆ DualLie (FreeAlgebra R (Fin n)) :=
    { toFun := fun w => DualLie.mk (FreeLieAlgebra.lift R (FreeAlgebra.ι R) w)
        (tderActionFreeAlgebra R n D (FreeLieAlgebra.lift R (FreeAlgebra.ι R) w))
      map_add' := fun v w => Prod.ext (map_add _ v w) (by simp only [map_add]; rfl)
      map_smul' := fun t w => Prod.ext (map_smul _ t w) (by simp only [map_smul]; rfl)
      map_lie' := fun {v w} => by
        refine Prod.ext (LieHom.map_lie _ v w) ?_
        change tderActionFreeAlgebra R n D (FreeLieAlgebra.lift R (FreeAlgebra.ι R) ⁅v, w⁆) =
          ⁅FreeLieAlgebra.lift R (FreeAlgebra.ι R) v,
              tderActionFreeAlgebra R n D (FreeLieAlgebra.lift R (FreeAlgebra.ι R) w)⁆ +
            ⁅tderActionFreeAlgebra R n D (FreeLieAlgebra.lift R (FreeAlgebra.ι R) v),
              FreeLieAlgebra.lift R (FreeAlgebra.ι R) w⁆
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket,
          LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, map_sub,
          tderActionFreeAlgebra_mul, tderActionFreeAlgebra_mul]
        abel }
  let ψ₂ : FreeLieAlgebra R (Fin n) →ₗ⁅R⁆ DualLie (FreeAlgebra R (Fin n)) :=
    { toFun := fun w => DualLie.mk (FreeLieAlgebra.lift R (FreeAlgebra.ι R) w)
        (FreeLieAlgebra.lift R (FreeAlgebra.ι R) ((D : LieDerivation R _ _) w))
      map_add' := fun v w => Prod.ext (map_add _ v w) (by simp only [map_add]; rfl)
      map_smul' := fun t w => Prod.ext (map_smul _ t w) (by simp only [map_smul]; rfl)
      map_lie' := fun {v w} => by
        refine Prod.ext (LieHom.map_lie _ v w) ?_
        change FreeLieAlgebra.lift R (FreeAlgebra.ι R) (D.1 ⁅v, w⁆) =
          ⁅FreeLieAlgebra.lift R (FreeAlgebra.ι R) v,
              FreeLieAlgebra.lift R (FreeAlgebra.ι R) (D.1 w)⁆ +
            ⁅FreeLieAlgebra.lift R (FreeAlgebra.ι R) (D.1 v),
              FreeLieAlgebra.lift R (FreeAlgebra.ι R) w⁆
        rw [LieDerivation.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, add_comm] }
  have key : ψ₁ = ψ₂ := FreeLieAlgebra.hom_ext fun i => by
    change DualLie.mk _ (tderActionFreeAlgebra R n D _) = DualLie.mk _ _
    rw [FreeLieAlgebra.lift_of_apply, tderActionFreeAlgebra_ι]
  exact congrArg Prod.snd (LieHom.congr_fun key u)

/-- `Ass_n` is a `tder_n`-module (Definition 3.18): the action respects the bracket,
`⁅D, E⁆ · u = D · (E · u) - E · (D · u)`. -/
theorem tderActionFreeAlgebra_lie (R : Type*) [CommRing R] (n : ℕ)
    (D E : FreeLieAlgebra.tangentialDerivations R n) (u : FreeAlgebra R (Fin n)) :
    tderActionFreeAlgebra R n ⁅D, E⁆ u =
      tderActionFreeAlgebra R n D (tderActionFreeAlgebra R n E u) -
        tderActionFreeAlgebra R n E (tderActionFreeAlgebra R n D u) := by
  have h0 : ∀ (F : FreeLieAlgebra.tangentialDerivations R n) (r : R),
      tderActionFreeAlgebra R n F (algebraMap R _ r) = 0 := fun F r => by
    have e : tderActionFreeAlgebra R n F 1 = 0 := by
      have h2 := congrArg (· - tderActionFreeAlgebra R n F 1) (tderActionFreeAlgebra_mul R n F 1 1)
      simp only [mul_one, one_mul, sub_self, add_sub_cancel_right] at h2
      exact h2.symm
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e, smul_zero]
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [h0, h0, h0, map_zero, map_zero, sub_zero]
  | grade1 i =>
    rw [tderActionFreeAlgebra_ι, tderActionFreeAlgebra_ι, tderActionFreeAlgebra_ι,
      tderActionFreeAlgebra_lift, tderActionFreeAlgebra_lift, LieSubalgebra.coe_bracket,
      LieDerivation.commutator_apply, map_sub]
  | mul a b ha hb =>
    rw [tderActionFreeAlgebra_mul, ha, hb, tderActionFreeAlgebra_mul R n E,
      tderActionFreeAlgebra_mul R n D a b, map_add, map_add, tderActionFreeAlgebra_mul,
      tderActionFreeAlgebra_mul, tderActionFreeAlgebra_mul, tderActionFreeAlgebra_mul]
    simp only [mul_sub, sub_mul]
    abel
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add, map_add]; abel

/-- Test (an explicit value of the action on `Ass_2` and `Ass_2^+`): for
`D : x ↦ 0, y ↦ ⁅y, ⁅x, y⁆⁆` in `tder_2`, `D · (xy) = x (y c - c y)` with `c = xy - yx`, on `Ass_2`
and on `Ass_2^+` alike, and it is not `0` (its image under `x ↦ [[1,1],[0,1]]`,
`y ↦ [[1,0],[1,1]]` has trace `2`). -/
theorem tderActionFreeAlgebra_xy :
    tderActionFreeAlgebra ℚ 2 ⟨_, derivationOfGenerators_mem_tder⟩ (𝐱 * 𝐲) =
        𝐱 * (𝐲 * (𝐱 * 𝐲 - 𝐲 * 𝐱) - (𝐱 * 𝐲 - 𝐲 * 𝐱) * 𝐲) ∧
      (tderActionAugmentationIdeal ℚ 2 ⟨_, derivationOfGenerators_mem_tder⟩
          ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩ : FreeAlgebra ℚ (Fin 2)) =
        𝐱 * (𝐲 * (𝐱 * 𝐲 - 𝐲 * 𝐱) - (𝐱 * 𝐲 - 𝐲 * 𝐱) * 𝐲) ∧
      𝐱 * (𝐲 * (𝐱 * 𝐲 - 𝐲 * 𝐱) - (𝐱 * 𝐲 - 𝐲 * 𝐱) * 𝐲) ≠ 0 := by
  have h : tderActionFreeAlgebra ℚ 2 ⟨_, derivationOfGenerators_mem_tder⟩ (𝐱 * 𝐲) =
      𝐱 * (𝐲 * (𝐱 * 𝐲 - 𝐲 * 𝐱) - (𝐱 * 𝐲 - 𝐲 * 𝐱) * 𝐲) := by
    rw [tderActionFreeAlgebra_mul, tderActionFreeAlgebra_ι, tderActionFreeAlgebra_ι]
    simp only [derivationOfGenerators_of, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      zero_mul, add_zero, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket]
  refine ⟨h, h, fun h0 => ?_⟩
  have := congrArg (fun u => Matrix.trace (FreeAlgebra.lift ℚ
    ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]] u)) h0
  simp only [map_mul, map_sub, FreeAlgebra.lift_ι_apply, map_zero, Matrix.trace_zero] at this
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of] at this

/-- Test (an explicit value of the action on `tr_2`): for `D : x ↦ 0, y ↦ ⁅y, ⁅x, y⁆⁆` in
`tder_2`, `D · tr (xy) = tr (x ⁅y, ⁅x, y⁆⁆) = 2 tr (xyxy) - tr (xyyx) - tr (xxyy)`, of trace
`2 · 7 - 6 - 6 = 2` under `x ↦ [[1,1],[0,1]]`, `y ↦ [[1,0],[1,1]]` (so not the zero action). -/
theorem traceForm_tderActionCyclicWords_xy :
    traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]
      (tderActionCyclicWords ℚ 2 ⟨_, derivationOfGenerators_mem_tder⟩
        (cyclicTrace ℚ 2 ⟨𝐱 * 𝐲, mul_ι_mem ℚ 2 _ _⟩)) = 2 := by
  rw [← cyclicTrace_tderActionAugmentationIdeal, traceForm_cyclicTrace]
  change Matrix.trace (FreeAlgebra.lift ℚ _ (tderActionFreeAlgebra ℚ 2 _ (𝐱 * 𝐲))) = 2
  rw [tderActionFreeAlgebra_mul, tderActionFreeAlgebra_ι, tderActionFreeAlgebra_ι]
  simp only [derivationOfGenerators_of, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero, zero_mul, add_zero, LieHom.map_lie,
    FreeLieAlgebra.lift_of_apply, LieRing.of_associative_ring_bracket, map_mul, map_sub,
    FreeAlgebra.lift_ι_apply]
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two_of]

/-- The divergence tells rotation classes apart where commuting letters could not:
`div (0, ⁅⁅x, y⁆, ⁅x, ⁅x, y⁆⁆⁆) = 2 tr (xxyxy) - 2 tr (xxxyy)` is not `div (0, 0) = 0` (it has
trace `2 · 10 - 2 · 8 = 4` under `x ↦ [[1,1],[0,1]]`, `y ↦ [[1,0],[1,1]]`), although the two words
have the same letters. -/
theorem divergence_zero_lie_lie_ne :
    divergence ℚ 2 ![0, ⁅⁅𝐗, 𝐘⁆, ⁅𝐗, ⁅𝐗, 𝐘⁆⁆⁆] ≠ divergence ℚ 2 ![0, 0] := by
  intro h
  have := congrArg (traceForm ![!![(1 : ℚ), 1; 0, 1], !![1, 0; 1, 1]]) h
  rw [divergence_eq, divergence_eq, traceForm_cyclicTrace, traceForm_cyclicTrace] at this
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_mul,
    zero_add, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
    LieRing.of_associative_ring_bracket, mul_sub, sub_mul, ← mul_assoc, map_sub,
    dropLastLetter_mul_ι, if_true, Fin.isValue, Matrix.trace_zero] at this
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two] at this

end AlekseevTorossian

end
