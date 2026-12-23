import Canon.AlgebraicGeometry.Group.Reductive.RootDatum

open Set

noncomputable section

namespace RootDatumWidening.InfiniteRootDatum

/-- The standard pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℤ²`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def dot : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The value of the standard pairing.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
@[simp] lemma dot_apply (x y : ℤ × ℤ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The standard pairing on `ℤ²` is perfect.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
scoped instance dotPerfPair : dot.IsPerfPair where
  bijective_left := by
    refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
    · have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp at h1 h2
      exact Prod.ext h1 h2
    · ext <;> simp
  bijective_right := by
    refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
    · have h1 := LinearMap.congr_fun h (1, 0)
      have h2 := LinearMap.congr_fun h (0, 1)
      simp at h1 h2
      exact Prod.ext h1 h2
    · ext <;> simp

/-- The roots of the probe: the vectors `(a, b) ∈ ℤ²` with `a² - 3 b² = 1`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellRoots : Set (ℤ × ℤ) := {x | x.1 ^ 2 - 3 * x.2 ^ 2 = 1}

/-- The reflection `s_β γ = γ - ⟨γ, β^∨⟩ β` with `β^∨ = (2 β₁, -6 β₂)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def refl (β γ : ℤ × ℤ) : ℤ × ℤ :=
  (γ.1 - (2 * γ.1 * β.1 - 6 * γ.2 * β.2) * β.1, γ.2 - (2 * γ.1 * β.1 - 6 * γ.2 * β.2) * β.2)

/-- The reflection in a root sends roots to roots.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
lemma refl_mem {β γ : ℤ × ℤ} (hβ : β ∈ pellRoots) (hγ : γ ∈ pellRoots) :
    refl β γ ∈ pellRoots := by
  simp only [pellRoots, Set.mem_ofPred_eq, refl] at *
  linear_combination hγ + (2 * γ.1 * β.1 - 6 * γ.2 * β.2) ^ 2 * hβ

/-- The reflection in a root is an involution.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
lemma refl_refl {β : ℤ × ℤ} (hβ : β ∈ pellRoots) (γ : ℤ × ℤ) : refl β (refl β γ) = γ := by
  simp only [pellRoots, Set.mem_ofPred_eq] at hβ
  simp only [refl, Prod.ext_iff]
  constructor
  · linear_combination (2 * (2 * γ.1 * β.1 - 6 * γ.2 * β.2) * β.1) * hβ
  · linear_combination (2 * (2 * γ.1 * β.1 - 6 * γ.2 * β.2) * β.2) * hβ

/-- The coroots `β ↦ β^∨ = (2 β₁, -6 β₂)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellCoroot : pellRoots ↪ ℤ × ℤ :=
  ⟨fun x => (2 * x.1.1, -6 * x.1.2), fun x y h => by
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (by omega) (by omega))⟩

/-- The value of the coroot map.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
@[simp] lemma pellCoroot_apply (x : pellRoots) : pellCoroot x = (2 * x.1.1, -6 * x.1.2) := rfl

/-- The reflections of the probe as permutations of its roots.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellPerm (i : pellRoots) : pellRoots ≃ pellRoots :=
  Function.Involutive.toPerm (fun j => ⟨refl i j, refl_mem i.2 j.2⟩)
    fun j => Subtype.ext (refl_refl i.2 j)

/-- The probe: a root datum over `ℤ²` (standard pairing) whose roots are the infinitely many
`β = (a, b)` with `a² - 3 b² = 1`, with coroots `β^∨ = (2a, -6b)`. It is the datum of no split
reductive group: its roots are not finite in number.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellDatum : RootDatum pellRoots (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  root := Function.Embedding.subtype _
  coroot := pellCoroot
  root_coroot_two i := by
    have h : i.1.1 ^ 2 - 3 * i.1.2 ^ 2 = 1 := i.2
    simp only [Function.Embedding.subtype_apply, pellCoroot_apply,
      dot_apply]
    linear_combination 2 * h
  reflectionPerm := pellPerm
  reflectionPerm_root i j := by
    simp only [pellPerm, Function.Involutive.coe_toPerm, Function.Embedding.subtype_apply,
      pellCoroot_apply, dot_apply, refl, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  reflectionPerm_coroot i j := by
    simp only [pellPerm, Function.Involutive.coe_toPerm, Function.Embedding.subtype_apply,
      pellCoroot_apply, dot_apply, refl, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring

/-- The root `(1, 0)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def rootA : pellRoots := ⟨(1, 0), by simp [pellRoots]⟩

/-- The root `(-2, 1)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def rootB : pellRoots := ⟨(-2, 1), by simp [pellRoots]⟩

/-- Every root `(a, b)` of the probe, or its negative, is `m (1, 0) + n (-2, 1)` with `m, n ∈ ℕ`:
`n = ±b`, `m = ±(a + 2b)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
lemma exists_nat_coeffs (x : ℤ × ℤ) (hx : x ∈ pellRoots) :
    ∃ m n : ℕ, (x.1 = m - 2 * n ∧ x.2 = n) ∨ (-x.1 = m - 2 * n ∧ -x.2 = n) := by
  simp only [pellRoots, Set.mem_ofPred_eq] at hx
  obtain ⟨a, b⟩ := x
  simp only at hx ⊢
  have key : ∀ a b : ℤ, a ^ 2 - 3 * b ^ 2 = 1 → 0 < b → 0 ≤ a + 2 * b := by
    intro a b h hb
    by_contra hc
    nlinarith
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have := key (-a) (-b) (by linear_combination hx) (by omega)
    exact ⟨(-a + 2 * -b).toNat, (-b).toNat, Or.inr ⟨by omega, by omega⟩⟩
  · subst hb
    have ha : a = 1 ∨ a = -1 := by
      have : (a - 1) * (a + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases ha with rfl | rfl
    · exact ⟨1, 0, Or.inl ⟨by norm_num, by norm_num⟩⟩
    · exact ⟨1, 0, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · have := key a b hx hb
    exact ⟨(a + 2 * b).toNat, b.toNat, Or.inl ⟨by omega, by omega⟩⟩

/-- A base `Δ = {(1, 0), (-2, 1)}` of the infinite root datum of the probe: every root is a
combination of the two with coefficients in `ℕ`, or the negative of one.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellBase : pellDatum.Base where
  support := {rootA, rootB}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by simp [rootA, rootB, Subtype.ext_iff])]
    intro c d h
    simp [pellDatum, rootA, rootB, Prod.ext_iff] at h
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton,
      LinearIndepOn.pair_iff _ (by simp [rootA, rootB, Subtype.ext_iff])]
    intro c d h
    simp [pellDatum, pellCoroot, rootA, rootB, Prod.ext_iff] at h
    omega
  root_mem_or_neg_mem i := by
    obtain ⟨m, n, h | h⟩ := exists_nat_coeffs i.1 i.2
    · left
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, AddSubmonoid.mem_closure_pair]
      refine ⟨m, n, Prod.ext ?_ ?_⟩ <;>
        simp [pellDatum, rootA, rootB] <;> omega
    · right
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, AddSubmonoid.mem_closure_pair]
      refine ⟨m, n, Prod.ext ?_ ?_⟩ <;>
        simp [pellDatum, rootA, rootB] <;> omega
  coroot_mem_or_neg_mem i := by
    obtain ⟨m, n, h | h⟩ := exists_nat_coeffs i.1 i.2
    · left
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, AddSubmonoid.mem_closure_pair]
      refine ⟨m, n, Prod.ext ?_ ?_⟩ <;>
        simp [pellDatum, pellCoroot, rootA, rootB] <;> omega
    · right
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, AddSubmonoid.mem_closure_pair]
      refine ⟨m, n, Prod.ext ?_ ?_⟩ <;>
        simp [pellDatum, pellCoroot, rootA, rootB] <;> omega

/-- The map `(a, b) ↦ (2a + 3b, a + 2b)`, which keeps `a² - 3 b²`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellStep (x : ℤ × ℤ) : ℤ × ℤ := (2 * x.1 + 3 * x.2, x.1 + 2 * x.2)

/-- The `n`-th solution `(a_n, b_n)` of `a² - 3 b² = 1` from `(1, 0)`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
def pellSeq (n : ℕ) : ℤ × ℤ := pellStep^[n] (1, 0)

/-- Each `(a_n, b_n)` is a root, with `a_n ≥ 1` and `b_n ≥ 0`.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
lemma pellSeq_spec (n : ℕ) :
    pellSeq n ∈ pellRoots ∧ 1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
  induction n with
  | zero => simp [pellSeq, pellRoots]
  | succ n ih =>
    obtain ⟨h, h1, h2⟩ := ih
    simp only [pellSeq, Function.iterate_succ_apply'] at h h1 h2 ⊢
    simp only [pellRoots, Set.mem_ofPred_eq] at h ⊢
    simp only [pellStep]
    refine ⟨by linear_combination h, by omega, by omega⟩

/-- The first coordinates `a_n` increase strictly, so the `(a_n, b_n)` are pairwise distinct.

See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
lemma pellSeq_injective : Function.Injective pellSeq := by
  have hmono : StrictMono fun n => (pellSeq n).1 := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨-, h1, h2⟩ := pellSeq_spec n
    simp only [pellSeq, Function.iterate_succ_apply'] at h1 h2 ⊢
    simp only [pellStep]
    omega
  exact fun m n h => hmono.injective (congrArg Prod.fst h)

/-- Two facts. (1) The declaration holds of the named instance: the
based root datum `(pellDatum, pellBase)`, in which the reflection in the root `(2, 1)` sends the
simple root `(1, 0)` to the root `(-7, -4)` (`⟨(1, 0), (4, -6)⟩ = 4`). (2) Its set of roots is not
finite, whereas the roots of a split reductive group, the source's standing assumption, are
finite in number.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.12, pdf p. 23.
Catalogue: nt-def-root-datum-2. -/
theorem pellDatum_probe :
    (∃ h : ((2, 1) : ℤ × ℤ) ∈ pellRoots,
      pellDatum.root (pellDatum.reflectionPerm ⟨(2, 1), h⟩ rootA) = (-7, -4) ∧
        rootA ∈ pellBase.support) ∧
      ¬ Finite pellRoots := by
  refine ⟨⟨by simp [pellRoots], ?_, by simp [pellBase]⟩, ?_⟩
  · simp [pellDatum, pellPerm, rootA, refl]
  · rw [Set.finite_coe_iff]
    exact Set.infinite_of_injective_forall_mem pellSeq_injective fun n => (pellSeq_spec n).1

end RootDatumWidening.InfiniteRootDatum
