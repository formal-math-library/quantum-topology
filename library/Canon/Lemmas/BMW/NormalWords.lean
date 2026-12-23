import Canon.Lemmas.BMW.Spanning
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Normal words of a Birman–Murakami–Wenzl family and the values of Markov forms

The normal form of `Canon.Lemmas.BMW.Spanning` is made explicit: for a family of letters `G`,
`H`, `E` the words `BMWAlgebraB.normalWord G H E t i`, indexed by `i : BMWAlgebraB.NormalIndex t`,
are defined by the recursion of the normal form, there are `1 · 3 · 5 ⋯ (2 t + 1)` of them, they
are natural in the family, and they span the subalgebra of the first `t` letters.

A linear map `T` on the algebra of a family is a Markov form with constants `cg` and `ce` when
`T (x * G t * y) = cg • T (x * y)` and `T (x * E t * y) = ce • T (x * y)` for `x`, `y` in the
subalgebra of the first `t` letters. By the normal form the values of such a map on the
subalgebra of all the letters lie in every submodule that contains `T 1`
(`BMWAlgebraB.IsFamily.map_mem_of_markov`). For two families with the same parameters in two
algebras this is applied to the product family: the pairs of values of two Markov forms lie in
every submodule that contains the pair of the values at `1`
(`BMWAlgebraB.IsFamily.map_prod_mem_of_markov`). This carries the values of a Markov form from a
generic point of the parameters to a special point.
-/

namespace BMWAlgebraB

section Index

/-- The index type of the normal words in the first `t` letters: a word in the first `t + 1`
letters is given either by a number `k ≤ t + 1` and a word in the first `t` letters, or by a
number `j ≤ t` and a word in the first `t` letters. -/
def NormalIndex : ℕ → Type
  | 0 => Unit
  | t + 1 => (Fin (t + 2) × NormalIndex t) ⊕ (Fin (t + 1) × NormalIndex t)

/-- The index types of the normal words are finite. -/
instance NormalIndex.instFintype : ∀ t, Fintype (NormalIndex t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 =>
    haveI := NormalIndex.instFintype t
    inferInstanceAs (Fintype ((Fin (t + 2) × NormalIndex t) ⊕ (Fin (t + 1) × NormalIndex t)))

/-- The index types of the normal words have decidable equality. -/
instance NormalIndex.instDecidableEq : ∀ t, DecidableEq (NormalIndex t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t + 1 =>
    haveI := NormalIndex.instDecidableEq t
    inferInstanceAs
      (DecidableEq ((Fin (t + 2) × NormalIndex t) ⊕ (Fin (t + 1) × NormalIndex t)))

/-- There are `1 · 3 · 5 ⋯ (2 t + 1)` normal words in the first `t` letters. -/
theorem card_normalIndex : ∀ t, Fintype.card (NormalIndex t) = Nat.doubleFactorial (2 * t + 1)
  | 0 => rfl
  | t + 1 => by
    have h : Fintype.card (NormalIndex (t + 1)) =
        Fintype.card ((Fin (t + 2) × NormalIndex t) ⊕ (Fin (t + 1) × NormalIndex t)) := rfl
    rw [h, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, card_normalIndex t, show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by ring,
      Nat.doubleFactorial_add_two]
    ring

end Index

section Words

variable {A : Type*} [Monoid A]

/-- The normal words of the sequences `G`, `H`, `E`: the only word in no letters is `1`, and the
words in the first `t + 1` letters are the products `u * (G t * G (t - 1) * ⋯ * G k)` with
`k ≤ t + 1` and the products `(H j * H (j + 1) * ⋯ * H (t - 1)) * E t * v` with `j ≤ t`, for
normal words `u`, `v` in the first `t` letters. -/
def normalWord (G H E : ℕ → A) : (t : ℕ) → NormalIndex t → A
  | 0, _ => 1
  | t + 1, Sum.inl (k, u) => normalWord G H E t u * descProd G k (t + 1 - k)
  | t + 1, Sum.inr (j, v) => ascProd H j (t - j) * E t * normalWord G H E t v

/-- The normal word in no letters. -/
theorem normalWord_zero (G H E : ℕ → A) (i : NormalIndex 0) : normalWord G H E 0 i = 1 := rfl

/-- A normal word of the first kind. -/
theorem normalWord_inl (G H E : ℕ → A) (t : ℕ) (k : Fin (t + 2)) (u : NormalIndex t) :
    normalWord G H E (t + 1) (Sum.inl (k, u)) =
      normalWord G H E t u * descProd G k (t + 1 - k) := rfl

/-- A normal word of the second kind. -/
theorem normalWord_inr (G H E : ℕ → A) (t : ℕ) (j : Fin (t + 1)) (v : NormalIndex t) :
    normalWord G H E (t + 1) (Sum.inr (j, v)) =
      ascProd H j (t - j) * E t * normalWord G H E t v := rfl

/-- A homomorphism of monoids carries an increasing product to the increasing product of the
images. -/
theorem map_ascProd {B F : Type*} [Monoid B] [FunLike F A B] [MonoidHomClass F A B] (f : F)
    (G : ℕ → A) (k l : ℕ) : f (ascProd G k l) = ascProd (fun i => f (G i)) k l := by
  induction l with
  | zero => exact map_one f
  | succ l ih => rw [ascProd_succ, ascProd_succ, map_mul, ih]

/-- A homomorphism of monoids carries a decreasing product to the decreasing product of the
images. -/
theorem map_descProd {B F : Type*} [Monoid B] [FunLike F A B] [MonoidHomClass F A B] (f : F)
    (G : ℕ → A) (k l : ℕ) : f (descProd G k l) = descProd (fun i => f (G i)) k l := by
  induction l with
  | zero => exact map_one f
  | succ l ih => rw [descProd_succ, descProd_succ, map_mul, ih]

/-- A homomorphism of monoids carries the normal words to the normal words of the images. -/
theorem map_normalWord {B F : Type*} [Monoid B] [FunLike F A B] [MonoidHomClass F A B] (f : F)
    (G H E : ℕ → A) : ∀ (t : ℕ) (i : NormalIndex t),
      f (normalWord G H E t i) =
        normalWord (fun i => f (G i)) (fun i => f (H i)) (fun i => f (E i)) t i
  | 0, _ => map_one f
  | t + 1, Sum.inl (k, u) => by
    rw [normalWord_inl, normalWord_inl, map_mul, map_normalWord f G H E t u, map_descProd]
  | t + 1, Sum.inr (j, v) => by
    rw [normalWord_inr, normalWord_inr, map_mul, map_mul, map_normalWord f G H E t v,
      map_ascProd]

end Words

section Span

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {G H E : ℕ → A}

/-- The normal words in the first `t` letters lie in the subalgebra of the first `t` letters. -/
theorem normalWord_mem_initialSub : ∀ (t : ℕ) (i : NormalIndex t),
    normalWord G H E t i ∈ initialSub R G H E t
  | 0, _ => one_mem _
  | t + 1, Sum.inl (k, u) => by
    rw [normalWord_inl]
    refine mul_mem (initialSub_mono (Nat.le_succ t) (normalWord_mem_initialSub t u)) ?_
    refine descProd_mem _ G _ _ fun i hi₁ hi₂ => letter_mem_initialSub ?_ (Or.inl rfl)
    have := k.2
    omega
  | t + 1, Sum.inr (j, v) => by
    rw [normalWord_inr]
    refine mul_mem (mul_mem ?_ (letter_mem_initialSub (Nat.lt_succ_self t) (Or.inr (Or.inr rfl))))
      (initialSub_mono (Nat.le_succ t) (normalWord_mem_initialSub t v))
    refine ascProd_mem _ H _ _ fun i hi₁ hi₂ => letter_mem_initialSub ?_ (Or.inr (Or.inl rfl))
    have := j.2
    omega

/-- An algebra map carries the subalgebra of the first `k` letters into the subalgebra of the
first `k` letters of the images. -/
theorem map_mem_initialSub {B : Type*} [Ring B] [Algebra R B] (f : A →ₐ[R] B) {k : ℕ} {x : A}
    (hx : x ∈ initialSub R G H E k) :
    f x ∈ initialSub R (fun i => f (G i)) (fun i => f (H i)) (fun i => f (E i)) k := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, hx⟩ := hx
    refine letter_mem_initialSub hi ?_
    rcases hx with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy

/-- The subalgebra of the first `k` letters over a smaller ring of scalars lies in the one over
the larger ring. -/
theorem mem_initialSub_of_tower (K : Type*) [CommRing K] [Algebra K R] [Algebra K A]
    [IsScalarTower K R A] {k : ℕ} {x : A} (hx : x ∈ initialSub K G H E k) :
    x ∈ initialSub R G H E k := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply K R A]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

namespace IsFamily

variable {a : Rˣ} {z δ : R} {L : ℕ}

/-- The normal words in the first `t` letters of a family span the subalgebra of the first `t`
letters. -/
theorem mem_span_normalWord (hF : IsFamily a z δ L G H E) : ∀ t, t ≤ L →
    ∀ x ∈ initialSub R G H E t, x ∈ Submodule.span R (Set.range (normalWord G H E t)) := by
  intro t
  induction t with
  | zero =>
    intro _ x hx
    obtain ⟨r, rfl⟩ := mem_initialSub_zero hx
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(), rfl⟩)
  | succ t ih =>
    intro ht x hx
    have hmulL : ∀ k l, k + l = t + 1 →
        ∀ u ∈ Submodule.span R (Set.range (normalWord G H E t)),
        u * descProd G k l ∈ Submodule.span R (Set.range (normalWord G H E (t + 1))) := by
      intro k l h u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        refine Submodule.subset_span ⟨Sum.inl (⟨k, by omega⟩, i), ?_⟩
        rw [normalWord_inl, show t + 1 - k = l by omega]
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
    have hmulR : ∀ j l, j + l = t → ∀ v ∈ Submodule.span R (Set.range (normalWord G H E t)),
        ascProd H j l * E t * v ∈ Submodule.span R (Set.range (normalWord G H E (t + 1))) := by
      intro j l h v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i, rfl⟩ := hv
        refine Submodule.subset_span ⟨Sum.inr (⟨j, by omega⟩, i), ?_⟩
        rw [normalWord_inr, show t - j = l by omega]
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
    have hleft : leftSpan R G H E t ≤
        Submodule.span R (Set.range (normalWord G H E (t + 1))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, l, h, u, hu, rfl⟩
      exact hmulL k l h u (ih (by omega) u hu)
    have hright : rightSpan R G H E t ≤
        Submodule.span R (Set.range (normalWord G H E (t + 1))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, l, h, v, hv, rfl⟩
      exact hmulR j l h v (ih (by omega) v hv)
    exact sup_le hleft hright (hF.mem_leftSpan_sup_rightSpan t (by omega) x hx)

/-- The image of a family under an algebra map is a family. -/
theorem map (hF : IsFamily a z δ L G H E) {B : Type*} [Ring B] [Algebra R B] (f : A →ₐ[R] B) :
    IsFamily a z δ L (fun i => f (G i)) (fun i => f (H i)) (fun i => f (E i)) where
  g_mul_h i hi := by simpa using congrArg f (hF.g_mul_h i hi)
  h_mul_g i hi := by simpa using congrArg f (hF.h_mul_g i hi)
  skein i hi := by simpa using congrArg f (hF.skein i hi)
  g_comm i j hij hj := by simpa using congrArg f (hF.g_comm i j hij hj)
  g_e_comm i j hij hj := by simpa using congrArg f (hF.g_e_comm i j hij hj)
  e_g_comm i j hij hj := by simpa using congrArg f (hF.e_g_comm i j hij hj)
  e_comm i j hij hj := by simpa using congrArg f (hF.e_comm i j hij hj)
  braid i hi := by simpa using congrArg f (hF.braid i hi)
  g_mul_e i hi := by simpa using congrArg f (hF.g_mul_e i hi)
  e_mul_g i hi := by simpa using congrArg f (hF.e_mul_g i hi)
  e_mul_e i hi := by simpa using congrArg f (hF.e_mul_e i hi)
  e_e_e i j h hi hj := by simpa using congrArg f (hF.e_e_e i j h hi hj)
  g_g_e i j h hi hj := by simpa using congrArg f (hF.g_g_e i j h hi hj)
  e_g_g i j h hi hj := by simpa using congrArg f (hF.e_g_g i j h hi hj)
  e_g_e i j h hi hj := by simpa using congrArg f (hF.e_g_e i j h hi hj)
  g_e_g i j h hi hj := by simpa using congrArg f (hF.g_e_g i j h hi hj)
  g_e_e i j h hi hj := by simpa using congrArg f (hF.g_e_e i j h hi hj)
  e_e_g i j h hi hj := by simpa using congrArg f (hF.e_e_g i j h hi hj)

/-- Two families with the same parameters give a family in the product of the two algebras. -/
theorem prod (hF : IsFamily a z δ L G H E) {B : Type*} [Ring B] [Algebra R B]
    {G' H' E' : ℕ → B} (hF' : IsFamily a z δ L G' H' E') :
    IsFamily a z δ L (fun i => (G i, G' i)) (fun i => (H i, H' i)) (fun i => (E i, E' i)) where
  g_mul_h i hi := Prod.ext (hF.g_mul_h i hi) (hF'.g_mul_h i hi)
  h_mul_g i hi := Prod.ext (hF.h_mul_g i hi) (hF'.h_mul_g i hi)
  skein i hi := Prod.ext (hF.skein i hi) (hF'.skein i hi)
  g_comm i j hij hj := Prod.ext (hF.g_comm i j hij hj) (hF'.g_comm i j hij hj)
  g_e_comm i j hij hj := Prod.ext (hF.g_e_comm i j hij hj) (hF'.g_e_comm i j hij hj)
  e_g_comm i j hij hj := Prod.ext (hF.e_g_comm i j hij hj) (hF'.e_g_comm i j hij hj)
  e_comm i j hij hj := Prod.ext (hF.e_comm i j hij hj) (hF'.e_comm i j hij hj)
  braid i hi := Prod.ext (hF.braid i hi) (hF'.braid i hi)
  g_mul_e i hi := Prod.ext (hF.g_mul_e i hi) (hF'.g_mul_e i hi)
  e_mul_g i hi := Prod.ext (hF.e_mul_g i hi) (hF'.e_mul_g i hi)
  e_mul_e i hi := Prod.ext (hF.e_mul_e i hi) (hF'.e_mul_e i hi)
  e_e_e i j h hi hj := Prod.ext (hF.e_e_e i j h hi hj) (hF'.e_e_e i j h hi hj)
  g_g_e i j h hi hj := Prod.ext (hF.g_g_e i j h hi hj) (hF'.g_g_e i j h hi hj)
  e_g_g i j h hi hj := Prod.ext (hF.e_g_g i j h hi hj) (hF'.e_g_g i j h hi hj)
  e_g_e i j h hi hj := Prod.ext (hF.e_g_e i j h hi hj) (hF'.e_g_e i j h hi hj)
  g_e_g i j h hi hj := Prod.ext (hF.g_e_g i j h hi hj) (hF'.g_e_g i j h hi hj)
  g_e_e i j h hi hj := Prod.ext (hF.g_e_e i j h hi hj) (hF'.g_e_e i j h hi hj)
  e_e_g i j h hi hj := Prod.ext (hF.e_e_g i j h hi hj) (hF'.e_e_g i j h hi hj)

/-- A family over a ring `R` is a family over every ring `K` of which `R` is an algebra, for
parameters in `K` that map to the parameters in `R`. -/
theorem of_tower (hF : IsFamily a z δ L G H E) (K : Type*) [CommRing K] [Algebra K R]
    [Algebra K A] [IsScalarTower K R A] {a' : Kˣ} {z' δ' : K}
    (ha : algebraMap K R a' = a) (hz : algebraMap K R z' = z) (hδ : algebraMap K R δ' = δ) :
    IsFamily a' z' δ' L G H E := by
  have hinv : algebraMap K R ((a'⁻¹ : Kˣ) : K) = ((a⁻¹ : Rˣ) : R) := by
    have h : algebraMap K R ((a'⁻¹ : Kˣ) : K) * (a : R) = 1 := by
      rw [← ha, ← map_mul, Units.inv_mul, map_one]
    exact Units.eq_inv_of_mul_eq_one_right h
  have hsmul : ∀ (r : K) (x : A), r • x = algebraMap K R r • x := fun r x =>
    (algebraMap_smul R r x).symm
  exact
    { g_mul_h := hF.g_mul_h
      h_mul_g := hF.h_mul_g
      skein := fun i hi => by rw [hsmul, hz, hF.skein i hi]
      g_comm := hF.g_comm
      g_e_comm := hF.g_e_comm
      e_g_comm := hF.e_g_comm
      e_comm := hF.e_comm
      braid := hF.braid
      g_mul_e := fun i hi => by rw [hsmul, hinv, hF.g_mul_e i hi]
      e_mul_g := fun i hi => by rw [hsmul, hinv, hF.e_mul_g i hi]
      e_mul_e := fun i hi => by rw [hsmul, hδ, hF.e_mul_e i hi]
      e_e_e := hF.e_e_e
      g_g_e := hF.g_g_e
      e_g_g := hF.e_g_g
      e_g_e := fun i j h hi hj => by rw [hsmul, ha, hF.e_g_e i j h hi hj]
      g_e_g := hF.g_e_g
      g_e_e := hF.g_e_e
      e_e_g := hF.e_e_g }

/-- The values of a linear map on the subalgebra of the letters of a family lie in a submodule
`S` as soon as `T 1` does and, for `x`, `y` in the subalgebra of the first `t` letters,
`T (x * G t * y)` and `T (x * E t * y)` lie in `S` whenever `T (x * y)` does. -/
theorem map_mem_of_forall_mem (hF : IsFamily a z δ L G H E) {M : Type*} [AddCommGroup M]
    [Module R M] (T : A →ₗ[R] M) (S : Submodule R M)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * y) ∈ S → T (x * G t * y) ∈ S)
    (he : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * y) ∈ S → T (x * E t * y) ∈ S)
    (h1 : T 1 ∈ S) :
    ∀ t, t ≤ L → ∀ w ∈ initialSub R G H E t, T w ∈ S := by
  intro t
  induction t with
  | zero =>
    intro _ w hw
    obtain ⟨r, rfl⟩ := mem_initialSub_zero hw
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    exact Submodule.smul_mem _ r h1
  | succ t ih =>
    intro ht w hw
    have hw' := hF.mem_midSpan_of_mem_initialSub (Nat.lt_of_succ_le ht) hw
    clear hw
    induction hw' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, hb, c, hc, b', hb', rfl⟩ := hw
      have hbb : T (b * b') ∈ S := ih (by omega) _ (mul_mem hb hb')
      rcases hc with rfl | rfl | rfl
      · rwa [mul_one]
      · exact hg t (Nat.lt_of_succ_le ht) b hb b' hb' hbb
      · exact he t (Nat.lt_of_succ_le ht) b hb b' hb' hbb
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The values of a Markov form: let `T` be a linear map on the algebra of a family with
`T (x * G t * y) = cg • T (x * y)` and `T (x * E t * y) = ce • T (x * y)` for `x`, `y` in the
subalgebra of the first `t` letters. Then the values of `T` on the subalgebra of the letters lie
in every submodule that contains `T 1`. -/
theorem map_mem_of_markov (hF : IsFamily a z δ L G H E) {M : Type*} [AddCommGroup M]
    [Module R M] (T : A →ₗ[R] M) (cg ce : R)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * G t * y) = cg • T (x * y))
    (he : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * E t * y) = ce • T (x * y))
    (S : Submodule R M) (h1 : T 1 ∈ S) :
    ∀ t, t ≤ L → ∀ w ∈ initialSub R G H E t, T w ∈ S :=
  hF.map_mem_of_forall_mem T S
    (fun t ht x hx y hy h => by
      rw [hg t ht x hx y hy]
      exact Submodule.smul_mem _ _ h)
    (fun t ht x hx y hy h => by
      rw [he t ht x hx y hy]
      exact Submodule.smul_mem _ _ h)
    h1

/-- The values of two Markov forms with the same constants, on two families with the same
parameters: the pairs `(T (w G H E), T' (w G' H' E'))`, for `w` in the subalgebra generated by
the pairs of letters in the product of the two algebras, lie in every submodule that contains
`(T 1, T' 1)`. -/
theorem map_prod_mem_of_markov (hF : IsFamily a z δ L G H E) {B : Type*} [Ring B] [Algebra R B]
    {G' H' E' : ℕ → B} (hF' : IsFamily a z δ L G' H' E') {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (T : A →ₗ[R] M) (T' : B →ₗ[R] M')
    (cg ce : R)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * G t * y) = cg • T (x * y))
    (he : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * E t * y) = ce • T (x * y))
    (hg' : ∀ t, t < L → ∀ x ∈ initialSub R G' H' E' t, ∀ y ∈ initialSub R G' H' E' t,
      T' (x * G' t * y) = cg • T' (x * y))
    (he' : ∀ t, t < L → ∀ x ∈ initialSub R G' H' E' t, ∀ y ∈ initialSub R G' H' E' t,
      T' (x * E' t * y) = ce • T' (x * y))
    (S : Submodule R (M × M')) (h1 : (T 1, T' 1) ∈ S) :
    ∀ w ∈ initialSub R (fun i => (G i, G' i)) (fun i => (H i, H' i)) (fun i => (E i, E' i)) L,
      (T w.1, T' w.2) ∈ S := by
  intro w hw
  have hfst : ∀ {t : ℕ} {x : A × B},
      x ∈ initialSub R (fun i => (G i, G' i)) (fun i => (H i, H' i)) (fun i => (E i, E' i)) t →
        x.1 ∈ initialSub R G H E t := by
    intro t x hx
    have h := map_mem_initialSub (AlgHom.fst R A B) hx
    exact h
  have hsnd : ∀ {t : ℕ} {x : A × B},
      x ∈ initialSub R (fun i => (G i, G' i)) (fun i => (H i, H' i)) (fun i => (E i, E' i)) t →
        x.2 ∈ initialSub R G' H' E' t := by
    intro t x hx
    have h := map_mem_initialSub (AlgHom.snd R A B) hx
    exact h
  have h1' : (T.prodMap T') 1 ∈ S := by
    rw [LinearMap.prodMap_apply, Prod.fst_one, Prod.snd_one]
    exact h1
  have key := (hF.prod hF').map_mem_of_markov (T.prodMap T') cg ce ?_ ?_ S h1' L le_rfl w hw
  · rwa [LinearMap.prodMap_apply] at key
  · intro t ht x hx y hy
    simp only [LinearMap.prodMap_apply, Prod.fst_mul, Prod.snd_mul, Prod.smul_mk]
    rw [hg t ht _ (hfst hx) _ (hfst hy), hg' t ht _ (hsnd hx) _ (hsnd hy)]
  · intro t ht x hx y hy
    simp only [LinearMap.prodMap_apply, Prod.fst_mul, Prod.snd_mul, Prod.smul_mk]
    rw [he t ht _ (hfst hx) _ (hfst hy), he' t ht _ (hsnd hx) _ (hsnd hy)]

/-- The values of two Markov forms on the products of two normal words: the pairs
`(T (w i * w j), T' (w' i * w' j))` lie in every submodule that contains `(T 1, T' 1)`. -/
theorem map_normalWord_mul_prod_mem (hF : IsFamily a z δ L G H E) {B : Type*} [Ring B]
    [Algebra R B] {G' H' E' : ℕ → B} (hF' : IsFamily a z δ L G' H' E') {M M' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] (T : A →ₗ[R] M)
    (T' : B →ₗ[R] M') (cg ce : R)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * G t * y) = cg • T (x * y))
    (he : ∀ t, t < L → ∀ x ∈ initialSub R G H E t, ∀ y ∈ initialSub R G H E t,
      T (x * E t * y) = ce • T (x * y))
    (hg' : ∀ t, t < L → ∀ x ∈ initialSub R G' H' E' t, ∀ y ∈ initialSub R G' H' E' t,
      T' (x * G' t * y) = cg • T' (x * y))
    (he' : ∀ t, t < L → ∀ x ∈ initialSub R G' H' E' t, ∀ y ∈ initialSub R G' H' E' t,
      T' (x * E' t * y) = ce • T' (x * y))
    (S : Submodule R (M × M')) (h1 : (T 1, T' 1) ∈ S) (i j : NormalIndex L) :
    (T (normalWord G H E L i * normalWord G H E L j),
      T' (normalWord G' H' E' L i * normalWord G' H' E' L j)) ∈ S := by
  have h := hF.map_prod_mem_of_markov hF' T T' cg ce hg he hg' he' S h1 _
    (mul_mem (normalWord_mem_initialSub (R := R) L i) (normalWord_mem_initialSub (R := R) L j))
  have h₁ := fun i => map_normalWord (MonoidHom.fst A B) (fun i => (G i, G' i))
    (fun i => (H i, H' i)) (fun i => (E i, E' i)) L i
  have h₂ := fun i => map_normalWord (MonoidHom.snd A B) (fun i => (G i, G' i))
    (fun i => (H i, H' i)) (fun i => (E i, E' i)) L i
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at h₁ h₂
  rw [Prod.fst_mul, Prod.snd_mul, h₁, h₁, h₂, h₂] at h
  exact h

end IsFamily

end Span

section Specialization

variable {K F k : Type*} [CommRing K] [CommRing F] [CommRing k] [Algebra K F] [Algebra K k]
  {A B : Type*} [Ring A] [Algebra F A] [Algebra K A] [IsScalarTower K F A]
  [Ring B] [Algebra k B] [Algebra K B] [IsScalarTower K k B]
  {a : Kˣ} {z δ : K} {L : ℕ} {G H E : ℕ → A} {G' H' E' : ℕ → B}

/-- Specialization of the values of a Markov form. Let `K` be a ring with homomorphisms to `F`
and to `k`, and let two families with the same parameters in `K` be given, one in an algebra
over `F` with a Markov form `T` and one in an algebra over `k` with a Markov form `T'`, with
`T 1 = 1`, `T' 1 = 1` and the same constants in `K`. Then the values of `T` on the products of
two normal words are the images of elements of `K` whose images in `k` are the values of
`T'`. -/
theorem IsFamily.exists_map_normalWord_mul_eq (hF : IsFamily a z δ L G H E)
    (hF' : IsFamily a z δ L G' H' E') (T : A →ₗ[F] F) (T' : B →ₗ[k] k) (cg ce : K)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub F G H E t, ∀ y ∈ initialSub F G H E t,
      T (x * G t * y) = algebraMap K F cg * T (x * y))
    (he : ∀ t, t < L → ∀ x ∈ initialSub F G H E t, ∀ y ∈ initialSub F G H E t,
      T (x * E t * y) = algebraMap K F ce * T (x * y))
    (hg' : ∀ t, t < L → ∀ x ∈ initialSub k G' H' E' t, ∀ y ∈ initialSub k G' H' E' t,
      T' (x * G' t * y) = algebraMap K k cg * T' (x * y))
    (he' : ∀ t, t < L → ∀ x ∈ initialSub k G' H' E' t, ∀ y ∈ initialSub k G' H' E' t,
      T' (x * E' t * y) = algebraMap K k ce * T' (x * y))
    (h1 : T 1 = 1) (h1' : T' 1 = 1) (i j : NormalIndex L) :
    ∃ c : K, T (normalWord G H E L i * normalWord G H E L j) = algebraMap K F c ∧
      T' (normalWord G' H' E' L i * normalWord G' H' E' L j) = algebraMap K k c := by
  let S : Submodule K (F × k) :=
    LinearMap.range ((Algebra.linearMap K F).prod (Algebra.linearMap K k))
  have hS : ((T.restrictScalars K) 1, (T'.restrictScalars K) 1) ∈ S :=
    ⟨1, by simp [h1, h1']⟩
  obtain ⟨c, hc⟩ := hF.map_normalWord_mul_prod_mem hF' (T.restrictScalars K)
    (T'.restrictScalars K) cg ce
    (fun t ht x hx y hy => by
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Algebra.smul_def]
      exact hg t ht x (mem_initialSub_of_tower K hx) y (mem_initialSub_of_tower K hy))
    (fun t ht x hx y hy => by
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Algebra.smul_def]
      exact he t ht x (mem_initialSub_of_tower K hx) y (mem_initialSub_of_tower K hy))
    (fun t ht x hx y hy => by
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Algebra.smul_def]
      exact hg' t ht x (mem_initialSub_of_tower K hx) y (mem_initialSub_of_tower K hy))
    (fun t ht x hx y hy => by
      rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, Algebra.smul_def]
      exact he' t ht x (mem_initialSub_of_tower K hx) y (mem_initialSub_of_tower K hy))
    S hS i j
  rw [LinearMap.prod_apply, Prod.ext_iff] at hc
  exact ⟨c, hc.1.symm, hc.2.symm⟩

/-- Specialization of the Gram determinant of a Markov form: in the situation of
`BMWAlgebraB.IsFamily.exists_map_normalWord_mul_eq`, if `K` injects into `F` and the matrix of
the values of `T'` on the products of two normal words has a nonzero determinant, then so has
the matrix of the values of `T`. -/
theorem IsFamily.det_map_normalWord_mul_ne_zero (hF : IsFamily a z δ L G H E)
    (hF' : IsFamily a z δ L G' H' E') (T : A →ₗ[F] F) (T' : B →ₗ[k] k) (cg ce : K)
    (hg : ∀ t, t < L → ∀ x ∈ initialSub F G H E t, ∀ y ∈ initialSub F G H E t,
      T (x * G t * y) = algebraMap K F cg * T (x * y))
    (he : ∀ t, t < L → ∀ x ∈ initialSub F G H E t, ∀ y ∈ initialSub F G H E t,
      T (x * E t * y) = algebraMap K F ce * T (x * y))
    (hg' : ∀ t, t < L → ∀ x ∈ initialSub k G' H' E' t, ∀ y ∈ initialSub k G' H' E' t,
      T' (x * G' t * y) = algebraMap K k cg * T' (x * y))
    (he' : ∀ t, t < L → ∀ x ∈ initialSub k G' H' E' t, ∀ y ∈ initialSub k G' H' E' t,
      T' (x * E' t * y) = algebraMap K k ce * T' (x * y))
    (h1 : T 1 = 1) (h1' : T' 1 = 1) (hinj : Function.Injective (algebraMap K F))
    (hdet : (Matrix.of fun i j : NormalIndex L =>
      T' (normalWord G' H' E' L i * normalWord G' H' E' L j)).det ≠ 0) :
    (Matrix.of fun i j : NormalIndex L =>
      T (normalWord G H E L i * normalWord G H E L j)).det ≠ 0 := by
  choose c hc hc' using fun i j : NormalIndex L =>
    hF.exists_map_normalWord_mul_eq hF' T T' cg ce hg he hg' he' h1 h1' i j
  have hT : (Matrix.of fun i j : NormalIndex L =>
      T (normalWord G H E L i * normalWord G H E L j)) =
        (algebraMap K F).mapMatrix (Matrix.of c) := by
    ext i j
    simp [hc]
  have hT' : (Matrix.of fun i j : NormalIndex L =>
      T' (normalWord G' H' E' L i * normalWord G' H' E' L j)) =
        (algebraMap K k).mapMatrix (Matrix.of c) := by
    ext i j
    simp [hc']
  rw [hT, ← RingHom.map_det]
  rw [hT', ← RingHom.map_det] at hdet
  intro h0
  rw [(map_eq_zero_iff _ hinj).1 h0, map_zero] at hdet
  exact hdet rfl

end Specialization

end BMWAlgebraB
