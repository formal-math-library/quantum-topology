/-
Tests of the Reidemeister torsion of a CW complex.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.CWComplex.CircleTorsion
import Canon.Lemmas.CWComplex.TorsionChoices
import Canon.Lemmas.CWComplex.TorsionQuotient
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Topology.MaximalAbelianCovering

/-!
# Tests for the Reidemeister torsion

General facts, for any covering of a finite CW complex:

* the chain space of degree `n` of `F ⊗_φ C_*(E)` has as dimension the number of `n`-cells;
* the torsion for given lifts, orientations and order exists and is unique: the lifted cells
  do form bases of `F ⊗_φ C_*(E)`, so every finite CW complex has Reidemeister torsions;
* two Reidemeister torsions for the same `φ` differ by a sign and a factor `φ(g)`, `g ∈ G`,
  and when the complex has a vertex every such multiple of a Reidemeister torsion is one;
* a Reidemeister torsion is `0` exactly when the complex `F ⊗_φ C_*(E)` is not acyclic;
* a permutation of the order of the cells of one dimension multiplies the torsion by its sign,
  and reversing the orientation of one cell reverses the sign of the torsion;
* the vectors `1 ⊗ c` satisfy `1 ⊗ (g c) = φ(g) (1 ⊗ c)`, and the differential is `1 ⊗ ∂`.

The settings of the sources:

* the universal covering (Friedl and Vidussi): `G` is the fundamental group of `X`, and the
  torsion with respect to a ring homomorphism on `ℤ[π₁(X)]` exists, up to a sign and `φ(g)`;
* the maximal abelian covering (Turaev): `G = H₁(X)`, the complex `F ⊗_φ C_*(E)` is Mathlib's
  tensor product over the commutative ring `ℤ[H₁(X)]`, and the torsion exists, as an element of
  `F` modulo `± φ(H₁(X))`;
* a covering that is a quotient of another one has the same torsions, for a homomorphism `ψ` on
  its group ring and for the composite of `ψ` with the map of group rings: the torsions over
  any regular covering are those over the universal covering for the pulled back homomorphism.

The circle `ℝ / ℤ`, with one vertex and one edge, and its universal covering `ℝ → ℝ / ℤ`, with
group `G` the translations by integers; `t` is the image under `φ` of the translation by `1`:

* the complex `F ⊗_φ C_*(ℝ)` has the chain spaces `F`, `F`, `0`, ..., the differential sends the
  edge `[b, b + 1]` to `(t - 1) t ^ (b - a)` times the vertex `a`, and it is acyclic exactly
  when `t ≠ 1`;
* the torsion for the vertex `a` and the edge `[b, b + 1]` is `± t ^ (a - b) (t - 1)⁻¹`;
* the Reidemeister torsions of the circle are the elements `± t ^ m (t - 1)⁻¹`;
* numerical examples over `ℚ`.
-/

namespace Topology.CWComplex.ReidemeisterTorsionSanity

open CategoryTheory AlgebraicTopology Topology.RelCWComplex Set UnitAddCircle

universe u v w

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [Group G] [MulAction G E]
  {F : Type v} [Field F]

/-- The torsion for a given fundamental family of cells, orientations and order is unique. -/
theorem isTorsion_unique (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) {t t' : F}
    (h : f.IsTorsion hp φ o ord t) (h' : f.IsTorsion hp φ o ord t') : t = t' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  have hcc : c = c' := by
    funext n
    exact Module.Basis.eq_of_apply_eq fun j => (hc n j).trans (hc' n j).symm
  rw [hcc]

/-- For every fundamental family of cells, orientations and order of the cells there is a
torsion: the vectors `1 ⊗ (± ẽ)` of the cells of the family do form a basis of `F ⊗_φ C_*(E)`
in every degree. -/
theorem exists_isTorsion (f : FundamentalFamily p) (hp : IsQuotientCoveringMap p G)
    (φ : MonoidAlgebra ℤ G →+* F) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) : ∃ t, f.IsTorsion hp φ o ord t := by
  have := hp.toContinuousConstSMul
  obtain ⟨c, hc⟩ := RelCWComplex.exists_basis_extendScalars hp φ f o ord
  exact ⟨_, c, hc, rfl⟩

/-- The chain space of degree `n` of the complex `F ⊗_φ C_*(E)` has as dimension the number of
`n`-cells of `X`: the cells of a fundamental family, one over each cell of `X`, give a basis. -/
theorem finrank_twistedCellularChainComplex (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) (n : ℕ) :
    Module.finrank F ((twistedCellularChainComplex hp φ).X n) =
      Nat.card (cell (Set.univ : Set X) n) := by
  have := hp.toContinuousConstSMul
  obtain ⟨B, -⟩ := RelCWComplex.exists_basis_equivariantCellularComplex ℤ hp f n
  exact Module.finrank_eq_nat_card_basis (ExtendScalars.basis φ B)

/-- A finite CW complex has a Reidemeister torsion with respect to every ring homomorphism
`φ : ℤ[G] → F`, for every choice of a fundamental family of cells. -/
theorem exists_isReidemeisterTorsion [Finite (Set.univ : Set X)] (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) :
    ∃ τ, IsReidemeisterTorsion hp φ τ := by
  have hcell : ∀ n, _root_.Finite (cell (Set.univ : Set X) n) := fun n =>
    FiniteType.finite_cell n
  obtain ⟨t, ht⟩ := exists_isTorsion f hp φ (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (Set.univ : Set X) n)).symm)
  exact ⟨t, f, _, _, _, ht⟩

/-- The choices are harmless up to a sign and a factor `φ(g)`: two Reidemeister torsions of a
finite CW complex with respect to the same homomorphism `φ`, for any two choices of the lifts,
the orientations and the order of the cells, differ by a factor `± φ(g)` with `g` in `G`. -/
theorem isReidemeisterTorsion_eq_mul [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) {τ τ' : F}
    (h : IsReidemeisterTorsion hp φ τ) (h' : IsReidemeisterTorsion hp φ τ') :
    ∃ (ε : ℤˣ) (g : G), τ' = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * τ := by
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := h
  obtain ⟨f', o', k', ord', c', hc', rfl⟩ := h'
  have hkk : k' = k := funext fun n => Fin.equiv_iff_eq.1 ⟨(ord' n).trans (ord n).symm⟩
  subst hkk
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k' i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k' i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have := hp.toContinuousConstSMul
  exact RelCWComplex.exists_acyclicTorsion_extendScalars_eq_mul hp φ f f' o o' ord ord' c c'
    hc hc' m hk

/-- Every factor occurs: if the complex has a vertex, the multiples of a Reidemeister torsion by
a sign and by `φ(g)`, `g ∈ G`, are Reidemeister torsions; translate the lifted vertex by `g`,
and reverse its orientation for the sign `-1`. -/
theorem isReidemeisterTorsion_mul [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (i₀ : cell (Set.univ : Set X) 0) {τ : F} (h : IsReidemeisterTorsion hp φ τ) (ε : ℤˣ)
    (g : G) : IsReidemeisterTorsion hp φ (((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * τ) := by
  obtain ⟨f, o, k, ord, c, hc, rfl⟩ := h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have := hp.toContinuousConstSMul
  obtain ⟨f', o', c', hc', ht⟩ := RelCWComplex.exists_basis_acyclicTorsion_extendScalars_eq_mul
    hp φ f o ord c hc m hk i₀ ε g
  exact ⟨f', o', k, ord, c', hc', ht.symm⟩

/-- The indeterminacy is exactly the group `± φ(G)`: with a vertex, the Reidemeister torsions
with respect to `φ` are the multiples of any one of them by the signs and the elements `φ(g)`,
`g ∈ G`, so that they form one class of `F` modulo `± φ(G)`. -/
theorem isReidemeisterTorsion_iff_exists_eq_mul [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (i₀ : cell (Set.univ : Set X) 0) {τ : F} (h : IsReidemeisterTorsion hp φ τ) (τ' : F) :
    IsReidemeisterTorsion hp φ τ' ↔
      ∃ (ε : ℤˣ) (g : G), τ' = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * τ := by
  constructor
  · exact fun h' => isReidemeisterTorsion_eq_mul hp φ h h'
  · rintro ⟨ε, g, rfl⟩
    exact isReidemeisterTorsion_mul hp φ i₀ h ε g

/-- If the complex `F ⊗_φ C_*(E)` is not acyclic, the only Reidemeister torsion is `0`. -/
theorem isReidemeisterTorsion_eq_zero_of_not_acyclic [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) {τ : F}
    (hC : ¬ (twistedCellularChainComplex hp φ).Acyclic) (h : IsReidemeisterTorsion hp φ τ) :
    τ = 0 := by
  obtain ⟨f, o, k, ord, c, -, rfl⟩ := h
  exact Torsion.acyclicTorsion_of_not_acyclic c hC

/-- If the complex `F ⊗_φ C_*(E)` is acyclic, no Reidemeister torsion is `0`. -/
theorem isReidemeisterTorsion_ne_zero_of_acyclic [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) {τ : F}
    (hC : (twistedCellularChainComplex hp φ).Acyclic) (h : IsReidemeisterTorsion hp φ τ) :
    τ ≠ 0 := by
  obtain ⟨f, o, k, ord, c, -, rfl⟩ := h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  intro h0
  exact (Torsion.acyclicTorsion_eq_zero_iff c m hk).1 h0 hC

/-- The torsion of a fundamental family of cells of a finite CW complex, for any orientations
and any order of the cells, is `0` exactly when the complex `F ⊗_φ C_*(E)` is not acyclic. -/
theorem isTorsion_eq_zero_iff [Finite (Set.univ : Set X)] (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) {t : F}
    (h : f.IsTorsion hp φ o ord t) :
    t = 0 ↔ ¬ (twistedCellularChainComplex hp φ).Acyclic := by
  obtain ⟨c, -, rfl⟩ := h
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  exact Torsion.acyclicTorsion_eq_zero_iff c m hk

/-- The order of the cells enters through a sign: if the numbering of the `m`-cells of a finite
CW complex is changed by a permutation `σ`, the torsion is multiplied by the sign of `σ`.  So
exchanging two cells of the same dimension in the order reverses the sign of the torsion. -/
theorem isTorsion_update_ord [Finite (Set.univ : Set X)] (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (σ : Equiv.Perm (Fin (k m)))
    {t : F} (h : f.IsTorsion hp φ o ord t) :
    f.IsTorsion hp φ o (Function.update ord m (σ.trans (ord m)))
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * t) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, max M m < i → k i = 0 := by
    intro i hi
    have h1 := hM i ((le_max_left M m).trans hi.le)
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have hc' : ∀ n j, Function.update c m ((c m).reindex σ.symm) n j =
      f.twistedCellClass hp φ o n (Function.update ord m (σ.trans (ord m)) n j) := by
    intro n j
    by_cases hn : n = m
    · subst hn
      rw [Function.update_self, Function.update_self, Module.Basis.reindex_apply,
        Equiv.symm_symm, hc]
      rfl
    · rw [Function.update_of_ne hn, Function.update_of_ne hn, hc]
  refine ⟨Function.update c m ((c m).reindex σ.symm), hc', ?_⟩
  rw [Torsion.acyclicTorsion_chain_basis_change c (Function.update c m ((c m).reindex σ.symm))
    (max M m) hk, Finset.prod_eq_single m]
  · rw [Function.update_self, Module.Basis.det_of_apply_eq_units_smul_perm (c m)
      ((c m).reindex σ.symm) σ 1 fun j => by
        rw [Module.Basis.reindex_apply, Equiv.symm_symm, Pi.one_apply, one_smul]]
    have hs : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F)) ^ ((-1 : ℤ) ^ (m + 1)) =
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : F) := by
      rcases neg_one_pow_eq_or ℤ (m + 1) with h | h
      · rw [h, zpow_one]
      · rw [h, zpow_neg_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
        · rw [h1, Units.val_one, Int.cast_one, inv_one]
        · rw [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_neg_one]
    simp only [Pi.one_apply, Finset.prod_const_one, inv_one, Units.val_one, one_mul,
      Equiv.Perm.sign_symm]
    rw [hs]
  · intro i _ hi
    rw [Function.update_of_ne hi, Module.Basis.det_self, one_zpow]
  · intro hm
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right M m))) hm

/-- The orientations enter through a sign: reversing the orientation of one cell of a finite CW
complex reverses the sign of the torsion. -/
theorem isTorsion_neg_of_orientation [Finite (Set.univ : Set X)] (f : FundamentalFamily p)
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F)
    (o o' : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (m : ℕ) (i : cell (Set.univ : Set X) m)
    (hi : o' m i = -o m i)
    (ho : ∀ n j, (⟨n, j⟩ : Σ n, cell (Set.univ : Set X) n) ≠ ⟨m, i⟩ → o' n j = o n j)
    {t : F} (h : f.IsTorsion hp φ o ord t) : f.IsTorsion hp φ o' ord (-t) := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ n, max M m < n → k n = 0 := by
    intro n hn
    have h1 := hM n ((le_max_left M m).trans hn.le)
    have h2 : IsEmpty (Fin (k n)) := (ord n).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  have hcls : ∀ n j, o' n j = o n j →
      f.twistedCellClass hp φ o' n j = f.twistedCellClass hp φ o n j := by
    intro n j hj
    unfold FundamentalFamily.twistedCellClass
    rw [hj]
  have hneg : f.twistedCellClass hp φ o' m i = -f.twistedCellClass hp φ o m i := by
    unfold FundamentalFamily.twistedCellClass
    rw [hi, Units.neg_smul, map_neg]
    rfl
  set u : Fin (k m) → Fˣ := fun j => if j = (ord m).symm i then -1 else 1 with hu
  have hc' : ∀ n j, Function.update c m ((c m).unitsSMul u) n j =
      f.twistedCellClass hp φ o' n (ord n j) := by
    intro n j
    by_cases hn : n = m
    · subst hn
      rw [Function.update_self, Module.Basis.unitsSMul_apply, hc]
      by_cases hj : j = (ord n).symm i
      · subst hj
        rw [hu]
        simp only [if_true, Equiv.apply_symm_apply]
        rw [hneg, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
      · rw [hu]
        simp only [hj, if_false, one_smul]
        refine (hcls n _ (ho n _ fun h => hj ?_)).symm
        rw [Sigma.mk.injEq] at h
        exact (Equiv.eq_symm_apply _).2 (eq_of_heq h.2)
    · rw [Function.update_of_ne hn, hc]
      exact (hcls n _ (ho n _ fun h => hn (congrArg Sigma.fst h))).symm
  refine ⟨Function.update c m ((c m).unitsSMul u), hc', ?_⟩
  rw [Torsion.acyclicTorsion_chain_basis_change c (Function.update c m ((c m).unitsSMul u))
    (max M m) hk, Finset.prod_eq_single m]
  · rw [Function.update_self, Module.Basis.det_of_apply_eq_units_smul_perm (c m)
      ((c m).unitsSMul u) 1 u fun j => by
        rw [Module.Basis.unitsSMul_apply, Equiv.Perm.one_apply]]
    have hprod : ∏ j, u j = -1 := by
      rw [hu, Finset.prod_ite_eq' Finset.univ ((ord m).symm i) fun _ => (-1 : Fˣ)]
      simp
    have hs : (-1 : F) ^ ((-1 : ℤ) ^ (m + 1)) = -1 := by
      rcases neg_one_pow_eq_or ℤ (m + 1) with h | h
      · rw [h, zpow_one]
      · rw [h, zpow_neg_one, inv_neg_one]
    rw [hprod]
    simp only [inv_neg_one, Units.val_neg, Units.val_one, Equiv.Perm.sign_symm,
      Equiv.Perm.sign_one, Int.cast_one, mul_one]
    rw [hs, neg_one_mul]
  · intro n _ hn
    rw [Function.update_of_ne hn, Module.Basis.det_self, one_zpow]
  · intro hm
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (le_max_right M m))) hm

/-- The convention for the twist: in `F ⊗_φ C_*(E)`, the vector `1 ⊗ (g c)` of the translate of a
chain `c` by a covering transformation `g` is `φ(g)` times `1 ⊗ c`. -/
theorem mk_of_smul (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) (g : G)
    (n : ℕ) (x : (coveringCellularChainComplex hp).X n) :
    (ExtendScalars.mk φ (MonoidAlgebra.of ℤ G g • x) : (twistedCellularChainComplex hp φ).X n) =
      φ (MonoidAlgebra.of ℤ G g) •
        (ExtendScalars.mk φ x : (twistedCellularChainComplex hp φ).X n) :=
  ExtendScalars.mk_smul φ _ x

/-- For a commutative group `G`, as for the maximal abelian covering, the complex
`F ⊗_φ C_*(E)` is the tensor product of Mathlib over the commutative ring `ℤ[G]`, for the
algebra structure on `F` given by `φ`: in every degree the chain space is `F ⊗ C_n(E)`, with
`1 ⊗ c` corresponding to `1 ⊗ₜ c`, and the differential is the base change of `∂`. -/
theorem twistedCellularChainComplex_equiv_tensorProduct {G : Type w} [CommGroup G]
    [MulAction G E] (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) :
    letI := φ.toAlgebra
    ∃ e : ∀ n, (twistedCellularChainComplex hp φ).X n ≃ₗ[F]
        TensorProduct (MonoidAlgebra ℤ G) F ((coveringCellularChainComplex hp).X n),
      (∀ n x, e n (ExtendScalars.mk φ x) = (1 : F) ⊗ₜ[MonoidAlgebra ℤ G] x) ∧
        ∀ n y, e n (((twistedCellularChainComplex hp φ).d (n + 1) n).hom y) =
          ((coveringCellularChainComplex hp).d (n + 1) n).hom.baseChange F (e (n + 1) y) := by
  let _ := φ.toAlgebra
  have _ := hp.toContinuousConstSMul
  have key : ∀ n,
      (ExtendScalars.equivTensorProduct (S := MonoidAlgebra ℤ G) (F := F)
          ((equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ =>
            hp.map_smul g).X n)).toLinearMap.comp
        (ExtendScalars.map (algebraMap (MonoidAlgebra ℤ G) F)
          ((equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ =>
            hp.map_smul g).d (n + 1) n).hom) =
      (((equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ =>
            hp.map_smul g).d (n + 1) n).hom.baseChange F).comp
        (ExtendScalars.equivTensorProduct (S := MonoidAlgebra ℤ G) (F := F)
          ((equivariantCellularComplex ℤ (Set.univ : Set X) G fun g _ =>
            hp.map_smul g).X (n + 1))).toLinearMap := by
    intro n
    refine ExtendScalars.hom_ext _ fun m => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ExtendScalars.map_mk,
      ExtendScalars.equivTensorProduct_mk, LinearMap.baseChange_tmul]
  exact ⟨fun n => ExtendScalars.equivTensorProduct _, fun n x =>
    ExtendScalars.equivTensorProduct_mk _ x, fun n y => LinearMap.congr_fun (key n) y⟩

end General

section Sources

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] {F : Type v} [Field F]

/-- Friedl and Vidussi's setting, the universal covering: when the covering space `E` is simply
connected, the group `G` is the fundamental group of `X` (Mathlib's isomorphism
`IsQuotientCoveringMap.fundamentalGroupEquiv` onto the opposite group of `G`, loops being
composed in the other order), so `φ` is a ring homomorphism on `ℤ[π₁(X)]`; the finite CW
complex `X` has a Reidemeister torsion with respect to `φ`, and every other one is a multiple
of it by a sign and a factor `φ(g)`. -/
theorem exists_isReidemeisterTorsion_of_simplyConnected {p : E → X} {G : Type w} [Group G]
    [MulAction G E] [SimplyConnectedSpace E] [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (φ : MonoidAlgebra ℤ G →+* F) (e : E) :
    Nonempty (FundamentalGroup X (p e) ≃* Gᵐᵒᵖ) ∧
      ∃ τ, IsReidemeisterTorsion hp φ τ ∧
        ∀ τ', IsReidemeisterTorsion hp φ τ' →
          ∃ (ε : ℤˣ) (g : G), τ' = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ G g) * τ := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨τ, hτ⟩ := exists_isReidemeisterTorsion f hp φ
  exact ⟨⟨hp.fundamentalGroupEquiv ⟨e, rfl⟩⟩, τ, hτ,
    fun τ' h' => isReidemeisterTorsion_eq_mul hp φ hτ h'⟩

variable [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- Turaev's setting, the maximal abelian covering `p : E → X` of a CW complex, with group
`H₁(X)`: for a fundamental family of cells of `E`, with orientations and an order, and a ring
homomorphism `φ : ℤ[H₁(X)] → F`, the torsion of the based complex `F ⊗_φ C_*(E)` exists and is
unique. -/
theorem existsUnique_isTorsion_of_isMaximalAbelianCovering (hp : IsMaximalAbelianCovering p)
    (f : FundamentalFamily p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) :
    ∃! t, f.IsTorsion hp.1.toMultiplicative φ o ord t := by
  obtain ⟨t, ht⟩ := exists_isTorsion f hp.1.toMultiplicative φ o ord
  exact ⟨t, ht, fun t' ht' => isTorsion_unique f hp.1.toMultiplicative φ o ord ht' ht⟩

/-- Turaev's setting: a finite CW complex `X` has a Reidemeister torsion with respect to every
ring homomorphism `φ : ℤ[H₁(X)] → F`, taken over its maximal abelian covering, and every other
one is a multiple of it by a sign and a factor `φ(h)`, `h ∈ H₁(X)`: the torsion is an element
of `F` modulo `± φ(H₁(X))`. -/
theorem exists_isReidemeisterTorsion_of_isMaximalAbelianCovering [Finite (Set.univ : Set X)]
    (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F) :
    ∃ τ, IsReidemeisterTorsion hp.1.toMultiplicative φ τ ∧
      ∀ τ', IsReidemeisterTorsion hp.1.toMultiplicative φ τ' →
        ∃ (ε : ℤˣ) (h : Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))),
          τ' = ((ε : ℤ) : F) * φ (MonoidAlgebra.of ℤ _ h) * τ := by
  obtain ⟨f⟩ := FundamentalFamily.nonempty_iff.2
    ⟨hp.1.toMultiplicative.isCoveringMap, hp.1.toMultiplicative.surjective⟩
  obtain ⟨τ, hτ⟩ := exists_isReidemeisterTorsion f hp.1.toMultiplicative φ
  exact ⟨τ, hτ, fun τ' h' => isReidemeisterTorsion_eq_mul hp.1.toMultiplicative φ hτ h'⟩

/-- Turaev's complex: for the maximal abelian covering, the complex `F ⊗_φ C_*(E)` is in every
degree Mathlib's tensor product over the commutative ring `ℤ[H₁(X)]` of `F`, an algebra through
`φ`, with the module of cellular chains of `E`; the vector `1 ⊗ c` corresponds to `1 ⊗ₜ c`. -/
theorem twistedCellularChainComplex_equiv_tensorProduct_of_isMaximalAbelianCovering
    (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F) :
    letI := φ.toAlgebra
    ∃ e : ∀ n, (twistedCellularChainComplex hp.1.toMultiplicative φ).X n ≃ₗ[F]
        TensorProduct (MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor
          (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)))) F
          ((coveringCellularChainComplex hp.1.toMultiplicative).X n),
      ∀ n x, e n (ExtendScalars.mk φ x) = (1 : F) ⊗ₜ[MonoidAlgebra ℤ _] x := by
  obtain ⟨e, he, -⟩ := twistedCellularChainComplex_equiv_tensorProduct hp.1.toMultiplicative φ
  exact ⟨e, he⟩

end Sources

section Quotient

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [CWComplex (Set.univ : Set X)] {p : E → X} {p' : E' → X} {G : Type w} [Group G]
  [MulAction G E] {G' : Type w} [Group G'] [MulAction G' E'] {F : Type v} [Field F]

/-- The covering matters only through the homomorphism: let `p : E → X` and `p' : E' → X` be
regular coverings of a finite CW complex with groups `G` and `G'`, and let `Φ : E → E'` be a
continuous map over `X` that is equivariant along a surjective homomorphism `κ : G → G'`, so
that `E'` is a quotient of `E`.  For a ring homomorphism `ψ : ℤ[G'] → F`, the Reidemeister
torsions of `X` over `E'` with respect to `ψ` are its Reidemeister torsions over `E` with
respect to the composite `ℤ[G] → ℤ[G'] → F`.  With `E` the universal covering, the torsions
over any regular covering are Friedl and Vidussi's torsions for the homomorphism pulled back to
the group ring of the fundamental group. -/
theorem isReidemeisterTorsion_comp_iff_of_equivariant [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G') (κ : G →* G')
    (hκ : Function.Surjective κ) (ψ : MonoidAlgebra ℤ G' →+* F) (Φ : C(E, E'))
    (hΦ : ∀ e, p' (Φ e) = p e) (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e) (τ : F) :
    IsReidemeisterTorsion hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) τ ↔
      IsReidemeisterTorsion hp' ψ τ :=
  IsReidemeisterTorsion.iff_of_equivariant hp hp' κ hκ ψ Φ hΦ hΦG τ

/-- The same for one family of cells: a fundamental family `f` of cells of `E` and the family
`f'` of their images in a quotient covering `E'`, with the same orientations and order, have
the same torsion, with respect to `ψ ∘ κ` over `E` and to `ψ` over `E'`. -/
theorem isTorsion_comp_iff_of_equivariant [Finite (Set.univ : Set X)]
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G') (κ : G →* G')
    (ψ : MonoidAlgebra ℤ G' →+* F) (Φ : C(E, E')) (hΦ : ∀ e, p' (Φ e) = p e)
    (hΦG : ∀ (g : G) (e : E), Φ (g • e) = κ g • Φ e)
    (f : FundamentalFamily p) (f' : FundamentalFamily p')
    (hf : ∀ n i v, f'.lift n i v = Φ (f.lift n i v))
    (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (Set.univ : Set X) n) (t : F) :
    f.IsTorsion hp (ψ.comp (MonoidAlgebra.mapDomainRingHom ℤ κ)) o ord t ↔
      f'.IsTorsion hp' ψ o ord t := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := ∅))
  have hk : ∀ i, m < i → k i = 0 := by
    intro i hi
    have h1 := hm i hi.le
    have h2 : IsEmpty (Fin (k i)) := (ord i).isEmpty
    by_contra h3
    exact h2.elim ⟨0, Nat.pos_of_ne_zero h3⟩
  exact FundamentalFamily.isTorsion_iff_of_equivariant κ ψ Φ hΦ hΦG hf o ord m hk t

end Quotient

section Circle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.uniqueCellZero
  UnitAddCircle.uniqueCellOne UnitAddCircle.continuousConstSMul_deck
  UnitAddCircle.finite_cwComplex

variable {F : Type u} [Field F]
  (φ : MonoidAlgebra ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) →+* F)

/-- The complex `F ⊗_φ C_*(ℝ)` of the universal covering of the circle is acyclic exactly when
the image `t` of the generator of the group is not `1`. -/
theorem acyclic_twistedCellularChainComplex_circle_iff :
    (twistedCellularChainComplex isQuotientCoveringMap_coe φ).Acyclic ↔
      φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ≠ 1 :=
  acyclic_extendScalars_iff φ

/-- The torsion of the circle for the vertex `a`, the edge `[b, b + 1]` of the line,
orientations `o` and any order of the cells: it is `± t ^ (a - b) (t - 1)⁻¹`, with the sign the
product of the two orientations. -/
theorem isTorsion_fundamentalFamily_iff (a b : ℤ)
    (o : ∀ n, cell (univ : Set UnitAddCircle) n → ℤˣ) {k : ℕ → ℕ}
    (ord : ∀ n, Fin (k n) ≃ cell (univ : Set UnitAddCircle) n) (τ : F) :
    (fundamentalFamily a b).IsTorsion isQuotientCoveringMap_coe φ o ord τ ↔
      τ = ((o 0 vertex : ℤ) : F) * ((o 1 edge : ℤ) : F) *
        φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^
          (a - b) *
        (φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) -
          1)⁻¹ := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact acyclicTorsion_extendScalars φ a b o ord c hc
  · rintro rfl
    obtain ⟨c, hc⟩ := exists_basis_extendScalars φ a b o ord
    exact ⟨c, hc, (acyclicTorsion_extendScalars φ a b o ord c hc).symm⟩

/-- The Reidemeister torsions of the circle with respect to `φ` are the elements
`± t ^ m (t - 1)⁻¹`, where `t` is the image under `φ` of the generator of the group of the
universal covering.  For `t = 1` the only one is `0`. -/
theorem isReidemeisterTorsion_circle_iff (τ : F) :
    IsReidemeisterTorsion isQuotientCoveringMap_coe φ τ ↔
      ∃ (ε : ℤˣ) (m : ℤ), τ = ((ε : ℤ) : F) *
        φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^ m *
        (φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) -
          1)⁻¹ := by
  constructor
  · rintro ⟨f, o, k, ord, h⟩
    obtain ⟨a, b, rfl⟩ := exists_eq_fundamentalFamily f
    rw [isTorsion_fundamentalFamily_iff] at h
    refine ⟨o 0 vertex * o 1 edge, a - b, ?_⟩
    rw [h, Units.val_mul, Int.cast_mul]
  · rintro ⟨ε, m, rfl⟩
    have hcell : ∀ n, _root_.Finite (cell (univ : Set UnitAddCircle) n) := fun n =>
      FiniteType.finite_cell n
    refine ⟨fundamentalFamily m 0, fun n _ => if n = 0 then ε else 1, _,
      fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm, ?_⟩
    rw [isTorsion_fundamentalFamily_iff]
    simp

/-- In the complex `F ⊗_φ C_*(ℝ)` of the circle, the differential sends the vector of the edge
`[b, b + 1]` to `(t - 1) t ^ (b - a)` times the vector of the vertex `a`, for the orientations
of the characteristic maps: the end points of the edge are the translates of the vertex `a` by
`b + 1 - a` and `b - a`. -/
theorem d_twistedCellClass_edge (a b : ℤ) :
    ((twistedCellularChainComplex isQuotientCoveringMap_coe φ).d 1 0).hom
        ((fundamentalFamily a b).twistedCellClass isQuotientCoveringMap_coe φ (fun _ _ => 1) 1
          edge) =
      ((φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) - 1) *
        φ (MonoidAlgebra.of ℤ (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (deck 1)) ^
          (b - a)) •
        (fundamentalFamily a b).twistedCellClass isQuotientCoveringMap_coe φ (fun _ _ => 1) 0
          vertex := by
  have key := map_mk_equivariantCellClass_edgeLift φ a b
  rw [← one_smul ℤˣ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 1 (edgeLift b)),
    ← one_smul ℤˣ (equivariantCellClass ℤ (univ : Set UnitAddCircle)
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) coe_smul 0 (vertexLift a))] at key
  exact key

/-- The chain spaces of the complex `F ⊗_φ C_*(ℝ)` of the circle have the dimensions
`1, 1, 0, 0, ...`: the numbers of cells of the circle. -/
theorem finrank_twistedCellularChainComplex_circle (n : ℕ) :
    Module.finrank F ((twistedCellularChainComplex isQuotientCoveringMap_coe φ).X n) =
      if n ≤ 1 then 1 else 0 := by
  have hcell : ∀ n, _root_.Finite (cell (univ : Set UnitAddCircle) n) := fun n =>
    FiniteType.finite_cell n
  obtain ⟨c, -⟩ := exists_basis_extendScalars φ 0 0 (fun _ _ => 1)
    (fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm)
  obtain ⟨h0, h1, hn⟩ := card_of_equiv_cell
    (fun n => (Finite.equivFin (cell (univ : Set UnitAddCircle) n)).symm)
  have h := Module.finrank_eq_card_basis (c n)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | m + 2 => exact hn (m + 2) (by omega)

/-- Over `ℚ` with `t = 3`: the differential sends the vector of the edge `[1, 2]` to
`6 = (t - 1) t` times the vector of the vertex `0`; the end points of the edge are the
translates of this vertex by `2` and by `1`. -/
theorem d_twistedCellClass_edge_three :
    ((twistedCellularChainComplex isQuotientCoveringMap_coe
        (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero))).d 1 0).hom
      ((fundamentalFamily 0 1).twistedCellClass isQuotientCoveringMap_coe
        (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun _ _ => 1) 1 edge) =
    (6 : ℚ) • (fundamentalFamily 0 1).twistedCellClass isQuotientCoveringMap_coe
        (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun _ _ => 1) 0 vertex := by
  rw [d_twistedCellClass_edge, deckCharacter_of_deck_one]
  norm_num

/-- Over `ℚ` with `t = 3`: the chains of degree `0` of the complex of the circle form a space
of dimension `1`, spanned by one vertex of the line; its other vertices are the translates of
this one, and the chains are tensored over the group ring of the translations. -/
theorem finrank_twistedCellularChainComplex_circle_three :
    Module.finrank ℚ ((twistedCellularChainComplex isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero))).X 0) = 1 := by
  rw [finrank_twistedCellularChainComplex_circle, if_pos zero_le_one]

/-- Over `ℚ` with `t = 3`: for the vertex `0`, the edge `[0, 1]` and the orientations of the
characteristic maps, the torsion of the circle is `1 / 2 = (t - 1)⁻¹`. -/
theorem isTorsion_fundamentalFamily_three :
    (fundamentalFamily 0 0).IsTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun _ _ => 1) cellOrder (1 / 2) := by
  rw [isTorsion_fundamentalFamily_iff, deckCharacter_of_deck_one]
  norm_num

/-- Over `ℚ` with `t = 3`: for the vertex `1` with the opposite orientation and the edge
`[0, 1]`, the torsion of the circle is `-3 / 2 = -t (t - 1)⁻¹`. -/
theorem isTorsion_fundamentalFamily_three_neg :
    (fundamentalFamily 1 0).IsTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun n _ => if n = 0 then -1 else 1)
      cellOrder (-3 / 2) := by
  rw [isTorsion_fundamentalFamily_iff, deckCharacter_of_deck_one]
  norm_num

/-- Over `ℚ` with `t = 3`: for the vertex `1` and the edge `[0, 1]`, with the orientations of
the characteristic maps, the torsion of the circle is not `1 / 2`. -/
theorem not_isTorsion_fundamentalFamily_three :
    ¬ (fundamentalFamily 1 0).IsTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun _ _ => 1) cellOrder (1 / 2) := by
  rw [isTorsion_fundamentalFamily_iff, deckCharacter_of_deck_one]
  norm_num

/-- Over `ℚ` with `t = 3`: `1 / 2 = (t - 1)⁻¹` is a Reidemeister torsion of the circle. -/
theorem isReidemeisterTorsion_circle_three_half :
    IsReidemeisterTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (1 / 2) := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  exact ⟨1, 0, by norm_num⟩

/-- Over `ℚ` with `t = 3`: `-3 / 2 = -t (t - 1)⁻¹` is a Reidemeister torsion of the circle, for
other lifts and orientations of the cells. -/
theorem isReidemeisterTorsion_circle_three_neg :
    IsReidemeisterTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (-3 / 2) := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  exact ⟨-1, 1, by norm_num⟩

/-- Over `ℚ` with `t = 3`: `0` is not a Reidemeister torsion of the circle, whose twisted
complex is acyclic. -/
theorem not_isReidemeisterTorsion_circle_three_zero :
    ¬ IsReidemeisterTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) 0 := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  rintro ⟨ε, m, h⟩
  have h3 : (3 : ℚ) ^ m ≠ 0 := zpow_ne_zero m three_ne_zero
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num at h <;> exact h3 h

/-- Over `ℚ` with `t = -1`: `1 / 2` is a Reidemeister torsion of the circle. -/
theorem isReidemeisterTorsion_circle_neg_one_half :
    IsReidemeisterTorsion isQuotientCoveringMap_coe (deckCharacter (-1 : ℚˣ)) (1 / 2) := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  exact ⟨-1, 0, by norm_num⟩

/-- Over `ℚ` with `t = -1`: the Reidemeister torsions of the circle are `1 / 2` and `-1 / 2`;
the number `2`, the value of `t - 1` up to sign, is not one of them. -/
theorem not_isReidemeisterTorsion_circle_neg_one_two :
    ¬ IsReidemeisterTorsion isQuotientCoveringMap_coe (deckCharacter (-1 : ℚˣ)) 2 := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  rintro ⟨ε, m, h⟩
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.even_or_odd m with hm | hm <;>
    simp [hm.neg_one_zpow] at h <;> norm_num at h

/-- For the trivial homomorphism, `t = 1`, the complex of the circle is not acyclic and `0` is
a Reidemeister torsion. -/
theorem isReidemeisterTorsion_circle_one_zero :
    IsReidemeisterTorsion isQuotientCoveringMap_coe (deckCharacter (1 : ℚˣ)) 0 := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  exact ⟨1, 0, by norm_num⟩

/-- For the trivial homomorphism, `t = 1`, the number `1` is not a Reidemeister torsion of the
circle. -/
theorem not_isReidemeisterTorsion_circle_one_one :
    ¬ IsReidemeisterTorsion isQuotientCoveringMap_coe (deckCharacter (1 : ℚˣ)) 1 := by
  rw [isReidemeisterTorsion_circle_iff, deckCharacter_of_deck_one]
  rintro ⟨ε, m, h⟩
  norm_num at h

/-- For the trivial homomorphism, `t = 1`, the complex of the circle is not acyclic, and the
torsion for the vertex `0`, the edge `[0, 1]` and the orientations of the characteristic maps
is `0`. -/
theorem isTorsion_fundamentalFamily_one :
    (fundamentalFamily 0 0).IsTorsion isQuotientCoveringMap_coe (deckCharacter (1 : ℚˣ))
      (fun _ _ => 1) cellOrder 0 := by
  rw [isTorsion_fundamentalFamily_iff, deckCharacter_of_deck_one]
  norm_num

/-- Over `ℚ` with `t = 3`: for the vertex `0` and the edge `[2, 3]`, the lift of the edge moved
two steps by the group, the torsion of the circle is `1 / 18 = t ^ (-2) (t - 1)⁻¹`. -/
theorem isTorsion_fundamentalFamily_three_translate :
    (fundamentalFamily 0 2).IsTorsion isQuotientCoveringMap_coe
      (deckCharacter (Units.mk0 (3 : ℚ) three_ne_zero)) (fun _ _ => 1) cellOrder (1 / 18) := by
  rw [isTorsion_fundamentalFamily_iff, deckCharacter_of_deck_one]
  norm_num

end Circle

end Topology.CWComplex.ReidemeisterTorsionSanity
