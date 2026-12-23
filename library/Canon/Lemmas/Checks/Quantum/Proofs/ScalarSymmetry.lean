/-
The symmetry index does not classify states when a matrix of the symmetry is scalar.
-/
import Canon.Lemmas.Checks.Quantum.PairStates
import Canon.Lemmas.Checks.Quantum.SymmetryIndexStates
import Canon.Quantum.Lattice.SPTIndex.Proofs.Completeness

/-!
# Symmetries with scalar matrices

The eight symmetries of the square act faithfully on a qubit by their integer matrices, and that of
the half turn is the scalar `-1`. On a chain of qubits the half turn acts trivially, so the action
is one of the four symmetries up to sign, which act on one qubit only projectively. Two states of
maximally entangled pairs of neighbours, one with a pair across the cut of the chain and one
without, have different indices for the four symmetries and the same index, zero, for the eight.
Automorphisms that are asymptotically inner in the fixed points keep the index for the four. So the
index for the eight does not classify pure invariant split states.

## Main results

* `Checks.Quantum.exists_isSymmetryIndex_not_quasiEquivalent`: the completeness of the index fails
  for a faithful symmetry with a scalar matrix.
-/

open CStarAlgebra Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra groupCohomology
open scoped ComplexOrder Matrix

universe u

namespace Checks.Quantum

/-- The integer matrices of the symmetries of the square are orthogonal over `ℂ` too. -/
theorem map_mul_transpose (g : Matrix.orthogonalGroup (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ) *
      ((g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ))ᵀ = 1 := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff (Fin 2) ℤ).1 g.2,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The symmetries of the square acting on a qubit by their matrices. -/
noncomputable def squareRep :
    Matrix.orthogonalGroup (Fin 2) ℤ →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨(g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ),
    Matrix.mem_unitaryGroup_iff.2 (Eq.trans (congrArg
      (fun M => (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℂ) * M)
      (Matrix.ext fun i j => by simp)) (map_mul_transpose g))⟩
  map_one' := Subtype.ext (Matrix.map_one _ (map_zero _) (map_one _))
  map_mul' u v := Subtype.ext (Matrix.map_mul (f := Int.castRingHom ℂ))

/-- There are finitely many symmetries of the square. -/
instance : Finite (Matrix.orthogonalGroup (Fin 2) ℤ) := by
  refine Finite.of_injective (β := Fin 2 → Fin 2 → Set.Icc (-1 : ℤ) 1)
    (fun u i j => ⟨(u : Matrix (Fin 2) (Fin 2) ℤ) i j, ?_⟩) fun u v h => Subtype.ext
      (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun h i) j))
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℤ).1 u.2) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum
    (f := fun j => (u : Matrix (Fin 2) (Fin 2) ℤ) i j * (u : Matrix (Fin 2) (Fin 2) ℤ)ᵀ j i)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)).trans_eq h))

/-- Representatives of the symmetries of the square up to sign. -/
def pauliSign (a : Multiplicative (ZMod 2 × ZMod 2)) : Matrix.orthogonalGroup (Fin 2) ℤ :=
  ⟨!![0, 1; 1, 0] ^ a.toAdd.1.val * !![1, 0; 0, -1] ^ a.toAdd.2.val, by
    rw [Matrix.mem_orthogonalGroup_iff]
    revert a
    decide⟩

/-- The representatives multiply up to sign. -/
theorem pauliSign_mul : ∀ a b, ∃ e : ℤˣ, (pauliSign a : Matrix (Fin 2) (Fin 2) ℤ) * pauliSign b =
    (e : ℤ) • (pauliSign (a * b) : Matrix (Fin 2) (Fin 2) ℤ) := by
  decide

/-- A sign of the integer matrix is a phase of the complex one. -/
theorem exists_squareRep_eq_smul {g k : Matrix.orthogonalGroup (Fin 2) ℤ} {e : ℤˣ}
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) = (e : ℤ) • (k : Matrix (Fin 2) (Fin 2) ℤ)) :
    ∃ z : Circle, (z : ℂ) = (e : ℤ) ∧ (squareRep g : Matrix (Fin 2) (Fin 2) ℂ) =
      (z : ℂ) • (squareRep k : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨⟨((e : ℤ) : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩, rfl, Matrix.ext fun i j => ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or e <;> simp
  · exact (congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun h i) j)).trans (Int.cast_mul _ _)

section Chain

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A phase of the matrix comes out once for every site. -/
theorem tensorUnitary_eq_smul {u v : Matrix.unitaryGroup (Fin n) ℂ} {z : Circle}
    (h : (u : Matrix (Fin n) (Fin n) ℂ) = (z : ℂ) • (v : Matrix (Fin n) (Fin n) ℂ))
    (X : Finset V) : (tensorUnitary ι X u : A) =
      ((z ^ X.card : Circle) : ℂ) • (tensorUnitary ι X v : A) := by
  change ι X (productOp fun _ => (u : Matrix (Fin n) (Fin n) ℂ)) = _
  rw [h, productOp_smul, map_smul]
  simp
  rfl

/-- On-site symmetries whose matrices differ by a phase agree. -/
theorem apply_eq_of_smul {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U Set.univ β) {g h : G} {z : Circle}
    (hz : (U g : Matrix (Fin n) (Fin n) ℂ) = (z : ℂ) • (U h : Matrix (Fin n) (Fin n) ℂ)) (a : A) :
    β g a = β h a := by
  refine DFunLike.congr_fun (hι.hom_ext (f := (β g : A →⋆ₐ[ℂ] A)) (g := (β h : A →⋆ₐ[ℂ] A))
    fun X c => ?_) a
  refine (apply_eq_conj hβ g X c).trans (Eq.trans ?_ (apply_eq_conj hβ h X c).symm)
  rw [tensorUnitary_eq_smul hz X, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
  simp

end Chain

section Class

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- A unitary representation has class zero. -/
theorem hasProjectiveClass_zero {G : Type} [Group G] {u : G → unitary R}
    (h : ∀ g k, (u g : R) * u k = u (g * k)) : Representation.HasProjectiveClass u 0 :=
  Representation.hasProjectiveClass_iff.2
    ⟨0, fun g k => (h g k).trans (one_smul ℂ (u (g * k) : R)).symm, map_zero _⟩

/-- The unitaries of a projective representation of class zero of a commutative group commute. -/
theorem mul_comm_of_hasProjectiveClass_zero {G : Type} [CommGroup G] {u : G → unitary R}
    (h : Representation.HasProjectiveClass u 0) (g k : G) : (u g : R) * u k = u k * u g := by
  obtain ⟨c, hc, h0⟩ := Representation.hasProjectiveClass_iff.1 h
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff _).1 h0
  have h1 : c (g, k) = c (k, g) := by
    rw [← congrFun hf (g, k), ← congrFun hf (k, g)]
    show f k - f (g * k) + f g = f g - f (k * g) + f k
    rw [mul_comm g k]
    abel
  rw [hc, hc, h1, mul_comm g k]

end Class

variable {A : Type u} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The state of the entangled pairs `{2k + δ, 2k + δ + 1}` of a chain of qubits: its index at the
cut between `-1` and `0` is zero for the symmetries of the square, and for the four symmetries up to
sign it is the class of their matrices at the sites of `F`. -/
theorem exists_chainState (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {β : Matrix.orthogonalGroup (Fin 2) ℤ → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction squareRep Set.univ β) {δ : ℤ} (hδ : δ = 0 ∨ δ = 1) {F F' : Finset ℤ}
    (hF : (F : Set ℤ) ⊆ Set.Ici 0) (hF' : (F' : Set ℤ) ⊆ (Set.Ici 0)ᶜ)
    (hFF : F ∪ F' = {δ - 2, δ - 1}) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsPureState ω ∧ (∀ g a, ω (β g a) = ω a) ∧ hι.IsSplit (Set.Ici 0) ω ∧
      hι.IsSymmetryIndex (Set.Ici 0) β ω 0 ∧
      ∀ κ, Representation.HasProjectiveClass
          (fun a => tensorUnitary ι F (squareRep (pauliSign a))) κ →
        hι.IsSymmetryIndex (Set.Ici 0) (fun a => β (pauliSign a)) ω κ := by
  have hB : Pairwise fun j k : ℤ => Disjoint ({2 * j + δ, 2 * j + δ + 1} : Finset ℤ)
      {2 * k + δ, 2 * k + δ + 1} := fun j k hjk => by
    simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcov : ∀ s : ℤ, ∃ k : ℤ, s ∈ ({2 * k + δ, 2 * k + δ + 1} : Finset ℤ) := fun s =>
    ⟨(s - δ) / 2, by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega⟩
  have hΓ : ∀ k : ℤ, k ≠ -1 → (({2 * k + δ, 2 * k + δ + 1} : Finset ℤ) : Set ℤ) ⊆ Set.Ici 0 ∨
      (({2 * k + δ, 2 * k + δ + 1} : Finset ℤ) : Set ℤ) ⊆ (Set.Ici 0)ᶜ := fun k hk => by
    refine (le_or_gt 0 k).imp (fun h x hx => ?_) fun h x hx => ?_ <;>
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_Ici, Set.mem_compl_iff] at hx ⊢
      omega
  obtain ⟨ω, hω, hs, h⟩ := exists_pairState hι (fun k => by omega) hB hcov (-1) hΓ hF hF'
    (hFF.trans (by ring_nf))
  obtain ⟨hinv, hi⟩ := h _ squareRep β hβ map_mul_transpose
  refine ⟨ω, hω, hinv, hs, hi _ id (fun a b x => hβ.apply_apply a b x) 0
    (hasProjectiveClass_zero fun g k => ?_), hi _ pauliSign fun a b x => ?_⟩
  · exact congrArg Subtype.val (((tensorUnitary ι F).comp squareRep).map_mul g k).symm
  · obtain ⟨e, he⟩ := pauliSign_mul a b
    obtain ⟨z, -, hz⟩ := exists_squareRep_eq_smul (g := pauliSign a * pauliSign b) he
    exact (hβ.apply_apply _ _ x).trans (apply_eq_of_smul hβ hz x)

/-- **The index is not complete when a matrix of the symmetry is scalar.** On every chain of qubits
a finite group acts through a faithful representation such that two pure invariant split states have
the same index, but neither is quasi-equivalent to the other composed with a product of
asymptotically inner fixed automorphisms of the two half chains. -/
theorem exists_isSymmetryIndex_not_quasiEquivalent (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (U : G →* Matrix.unitaryGroup (Fin 2) ℂ)
      (β : G → A ≃⋆ₐ[ℂ] A) (ω₀ ω₁ : A →ₗ[ℂ] ℂ), Function.Injective U ∧
      hι.IsOnSiteAction U Set.univ β ∧ IsPureState ω₀ ∧ IsPureState ω₁ ∧
      (∀ g a, ω₀ (β g a) = ω₀ a) ∧ (∀ g a, ω₁ (β g a) = ω₁ a) ∧
      hι.IsSplit (Set.Ici 0) ω₀ ∧ hι.IsSplit (Set.Ici 0) ω₁ ∧
      (∃ κ, hι.IsSymmetryIndex (Set.Ici 0) β ω₀ κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω₁ κ) ∧
      ¬ ∃ (ΞL : hι.regionAlgebra (Set.Iio 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Iio 0))
          (ΞR : hι.regionAlgebra (Set.Ici 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Ici 0))
          (Ξ : A ≃⋆ₐ[ℂ] A),
          hι.IsAsymptoticallyInnerFixed (Set.Iio 0) β ΞL ∧
          hι.IsAsymptoticallyInnerFixed (Set.Ici 0) β ΞR ∧
          (∀ a : hι.regionAlgebra (Set.Iio 0), Ξ a = (ΞL a : A)) ∧
          (∀ a : hι.regionAlgebra (Set.Ici 0), Ξ a = (ΞR a : A)) ∧
          LinearMap.AreQuasiEquivalent ω₁ (ω₀.comp Ξ.toAlgEquiv.toLinearMap) := by
  obtain ⟨β, hβ, -⟩ := hι.existsUnique_isOnSiteAction squareRep Set.univ
  obtain ⟨ω₀, hω₀, hinv₀, hs₀, hi₀, h₀⟩ := exists_chainState hι hβ (Or.inl rfl) (F := ∅)
    (F' := {-2, -1}) (by simp) (by simp [Set.insert_subset_iff]) (by simp)
  obtain ⟨ω₁, hω₁, hinv₁, hs₁, hi₁, h₁⟩ := exists_chainState hι hβ (Or.inr rfl) (F := {0})
    (F' := {-1}) (by simp) (by simp) (by decide)
  refine ⟨_, inferInstance, inferInstance, squareRep, β, ω₀, ω₁, fun g k h => ?_, hβ, hω₀, hω₁,
    hinv₀, hinv₁, hs₀, hs₁, ⟨0, hi₀, hi₁⟩, ?_⟩
  · refine Subtype.ext (Matrix.ext fun i j => Int.cast_injective (α := ℂ) ?_)
    exact congrFun (congrFun (congrArg Subtype.val h) i) j
  · rintro ⟨-, ΞR, Ξ, -, ⟨w, hw⟩, -, hΞ, he⟩
    have : Nontrivial A := (hι.injective ∅).nontrivial
    have hm : ∀ (X : Finset ℤ) (g k : Matrix.orthogonalGroup (Fin 2) ℤ) (e : ℤˣ),
        (g : Matrix (Fin 2) (Fin 2) ℤ) = (e : ℤ) • (k : Matrix (Fin 2) (Fin 2) ℤ) →
        ∃ z : Circle, (z : ℂ) = (e : ℤ) ∧ (tensorUnitary ι X (squareRep g) : A) =
          ((z ^ X.card : Circle) : ℂ) • (tensorUnitary ι X (squareRep k) : A) :=
      fun X g k e h => (exists_squareRep_eq_smul h).imp fun z hz =>
        ⟨hz.1, tensorUnitary_eq_smul hz.2 X⟩
    have hmul : ∀ (X : Finset ℤ) (g k : Matrix.orthogonalGroup (Fin 2) ℤ),
        (tensorUnitary ι X (squareRep g) : A) * tensorUnitary ι X (squareRep k) =
          tensorUnitary ι X (squareRep (g * k)) := fun X g k =>
      congrArg Subtype.val (((tensorUnitary ι X).comp squareRep).map_mul g k).symm
    -- the index for the four symmetries up to sign is zero for `ω₀`, hence for `ω₁`
    have h2 := isSymmetryIndex_of_areQuasiEquivalent hω₀ hω₁ hs₀ hs₁ (β := fun a => β (pauliSign a))
      ⟨w, hw.1, hw.2.1, fun t ht => ⟨(hw.2.2.1 t ht).1, (hw.2.2.1 t ht).2.1, fun a =>
        (hw.2.2.1 t ht).2.2 _⟩, hw.2.2.2⟩ hΞ he (h₀ 0 (hasProjectiveClass_zero fun a b => ?_))
    · obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class
        (fun a => tensorUnitary ι {0} (squareRep (pauliSign a))) fun a b => by
          obtain ⟨e, he⟩ := pauliSign_mul a b
          obtain ⟨z, -, hz⟩ := hm {0} (pauliSign a * pauliSign b) _ e he
          exact ⟨_, (hmul _ _ _).trans hz⟩
      obtain rfl := isSymmetryIndex_unique (fun a => hβ.image_regionAlgebra (pauliSign a) _)
        (h₁ κ hκ) h2
      let a : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
      let b : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (0, 1)
      obtain ⟨z, h3, hz⟩ := hm {0} (pauliSign a * pauliSign b) (pauliSign b * pauliSign a) (-1)
        (by decide)
      have h4 := mul_comm_of_hasProjectiveClass_zero hκ a b
      rw [hmul, hmul, hz, Finset.card_singleton, pow_one] at h4
      have h5 := Representation.circle_eq_of_smul_eq (b := 1) (h4.trans (by simp))
      rw [h5] at h3
      norm_num at h3
    · obtain ⟨e, he⟩ := pauliSign_mul a b
      obtain ⟨z, -, hz⟩ := hm ∅ (pauliSign a * pauliSign b) _ e he
      exact (hmul _ _ _).trans (hz.trans (by simp))

end Checks.Quantum
