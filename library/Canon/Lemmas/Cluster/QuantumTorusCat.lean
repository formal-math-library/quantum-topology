import Canon.Cluster.QuantumTorusCat
import Canon.Lemmas.Cluster.LaurentSkewField

/-!
# Relabelling morphisms of the category of quantum torus algebras

A bijection of the index sets of two feeds that carries the exponents `N * ε̂` of the one to
those of the other, up to signs, induces a morphism of the category `QTor*` between their
quantum torus algebras: it sends every generator to the generator of the corresponding index,
or to its inverse, and `q ^ (1 / N)` to `q ^ (1 / N)`. The isomorphisms of feeds give such
morphisms without inversions, and for feeds with `ε = 0` every set of generators may be
inverted.
-/

namespace Cluster

namespace QuantumTorusCat

open LaurentPolynomial MulOpposite CategoryTheory Feed Feed.SkewField

variable {I J : Type} [Finite I] [Finite J]

/-- A relabelling with inversions is a morphism of `QTor*`: for a bijection `σ` of the index
sets of two feeds `i` and `j` and signs `u` such that
`N * ε̂ (σ a) (σ b) = u a * u b * (N * ε̂ a b)`, there is a morphism from the quantum torus
algebra of `j` to that of `i` that sends `q ^ (1 / N)` to `q ^ (1 / N)` and the generator
`X (σ a)` to `X a` or to `(X a)⁻¹`, according to the sign `u a`. -/
theorem exists_hom_relabel_zpow (i : Feed I) (j : Feed J) (σ : I ≃ J) (u : I → ℤˣ)
    (hS : ∀ a b, QuantumTorus.scaledSkew j (σ a) (σ b) =
      u a * u b * QuantumTorus.scaledSkew i a b) :
    ∃ φ : QuantumTorusCat.of j ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom φ (qRoot j) = qRoot i ∧
        ∀ a, TorusHom.toRingHom φ (X j (σ a)) = X i a ^ ((u a : ℤˣ) : ℤ) := by
  let : Fintype I := Fintype.ofFinite I
  let : Fintype J := Fintype.ofFinite J
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : j.SkewField →ₐ[ℚ[T;T⁻¹]] i.SkewField,
      ∀ a, ψ (X j (σ a)) = X i a ^ ((u a : ℤˣ) : ℤ) :=
    LaurentSkewField.exists_algHom_xCoord_zpow laurentRoot
      (S := Matrix.of (QuantumTorus.scaledSkew i)) (S' := Matrix.of (QuantumTorus.scaledSkew j))
      (QuantumTorus.scaledSkew_antisymm i) σ u hS
  have hq : ∀ n, ψ (algebraMap ℚ[T;T⁻¹] j.SkewField (T n)) =
      algebraMap ℚ[T;T⁻¹] i.SkewField (T n) := fun n => ψ.commutes (T n)
  have hstarX : ∀ a, star i (X i a) = op (X i a) := fun a =>
    Skein.QuantumTorus.FractionField.antiHom_toFractionField_e _ _ _ _ _
  have hX0 : ∀ a, X i a ≠ 0 := XChart.ne_zero_of_isXChart
    (XChart.isXChart_xCoord (R := ℚ[T;T⁻¹]) laurentRoot (QuantumTorus.scaledSkew_antisymm i))
  have hXm : ∀ a, X i a ∈ subtractionFree i := fun a =>
    DivisionRing.subset_subtractionFreeClosure (Or.inl ⟨a, rfl⟩)
  have hX : ∀ c, star i (ψ (X j c)) = op (ψ (X j c)) := fun c => by
    obtain ⟨a, rfl⟩ := σ.surjective c
    rw [hψ, map_zpow₀, hstarX, op_zpow]
  have hT : star i (ψ (algebraMap ℚ[T;T⁻¹] j.SkewField (T 1))) =
      op (ψ (algebraMap ℚ[T;T⁻¹] j.SkewField (T (-1)))) := by
    rw [hq, hq]
    exact LaurentSkewField.antiHom_algebraMap_T 1
  refine ⟨⟨(ψ : j.SkewField →+* i.SkewField), fun x =>
    LaurentSkewField.antiHom_comm (q := laurentRoot)
      (S := Matrix.of (QuantumTorus.scaledSkew j)) (QuantumTorus.scaledSkew_antisymm j)
      (ψ : j.SkewField →+* i.SkewField) hX hT x,
    DivisionRing.mapsTo_subtractionFreeClosure _ ?_⟩, hq 1, hψ⟩
  rintro _ (⟨c, rfl⟩ | rfl)
  · obtain ⟨a, rfl⟩ := σ.surjective c
    change ψ (X j (σ a)) ∈ subtractionFree i
    rw [hψ]
    exact DivisionRing.zpow_mem_subtractionFreeClosure (hXm a) (hX0 a) _
  · change ψ (qRoot j) ∈ subtractionFree i
    rw [show ψ (qRoot j) = qRoot i from hq 1]
    exact DivisionRing.subset_subtractionFreeClosure (Or.inr rfl)

/-- An isomorphism of feeds is a morphism of `QTor*`: a bijection `σ` of the index sets that
carries the matrix `ε` and the family `d` of the feed `i` to those of the feed `j` induces a
morphism from the quantum torus algebra of `j` to that of `i` that sends `q ^ (1 / N)` to
`q ^ (1 / N)` and every generator `X (σ a)` to `X a`. -/
theorem exists_hom_relabel (i : Feed I) (j : Feed J) (σ : I ≃ J)
    (hε : ∀ a b, j.ε (σ a) (σ b) = i.ε a b) (hd : ∀ a, j.d (σ a) = i.d a) :
    ∃ φ : QuantumTorusCat.of j ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom φ (qRoot j) = qRoot i ∧
        ∀ a, TorusHom.toRingHom φ (X j (σ a)) = X i a := by
  have hrange : Set.range j.d = Set.range i.d := by
    ext n
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨σ.symm c, by rw [← hd, Equiv.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨σ a, hd a⟩
  have hlcm : QuantumTorus.lcmD j = QuantumTorus.lcmD i := by
    unfold QuantumTorus.lcmD
    congr 1
    ext n
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hrange]
  obtain ⟨φ, hq, hφ⟩ := exists_hom_relabel_zpow i j σ (fun _ => 1) fun a b => by
    rw [Units.val_one, one_mul, one_mul, QuantumTorus.scaledSkew, QuantumTorus.scaledSkew, hε,
      hd, hlcm]
  exact ⟨φ, hq, fun a => by rw [hφ, Units.val_one, zpow_one]⟩

/-- A relabelling with inversions of feeds with `ε = 0`: for two feeds with `ε = 0`, a bijection
`σ` of their index sets and a set `s` of indices, there is a morphism from the quantum torus
algebra of `j` to that of `i` that sends `q ^ (1 / N)` to `q ^ (1 / N)` and the generator
`X (σ a)` to `(X a)⁻¹` if `a` is in `s`, and to `X a` if not. -/
theorem exists_hom_relabel_inv (i : Feed I) (j : Feed J) (σ : I ≃ J)
    (h0 : ∀ a b, i.ε a b = 0) (h0' : ∀ a b, j.ε a b = 0) (s : Set I) :
    ∃ φ : QuantumTorusCat.of j ⟶ QuantumTorusCat.of i,
      TorusHom.toRingHom φ (qRoot j) = qRoot i ∧
        (∀ a ∈ s, TorusHom.toRingHom φ (X j (σ a)) = (X i a)⁻¹) ∧
        ∀ a, a ∉ s → TorusHom.toRingHom φ (X j (σ a)) = X i a := by
  classical
  obtain ⟨φ, hq, hφ⟩ := exists_hom_relabel_zpow i j σ (fun a => if a ∈ s then -1 else 1)
    fun a b => by
      rw [QuantumTorus.scaledSkew, QuantumTorus.scaledSkew, h0, h0', zero_mul, zero_mul,
        mul_zero]
  refine ⟨φ, hq, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hφ, if_pos ha, Units.val_neg, Units.val_one, zpow_neg_one]
  · rw [hφ, if_neg ha, Units.val_one, zpow_one]

end QuantumTorusCat

end Cluster
