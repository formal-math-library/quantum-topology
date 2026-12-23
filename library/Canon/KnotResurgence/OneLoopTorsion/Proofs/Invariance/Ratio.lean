/-
The ratio of two torsions with based homology as the torsion of a cone.
-/
import Canon.Lemmas.SpineCalculus.Torsion.Homology
import Canon.Torsion.Adjoint

/-!
# The torsions of two triangulations compared

Let two triangulations of a space carry bases of their twisted homology in degrees one and two,
and let a chain map between their twisted complexes carry the vectors of the first bases to
multiples of those of the second, the factors of a component agreeing in the two degrees up to
sign.  The torsions then differ by the torsion of the cone of the map, up to sign: the factors
cancel between the two degrees (`SpineCalculus.exists_twistedTorsion_eq_cone_mul`).

## Main results

* `SpineCalculus.Torsion.exists_torsion_eq_matTorsion_coneMat_mul_of_smul`: the algebra.
* `SpineCalculus.exists_twistedTorsion_eq_cone_mul`: for triangulations.
-/

open Matrix CategoryTheory

namespace SpineCalculus

namespace Torsion

open _root_.Torsion (matrixComplex matrixBasis)

/-- **Change of the torsion under a chain map, with factors.**  If a chain map carries a basis of
the homology to non-zero multiples of another and the alternating product of the factors is one,
the torsions differ by the torsion of its cone, up to sign. -/
theorem exists_torsion_eq_matTorsion_coneMat_mul_of_smul {F : Type} [Field F] {ι ι' : ℕ → Type}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)]
    [∀ n, DecidableEq (ι' n)] {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    {hM : ∀ n, M n * M (n + 1) = 0} {M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F}
    {hM' : ∀ n, M' n * M' (n + 1) = 0} {N N' : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))
    (e' : ∀ n, ι' n ≃ Fin (N' n)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M hM).homology i))
    (h' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i))
    (f : ∀ n, Matrix (ι' n) (ι n) F) (hf : ∀ n, M' n * f (n + 1) = f n * M n)
    (c : ∀ i, Fin (k i) → Fˣ)
    (hh : ∀ i j, ∃ (y : (matrixComplex M hM).cycles i) (y' : (matrixComplex M' hM').cycles i)
      (ε : ℤˣ), ((matrixComplex M' hM').iCycles i).hom y' =
          f i *ᵥ (((matrixComplex M hM).iCycles i).hom y : ι i → F) ∧
        ((matrixComplex M hM).homologyπ i).hom y = h i j ∧
        ((matrixComplex M' hM').homologyπ i).hom y' =
          ((ε : ℤ) : F) • (c i j : F) • h' i j)
    {m : ℕ} (hι : ∀ i, m < i → IsEmpty (ι i)) (hι' : ∀ i, m < i → IsEmpty (ι' i))
    (hc : ∏ i ∈ Finset.range (m + 1), (∏ j, (c i j : F)) ^ ((-1 : ℤ) ^ (i + 1)) = 1) :
    matTorsion (coneMat M' M f) ≠ 0 ∧ ∃ s : ℤˣ,
      _root_.Torsion.torsion (matrixComplex M' hM') (matrixBasis M' hM' e') h' =
        ((s : ℤ) : F) * (matTorsion (coneMat M' M f) *
          _root_.Torsion.torsion (matrixComplex M hM) (matrixBasis M hM e) h) := by
  let h'' : ∀ i, Module.Basis (Fin (k i)) F ((matrixComplex M' hM').homology i) := fun i =>
    (h' i).unitsSMul (c i)
  obtain ⟨hne, s, hs⟩ := exists_torsion_eq_matTorsion_coneMat_mul e e' h h'' f hf
    (fun i j => by
      obtain ⟨y, y', ε, h1, h2, h3⟩ := hh i j
      exact ⟨y, y', ε, h1, h2, by rw [h3, Module.Basis.unitsSMul_apply]; rfl⟩) hι hι'
  refine ⟨hne, s, ?_⟩
  rw [← hs, _root_.Torsion.torsion_homology_basis_change (matrixComplex M' hM')
    (matrixBasis M' hM' e') h' h'' m fun i hi => by
      rw [← Fintype.card_fin (N' i), ← Fintype.card_congr (e' i)]
      exact card_eq_zero_of_isEmpty hι' i hi]
  have hdet : ∀ i, (h' i).det (h'' i) = ∏ j, (c i j : F) := fun i => by
    have hfun : (h'' i : Fin (k i) → (matrixComplex M' hM').homology i) =
        fun j => (c i j : F) • h' i j := funext fun j => by
      rw [Module.Basis.unitsSMul_apply]
      rfl
    rw [hfun, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  rw [Finset.prod_congr rfl fun i _ => by rw [hdet i], hc, one_mul]

end Torsion

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- **The torsions of two triangulations.**  A chain map between the twisted complexes of two
triangulations that carries `n` cycles in degree one and `n` in degree two to multiples of such
cycles, with factors that agree in the two degrees up to sign, changes the torsion in these bases
by the torsion of its cone, up to sign. -/
theorem exists_twistedTorsion_eq_cone_mul {F : Type} [Field F] {r n : ℕ}
    (T T' : TriangulationB X) (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)
    (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x) {N N' : ℕ → ℕ}
    (e : ∀ k, T.Simplex k × Fin r ≃ Fin (N k)) (e' : ∀ k, T'.Simplex k × Fin r ≃ Fin (N' k))
    (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F
      ((T.twistedChainComplex ρ γ).homology k))
    (h' : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then n else 0)) F
      ((T'.twistedChainComplex ρ γ').homology k))
    (P : ∀ k, Matrix (T'.Simplex k × Fin r) (T.Simplex k × Fin r) F)
    (hP : ∀ k, T'.twistedBoundary ρ γ' k * P (k + 1) = P k * T.twistedBoundary ρ γ k)
    (c : Fin n → Fˣ)
    (hh₁ : ∀ i, ∃ (y : (T.twistedChainComplex ρ γ).cycles 1)
      (y' : (T'.twistedChainComplex ρ γ').cycles 1) (ε : ℤˣ),
        ((T'.twistedChainComplex ρ γ').iCycles 1).hom y' =
          P 1 *ᵥ (((T.twistedChainComplex ρ γ).iCycles 1).hom y : T.Simplex 1 × Fin r → F) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 1).hom y = h 1 (Fin.cast (by simp) i) ∧
        ((T'.twistedChainComplex ρ γ').homologyπ 1).hom y' =
          ((ε : ℤ) : F) • (c i : F) • h' 1 (Fin.cast (by simp) i))
    (hh₂ : ∀ i, ∃ (y : (T.twistedChainComplex ρ γ).cycles 2)
      (y' : (T'.twistedChainComplex ρ γ').cycles 2) (ε : ℤˣ),
        ((T'.twistedChainComplex ρ γ').iCycles 2).hom y' =
          P 2 *ᵥ (((T.twistedChainComplex ρ γ).iCycles 2).hom y : T.Simplex 2 × Fin r → F) ∧
        ((T.twistedChainComplex ρ γ).homologyπ 2).hom y = h 2 (Fin.cast (by simp) i) ∧
        ((T'.twistedChainComplex ρ γ').homologyπ 2).hom y' =
          ((ε : ℤ) : F) • (c i : F) • h' 2 (Fin.cast (by simp) i)) :
    Torsion.matTorsion (Torsion.coneMat (T'.twistedBoundary ρ γ') (T.twistedBoundary ρ γ) P)
        ≠ 0 ∧
      ∃ s : ℤˣ,
        _root_.Torsion.torsion (T'.twistedChainComplex ρ γ') (T'.twistedBasis ρ γ' e') h' =
          ((s : ℤ) : F) *
            (Torsion.matTorsion
                (Torsion.coneMat (T'.twistedBoundary ρ γ') (T.twistedBoundary ρ γ) P) *
              _root_.Torsion.torsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e) h) := by
  let k : ℕ → ℕ := fun i => if i = 1 ∨ i = 2 then n else 0
  let C : ∀ i, Fin (k i) → Fˣ := fun i j =>
    if hi : i = 1 ∨ i = 2 then c (Fin.cast (by simp [k, hi]) j) else 1
  have hC₁ : ∏ j, (C 1 j : F) = ∏ i, (c i : F) :=
    Fintype.prod_equiv (finCongr (by simp [k])) _ _ fun j => by simp [C]
  have hC₂ : ∏ j, (C 2 j : F) = ∏ i, (c i : F) :=
    Fintype.prod_equiv (finCongr (by simp [k])) _ _ fun j => by simp [C]
  have hC : ∀ i, i ≠ 1 → i ≠ 2 → ∏ j, (C i j : F) = 1 := fun i h1 h2 =>
    Finset.prod_eq_one fun j _ => by simp [C, h1, h2]
  refine Torsion.exists_torsion_eq_matTorsion_coneMat_mul_of_smul
    (hM := T.twistedBoundary_mul_twistedBoundary ρ γ)
    (hM' := T'.twistedBoundary_mul_twistedBoundary ρ γ') e e' h h' P hP C (fun i j => ?_)
    (m := T.numVertices + T'.numVertices + 2)
    (fun i hi => ⟨fun q => (T.isEmpty_simplex_of_numVertices_le (by omega)).elim q.1⟩)
    (fun i hi => ⟨fun q => (T'.isEmpty_simplex_of_numVertices_le (by omega)).elim q.1⟩) ?_
  · rcases eq_or_ne i 1 with rfl | h1
    · obtain ⟨y, y', ε, hy, hy1, hy2⟩ := hh₁ (Fin.cast (by simp) j)
      refine ⟨y, y', ε, hy, ?_, ?_⟩
      · exact hy1
      · exact hy2.trans (by simp [C]; rfl)
    · rcases eq_or_ne i 2 with rfl | h2
      · obtain ⟨y, y', ε, hy, hy1, hy2⟩ := hh₂ (Fin.cast (by simp) j)
        refine ⟨y, y', ε, hy, ?_, ?_⟩
        · exact hy1
        · exact hy2.trans (by simp [C]; rfl)
      · exact (Fin.cast (by simp [h1, h2]) j : Fin 0).elim0
  · have hne : ∏ i, (c i : F) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (c i).ne_zero
    rw [← Finset.prod_subset (s₁ := {1, 2}) (by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]
        omega) fun i _ hi => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rw [hC i hi.1 hi.2, _root_.one_zpow],
      Finset.prod_pair (by norm_num), hC₁, hC₂]
    norm_num
    exact mul_inv_cancel₀ hne

end SpineCalculus
