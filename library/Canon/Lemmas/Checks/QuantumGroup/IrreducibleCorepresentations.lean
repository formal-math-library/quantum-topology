/-
The adjoint of an irreducible unitary corepresentation.
-/
import Canon.Lemmas.SharedLemmasB.IrreducibleCorep
import Canon.Lemmas.QuantumGroup.CompactMatrix.Coefficient
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepIso

/-!
# The trivial corepresentation and adjoints

Bichon, De Rijdt and Vaes recall that each irreducible corepresentation `x` of a compact quantum
group has exactly one adjoint: an irreducible `y` with a nonzero intertwiner from the trivial
corepresentation to `x ⊗ y`.  Here it is proved for compact matrix quantum groups.

* `Checks.IrreducibleCorep.exists_ne_zero_iff`: for irreducible `x` and `y` there is such an
  intertwiner exactly when `y` is equivalent to the matrix `(x_ij^*)`.
* `Checks.IrreducibleCorep.exists_adjoint`: such a `y` exists, and it is unique up to unitary
  equivalence.
-/

open CategoryTheory Matrix QuantumHaar

universe u

namespace Checks.IrreducibleCorep

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- A vector of the tensor product of the spaces of `V` and `W`, read as a matrix. -/
def vecMatrix {V W : UnitaryCorep G} (t : Matrix (Fin (V.dim * W.dim)) (Fin 1) ℂ) :
    Matrix (Fin W.dim) (Fin V.dim) ℂ :=
  of fun k i => t (finProdFinEquiv (i, k)) 0

/-- A vector of `V ⊗ W` is invariant exactly when its matrix intertwines the entrywise adjoint of
`V` with `W`. -/
theorem mem_intertwiners_trivial_iff {V W : UnitaryCorep G}
    (t : Matrix (Fin (V.dim * W.dim)) (Fin 1) ℂ) :
    t ∈ UnitaryCorep.intertwiners (UnitaryCorep.trivial G) (V.tensor W) ↔
      vecMatrix t ∈ FreeOrth.intertwiners (V.mat.map star) W.mat := by
  set X : Matrix (Fin W.dim) (Fin V.dim) G.carrier := FreeOrth.scalarMat G.carrier (vecMatrix t)
  have h1 : t ∈ UnitaryCorep.intertwiners (UnitaryCorep.trivial G) (V.tensor W) ↔
      Xᵀ = V.mat * (W.mat * X)ᵀ := by
    have hl : ∀ i k, (FreeOrth.scalarMat G.carrier t * (1 : Matrix (Fin 1) (Fin 1) G.carrier))
        (finProdFinEquiv (i, k)) 0 = Xᵀ i k := fun i k => by
      rw [Matrix.mul_one]
      rfl
    have hr : ∀ i k, (finKron V.mat W.mat * FreeOrth.scalarMat G.carrier t)
        (finProdFinEquiv (i, k)) 0 = (V.mat * (W.mat * X)ᵀ) i k := fun i k => by
      rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [transpose_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [finKron_apply, mul_assoc]; rfl
    change FreeOrth.scalarMat G.carrier t * (1 : Matrix (Fin 1) (Fin 1) G.carrier) =
      finKron V.mat W.mat * FreeOrth.scalarMat G.carrier t ↔ _
    rw [← Matrix.ext_iff, ← Matrix.ext_iff]
    refine ⟨fun h i k => ?_, fun h p z => ?_⟩
    · rw [← hl, ← hr, h]
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
      rw [Subsingleton.elim z 0, hl, hr, h]
  have hX : (X * V.mat.map star)ᵀ = V.matᴴ * Xᵀ := by
    ext i k
    simp only [transpose_apply, Matrix.mul_apply, map_apply, conjTranspose_apply, X,
      FreeOrth.scalarMat_apply, Algebra.commutes]
  have hu : V.matᴴ * V.mat = 1 := (Unitary.mem_iff.1 V.mat_mem_unitary).1
  have hu' : V.mat * V.matᴴ = 1 := (Unitary.mem_iff.1 V.mat_mem_unitary).2
  rw [h1, FreeOrth.mem_intertwiners]
  change _ ↔ X * V.mat.map star = W.mat * X
  rw [← transpose_inj (A := X * V.mat.map star), hX]
  constructor
  · intro h
    rw [h, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  · intro h
    rw [← h, ← Matrix.mul_assoc, hu', Matrix.one_mul]

/-- `W` is equivalent to the matrix of the adjoints of the entries of `V`. -/
def IsConjugate (V W : UnitaryCorep G) : Prop :=
  ∃ (S : Matrix (Fin W.dim) (Fin V.dim) ℂ) (R : Matrix (Fin V.dim) (Fin W.dim) ℂ),
    S ∈ FreeOrth.intertwiners (V.mat.map star) W.mat ∧
    R ∈ FreeOrth.intertwiners W.mat (V.mat.map star) ∧ R * S = 1 ∧ S * R = 1

/-- A change of basis intertwines a matrix with the changed one, in both directions. -/
theorem mem_intertwiners_conj {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
    (v : Matrix ι ι A) {R S : Matrix ι ι ℂ} (hRS : R * S = 1) :
    S ∈ FreeOrth.intertwiners v (FreeOrth.scalarMat A S * v * FreeOrth.scalarMat A R) ∧
      R ∈ FreeOrth.intertwiners (FreeOrth.scalarMat A S * v * FreeOrth.scalarMat A R) v := by
  have h : FreeOrth.scalarMat A R * FreeOrth.scalarMat A S = 1 := by
    rw [← FreeOrth.scalarMat_mul, hRS, FreeOrth.scalarMat_one]
  rw [FreeOrth.mem_intertwiners, FreeOrth.mem_intertwiners]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc _ _ (FreeOrth.scalarMat A S), h, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The matrix of adjoints of an irreducible corepresentation is equivalent to an irreducible
one. -/
theorem exists_isConjugate {V : UnitaryCorep G} (hV : V.IsIrreducible) :
    ∃ W : UnitaryCorep G, W.IsIrreducible ∧ IsConjugate V W := by
  obtain ⟨h, hh, hl⟩ := G.exists_invariantState
  have hd : Dense (goodSpan G.comul : Set G.carrier) := dense_goodSpan hh hl (v := G.fund)
    G.comul_fund (Unitary.isUnit_coe (U := ⟨_, G.fund_mem_unitary⟩)) G.isUnit_fund_map_star
    G.dense_adjoin
  have hi : IsIrred V.mat := ((SharedLemmasB.irrEquiv G).symm ⟨V, hV⟩).irred
  have hg := hi.isGood hh hl hd V.comul_mat V.mat_mem_unitary
  obtain ⟨R, S, hRS, hSR, hc, hm⟩ := exists_unitarise hh hl hg.comul.map_star hg.isUnit_map_star
  obtain ⟨hS, hR⟩ := mem_intertwiners_conj (V.mat.map star) hRS
  refine ⟨⟨V.dim, _, hm, hc⟩, ⟨hV.1, fun f => ?_⟩, S, R, hS, hR, hRS, hSR⟩
  obtain ⟨T, hT⟩ := f
  have h1 := map_star_mem_intertwiners
    (FreeOrth.mul_mem_intertwiners hR (FreeOrth.mul_mem_intertwiners hT hS))
  rw [Matrix.map_map, star_involutive.comp_self, Matrix.map_id] at h1
  obtain ⟨a, ha⟩ := hi.eq_smul_one _ h1
  have h2 : R * (T * S) = star a • (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) := by
    ext i j
    have := congrArg star (congrFun (congrFun ha i) j)
    rw [map_apply, star_star] at this
    rw [this, Matrix.smul_apply, Matrix.smul_apply, star_smul, ← conjTranspose_apply,
      conjTranspose_one, one_apply, one_apply]
    simp only [eq_comm]
  refine ⟨star a, UnitaryCorep.hom_ext ?_⟩
  calc T = S * R * T * (S * R) := by rw [hSR, Matrix.one_mul, Matrix.mul_one]
    _ = S * (R * (T * S)) * R := by simp only [Matrix.mul_assoc]
    _ = star a • 1 := by rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSR]

/-- For irreducible `V` and `W` there is a nonzero invariant vector in `V ⊗ W` exactly when `W` is
equivalent to the matrix of adjoints of `V`. -/
theorem exists_ne_zero_iff {V W : UnitaryCorep G} (hV : V.IsIrreducible) (hW : W.IsIrreducible) :
    (∃ t : UnitaryCorep.trivial G ⟶ V.tensor W, t ≠ 0) ↔ IsConjugate V W := by
  constructor
  · rintro ⟨⟨t, ht⟩, h0⟩
    obtain ⟨W₀, hW₀, S, R, hS, hR, hRS, hSR⟩ := exists_isConjugate hV
    have hX := (mem_intertwiners_trivial_iff t).1 ht
    have h1 : vecMatrix t * R ≠ 0 := fun h => h0 <| UnitaryCorep.hom_ext <| by
      have h2 : vecMatrix t = 0 := by
        rw [← Matrix.mul_one (vecMatrix t), ← hRS, ← Matrix.mul_assoc, h, Matrix.zero_mul]
      ext p (z : Fin 1)
      obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
      obtain rfl := Subsingleton.elim z 0
      exact congrFun (congrFun h2 k) i
    obtain ⟨U, hU, hUU, hUU'⟩ := FreeOrth.exists_unitary_of_irreducible W₀.mat_mem_unitary
      W.mat_mem_unitary ((SharedLemmasB.irrEquiv G).symm ⟨W₀, hW₀⟩).irred.eq_smul_one
      ((SharedLemmasB.irrEquiv G).symm ⟨W, hW⟩).irred.eq_smul_one
      (FreeOrth.mul_mem_intertwiners hX hR) h1
    refine ⟨U * S, R * Uᴴ, FreeOrth.mul_mem_intertwiners hU hS, FreeOrth.mul_mem_intertwiners hR
      (FreeOrth.conjTranspose_mem_intertwiners W₀.mat_mem_unitary W.mat_mem_unitary hU), ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hRS]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hSR, Matrix.one_mul, hUU']
  · rintro ⟨S, R, hS, -, hRS, -⟩
    let t : Matrix (Fin (V.dim * W.dim)) (Fin 1) ℂ :=
      of fun p _ => S (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1
    have ht : vecMatrix t = S := by
      ext k i
      change S (finProdFinEquiv.symm (finProdFinEquiv (i, k))).2 _ = _
      rw [Equiv.symm_apply_apply]
    refine ⟨⟨t, (mem_intertwiners_trivial_iff t).2 (ht ▸ hS)⟩, fun h => ?_⟩
    have h0 : t = 0 := congrArg Subtype.val h
    have hS0 : S = 0 := by rw [← ht, h0]; rfl
    have : Nonempty (Fin V.dim) := ⟨⟨0, Nat.pos_of_ne_zero hV.1⟩⟩
    exact one_ne_zero (α := Matrix (Fin V.dim) (Fin V.dim) ℂ) (by rw [← hRS, hS0, Matrix.mul_zero])

/-- **The adjoint of an irreducible corepresentation.** For an irreducible `V` there is an
irreducible `W` such that an irreducible `W'` has a nonzero intertwiner from the trivial
corepresentation to `V ⊗ W'` exactly when it is unitarily equivalent to `W`. -/
theorem exists_adjoint {V : UnitaryCorep G} (hV : V.IsIrreducible) :
    ∃ W : UnitaryCorep G, W.IsIrreducible ∧ ∀ W' : UnitaryCorep G, W'.IsIrreducible →
      ((∃ t : UnitaryCorep.trivial G ⟶ V.tensor W', t ≠ 0) ↔
        ∃ e : W ≅ W', TensorCat.DaggerCategory.dagger e.hom = e.inv) := by
  obtain ⟨W, hW, S, R, hS, hR, hRS, hSR⟩ := exists_isConjugate hV
  refine ⟨W, hW, fun W' hW' => (exists_ne_zero_iff hV hW').trans ⟨?_, ?_⟩⟩
  · rintro ⟨S', R', hS', -, hRS', -⟩
    have h0 : S' * R ≠ 0 := fun h => hV.1 <| by
      have h1 : (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) = 0 := by
        rw [← hRS', ← Matrix.mul_one S', ← hRS, ← Matrix.mul_assoc S', h, Matrix.zero_mul,
          Matrix.mul_zero]
      by_contra hd
      have : Nonempty (Fin V.dim) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      exact one_ne_zero h1
    obtain ⟨U, hU, h1, h2⟩ := FreeOrth.exists_unitary_of_irreducible W.mat_mem_unitary
      W'.mat_mem_unitary ((SharedLemmasB.irrEquiv G).symm ⟨W, hW⟩).irred.eq_smul_one
      ((SharedLemmasB.irrEquiv G).symm ⟨W', hW'⟩).irred.eq_smul_one
      (FreeOrth.mul_mem_intertwiners hS' hR) h0
    exact ⟨FreeOrth.isoOfUnitary U hU h1 h2, rfl⟩
  · rintro ⟨e, -⟩
    have h1 : e.inv.1 * e.hom.1 = 1 := congrArg Subtype.val e.hom_inv_id
    have h2 : e.hom.1 * e.inv.1 = 1 := congrArg Subtype.val e.inv_hom_id
    refine ⟨e.hom.1 * S, R * e.inv.1, FreeOrth.mul_mem_intertwiners e.hom.2 hS,
      FreeOrth.mul_mem_intertwiners hR e.inv.2, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc e.inv.1, h1, Matrix.one_mul, hRS]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, hSR, Matrix.one_mul, h2]

end Checks.IrreducibleCorep
