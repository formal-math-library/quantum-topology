/-
Tests for `Canon.CharacterVariety.IdealPoint`: the tautological representation, trace functions
on a curve of characters, the tautological representation of a curve of representations, lifts.
-/
import Canon.CharacterVariety.IdealPoint
import Canon.Lemmas.AlgebraicSet.CurveLift
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.BruhatTits.Vertex
import Canon.Lemmas.CharacterVariety.CyclicLift
import Canon.Lemmas.CharacterVariety.CyclicThreeLift
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.CharacterVariety.TracePolynomial
import Canon.Lemmas.Matrix.TraceFinTwo
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace CharacterVariety.IdealPointSanity

open Matrix AlgebraicSet Topology Polynomial

variable {G : Type*} [Group G] {n : ℕ}

/-! ### Representations and characters in `SLₙ(ℂ)` -/

/-- The regular functions separate the representations in `SLₙ(ℂ)`. -/
theorem eq_of_forall_coordinateRingSL_apply_eq (ρ η : G →* SpecialLinearGroup (Fin n) ℂ)
    (h : ∀ f : coordinateRingSL n G, (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ =
      (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) η) : ρ = η :=
  MonoidHom.ext fun γ => Subtype.ext (Matrix.ext fun i j => h (entryFunction γ i j))

/-- The character of a representation in `SLₙ(ℂ)` takes the value `n` at the unit element. -/
theorem characterSL_one (ρ : G →* SpecialLinearGroup (Fin n) ℂ) : characterSL ρ 1 = n := by
  simp [characterSL]

/-- The character of a representation in `SLₙ(ℂ)` is a class function. -/
theorem characterSL_conj (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (g h : G) :
    characterSL ρ (g * h * g⁻¹) = characterSL ρ h := by
  simp only [characterSL, map_mul, SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Conjugate representations in `SLₙ(ℂ)` have the same character. -/
theorem characterSL_conj_rep (A : SpecialLinearGroup (Fin n) ℂ)
    (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    characterSL ((MulAut.conj A).toMonoidHom.comp ρ) = characterSL ρ := by
  funext g
  simp only [characterSL, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- For `n = 1` the only character is the constant `1`. -/
theorem characterSetSL_one : characterSetSL 1 G = {fun _ => 1} := by
  ext χ
  constructor
  · rintro ⟨ρ, rfl⟩
    refine funext fun g => ?_
    have h : ρ g = 1 := Subsingleton.elim _ _
    simp [characterSL, h]
  · rintro rfl
    exact ⟨1, funext fun g => by simp [characterSL]⟩

/-- For `n = 0` the only character is the zero function; the sources take `n ≥ 1`. -/
theorem characterSetSL_zero : characterSetSL 0 G = {0} := by
  ext χ
  constructor
  · rintro ⟨ρ, rfl⟩
    refine funext fun g => ?_
    simp [characterSL, Matrix.trace]
  · rintro rfl
    exact ⟨1, funext fun g => by simp [characterSL, Matrix.trace]⟩

/-- For `n = 3` and the infinite cyclic group: the character of the representation sending the
generator `t` to a diagonal matrix with diagonal entries `a`, `b`, `c` takes the value
`a + b + c` at `t`. -/
theorem characterSL_three_generator_diagonal (A : SpecialLinearGroup (Fin 3) ℂ) (a b c : ℂ)
    (hA : A.1 = Matrix.diagonal ![a, b, c]) :
    characterSL (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A) (Multiplicative.ofAdd 1) =
      a + b + c := by
  rw [characterSL, zpowersHom_apply, toAdd_ofAdd, zpow_one, hA, Matrix.trace_diagonal,
    Fin.sum_univ_three]
  rfl

/-- For non-zero `a` and `b` the diagonal matrix with diagonal entries `a`, `b`, `(a b)⁻¹` lies in
`SL₃(ℂ)`. -/
theorem exists_sl3_diagonal {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ A : SpecialLinearGroup (Fin 3) ℂ, A.1 = Matrix.diagonal ![a, b, (a * b)⁻¹] :=
  ⟨⟨Matrix.diagonal ![a, b, (a * b)⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    change a * b * (a * b)⁻¹ = 1
    exact mul_inv_cancel₀ (mul_ne_zero ha hb)⟩, rfl⟩

/-- The trace function of `g` takes the value `tr ρ(g)` at the character of `ρ`. -/
theorem traceFunctionSL_characterMapSL (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (g : G) :
    traceFunctionSL g (characterMapSL ρ) = Matrix.trace (ρ g).1 :=
  rfl

/-- The map from the representations in `SLₙ(ℂ)` to their characters is onto. -/
theorem surjective_characterMapSL :
    Function.Surjective (characterMapSL (G := G) (n := n)) := by
  rintro ⟨_, ρ, rfl⟩
  exact ⟨ρ, rfl⟩

/-- The regular functions separate the characters of the representations in `SLₙ(ℂ)`. -/
theorem eq_of_forall_characterCoordinateRingSL_apply_eq (χ ψ : characterSetSL n G)
    (h : ∀ f : characterCoordinateRingSL n G,
      (f : characterSetSL n G → ℂ) χ = (f : characterSetSL n G → ℂ) ψ) : χ = ψ :=
  Subtype.ext (funext fun γ =>
    h ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩)

/-- The pull-back of a regular function on the set of characters takes at a representation
the value of the function at its character. -/
theorem characterComap_apply (f : characterCoordinateRingSL n G)
    (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    (characterComap n G f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ =
      (f : characterSetSL n G → ℂ) (characterMapSL ρ) :=
  rfl

/-- The pull-back of regular functions along the character map is injective. -/
theorem injective_characterComap : Function.Injective (characterComap n G) := by
  intro f g h
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨ρ, rfl⟩ := surjective_characterMapSL χ
  exact congrArg (fun F : coordinateRingSL n G =>
    (F : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ) h

/-- The pull-back of a regular function on the set of characters is invariant under
conjugation of representations. -/
theorem characterComap_apply_conj (A : SpecialLinearGroup (Fin n) ℂ)
    (f : characterCoordinateRingSL n G) (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    (characterComap n G f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ)
        ((MulAut.conj A).toMonoidHom.comp ρ) =
      (characterComap n G f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ := by
  rw [characterComap_apply, characterComap_apply]
  exact congrArg _ (Subtype.ext (characterSL_conj_rep A ρ))

/-! ### The tautological representation -/

/-- Evaluating the entries of the tautological representation at a representation `ρ` gives
`ρ` back. -/
theorem map_eval_tautologicalRep (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (γ : G) :
    SpecialLinearGroup.map
      ((Pi.evalRingHom (fun _ : G →* SpecialLinearGroup (Fin n) ℂ => ℂ) ρ).comp
        (coordinateRingSL n G).toSubring.subtype) (tautologicalRep n G γ) = ρ γ := by
  ext i j
  rfl

/-- The tautological representation is the only family of matrices of regular functions whose
value at every representation `ρ` is `ρ`. -/
theorem eq_tautologicalRep_of_map_eval
    (τ : G → SpecialLinearGroup (Fin n) (coordinateRingSL n G))
    (h : ∀ (ρ : G →* SpecialLinearGroup (Fin n) ℂ) (γ : G), SpecialLinearGroup.map
      ((Pi.evalRingHom (fun _ : G →* SpecialLinearGroup (Fin n) ℂ => ℂ) ρ).comp
        (coordinateRingSL n G).toSubring.subtype) (τ γ) = ρ γ) (γ : G) :
    τ γ = tautologicalRep n G γ := by
  ext i j ρ
  exact congrArg (fun A : SpecialLinearGroup (Fin n) ℂ => A.1 i j) (h ρ γ)

/-- The trace of the tautological matrix of `γ` is the pull-back of the trace function of `γ`
along the character map. -/
theorem trace_tautologicalRep (γ : G) :
    Matrix.trace (tautologicalRep n G γ).1 =
      characterComap n G
        ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩ := by
  refine Subtype.ext (funext fun ρ => ?_)
  change ((∑ i, entryFunction γ i i : coordinateRingSL n G) :
    (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ = Matrix.trace (ρ γ).1
  simp [entryFunction, Matrix.trace]

/-- For the infinite cyclic group and the representation sending the generator to the upper
unipotent matrix with entries `1, 1, 0, 1`: the upper right entry of the tautological matrix of
the generator takes the value `1` and the lower left entry the value `0`. -/
theorem tautologicalRep_generator_upper :
    ((tautologicalRep 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)).1 0 1 :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ)
        (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1)) = 1 ∧
      ((tautologicalRep 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)).1 1 0 :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ)
        (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1)) = 0 := by
  have h : zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1) (Multiplicative.ofAdd 1) =
      sl2Upper 1 := by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  constructor
  · change (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1) (Multiplicative.ofAdd 1)).1
      0 1 = 1
    rw [h, coe_sl2Upper]
    simp
  · change (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1) (Multiplicative.ofAdd 1)).1
      1 0 = 0
    rw [h, coe_sl2Upper]
    simp

/-- The entries of the tautological representation generate the ring of regular functions on
the representation variety as an algebra over the complex numbers. -/
theorem adjoin_range_entries_tautologicalRep :
    Algebra.adjoin ℂ (Set.range fun p : G × Fin n × Fin n =>
      (tautologicalRep n G p.1).1 p.2.1 p.2.2) = ⊤ := by
  apply Subalgebra.map_injective (f := (coordinateRingSL n G).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

/-- An element of the group goes to the identity matrix under the tautological representation
exactly when every representation in `SLₙ(ℂ)` sends it to the identity. -/
theorem tautologicalRep_eq_one_iff (γ : G) :
    tautologicalRep n G γ = 1 ↔ ∀ ρ : G →* SpecialLinearGroup (Fin n) ℂ, ρ γ = 1 := by
  constructor
  · intro h ρ
    ext i j
    have := congrArg (fun A : SpecialLinearGroup (Fin n) (coordinateRingSL n G) =>
      ((A.1 i j : coordinateRingSL n G) : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ) h
    simp only [SpecialLinearGroup.coe_one, Matrix.one_apply] at this
    change (ρ γ).1 i j = _ at this
    rw [this, SpecialLinearGroup.coe_one, Matrix.one_apply]
    split_ifs <;> rfl
  · intro h
    ext i j ρ
    change (ρ γ).1 i j = _
    rw [h ρ, SpecialLinearGroup.coe_one, SpecialLinearGroup.coe_one, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> rfl

/-- For `n = 2` the tautological representation is a representation over the ring
`coordinateRing G`, which is the ring `coordinateRingSL 2 G`, and evaluating its entries at a
representation `ρ` in `SL₂(ℂ)` gives `ρ` back. -/
theorem tautologicalRep_two (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) (γ : G) :
    coordinateRingSL 2 G = coordinateRing G ∧
      SpecialLinearGroup.map
        ((Pi.evalRingHom (fun _ : G →* SpecialLinearGroup (Fin 2) ℂ => ℂ) ρ).comp
          (coordinateRing G).toSubring.subtype) (tautologicalRep 2 G γ) = ρ γ :=
  ⟨rfl, map_eval_tautologicalRep ρ γ⟩

/-- Every homomorphism of `ℂ`-algebras from the regular functions on the representations in
`SLₙ(ℂ)` to `ℂ` is the evaluation at one and only one representation: the one obtained by
applying the homomorphism to the entries of the tautological representation. -/
theorem existsUnique_forall_eq_coordinateRingSL_apply (φ : coordinateRingSL n G →ₐ[ℂ] ℂ) :
    ∃! ρ : G →* SpecialLinearGroup (Fin n) ℂ, ∀ f : coordinateRingSL n G,
      φ f = (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ := by
  have key : ∀ f : coordinateRingSL n G, φ f = (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ)
      ((SpecialLinearGroup.map φ.toRingHom).comp (tautologicalRep n G)) := fun f => by
    refine algHom_eq_eval_of_adjoin φ _ ?_ f
    rintro _ ⟨⟨γ, i, j⟩, rfl⟩
    rfl
  exact ⟨_, key, fun η hη =>
    eq_of_forall_coordinateRingSL_apply_eq _ _ fun f => (hη f).symm.trans (key f)⟩

/-- If a set `S` generates the group `G`, the entries of the tautological matrices of the
elements of `S` generate the ring of regular functions on the representations in `SLₙ(ℂ)`:
the entries of a product are sums of products of entries, and those of an inverse are the
cofactors, since the determinant is one. -/
theorem adjoin_entries_tautologicalRep_of_closure_eq_top {S : Set G}
    (hS : Subgroup.closure S = ⊤) :
    Algebra.adjoin ℂ ((fun p : G × Fin n × Fin n => (tautologicalRep n G p.1).1 p.2.1 p.2.2) ''
      (S ×ˢ Set.univ)) = ⊤ := by
  set B : Subalgebra ℂ (coordinateRingSL n G) := Algebra.adjoin ℂ
    ((fun p : G × Fin n × Fin n => (tautologicalRep n G p.1).1 p.2.1 p.2.2) ''
      (S ×ˢ Set.univ)) with hB
  have key : ∀ γ : G, ∀ i j, (tautologicalRep n G γ).1 i j ∈ B := by
    intro γ
    have hγ : γ ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem s hs => exact fun i j => Algebra.subset_adjoin ⟨(s, i, j), ⟨hs, Set.mem_univ _⟩, rfl⟩
    | one =>
      intro i j
      rw [map_one, SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      · exact one_mem B
      · exact zero_mem B
    | mul g h _ _ ihg ihh =>
      intro i j
      rw [map_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (ihg i k) (ihh k j)
    | inv g _ ih =>
      intro i j
      rw [map_inv, SpecialLinearGroup.coe_inv]
      rw [Matrix.adjugate_apply, Matrix.det_apply']
      refine sum_mem fun σ _ => mul_mem (intCast_mem B _) (prod_mem fun k _ => ?_)
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact one_mem B
        · exact zero_mem B
      · exact ih _ _
  rw [eq_top_iff, ← adjoin_range_entries_tautologicalRep]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨p, rfl⟩
  exact key p.1 p.2.1 p.2.2

/-- For a finitely generated group, the ring of regular functions on the representations in
`SLₙ(ℂ)` is a finitely generated algebra. -/
theorem finiteType_coordinateRingSL [hG : Group.FG G] :
    Algebra.FiniteType ℂ (coordinateRingSL n G) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 hG
  refine ⟨Subalgebra.fg_def.2 ⟨_, ?_, adjoin_entries_tautologicalRep_of_closure_eq_top hS⟩⟩
  exact (hfin.prod Set.finite_univ).image _

/-- For `n = 3`, the infinite cyclic group and the representation sending the generator `t` to
the upper unipotent matrix with rows `(1, 1, 0)`, `(0, 1, 1)`, `(0, 0, 1)`: the entry `(0, 1)`
of the tautological matrix of `t` takes the value `1`, its entry `(1, 0)` the value `0`, and the
entry `(0, 2)` of the tautological matrix of `t²` the value `1`. -/
theorem tautologicalRep_three_generator_upper
    (A : SpecialLinearGroup (Fin 3) ℂ) (hA : A.1 = !![1, 1, 0; 0, 1, 1; 0, 0, 1]) :
    ((tautologicalRep 3 (Multiplicative ℤ) (Multiplicative.ofAdd 1)).1 0 1 :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ)
        (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A) = 1 ∧
      ((tautologicalRep 3 (Multiplicative ℤ) (Multiplicative.ofAdd 1)).1 1 0 :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ)
        (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A) = 0 ∧
      ((tautologicalRep 3 (Multiplicative ℤ) (Multiplicative.ofAdd 2)).1 0 2 :
        (Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) → ℂ)
        (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A) = 1 := by
  have h1 : zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A (Multiplicative.ofAdd 1) = A := by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h2 : zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A (Multiplicative.ofAdd 2) = A * A := by
    rw [zpowersHom_apply, toAdd_ofAdd]
    exact zpow_two A
  refine ⟨?_, ?_, ?_⟩
  · change (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A (Multiplicative.ofAdd 1)).1 0 1 = 1
    rw [h1, hA]
    simp
  · change (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A (Multiplicative.ofAdd 1)).1 1 0 = 0
    rw [h1, hA]
    simp
  · change (zpowersHom (SpecialLinearGroup (Fin 3) ℂ) A (Multiplicative.ofAdd 2)).1 0 2 = 1
    rw [h2, SpecialLinearGroup.coe_mul, hA]
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The matrix with rows `(1, 1, 0)`, `(0, 1, 1)`, `(0, 0, 1)` lies in `SL₃(ℂ)`. -/
theorem exists_sl3_upper :
    ∃ A : SpecialLinearGroup (Fin 3) ℂ, A.1 = !![1, 1, 0; 0, 1, 1; 0, 0, 1] :=
  ⟨⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩, rfl⟩

/-- The tautological representation in `SL₁` is trivial. -/
theorem tautologicalRep_one_eq_one (γ : G) : tautologicalRep 1 G γ = 1 :=
  Subsingleton.elim _ _

/-- The tautological representation of the infinite cyclic group is faithful: the
representation sending the generator to the upper unipotent matrix with entries `1, 1, 0, 1`
already separates its elements. -/
theorem tautologicalRep_int_injective :
    Function.Injective (tautologicalRep 2 (Multiplicative ℤ)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h := (tautologicalRep_eq_one_iff g).1 hg
    (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (sl2Upper 1))
  rw [zpowersHom_apply, sl2Upper_zpow, mul_one] at h
  have h01 := congrArg (fun A : SpecialLinearGroup (Fin 2) ℂ => A.1 0 1) h
  simp only [coe_sl2Upper, SpecialLinearGroup.coe_one] at h01
  have : ((Multiplicative.toAdd g : ℤ) : ℂ) = 0 := by simpa using h01
  have h0 : Multiplicative.toAdd g = 0 := by exact_mod_cast this
  exact Multiplicative.toAdd.injective h0

/-- A matrix in `SL₂(ℂ)` whose square is the identity is the identity or its negative. -/
theorem coe_eq_one_or_neg_one_of_mul_self (A : SpecialLinearGroup (Fin 2) ℂ)
    (h : A * A = 1) : A.1 = 1 ∨ A.1 = -1 := by
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  have h' : A.1 * A.1 = 1 := congrArg Subtype.val h
  have h00 := congrFun (congrFun h' 0) 0
  have h01 := congrFun (congrFun h' 0) 1
  have h10 := congrFun (congrFun h' 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] at h00 h01 h10
  by_cases hs : A.1 0 0 + A.1 1 1 = 0
  · exfalso
    have h2 : (2 : ℂ) = 0 := by linear_combination (-1 : ℂ) * h00 - hdet + A.1 0 0 * hs
    norm_num at h2
  · have hb : A.1 0 1 = 0 := by
      have : A.1 0 1 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination h01
      exact (mul_eq_zero.1 this).resolve_right hs
    have hc : A.1 1 0 = 0 := by
      have : A.1 1 0 * (A.1 0 0 + A.1 1 1) = 0 := by linear_combination h10
      exact (mul_eq_zero.1 this).resolve_right hs
    rw [hb, hc] at hdet
    rw [hb] at h00
    have ha : (A.1 0 0 - 1) * (A.1 0 0 + 1) = 0 := by linear_combination h00
    have hd : A.1 1 1 = A.1 0 0 := by
      have h3 : A.1 0 0 * (A.1 1 1 - A.1 0 0) = 0 := by linear_combination hdet - h00
      have ha0 : A.1 0 0 ≠ 0 := by
        intro h0
        rw [h0] at h00
        norm_num at h00
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left ha0)
    rcases mul_eq_zero.1 ha with h1 | h1
    · left
      have ha1 : A.1 0 0 = 1 := sub_eq_zero.1 h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, ha1]
    · right
      have ha1 : A.1 0 0 = -1 := eq_neg_of_add_eq_zero_left h1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hd, ha1]

/-- The tautological representation of the dihedral group of order six is not faithful: a
reflection goes to plus or minus the identity under every representation in `SL₂(ℂ)`, so the
rotation of order three, a product of two reflections, goes to the identity matrix. -/
theorem tautologicalRep_dihedral_not_injective :
    ¬ Function.Injective (tautologicalRep 2 (DihedralGroup 3)) := by
  intro hinj
  have h1 : tautologicalRep 2 (DihedralGroup 3) (DihedralGroup.r 1) = 1 := by
    rw [tautologicalRep_eq_one_iff]
    intro ρ
    have hr : (DihedralGroup.r 1 : DihedralGroup 3) =
        DihedralGroup.sr 0 * DihedralGroup.sr 1 := by
      decide
    have hs : ∀ i : ZMod 3,
        (ρ (DihedralGroup.sr i)).1 = 1 ∨ (ρ (DihedralGroup.sr i)).1 = -1 :=
      fun i => coe_eq_one_or_neg_one_of_mul_self _ (by
        rw [← map_mul, DihedralGroup.sr_mul_self, map_one])
    have h3 : (ρ (DihedralGroup.r 1)).1 ^ 3 = 1 := by
      rw [← SpecialLinearGroup.coe_pow, ← map_pow]
      have : (DihedralGroup.r 1 : DihedralGroup 3) ^ 3 = 1 := by decide
      rw [this, map_one, SpecialLinearGroup.coe_one]
    have hm : (ρ (DihedralGroup.r 1)).1 =
        (ρ (DihedralGroup.sr 0)).1 * (ρ (DihedralGroup.sr 1)).1 := by
      rw [hr, map_mul, SpecialLinearGroup.coe_mul]
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_one]
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1
    · rw [hm, h0, h1, mul_one]
    · exfalso
      rw [hm, h0, h1, one_mul] at h3
      have := congrFun (congrFun h3 0) 0
      norm_num [pow_succ, Matrix.one_apply_eq] at this
    · exfalso
      rw [hm, h0, h1, mul_one] at h3
      have := congrFun (congrFun h3 0) 0
      norm_num [pow_succ, Matrix.one_apply_eq] at this
    · rw [hm, h0, h1, neg_mul_neg, mul_one]
  exact absurd (hinj (h1.trans (map_one _).symm)) (by decide)

/-! ### Trace functions on a curve of characters -/

/-- The trace function of `γ` on a curve `C` is the restriction of a regular function `f`
exactly when `f` takes the value `χ γ` at every character `χ` on `C`. -/
theorem curveTrace_eq_algebraMap_iff (C : Curve (characterCoordinateRing G)) (γ : G)
    (f : characterCoordinateRing G) :
    curveTrace C γ = algebraMap (characterCoordinateRing G) C.functionField f ↔
      ∀ χ ∈ C.carrier, χ.1 γ = (f : characterSet G → ℂ) χ :=
  Curve.algebraMap_functionField_eq_iff C _ f

/-- In terms of representations: the trace function of `γ` on a curve `C` is the restriction
of a regular function `f` exactly when `f` takes the value `tr ρ(γ)` at the character of every
representation `ρ` whose character lies on `C`. -/
theorem curveTrace_eq_algebraMap_iff_forall_trace (C : Curve (characterCoordinateRing G)) (γ : G)
    (f : characterCoordinateRing G) :
    curveTrace C γ = algebraMap (characterCoordinateRing G) C.functionField f ↔
      ∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, characterMapB ρ ∈ C.carrier →
        Matrix.trace (ρ γ).1 = (f : characterSet G → ℂ) (characterMapB ρ) := by
  rw [curveTrace_eq_algebraMap_iff]
  constructor
  · intro h ρ hρ
    exact h _ hρ
  · intro h χ hχ
    obtain ⟨ρ, hρ⟩ := χ.2
    have e : χ = characterMapB ρ := Subtype.ext hρ.symm
    subst e
    exact h ρ hχ

/-- Two elements have the same trace function on a curve exactly when every character on the
curve takes the same value at them. -/
theorem curveTrace_eq_curveTrace_iff (C : Curve (characterCoordinateRing G)) (γ δ : G) :
    curveTrace C γ = curveTrace C δ ↔ ∀ χ ∈ C.carrier, χ.1 γ = χ.1 δ :=
  Curve.algebraMap_functionField_eq_iff C _ _

/-- The trace function of `γ` on a curve is the constant `c` exactly when every character on
the curve takes the value `c` at `γ`. -/
theorem curveTrace_eq_const_iff (C : Curve (characterCoordinateRing G)) (γ : G) (c : ℂ) :
    curveTrace C γ = algebraMap ℂ C.functionField c ↔ ∀ χ ∈ C.carrier, χ.1 γ = c :=
  Curve.algebraMap_functionField_eq_const_iff C _ c

/-- The trace function of the unit element is the constant `2`. -/
theorem curveTrace_one (C : Curve (characterCoordinateRing G)) : curveTrace C (1 : G) = 2 := by
  have h := (curveTrace_eq_const_iff C (1 : G) 2).2 (by
    intro χ _
    obtain ⟨ρ, hρ⟩ := χ.2
    rw [← hρ]
    simp only [character, map_one, SpecialLinearGroup.coe_one, Matrix.trace_one,
      Fintype.card_fin]
    norm_num)
  rw [map_ofNat] at h
  exact h

/-- The trace identity of `SL₂` for trace functions on a curve. -/
theorem curveTrace_mul_add_curveTrace_mul_inv (C : Curve (characterCoordinateRing G)) (g h : G) :
    curveTrace C (g * h) + curveTrace C (g * h⁻¹) = curveTrace C g * curveTrace C h := by
  unfold curveTrace
  rw [← map_add, ← map_mul]
  congr 1
  refine Subtype.ext (funext fun χ => ?_)
  obtain ⟨ρ, hρ⟩ := χ.2
  change χ.1 (g * h) + χ.1 (g * h⁻¹) = χ.1 g * χ.1 h
  rw [← hρ]
  simp only [character, map_mul, map_inv, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv]
  exact Matrix.trace_mul_add_trace_mul_adjugate _ _

/-- The trace function of a square: `I_{g²} = I_g² - 2`. -/
theorem curveTrace_mul_self (C : Curve (characterCoordinateRing G)) (g : G) :
    curveTrace C (g * g) = curveTrace C g ^ 2 - 2 := by
  have h := curveTrace_mul_add_curveTrace_mul_inv C g g
  rw [mul_inv_cancel, curveTrace_one] at h
  rw [sq, ← h, add_sub_cancel_right]

/-- An element and its inverse have the same trace function. -/
theorem curveTrace_inv (C : Curve (characterCoordinateRing G)) (g : G) :
    curveTrace C g⁻¹ = curveTrace C g := by
  rw [curveTrace_eq_curveTrace_iff]
  intro χ _
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ]
  simp only [character, map_inv, SpecialLinearGroup.coe_inv]
  exact Matrix.trace_adjugate_fin_two _

/-- Conjugate elements have the same trace function. -/
theorem curveTrace_conj (C : Curve (characterCoordinateRing G)) (g h : G) :
    curveTrace C (h * g * h⁻¹) = curveTrace C g := by
  rw [curveTrace_eq_curveTrace_iff]
  intro χ _
  obtain ⟨ρ, hρ⟩ := χ.2
  rw [← hρ]
  simp only [character, map_mul, map_inv, SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- If `a 0, …, a (n - 1)` generate the group, then every trace function on a curve of
characters lies in the ring generated by the trace functions of the ordered products
`a i₁ * ⋯ * a iₖ` with `i₁ < ⋯ < iₖ`. -/
theorem curveTrace_mem_closure_of_closure_eq_top (C : Curve (characterCoordinateRing G)) {n : ℕ}
    (a : Fin n → G) (ha : Subgroup.closure (Set.range a) = ⊤) (g : G) :
    curveTrace C g ∈ Subring.closure (Set.range fun I : {I : Finset (Fin n) // I.Nonempty} =>
      curveTrace C (((List.finRange n).filter (· ∈ I.1)).map a).prod) := by
  let _ : Algebra ℤ C.functionField := Ring.toIntAlgebra _
  exact traceIdentity_mem_of_mem_closure a (curveTrace_one C)
    (curveTrace_mul_add_curveTrace_mul_inv C)
    (subalgebraOfSubring (Subring.closure (Set.range
      fun I : {I : Finset (Fin n) // I.Nonempty} =>
        curveTrace C (((List.finRange n).filter (· ∈ I.1)).map a).prod)))
    (fun I hI => Subring.subset_closure ⟨⟨I, hI⟩, rfl⟩) (ha ▸ Subgroup.mem_top g)

/-- A point of the smooth projective model of a curve of characters is an ideal point exactly
when the trace function of some element of the group has a pole there. -/
theorem isIdealPoint_iff_exists_curveTrace_notMem (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) :
    C.IsIdealPoint x ↔ ∃ γ : G, curveTrace C γ ∉ x.ring := by
  constructor
  · rintro ⟨⟨f, hfmem⟩, hf⟩
    by_contra hcon
    rw [not_exists] at hcon
    have key : ∀ (f : characterSet G → ℂ) (hfmem : f ∈ characterCoordinateRing G),
        algebraMap (characterCoordinateRing G) C.functionField ⟨f, hfmem⟩ ∈ x.ring := by
      intro f hfmem
      induction hfmem using Algebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨γ, rfl⟩ := hf
        exact not_not.1 (hcon γ)
      | algebraMap r =>
        have h := x.algebraMap_mem r
        rw [IsScalarTower.algebraMap_apply ℂ (characterCoordinateRing G) C.functionField] at h
        exact h
      | add f g hf hg ihf ihg =>
        change algebraMap (characterCoordinateRing G) C.functionField (⟨f, hf⟩ + ⟨g, hg⟩) ∈ x.ring
        rw [map_add]
        exact add_mem ihf ihg
      | mul f g hf hg ihf ihg =>
        change algebraMap (characterCoordinateRing G) C.functionField (⟨f, hf⟩ * ⟨g, hg⟩) ∈ x.ring
        rw [map_mul]
        exact mul_mem ihf ihg
    exact hf (key f hfmem)
  · rintro ⟨γ, hγ⟩
    exact ⟨_, hγ⟩

/-! ### The tautological representation of a curve of representations -/

/-- The pull-back to `D` of the restriction to `C` of a regular function on the set of
characters is the restriction to `D` of its composition with the character map. -/
theorem functionFieldMap_algebraMap (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (h : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier)
    (f : characterCoordinateRingSL n G) :
    functionFieldMap D C h (algebraMap (characterCoordinateRingSL n G) C.functionField f) =
      algebraMap (coordinateRingSL n G) D.functionField (characterComap n G f) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ f

/-- An entry of the tautological matrix of `γ` over the function field of a curve `D` of
representations is the restriction of a regular function `f` exactly when `f` takes the value
of that entry of `ρ γ` at every representation `ρ` on `D`. -/
theorem curveTautologicalRep_apply_eq_algebraMap_iff
    {A : Subalgebra ℂ ((G →* SpecialLinearGroup (Fin n) ℂ) → ℂ)}
    [hA : Fact (A = coordinateRingSL n G)] (D : Curve A) (γ : G) (i j : Fin n) (f : A) :
    (curveTautologicalRep D γ).1 i j = algebraMap A D.functionField f ↔
      ∀ ρ ∈ D.carrier, (ρ γ).1 i j = (f : (G →* SpecialLinearGroup (Fin n) ℂ) → ℂ) ρ :=
  Curve.algebraMap_functionField_eq_iff D
    (Subalgebra.inclusion hA.out.ge (entryFunction γ i j)) f

/-- For `n = 2` the ring `coordinateRing G` is the ring `coordinateRingSL 2 G`, so that a curve
`D` of `coordinateRing G` has a tautological representation, and an entry of it at `γ` is the
restriction of a regular function `f` in `coordinateRing G` exactly when `f` takes the value of
that entry of `ρ γ` at every representation `ρ` on `D`. -/
theorem curveTautologicalRep_two (D : Curve (coordinateRing G)) (γ : G) (i j : Fin 2)
    (f : coordinateRing G) :
    coordinateRing G = coordinateRingSL 2 G ∧
      ((curveTautologicalRep D γ).1 i j = algebraMap (coordinateRing G) D.functionField f ↔
        ∀ ρ ∈ D.carrier, (ρ γ).1 i j =
          (f : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ) :=
  ⟨rfl, curveTautologicalRep_apply_eq_algebraMap_iff D γ i j f⟩

/-- An entry of the tautological matrix of `γ` over the function field of a curve `D` is the
constant `c` exactly when that entry of `ρ γ` is `c` for every representation `ρ` on `D`. -/
theorem curveTautologicalRep_apply_eq_const_iff
    {A : Subalgebra ℂ ((G →* SpecialLinearGroup (Fin n) ℂ) → ℂ)}
    [hA : Fact (A = coordinateRingSL n G)] (D : Curve A) (γ : G) (i j : Fin n) (c : ℂ) :
    (curveTautologicalRep D γ).1 i j = algebraMap ℂ D.functionField c ↔
      ∀ ρ ∈ D.carrier, (ρ γ).1 i j = c :=
  Curve.algebraMap_functionField_eq_const_iff D
    (Subalgebra.inclusion hA.out.ge (entryFunction γ i j)) c

/-- The kernel of the tautological representation of a curve `D` consists of the elements
sent to the identity by every representation on `D`. -/
theorem curveTautologicalRep_eq_one_iff
    {A : Subalgebra ℂ ((G →* SpecialLinearGroup (Fin n) ℂ) → ℂ)}
    [Fact (A = coordinateRingSL n G)] (D : Curve A) (γ : G) :
    curveTautologicalRep D γ = 1 ↔ ∀ ρ ∈ D.carrier, ρ γ = 1 := by
  constructor
  · intro h ρ hρ
    ext i j
    have h1 := congrArg (fun A : SpecialLinearGroup (Fin n) D.functionField => A.1 i j) h
    have h2 : (curveTautologicalRep D γ).1 i j =
        algebraMap ℂ D.functionField ((1 : Matrix (Fin n) (Fin n) ℂ) i j) := by
      rw [h1]
      simp only [SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
    exact (curveTautologicalRep_apply_eq_const_iff D γ i j _).1 h2 ρ hρ
  · intro h
    ext i j
    have h2 := (curveTautologicalRep_apply_eq_const_iff D γ i j
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).2 (fun ρ hρ => by rw [h ρ hρ]; rfl)
    rw [h2]
    simp only [SpecialLinearGroup.coe_one, Matrix.one_apply]
    split_ifs <;> simp

/-- When the image of `D` is dense in `C`, the pull-back to `D` of the trace function of `γ`
on `C` is the trace of the tautological matrix of `γ` over the function field of `D`. -/
theorem trace_curveTautologicalRep_eq_functionFieldMap (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (h : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier)
    (γ : G) :
    Matrix.trace (curveTautologicalRep D γ).1 =
      functionFieldMap D C h (algebraMap (characterCoordinateRingSL n G) C.functionField
        ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩) := by
  rw [functionFieldMap_algebraMap, ← trace_tautologicalRep]
  change Matrix.trace ((tautologicalRep n G γ).1.map
    (algebraMap (coordinateRingSL n G) D.functionField)) = _
  rw [Matrix.trace, Matrix.trace, map_sum]
  rfl

/-- For `n = 2`: when the image of `D` is dense in `C`, the pull-back to `D` of the trace
function `I_γ` on `C` is the trace of the tautological matrix of `γ` over the function field of
`D`. -/
theorem trace_curveTautologicalRep (D : Curve (coordinateRing G))
    (C : Curve (characterCoordinateRing G))
    (h : @closure _ (zariskiTopology (characterCoordinateRing G)) (characterMapB '' D.carrier) =
        C.carrier)
    (γ : G) :
    Matrix.trace (curveTautologicalRep D γ).1 = functionFieldMap D C h (curveTrace C γ) :=
  trace_curveTautologicalRep_eq_functionFieldMap (n := 2) D C h γ

/-! ### Points lying over points, and lifts of ideal points -/

/-- The image of a curve lying over a curve of characters is dense in it. -/
theorem closure_eq_of_liesOver {D : Curve (coordinateRingSL n G)} {y : Place ℂ D.functionField}
    {C : Curve (characterCoordinateRingSL n G)} {x : Place ℂ C.functionField}
    (h : LiesOver D y C x) :
    @closure _ (zariskiTopology (characterCoordinateRingSL n G))
      (characterMapSL '' D.carrier) = C.carrier :=
  h.1

/-- The points of the set of characters are Zariski closed. -/
theorem isClosed_singleton_character (χ₀ : characterSetSL n G) :
    IsClosed[zariskiTopology (characterCoordinateRingSL n G)]
      ({χ₀} : Set (characterSetSL n G)) := by
  rw [isClosed_iff]
  refine ⟨Set.range fun γ : G => (⟨traceFunctionSL γ, Algebra.subset_adjoin
    (Set.mem_range_self γ)⟩ : characterCoordinateRingSL n G) -
      algebraMap ℂ (characterCoordinateRingSL n G) (χ₀.1 γ), ?_⟩
  ext χ
  rw [Set.mem_singleton_iff, mem_zeroLocus, Set.forall_mem_range]
  constructor
  · rintro rfl γ
    exact sub_self _
  · intro h
    exact Subtype.ext (funext fun γ => sub_eq_zero.1 (h γ))

/-- The character map is continuous for the Zariski topologies. -/
theorem continuous_characterMapSL :
    @Continuous _ _ (zariskiTopology (coordinateRingSL n G))
        (zariskiTopology (characterCoordinateRingSL n G))
      (characterMapSL (G := G)) := by
  let _ := zariskiTopology (coordinateRingSL n G)
  let _ := zariskiTopology (characterCoordinateRingSL n G)
  rw [continuous_iff_isClosed]
  intro W hW
  obtain ⟨S, rfl⟩ := (isClosed_iff _ _).1 hW
  have h : characterMapSL ⁻¹' zeroLocus (characterCoordinateRingSL n G) S =
      zeroLocus (coordinateRingSL n G) (characterComap n G '' S) := by
    ext ρ
    rw [Set.mem_preimage, mem_zeroLocus, mem_zeroLocus, Set.forall_mem_image]
    rfl
  rw [h]
  exact isClosed_zeroLocus (A := coordinateRingSL n G) _

/-- The source's form of the first clause of a lift: the image of a curve `D` of representations
is Zariski dense in a curve `C` of characters exactly when `D` lies in the inverse image of `C`
under the character map and the character map is not constant on `D`. -/
theorem closure_image_eq_iff (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G)) :
    @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier ↔
      (∀ ρ ∈ D.carrier, characterMapSL ρ ∈ C.carrier) ∧
        ¬ ∃ χ : characterSetSL n G, ∀ ρ ∈ D.carrier, characterMapSL ρ = χ := by
  let _ := zariskiTopology (coordinateRingSL n G)
  let _ := zariskiTopology (characterCoordinateRingSL n G)
  constructor
  · intro h
    refine ⟨fun ρ hρ => h ▸ subset_closure ⟨ρ, hρ, rfl⟩, ?_⟩
    rintro ⟨χ, hχ⟩
    obtain ⟨ρ₀, hρ₀⟩ := D.isIrreducible.1
    have himg : characterMapSL '' D.carrier = {χ} := by
      ext χ'
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        exact hχ ρ hρ
      · rintro rfl
        exact ⟨ρ₀, hρ₀, hχ ρ₀ hρ₀⟩
    rw [himg, (isClosed_singleton_character χ).closure_eq] at h
    have hd := C.dim_eq_one
    rw [← h, dim_singleton] at hd
    exact zero_ne_one hd
  · rintro ⟨hsub, hnc⟩
    obtain ⟨ρ₀, hρ₀⟩ := D.isIrreducible.1
    have hex : ∃ ρ₁ ∈ D.carrier, characterMapSL ρ₁ ≠ characterMapSL ρ₀ := by
      by_contra hcon
      exact hnc ⟨characterMapSL ρ₀, fun ρ hρ => by
        by_contra hne
        exact hcon ⟨ρ, hρ, hne⟩⟩
    obtain ⟨ρ₁, hρ₁, hne⟩ := hex
    have hirr : IsIrreducible (closure (characterMapSL '' D.carrier)) :=
      (D.isIrreducible.image characterMapSL continuous_characterMapSL.continuousOn).closure
    exact C.eq_carrier_of_isIrreducible_of_ne isClosed_singleton_character hirr isClosed_closure
      (closure_minimal (by rintro _ ⟨ρ, hρ, rfl⟩; exact hsub ρ hρ) C.isClosed)
      (subset_closure ⟨ρ₁, hρ₁, rfl⟩) (subset_closure ⟨ρ₀, hρ₀, rfl⟩) hne

/-- Lying over in the terms of the source: `(D, y)` lies over `(C, x)` exactly when `D` lies in
the inverse image of `C` under the character map, the character map is not constant on `D`,
and a quotient of two regular functions on the set of characters is regular at `x` exactly
when its pull-back to `D` is regular at `y`. -/
theorem liesOver_iff (D : Curve (coordinateRingSL n G)) (y : Place ℂ D.functionField)
    (C : Curve (characterCoordinateRingSL n G)) (x : Place ℂ C.functionField) :
    LiesOver D y C x ↔
      (∀ ρ ∈ D.carrier, characterMapSL ρ ∈ C.carrier) ∧
        (¬ ∃ χ : characterSetSL n G, ∀ ρ ∈ D.carrier, characterMapSL ρ = χ) ∧
          ∀ f g : characterCoordinateRingSL n G,
            algebraMap (characterCoordinateRingSL n G) C.functionField g ≠ 0 →
            (algebraMap (characterCoordinateRingSL n G) C.functionField f /
                algebraMap (characterCoordinateRingSL n G) C.functionField g ∈ x.ring ↔
              algebraMap (coordinateRingSL n G) D.functionField (characterComap n G f) /
                algebraMap (coordinateRingSL n G) D.functionField (characterComap n G g) ∈
                  y.ring) := by
  constructor
  · rintro ⟨hcl, hring⟩
    obtain ⟨hsub, hnc⟩ := (closure_image_eq_iff D C).1 hcl
    refine ⟨hsub, hnc, fun f g _ => ?_⟩
    rw [hring, ValuationSubring.mem_comap, map_div₀, functionFieldMap_algebraMap,
      functionFieldMap_algebraMap]
  · rintro ⟨hsub, hnc, hreg⟩
    refine ⟨(closure_image_eq_iff D C).2 ⟨hsub, hnc⟩, ?_⟩
    ext z
    obtain ⟨f, g, hg, rfl⟩ := C.exists_eq_algebraMap_div z
    rw [ValuationSubring.mem_comap, map_div₀, functionFieldMap_algebraMap,
      functionFieldMap_algebraMap]
    exact hreg f g hg

/-- The point below a point of a curve of representations is determined by it. -/
theorem ring_eq_of_liesOver {D : Curve (coordinateRingSL n G)} {y : Place ℂ D.functionField}
    {C : Curve (characterCoordinateRingSL n G)} {x x' : Place ℂ C.functionField}
    (h : LiesOver D y C x) (h' : LiesOver D y C x') : x.ring = x'.ring := by
  obtain ⟨_, e⟩ := h
  obtain ⟨_, e'⟩ := h'
  exact e.trans e'.symm

/-- A point lying over an ideal point is an ideal point. -/
theorem isIdealPoint_of_liesOver {D : Curve (coordinateRingSL n G)} {y : Place ℂ D.functionField}
    {C : Curve (characterCoordinateRingSL n G)} {x : Place ℂ C.functionField} (h : LiesOver D y C x)
    (hx : C.IsIdealPoint x) : D.IsIdealPoint y := by
  obtain ⟨hcl, hring⟩ := h
  obtain ⟨f, hf⟩ := hx
  refine ⟨characterComap n G f, fun hmem => hf ?_⟩
  rw [hring, ValuationSubring.mem_comap, functionFieldMap_algebraMap]
  exact hmem

/-- When `(D, y)` lies over `(C, x)`, the trace function of `γ` is regular at `x` exactly when
the trace of the tautological matrix of `γ` over the function field of `D` is regular at
`y`. -/
theorem curveTrace_mem_iff_of_liesOver {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRing G)}
        {x : Place ℂ C.functionField}
    (h : LiesOver D y C x) (γ : G) :
    curveTrace C γ ∈ x.ring ↔ Matrix.trace (curveTautologicalRep D γ).1 ∈ y.ring := by
  obtain ⟨hcl, hring⟩ := h
  rw [hring, trace_curveTautologicalRep D C hcl γ]
  rfl

/-- A lift in the terms of the source: `(D, y)` is a lift of `(C, x)` exactly when `x` is an
ideal point of `C`, `y` is an ideal point of `D`, the curve `D` lies in the inverse image of `C`
under the character map, the character map is not constant on `D`, and a quotient of two
regular functions on the set of characters is regular at `x` exactly when its pull-back to `D`
is regular at `y`. -/
theorem isLift_iff (D : Curve (coordinateRingSL n G)) (y : Place ℂ D.functionField)
    (C : Curve (characterCoordinateRingSL n G)) (x : Place ℂ C.functionField) :
    IsLift D y C x ↔
      C.IsIdealPoint x ∧ D.IsIdealPoint y ∧
        (∀ ρ ∈ D.carrier, characterMapSL ρ ∈ C.carrier) ∧
        (¬ ∃ χ : characterSetSL n G, ∀ ρ ∈ D.carrier, characterMapSL ρ = χ) ∧
          ∀ f g : characterCoordinateRingSL n G,
            algebraMap (characterCoordinateRingSL n G) C.functionField g ≠ 0 →
            (algebraMap (characterCoordinateRingSL n G) C.functionField f /
                algebraMap (characterCoordinateRingSL n G) C.functionField g ∈ x.ring ↔
              algebraMap (coordinateRingSL n G) D.functionField (characterComap n G f) /
                algebraMap (coordinateRingSL n G) D.functionField (characterComap n G g) ∈
                  y.ring) := by
  constructor
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, (liesOver_iff D y C x).1 h⟩
  · rintro ⟨hx, hy, h⟩
    exact ⟨hx, hy, (liesOver_iff D y C x).2 h⟩

/-- The lifts of an ideal point are the points lying over it: a point lying over an ideal point
is itself an ideal point. -/
theorem isLift_iff_liesOver {D : Curve (coordinateRingSL n G)} {y : Place ℂ D.functionField}
    {C : Curve (characterCoordinateRingSL n G)} {x : Place ℂ C.functionField}
    (hx : C.IsIdealPoint x) : IsLift D y C x ↔ LiesOver D y C x :=
  ⟨fun h => h.2.2, fun h => ⟨hx, isIdealPoint_of_liesOver h hx, h⟩⟩

/-- The ideal point below a lift is determined by the lift. -/
theorem ring_eq_of_isLift {D : Curve (coordinateRingSL n G)} {y : Place ℂ D.functionField}
    {C : Curve (characterCoordinateRingSL n G)} {x x' : Place ℂ C.functionField}
    (h : IsLift D y C x) (h' : IsLift D y C x') : x.ring = x'.ring :=
  ring_eq_of_liesOver h.2.2 h'.2.2

/-- For `n = 2` a lift is a lift in the terms of `characterSet G`, `characterMapB`,
`traceFunction`, `characterCoordinateRing G` and `coordinateRing G`, which are the set of
characters, the character map, the trace functions and the rings of regular functions for
`SL₂(ℂ)`: `(D, y)` is a lift of `(C, x)` exactly when `x` is an ideal point of `C`, `y` is an
ideal point of `D`, the curve `D` lies in the inverse image of `C` under the character map, the
character map is not constant on `D`, and a quotient of two regular functions on the set of
characters is regular at `x` exactly when its pull-back to `D` is regular at `y`. -/
theorem isLift_two (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField)
    (C : Curve (characterCoordinateRing G)) (x : Place ℂ C.functionField) :
    characterSetSL 2 G = characterSet G ∧
      characterCoordinateRingSL 2 G = characterCoordinateRing G ∧
      (∀ ρ : G →* SpecialLinearGroup (Fin 2) ℂ,
        characterSL ρ = character ρ ∧ characterMapSL ρ = characterMapB ρ) ∧
      (∀ g : G, traceFunctionSL (n := 2) g = traceFunction g) ∧
      (IsLift D y C x ↔
        C.IsIdealPoint x ∧ D.IsIdealPoint y ∧
          (∀ ρ ∈ D.carrier, characterMapB ρ ∈ C.carrier) ∧
          (¬ ∃ χ : characterSet G, ∀ ρ ∈ D.carrier, characterMapB ρ = χ) ∧
            ∀ f g : characterCoordinateRing G,
              algebraMap (characterCoordinateRing G) C.functionField g ≠ 0 →
              (algebraMap (characterCoordinateRing G) C.functionField f /
                  algebraMap (characterCoordinateRing G) C.functionField g ∈ x.ring ↔
                algebraMap (coordinateRing G) D.functionField (characterComap 2 G f) /
                  algebraMap (coordinateRing G) D.functionField (characterComap 2 G g) ∈
                    y.ring)) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, isLift_iff (n := 2) D y C x⟩

/-! ### Trace functions and conjugates in `SLₙ` -/

/-- A point of the smooth projective model of a curve of characters of representations in
`SLₙ(ℂ)` is an ideal point exactly when the trace function of some element of the group has a
pole there. -/
theorem isIdealPoint_iff_exists_traceFunctionSL_notMem
    (C : Curve (characterCoordinateRingSL n G)) (x : Place ℂ C.functionField) :
    C.IsIdealPoint x ↔ ∃ γ : G, algebraMap (characterCoordinateRingSL n G) C.functionField
      ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩ ∉ x.ring := by
  constructor
  · rintro ⟨⟨f, hfmem⟩, hf⟩
    by_contra hcon
    rw [not_exists] at hcon
    have key : ∀ (f : characterSetSL n G → ℂ) (hfmem : f ∈ characterCoordinateRingSL n G),
        algebraMap (characterCoordinateRingSL n G) C.functionField ⟨f, hfmem⟩ ∈ x.ring := by
      intro f hfmem
      induction hfmem using Algebra.adjoin_induction with
      | mem f hf =>
        obtain ⟨γ, rfl⟩ := hf
        exact not_not.1 (hcon γ)
      | algebraMap r =>
        have h := x.algebraMap_mem r
        rw [IsScalarTower.algebraMap_apply ℂ (characterCoordinateRingSL n G) C.functionField]
          at h
        exact h
      | add f g hf hg ihf ihg =>
        change algebraMap (characterCoordinateRingSL n G) C.functionField
          (⟨f, hf⟩ + ⟨g, hg⟩) ∈ x.ring
        rw [map_add]
        exact add_mem ihf ihg
      | mul f g hf hg ihf ihg =>
        change algebraMap (characterCoordinateRingSL n G) C.functionField
          (⟨f, hf⟩ * ⟨g, hg⟩) ∈ x.ring
        rw [map_mul]
        exact mul_mem ihf ihg
    exact hf (key f hfmem)
  · rintro ⟨γ, hγ⟩
    exact ⟨_, hγ⟩

/-- When `(D, y)` lies over `(C, x)`, the trace function of `γ` is regular at `x` exactly when
the trace of the tautological matrix of `γ` over the function field of `D` is regular at
`y`. -/
theorem traceFunctionSL_mem_iff_of_liesOver {D : Curve (coordinateRingSL n G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRingSL n G)}
    {x : Place ℂ C.functionField} (h : LiesOver D y C x) (γ : G) :
    algebraMap (characterCoordinateRingSL n G) C.functionField
        ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩ ∈ x.ring ↔
      Matrix.trace (curveTautologicalRep D γ).1 ∈ y.ring := by
  obtain ⟨hcl, hring⟩ := h
  rw [hring, ValuationSubring.mem_comap, trace_curveTautologicalRep_eq_functionFieldMap D C hcl]

/-- When `(D, y)` lies over `(C, x)` and some conjugate of the tautological matrix of `γ` by an
invertible matrix over the function field of `D` has all its entries regular at `y`, the trace
function of `γ` is regular at `x`. The stabilisers of the vertices of the Bruhat–Tits building
of `SLₙ` are the conjugates of `SLₙ` of the valuation ring, so this is the statement that the
trace function of an element fixing a vertex is regular at `x`. -/
theorem traceFunctionSL_mem_of_conj_mem {D : Curve (coordinateRingSL n G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRingSL n G)}
    {x : Place ℂ C.functionField} (h : LiesOver D y C x) (γ : G)
    (g : (Matrix (Fin n) (Fin n) D.functionField)ˣ)
    (hg : ∀ i j, (g.1 * (curveTautologicalRep D γ).1 * g⁻¹.1) i j ∈ y.ring) :
    algebraMap (characterCoordinateRingSL n G) C.functionField
        ⟨traceFunctionSL γ, Algebra.subset_adjoin (Set.mem_range_self γ)⟩ ∈ x.ring := by
  rw [traceFunctionSL_mem_iff_of_liesOver h, ← Matrix.trace_units_conj g]
  exact sum_mem fun i _ => hg i i

/-- At a lift `(D, y)` of an ideal point `x` of `C`, no conjugate of the image of the group
under the tautological representation of `D` has all its entries regular at `y`: the group
fixes no vertex of the Bruhat–Tits building of `SLₙ`. -/
theorem not_forall_conj_mem_of_isLift {D : Curve (coordinateRingSL n G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRingSL n G)}
    {x : Place ℂ C.functionField} (h : IsLift D y C x)
    (g : (Matrix (Fin n) (Fin n) D.functionField)ˣ) :
    ¬ ∀ (γ : G) (i j : Fin n), (g.1 * (curveTautologicalRep D γ).1 * g⁻¹.1) i j ∈ y.ring := by
  intro hg
  obtain ⟨γ, hγ⟩ := (isIdealPoint_iff_exists_traceFunctionSL_notMem C x).1 h.1
  exact hγ (traceFunctionSL_mem_of_conj_mem h.2.2 γ g (hg γ))

/-! ### The action on the tree

When `(D, y)` lies over `(C, x)` the group acts, through the tautological representation of `D`,
on the Bruhat–Tits tree of `SL₂` over the function field of `D` with the valuation ring of
`y`. -/

/-- The criterion of Culler and Shalen for fixed vertices: when `(D, y)` lies over `(C, x)`, an
element `γ` of the group fixes a vertex of the tree exactly when its trace function on `C` is
regular at `x`. -/
theorem exists_vertex_smul_eq_iff_curveTrace_mem {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} (h : LiesOver D y C x) (γ : G) :
    (∃ s : BruhatTitsB.Vertex y.ring D.functionField, curveTautologicalRep D γ • s = s) ↔
      curveTrace C γ ∈ x.ring := by
  rw [curveTrace_mem_iff_of_liesOver h]
  exact (BruhatTitsB.Vertex.exists_smul_eq_iff _).trans
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun ht => ⟨⟨_, ht⟩, rfl⟩⟩

/-- At a lift `(D, y)` of an ideal point `x` of `C`, no vertex of the tree is fixed by the
whole group. -/
theorem not_exists_vertex_forall_smul_eq {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} (h : IsLift D y C x) :
    ¬ ∃ s : BruhatTitsB.Vertex y.ring D.functionField,
      ∀ γ : G, curveTautologicalRep D γ • s = s := by
  rintro ⟨s, hs⟩
  obtain ⟨γ, hγ⟩ := (isIdealPoint_iff_exists_curveTrace_notMem C x).1 h.1
  exact hγ ((exists_vertex_smul_eq_iff_curveTrace_mem h.2.2 γ).1 ⟨s, hs γ⟩)

/-- At a lift `(D, y)` of an ideal point `x` of `C`, an element `γ` of the group fixes a vertex
of the tree exactly when its trace function on `C` is regular at `x`. -/
theorem exists_vertex_smul_eq_iff_curveTrace_mem_of_isLift {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} (h : IsLift D y C x) (γ : G) :
    (∃ s : BruhatTitsB.Vertex y.ring D.functionField, curveTautologicalRep D γ • s = s) ↔
      curveTrace C γ ∈ x.ring :=
  exists_vertex_smul_eq_iff_curveTrace_mem h.2.2 γ

/-- When `(D, y)` lies over a point `x` of `C` that is not an ideal point, every element of the
group fixes a vertex of the tree. -/
theorem exists_vertex_smul_eq_of_not_isIdealPoint {D : Curve (coordinateRing G)}
    {y : Place ℂ D.functionField} {C : Curve (characterCoordinateRing G)}
    {x : Place ℂ C.functionField} (h : LiesOver D y C x) (hx : ¬ C.IsIdealPoint x) (γ : G) :
    ∃ s : BruhatTitsB.Vertex y.ring D.functionField, curveTautologicalRep D γ • s = s := by
  rw [exists_vertex_smul_eq_iff_curveTrace_mem h]
  by_contra hγ
  exact hx ((isIdealPoint_iff_exists_curveTrace_notMem C x).2 ⟨γ, hγ⟩)

/-! ### Curves in the varieties of a finitely generated group -/

/-- For a finitely generated group, every Zariski closed, irreducible, one-dimensional set `Z`
of characters is a curve of characters, and on it two elements have the same trace function
exactly when every character in `Z` takes the same value at them. -/
theorem exists_curve_curveTrace_eq_curveTrace_iff [Group.FG G] {Z : Set (characterSet G)}
    (hc : IsClosed[zariskiTopology (characterCoordinateRing G)] Z)
    (hi : @IsIrreducible _ (zariskiTopology (characterCoordinateRing G)) Z)
    (hd : dim (characterCoordinateRing G) Z = 1) :
    ∃ C : Curve (characterCoordinateRing G), C.carrier = Z ∧
      ∀ γ δ : G, curveTrace C γ = curveTrace C δ ↔ ∀ χ ∈ Z, χ.1 γ = χ.1 δ :=
  ⟨{ carrier := Z, isClosed := hc, isIrreducible := hi, dim_eq_one := hd,
      finiteType := finiteType_quotient _ _,
      existsUnique_eval := existsUnique_eval_of_isClosed _
        characterCoordinateRing.eq_of_forall_apply_eq
        characterCoordinateRing.exists_forall_eq_apply hc },
    rfl, fun γ δ => curveTrace_eq_curveTrace_iff _ γ δ⟩

/-- For a finitely generated group, every Zariski closed, irreducible, one-dimensional set `Z`
of representations is a curve of representations, and an entry of its tautological
representation at `γ` is the restriction of a regular function `f` exactly when `f` takes the
value of that entry of `ρ γ` at every representation `ρ` in `Z`. -/
theorem exists_curve_curveTautologicalRep_apply_eq_iff [Group.FG G]
    {Z : Set (G →* SpecialLinearGroup (Fin 2) ℂ)}
    (hc : IsClosed[zariskiTopology (coordinateRing G)] Z)
    (hi : @IsIrreducible _ (zariskiTopology (coordinateRing G)) Z)
    (hd : dim (coordinateRing G) Z = 1) :
    ∃ D : Curve (coordinateRing G), D.carrier = Z ∧
      ∀ (γ : G) (i j : Fin 2) (f : coordinateRing G),
        (curveTautologicalRep D γ).1 i j = algebraMap (coordinateRing G) D.functionField f ↔
          ∀ ρ ∈ Z, (ρ γ).1 i j = (f : (G →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ :=
  ⟨{ carrier := Z, isClosed := hc, isIrreducible := hi, dim_eq_one := hd,
      finiteType := finiteType_quotient _ _,
      existsUnique_eval := existsUnique_eval_of_isClosed _
        coordinateRing.eq_of_forall_apply_eq coordinateRing.exists_forall_eq_apply hc },
    rfl, fun γ i j f => curveTautologicalRep_apply_eq_algebraMap_iff _ γ i j f⟩

/-! ### Existence of lifts

The character map is onto and regular, and for a finitely generated group both varieties are
affine, so every curve of characters with a point of its smooth projective model has a curve of
representations with a point lying over it; and over a given curve `D` of representations the
map of smooth projective models is onto. In particular every ideal point has a lift. -/

/-- For a finitely generated group and every `n`, if the image of a curve `D` of
representations in `SLₙ(ℂ)` is dense in a curve `C` of characters, every point `x` of the
smooth projective model of `C` has a point `y` of the smooth projective model of `D` for which
`(D, y)` lies over `(C, x)`: the map of smooth projective models is onto. -/
theorem exists_liesOver_of_closure_eq [Group.FG G] (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (h : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier) (x : Place ℂ C.functionField) :
    ∃ y : Place ℂ D.functionField, LiesOver D y C x := by
  have := finiteType_coordinateRingSL (G := G) (n := n)
  obtain ⟨y, hy⟩ := exists_place_comap_eq (coordinateRingSL n G) (characterCoordinateRingSL n G)
    (characterComap n G) eq_of_forall_coordinateRingSL_apply_eq
    (fun φ => (existsUnique_forall_eq_coordinateRingSL_apply φ).exists)
    eq_of_forall_characterCoordinateRingSL_apply_eq D C (ideal_eq_comap_of_closure_eq D C h) x
  exact ⟨y, h, hy⟩

/-- For a finitely generated group, every irreducible curve `C` of characters with a point `x`
of its smooth projective model has a curve `D` of representations with a point `y` such that
`(D, y)` lies over `(C, x)`. -/
theorem exists_liesOver [Group.FG G] (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) :
    ∃ (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField), LiesOver D y C x := by
  obtain ⟨D, hid, y, hcl, hy⟩ := exists_curve_place_comap_eq (coordinateRing G)
    (characterCoordinateRing G) (characterComap 2 G) coordinateRing.eq_of_forall_apply_eq
    coordinateRing.exists_forall_eq_apply characterCoordinateRing.eq_of_forall_apply_eq
    characterCoordinateRing.exists_forall_eq_apply characterMapB (fun _ _ => rfl)
    (fun χ => by
      obtain ⟨_, ρ, rfl⟩ := χ
      exact ⟨ρ, rfl⟩) C x
  exact ⟨D, y, hcl, hy⟩

/-- For a finitely generated group and every `n`, if the image of a curve `D` of
representations in `SLₙ(ℂ)` is dense in a curve `C` of characters, every ideal point `x` of `C`
has a point `y` of the smooth projective model of `D` for which `(D, y)` is a lift of
`(C, x)`. -/
theorem exists_isLift_of_closure_eq [Group.FG G] (D : Curve (coordinateRingSL n G))
    (C : Curve (characterCoordinateRingSL n G))
    (h : @closure _ (zariskiTopology (characterCoordinateRingSL n G))
        (characterMapSL '' D.carrier) = C.carrier) (x : Place ℂ C.functionField)
    (hx : C.IsIdealPoint x) :
    ∃ y : Place ℂ D.functionField, IsLift D y C x := by
  obtain ⟨y, hy⟩ := exists_liesOver_of_closure_eq D C h x
  exact ⟨y, (isLift_iff_liesOver hx).2 hy⟩

/-- For a finitely generated group, every ideal point `x` of an irreducible curve `C` of
characters has a lift `(D, y)`. -/
theorem exists_isLift [Group.FG G] (C : Curve (characterCoordinateRing G))
    (x : Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    ∃ (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField), IsLift D y C x := by
  obtain ⟨D, y, h⟩ := exists_liesOver C x
  exact ⟨D, y, (isLift_iff_liesOver hx).2 h⟩

/-- For a finitely generated group, every ideal point `x` of a curve `C` of characters has a
lift `(D, y)`, and at it no vertex of the tree is fixed by the whole group. -/
theorem exists_isLift_not_exists_vertex_forall_smul_eq [Group.FG G]
    (C : Curve (characterCoordinateRing G)) (x : Place ℂ C.functionField)
    (hx : C.IsIdealPoint x) :
    ∃ (D : Curve (coordinateRing G)) (y : Place ℂ D.functionField), IsLift D y C x ∧
      ¬ ∃ s : BruhatTitsB.Vertex y.ring D.functionField,
        ∀ γ : G, curveTautologicalRep D γ • s = s := by
  obtain ⟨D, y, h⟩ := exists_isLift C x hx
  exact ⟨D, y, h, not_exists_vertex_forall_smul_eq h⟩

/-! ### The infinite cyclic group

The character variety of the infinite cyclic group is a line with coordinate `x`, the value of
a character at the generator `t`; its function field is `ℂ(x)`. The diagonal representations
`t ↦ diag(u, u⁻¹)` form a curve with function field `ℂ(u)`, lying over it by `x = u + u⁻¹`. -/

/-- The model curve of characters consists of all characters of the infinite cyclic group. -/
theorem cyclic_curve_carrier : Cyclic.curve.carrier = Set.univ :=
  rfl

/-- The model curve of representations consists of the representations of the infinite cyclic
group sending the generator to a diagonal matrix. -/
theorem cyclic_diagCurve_carrier (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) :
    ρ ∈ Cyclic.diagCurve.carrier ↔
      (ρ (Multiplicative.ofAdd 1)).1 0 1 = 0 ∧ (ρ (Multiplicative.ofAdd 1)).1 1 0 = 0 :=
  Cyclic.mem_diagSet_iff ρ

/-- The model curve of characters is the whole character variety: two elements of the infinite
cyclic group have the same trace function on it exactly when their images under every
representation have the same trace. -/
theorem curveTrace_cyclic_eq_curveTrace_iff (γ δ : Multiplicative ℤ) :
    curveTrace Cyclic.curve γ = curveTrace Cyclic.curve δ ↔
      ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
        Matrix.trace (ρ γ).1 = Matrix.trace (ρ δ).1 := by
  rw [curveTrace_eq_curveTrace_iff]
  constructor
  · intro h ρ
    exact h (characterMapB ρ) trivial
  · intro h χ _
    obtain ⟨ρ, hρ⟩ := χ.2
    rw [← hρ]
    exact h ρ

/-- The trace function of the generator is transcendental over `ℂ` on the character variety of
the infinite cyclic group. -/
theorem transcendental_curveTrace_cyclic_generator :
    Transcendental ℂ (curveTrace Cyclic.curve (Multiplicative.ofAdd 1)) := by
  have h : curveTrace Cyclic.curve (Multiplicative.ofAdd 1) =
      Cyclic.ratFuncEquivCurve RatFunc.X := Cyclic.ratFuncEquivCurve_X.symm
  rw [h]
  exact fun halg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff
    (Cyclic.ratFuncEquivCurve : RatFunc ℂ →ₐ[ℂ] Cyclic.curve.functionField)
    Cyclic.ratFuncEquivCurve.injective).1 halg)

/-- Every rational function on the character variety of the infinite cyclic group is a
quotient of two polynomials in the trace function of the generator. -/
theorem exists_aeval_curveTrace_cyclic_div (z : Cyclic.curve.functionField) :
    ∃ p q : ℂ[X], aeval (curveTrace Cyclic.curve (Multiplicative.ofAdd 1)) q ≠ 0 ∧
      z = aeval (curveTrace Cyclic.curve (Multiplicative.ofAdd 1)) p /
        aeval (curveTrace Cyclic.curve (Multiplicative.ofAdd 1)) q := by
  obtain ⟨f, g, hg, rfl⟩ := Cyclic.curve.exists_eq_algebraMap_div z
  obtain ⟨p, rfl⟩ := Cyclic.polyHom_surjective f
  obtain ⟨q, rfl⟩ := Cyclic.polyHom_surjective g
  have e : ∀ p : ℂ[X],
      algebraMap (characterCoordinateRing (Multiplicative ℤ)) Cyclic.curve.functionField
          (Cyclic.polyHom p) =
        aeval (curveTrace Cyclic.curve (Multiplicative.ofAdd 1)) p := fun p => by
    rw [Cyclic.polyHom, ← aeval_algebraMap_apply]
    rfl
  rw [e] at hg
  exact ⟨p, q, hg, by rw [e, e]⟩

/-- On the character variety of the infinite cyclic group, the trace function of the generator
is the coordinate `x` of the function field `ℂ(x)`. -/
theorem curveTrace_cyclic_generator :
    curveTrace Cyclic.curve (Multiplicative.ofAdd 1) = Cyclic.ratFuncEquivCurve RatFunc.X :=
  Cyclic.ratFuncEquivCurve_X.symm

/-- On the character variety of the infinite cyclic group, the trace function of the square of
the generator is `x ^ 2 - 2`. -/
theorem curveTrace_cyclic_generator_sq :
    curveTrace Cyclic.curve (Multiplicative.ofAdd 2) =
      Cyclic.ratFuncEquivCurve (RatFunc.X ^ 2 - 2) := by
  have h : algebraMap (characterCoordinateRing (Multiplicative ℤ)) Cyclic.curve.functionField
      (Cyclic.coordinate ^ 2 - 2) = Cyclic.ratFuncEquivCurve (RatFunc.X ^ 2 - 2) := by
    rw [map_sub, map_sub, map_pow, map_pow, Cyclic.ratFuncEquivCurve_X, map_ofNat, map_ofNat]
  rw [← h]
  refine congrArg _ (Subtype.ext (funext fun χ => ?_))
  exact traceFunction_ofAdd_two_apply χ

/-- The trace function of the generator is not a constant on the character variety of the
infinite cyclic group. -/
theorem curveTrace_cyclic_generator_ne_const (c : ℂ) :
    curveTrace Cyclic.curve (Multiplicative.ofAdd 1) ≠
      algebraMap ℂ Cyclic.curve.functionField c := by
  intro h
  have h1 := (curveTrace_eq_const_iff Cyclic.curve (Multiplicative.ofAdd 1) c).1 h
    (Cyclic.evalT.symm (c + 1)) trivial
  rw [← Cyclic.evalT_apply, Equiv.apply_symm_apply] at h1
  exact one_ne_zero (add_eq_left.1 h1)

/-- The trace function of the generator has a pole at the point at infinity of the character
variety of the infinite cyclic group. -/
theorem curveTrace_cyclic_generator_notMem_infty :
    curveTrace Cyclic.curve (Multiplicative.ofAdd 1) ∉
      (Cyclic.curvePlace (placeInfty ℂ)).ring :=
  Cyclic.coordinate_notMem_ring_infty

/-- Every trace function is regular at the point `x = a` of the character variety of the
infinite cyclic group. -/
theorem curveTrace_cyclic_mem_at (a : ℂ) (γ : Multiplicative ℤ) :
    curveTrace Cyclic.curve γ ∈ (Cyclic.curvePlace (placeAt a)).ring :=
  Cyclic.algebraMap_mem_ring_at a _

/-- The point at infinity is an ideal point of the character variety of the infinite cyclic
group. -/
theorem isIdealPoint_cyclic_infty :
    Cyclic.curve.IsIdealPoint (Cyclic.curvePlace (placeInfty ℂ)) :=
  (isIdealPoint_iff_exists_curveTrace_notMem _ _).2
    ⟨Multiplicative.ofAdd 1, curveTrace_cyclic_generator_notMem_infty⟩

/-- The point `x = a` is not an ideal point of the character variety of the infinite cyclic
group. -/
theorem not_isIdealPoint_cyclic_at (a : ℂ) :
    ¬ Cyclic.curve.IsIdealPoint (Cyclic.curvePlace (placeAt a)) := by
  rw [isIdealPoint_iff_exists_curveTrace_notMem]
  rintro ⟨γ, hγ⟩
  exact hγ (curveTrace_cyclic_mem_at a γ)

/-- The entry functions used for the model are the entry functions of the tautological
matrix. -/
theorem tautologicalRep_apply_eq_cyclic_entry (g : Multiplicative ℤ) (i j : Fin 2) :
    (tautologicalRep 2 (Multiplicative ℤ) g).1 i j = Cyclic.entry g i j :=
  rfl

/-- The model curve of representations is the curve of diagonal representations: an entry of
the tautological matrix of `γ` over its function field is the restriction of a regular function
`f` exactly when `f` takes the value of that entry of `ρ γ` at every representation `ρ` sending
the generator to a diagonal matrix. -/
theorem curveTautologicalRep_diag_apply_eq_algebraMap_iff (γ : Multiplicative ℤ) (i j : Fin 2)
    (f : coordinateRing (Multiplicative ℤ)) :
    (curveTautologicalRep Cyclic.diagCurve γ).1 i j =
        algebraMap (coordinateRing (Multiplicative ℤ)) Cyclic.diagCurve.functionField f ↔
      ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
        (ρ (Multiplicative.ofAdd 1)).1 0 1 = 0 → (ρ (Multiplicative.ofAdd 1)).1 1 0 = 0 →
          (ρ γ).1 i j = (f : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ := by
  refine (curveTautologicalRep_apply_eq_algebraMap_iff (n := 2) Cyclic.diagCurve γ i j f).trans ?_
  constructor
  · intro h ρ h1 h2
    exact h ρ ((cyclic_diagCurve_carrier ρ).2 ⟨h1, h2⟩)
  · intro h ρ hρ
    obtain ⟨h1, h2⟩ := (cyclic_diagCurve_carrier ρ).1 hρ
    exact h ρ h1 h2

/-- Over the function field of the curve of diagonal representations, the tautological matrix
of the `n`-th power of the generator is the diagonal matrix with entries `u ^ n` and `u ^ (-n)`,
where `u` is the upper left entry of the tautological matrix of the generator. -/
theorem curveTautologicalRep_diag (g : Multiplicative ℤ) :
    (curveTautologicalRep Cyclic.diagCurve g).1 =
      !![(curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0 ^
          Multiplicative.toAdd g, 0;
        0, (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0 ^
          (-Multiplicative.toAdd g)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact Cyclic.algebraMap_entry_zero_zero g
  · exact Cyclic.algebraMap_entry_zero_one g
  · exact Cyclic.algebraMap_entry_one_zero g
  · exact Cyclic.algebraMap_entry_one_one g

/-- The upper left entry `u` of the tautological matrix of the generator is the coordinate of
the function field `ℂ(u)` of the curve of diagonal representations. -/
theorem curveTautologicalRep_diag_generator :
    (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0 =
      Cyclic.ratFuncEquivDiag RatFunc.X :=
  Cyclic.ratFuncEquivDiag_X.symm

/-- The upper left entry `u` of the tautological matrix of the generator is transcendental over
`ℂ` on the curve of diagonal representations. -/
theorem transcendental_curveTautologicalRep_diag_generator :
    Transcendental ℂ ((curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0) := by
  rw [curveTautologicalRep_diag_generator]
  exact fun halg => RatFunc.transcendental_X ((isAlgebraic_algHom_iff
    (Cyclic.ratFuncEquivDiag : RatFunc ℂ →ₐ[ℂ] Cyclic.diagCurve.functionField)
    Cyclic.ratFuncEquivDiag.injective).1 halg)

/-- The upper left entry `u` of the tautological matrix of the generator is not a constant on
the curve of diagonal representations. -/
theorem curveTautologicalRep_diag_generator_ne_const (c : ℂ) :
    (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0 ≠
      algebraMap ℂ Cyclic.diagCurve.functionField c := by
  intro h
  have h1 := (curveTautologicalRep_apply_eq_const_iff Cyclic.diagCurve _ 0 0 c).1 h
  have h2 := h1 (Cyclic.diag 1) ⟨1, rfl⟩
  have h3 := h1 (Cyclic.diag (Units.mk0 2 two_ne_zero)) ⟨_, rfl⟩
  rw [Cyclic.diag_ofAdd_one, Cyclic.coe_unitsDiag] at h2 h3
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Units.val_one, Units.val_mk0] at h2 h3
  rw [← h2] at h3
  norm_num at h3

/-- The lower right entry `u⁻¹` of the tautological matrix of the generator has a pole at the
point `u = 0` of the curve of diagonal representations. -/
theorem curveTautologicalRep_diag_generator_notMem_zero :
    (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 1 1 ∉
      (Cyclic.diagPlace (placeAt 0)).ring :=
  Cyclic.algebraMap_entry_one_one_notMem_diag_ring_zero

/-- The upper left entry `u` of the tautological matrix of the generator has a pole at the
point `u = ∞` of the curve of diagonal representations. -/
theorem curveTautologicalRep_diag_generator_notMem_infty :
    (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 0 0 ∉
      (Cyclic.diagPlace (placeInfty ℂ)).ring :=
  Cyclic.algebraMap_entry_zero_zero_notMem_diag_ring_infty

/-- Every entry of every tautological matrix is regular at the point `u = a`, `a ≠ 0`, of the
curve of diagonal representations. -/
theorem curveTautologicalRep_diag_mem_at {a : ℂ} (ha : a ≠ 0) (γ : Multiplicative ℤ)
    (i j : Fin 2) :
    (curveTautologicalRep Cyclic.diagCurve γ).1 i j ∈ (Cyclic.diagPlace (placeAt a)).ring :=
  Cyclic.algebraMap_mem_diag_ring_at ha _

/-- The embedding of function fields of the model curves sends the restriction of a regular
function on the set of characters to the restriction of any regular function on the
representation variety that agrees with its composition with the character map. -/
theorem functionFieldMap_cyclic (f : characterCoordinateRing (Multiplicative ℤ))
    (g : coordinateRing (Multiplicative ℤ))
    (h : ∀ ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ,
      (g : (Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        (f : characterSet (Multiplicative ℤ) → ℂ) (characterMapB ρ)) :
    functionFieldMap Cyclic.diagCurve Cyclic.curve Cyclic.closure_characterMap_image_diagCurve
        (algebraMap (characterCoordinateRing (Multiplicative ℤ)) Cyclic.curve.functionField f) =
      algebraMap (coordinateRing (Multiplicative ℤ)) Cyclic.diagCurve.functionField g := by
  refine (functionFieldMap_algebraMap (n := 2) _ _ _ f).trans ?_
  exact congrArg _ (Subtype.ext (funext fun ρ => (h ρ).symm))

/-- The embedding of function fields of the model curves is `x ↦ u + u⁻¹`. -/
theorem functionFieldMap_cyclic_X :
    functionFieldMap Cyclic.diagCurve Cyclic.curve Cyclic.closure_characterMap_image_diagCurve
        (Cyclic.ratFuncEquivCurve RatFunc.X) =
      Cyclic.ratFuncEquivDiag (RatFunc.X + RatFunc.X⁻¹) := by
  rw [← Cyclic.symm_map_X functionFieldMap_cyclic, AlgEquiv.apply_symm_apply]
  rfl

/-- The curve of diagonal representations with its point `u = 0` lies over the character
variety of the infinite cyclic group with its point at infinity. -/
theorem liesOver_diag_zero_cyclic_infty :
    LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt 0)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) :=
  ⟨Cyclic.closure_characterMap_image_diagCurve, Cyclic.comap_place_zero_eq functionFieldMap_cyclic⟩

/-- The curve of diagonal representations with its point `u = 0` is a lift of the character
variety of the infinite cyclic group with its ideal point, the point at infinity. -/
theorem isLift_diag_zero_cyclic_infty :
    IsLift Cyclic.diagCurve (Cyclic.diagPlace (placeAt 0)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) :=
  (isLift_iff_liesOver isIdealPoint_cyclic_infty).2 liesOver_diag_zero_cyclic_infty

/-- The curve of diagonal representations with its point `u = ∞` lies over the character
variety of the infinite cyclic group with its point at infinity. -/
theorem liesOver_diag_infty_cyclic_infty :
    LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeInfty ℂ)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) :=
  ⟨Cyclic.closure_characterMap_image_diagCurve,
    Cyclic.comap_place_infty_eq functionFieldMap_cyclic⟩

/-- The curve of diagonal representations with its point `u = ∞` is a lift of the character
variety of the infinite cyclic group with its ideal point, the point at infinity. -/
theorem isLift_diag_infty_cyclic_infty :
    IsLift Cyclic.diagCurve (Cyclic.diagPlace (placeInfty ℂ)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) :=
  (isLift_iff_liesOver isIdealPoint_cyclic_infty).2 liesOver_diag_infty_cyclic_infty

/-- The curve of diagonal representations with its point `u = a`, `a ≠ 0`, does not lie over
the character variety of the infinite cyclic group with its point at infinity. -/
theorem not_liesOver_diag_at_cyclic_infty {a : ℂ} (ha : a ≠ 0) :
    ¬ LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) := by
  rintro ⟨_, h⟩
  exact Cyclic.comap_place_ne functionFieldMap_cyclic ha h

/-- The curve of diagonal representations with its point `u = a`, `a ≠ 0`, is not a lift of the
character variety of the infinite cyclic group with its point at infinity. -/
theorem not_isLift_diag_at_cyclic_infty {a : ℂ} (ha : a ≠ 0) :
    ¬ IsLift Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
      (Cyclic.curvePlace (placeInfty ℂ)) := fun h =>
  not_liesOver_diag_at_cyclic_infty ha h.2.2

/-- The curve of diagonal representations with its point `u = a`, `a ≠ 0`, lies over the
character variety of the infinite cyclic group with its point `x = b` exactly when
`b = a + a⁻¹`. -/
theorem liesOver_diag_at_cyclic_at_iff {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
        (Cyclic.curvePlace (placeAt b)) ↔ b = a + a⁻¹ := by
  have h : LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
      (Cyclic.curvePlace (placeAt (a + a⁻¹))) :=
    ⟨Cyclic.closure_characterMap_image_diagCurve,
      Cyclic.comap_place_at_eq functionFieldMap_cyclic ha⟩
  constructor
  · intro hb
    by_contra hne
    exact Cyclic.ring_at_ne_ring_at hne (ring_eq_of_liesOver hb h)
  · rintro rfl
    exact h

/-- The curve of diagonal representations with its point `u = a`, `a ≠ 0`, which lies over the
point `x = a + a⁻¹` of the character variety of the infinite cyclic group, is not a lift of it:
that point is not an ideal point. -/
theorem not_isLift_diag_at_cyclic_at {a : ℂ} (ha : a ≠ 0) :
    LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
        (Cyclic.curvePlace (placeAt (a + a⁻¹))) ∧
      ¬ IsLift Cyclic.diagCurve (Cyclic.diagPlace (placeAt a)) Cyclic.curve
        (Cyclic.curvePlace (placeAt (a + a⁻¹))) :=
  ⟨(liesOver_diag_at_cyclic_at_iff ha _).2 rfl, fun h => not_isIdealPoint_cyclic_at _ h.1⟩

/-- The curve of diagonal representations with its point `u = 0` does not lie over the
character variety of the infinite cyclic group with a point `x = a`. -/
theorem not_liesOver_diag_zero_cyclic_at (a : ℂ) :
    ¬ LiesOver Cyclic.diagCurve (Cyclic.diagPlace (placeAt 0)) Cyclic.curve
      (Cyclic.curvePlace (placeAt a)) := fun h =>
  Cyclic.ring_at_ne_ring_infty a (ring_eq_of_liesOver h liesOver_diag_zero_cyclic_infty)

/-- A point of the smooth projective model of the character variety of the infinite cyclic
group is an ideal point exactly when the trace function of the generator has a pole there. -/
theorem isIdealPoint_cyclic_iff (x : Place ℂ Cyclic.curve.functionField) :
    Cyclic.curve.IsIdealPoint x ↔ curveTrace Cyclic.curve (Multiplicative.ofAdd 1) ∉ x.ring := by
  constructor
  · rintro ⟨f, hf⟩ h
    exact hf (Cyclic.algebraMap_mem_of_coordinate_mem x h f)
  · intro h
    exact ⟨Cyclic.coordinate, h⟩

/-- The character variety of the infinite cyclic group has only one ideal point. -/
theorem ring_eq_of_isIdealPoint_cyclic {x x' : Place ℂ Cyclic.curve.functionField}
    (hx : Cyclic.curve.IsIdealPoint x) (hx' : Cyclic.curve.IsIdealPoint x') :
    x.ring = x'.ring := by
  rw [isIdealPoint_cyclic_iff] at hx hx'
  rw [Cyclic.ring_eq_ring_infty_of_coordinate_notMem x hx,
    Cyclic.ring_eq_ring_infty_of_coordinate_notMem x' hx']

/-- Proposition 7.1 (1) on the model: the character variety of the infinite cyclic group has
exactly one ideal point, and it is the pole of the trace function of the generator. -/
theorem exists_isIdealPoint_cyclic_forall_ring_eq :
    ∃ x : Place ℂ Cyclic.curve.functionField, Cyclic.curve.IsIdealPoint x ∧
      curveTrace Cyclic.curve (Multiplicative.ofAdd 1) ∉ x.ring ∧
      ∀ x' : Place ℂ Cyclic.curve.functionField, Cyclic.curve.IsIdealPoint x' →
        x'.ring = x.ring :=
  ⟨Cyclic.curvePlace (placeInfty ℂ), isIdealPoint_cyclic_infty,
    curveTrace_cyclic_generator_notMem_infty,
    fun _ hx' => ring_eq_of_isIdealPoint_cyclic hx' isIdealPoint_cyclic_infty⟩

/-- A point of the smooth projective model of the curve of diagonal representations is an
ideal point exactly when the trace `u + u⁻¹` of the tautological matrix of the generator has a
pole there. -/
theorem isIdealPoint_diag_iff (y : Place ℂ Cyclic.diagCurve.functionField) :
    Cyclic.diagCurve.IsIdealPoint y ↔
      Matrix.trace (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 ∉
        y.ring := by
  have e : Matrix.trace (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 =
      algebraMap (coordinateRing (Multiplicative ℤ)) Cyclic.diagCurve.functionField
        (Cyclic.entry (Multiplicative.ofAdd 1) 0 0 +
          Cyclic.entry (Multiplicative.ofAdd 1) 1 1) := by
    rw [Matrix.trace_fin_two, map_add]
    rfl
  rw [e]
  change Cyclic.diagCurve.IsIdealPoint y ↔
    ¬ (algebraMap (coordinateRing (Multiplicative ℤ)) Cyclic.diagCurve.functionField
      (Cyclic.entry (Multiplicative.ofAdd 1) 0 0 + Cyclic.entry (Multiplicative.ofAdd 1) 1 1) ∈
        y.ring)
  rw [Cyclic.algebraMap_entry_add_entry_mem_iff]
  constructor
  · rintro ⟨g, hg⟩ ⟨h0, h1⟩
    exact hg (Cyclic.algebraMap_mem_of_entry_mem y h0 h1 g)
  · intro h
    by_contra hcon
    exact h ⟨not_not.1 fun h0 => hcon ⟨_, h0⟩, not_not.1 fun h1 => hcon ⟨_, h1⟩⟩

/-- The points of the curve of diagonal representations that lie over the ideal point of the
character variety of the infinite cyclic group are exactly its ideal points. -/
theorem liesOver_diag_cyclic_iff_isIdealPoint {x : Place ℂ Cyclic.curve.functionField}
    (hx : Cyclic.curve.IsIdealPoint x) (y : Place ℂ Cyclic.diagCurve.functionField) :
    LiesOver Cyclic.diagCurve y Cyclic.curve x ↔ Cyclic.diagCurve.IsIdealPoint y := by
  constructor
  · intro h
    exact isIdealPoint_of_liesOver h hx
  · intro hy
    rw [isIdealPoint_cyclic_iff] at hx
    rw [isIdealPoint_diag_iff, trace_curveTautologicalRep Cyclic.diagCurve Cyclic.curve
      Cyclic.closure_characterMap_image_diagCurve, curveTrace_cyclic_generator,
      functionFieldMap_cyclic_X, ← Cyclic.diagPlace_comap_ring y] at hy
    have hy' : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℂ) ∉
        (Place.comap Cyclic.ratFuncEquivDiag y).ring := fun h' =>
      hy ((Cyclic.ratFuncEquivDiag_mem_diagPlace_iff _ _).2 h')
    refine ⟨Cyclic.closure_characterMap_image_diagCurve, ?_⟩
    rw [Cyclic.ring_eq_ring_infty_of_coordinate_notMem x hx, ← Cyclic.diagPlace_comap_ring y]
    exact (Cyclic.comap_place_eq_iff functionFieldMap_cyclic _).2 hy'

/-- The lifts of the ideal point of the character variety of the infinite cyclic group on the
curve of diagonal representations are exactly the ideal points of that curve. -/
theorem isLift_diag_cyclic_iff_isIdealPoint {x : Place ℂ Cyclic.curve.functionField}
    (hx : Cyclic.curve.IsIdealPoint x) (y : Place ℂ Cyclic.diagCurve.functionField) :
    IsLift Cyclic.diagCurve y Cyclic.curve x ↔ Cyclic.diagCurve.IsIdealPoint y := by
  exact (isLift_iff_liesOver hx).trans (liesOver_diag_cyclic_iff_isIdealPoint hx y)

/-- On the model an ideal point has only finitely many lifts: the ideal point of the character
variety of the infinite cyclic group has exactly two lifts on the curve of diagonal
representations, the points `u = 0` and `u = ∞`. -/
theorem isLift_diag_cyclic_infty_iff (y : Place ℂ Cyclic.diagCurve.functionField) :
    IsLift Cyclic.diagCurve y Cyclic.curve (Cyclic.curvePlace (placeInfty ℂ)) ↔
      y.ring = (Cyclic.diagPlace (placeAt 0)).ring ∨
        y.ring = (Cyclic.diagPlace (placeInfty ℂ)).ring := by
  have key : ∀ y' : Place ℂ Cyclic.diagCurve.functionField,
      IsLift Cyclic.diagCurve y' Cyclic.curve (Cyclic.curvePlace (placeInfty ℂ)) ↔
        Matrix.trace (curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1)).1 ∉
          y'.ring := fun y' =>
    (isLift_diag_cyclic_iff_isIdealPoint isIdealPoint_cyclic_infty y').trans
      (isIdealPoint_diag_iff y')
  have congr : ∀ y' : Place ℂ (RatFunc ℂ),
      (Place.comap Cyclic.ratFuncEquivDiag y).ring = y'.ring →
        y.ring = (Cyclic.diagPlace y').ring := fun y' h => by
    rw [← Cyclic.diagPlace_comap_ring y]
    ext z
    rw [Place.mem_comap_ring_iff, h, Place.mem_comap_ring_iff]
  constructor
  · intro hy
    have hC : ∀ c : ℂ, RatFunc.C c ∈ (Place.comap Cyclic.ratFuncEquivDiag y).ring := fun c => by
      rw [← RatFunc.algebraMap_eq_C]
      exact (Place.comap Cyclic.ratFuncEquivDiag y).algebraMap_mem c
    rcases RatFunc.eq_ringAtInfty_or_exists_eq_ringAt _ hC with h | ⟨a, h⟩
    · exact Or.inr (congr (placeInfty ℂ) h)
    · by_cases ha : a = 0
      · subst ha
        exact Or.inl (congr (placeAt 0) h)
      · have hya := congr (placeAt a) h
        rw [key, hya, ← key] at hy
        exact absurd hy (not_isLift_diag_at_cyclic_infty ha)
  · rintro (h | h)
    · rw [key, h, ← key]
      exact isLift_diag_zero_cyclic_infty
    · rw [key, h, ← key]
      exact isLift_diag_infty_cyclic_infty

/-- On the model, a point of the curve of diagonal representations is an ideal point exactly
when the point of the character variety below it is one. -/
theorem isIdealPoint_iff_of_liesOver_diag_cyclic {x : Place ℂ Cyclic.curve.functionField}
    {y : Place ℂ Cyclic.diagCurve.functionField} (h : LiesOver Cyclic.diagCurve y Cyclic.curve x) :
    Cyclic.diagCurve.IsIdealPoint y ↔ Cyclic.curve.IsIdealPoint x := by
  rw [isIdealPoint_diag_iff, isIdealPoint_cyclic_iff, curveTrace_mem_iff_of_liesOver h]

/-- On the model: at the point `u = 0` of the curve of diagonal representations, which lies
over the ideal point of the character variety of the infinite cyclic group, the generator
fixes no vertex of the tree. -/
theorem not_exists_vertex_smul_eq_diag_zero :
    ¬ ∃ s : BruhatTitsB.Vertex (Cyclic.diagPlace (placeAt 0)).ring
        Cyclic.diagCurve.functionField,
      curveTautologicalRep Cyclic.diagCurve (Multiplicative.ofAdd 1) • s = s := by
  rw [exists_vertex_smul_eq_iff_curveTrace_mem liesOver_diag_zero_cyclic_infty]
  exact curveTrace_cyclic_generator_notMem_infty

/-- On the model: at a point `u = a`, `a ≠ 0`, of the curve of diagonal representations, every
element of the group fixes a vertex of the tree. -/
theorem exists_vertex_smul_eq_diag_at {a : ℂ} (ha : a ≠ 0) (γ : Multiplicative ℤ) :
    ∃ s : BruhatTitsB.Vertex (Cyclic.diagPlace (placeAt a)).ring Cyclic.diagCurve.functionField,
      curveTautologicalRep Cyclic.diagCurve γ • s = s := by
  rw [exists_vertex_smul_eq_iff_curveTrace_mem ((liesOver_diag_at_cyclic_at_iff ha _).2 rfl)]
  exact curveTrace_cyclic_mem_at _ γ

/-! ### A lift for `n = 3`: the representations `t ↦ diag(u, u⁻¹, 1)` of the infinite cyclic
group -/

/-- For `n = 3` and the infinite cyclic group with generator `t`: the points of the curve
`CyclicThree.diagCurve` are the representations sending `t` to a diagonal matrix
`diag(u, u⁻¹, 1)` with `u ≠ 0`. -/
theorem cyclicThree_diagCurve_carrier (ρ : Multiplicative ℤ →* SpecialLinearGroup (Fin 3) ℂ) :
    ρ ∈ CyclicThree.diagCurve.carrier ↔ ∃ u : ℂˣ, (ρ (Multiplicative.ofAdd 1)).1 =
      Matrix.diagonal ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ), 1] :=
  CyclicThree.mem_diagSet_iff_exists ρ

/-- For `n = 3`: the points of the curve `CyclicThree.curve` are the characters of these
representations, that is, the functions `tⁿ ↦ uⁿ + u⁻ⁿ + 1` with `u ≠ 0`. -/
theorem cyclicThree_curve_carrier (χ : characterSetSL 3 (Multiplicative ℤ)) :
    χ ∈ CyclicThree.curve.carrier ↔ ∃ u : ℂˣ, ∀ g : Multiplicative ℤ,
      χ.1 g = ((u ^ Multiplicative.toAdd g : ℂˣ) : ℂ) +
        (((u ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ) + 1 :=
  CyclicThree.mem_charSet_iff_forall χ

/-- For `n = 3`: on the curve of the representations `t ↦ diag(u, u⁻¹, 1)`, the tautological
representation sends `tⁿ` to the diagonal matrix `diag(uⁿ, u⁻ⁿ, 1)` over the field of rational
functions in `u`. -/
theorem curveTautologicalRep_cyclicThree (g : Multiplicative ℤ) :
    (curveTautologicalRep CyclicThree.diagCurve g).1 =
      Matrix.diagonal ![CyclicThree.ratFuncEquivDiag RatFunc.X ^ Multiplicative.toAdd g,
        CyclicThree.ratFuncEquivDiag RatFunc.X ^ (-Multiplicative.toAdd g), 1] :=
  CyclicThree.algebraMap_entryFunction_eq_diagonal g

/-- For `n = 3`: in the rational coordinates `x` of the curve of characters and `u` of the
curve of representations, the embedding of function fields induced by the character map sends
`x` to `u + u⁻¹ + 1`. -/
theorem functionFieldMap_cyclicThree_X :
    CyclicThree.ratFuncEquivDiag.symm (functionFieldMap CyclicThree.diagCurve CyclicThree.curve
        CyclicThree.closure_characterMapSL_image_diagCurve
        (CyclicThree.ratFuncEquivCurve RatFunc.X)) =
      RatFunc.X + RatFunc.X⁻¹ + 1 :=
  CyclicThree.functionFieldMap_X

/-- For `n = 3`: the point `x = ∞` is an ideal point of the curve of the characters of the
representations `t ↦ diag(u, u⁻¹, 1)`. -/
theorem isIdealPoint_cyclicThree_infty :
    CyclicThree.curve.IsIdealPoint (CyclicThree.curvePlace (placeInfty ℂ)) :=
  CyclicThree.isIdealPoint_curve_infty

/-- For `n = 3`: a point `x = a` of the curve of the characters of the representations
`t ↦ diag(u, u⁻¹, 1)` is not an ideal point. -/
theorem not_isIdealPoint_cyclicThree_at (a : ℂ) :
    ¬ CyclicThree.curve.IsIdealPoint (CyclicThree.curvePlace (placeAt a)) :=
  CyclicThree.not_isIdealPoint_curve_at a

/-- For `n = 3`: the curve of the characters of the representations `t ↦ diag(u, u⁻¹, 1)` has
exactly one ideal point, the point `x = ∞`. -/
theorem isIdealPoint_cyclicThree_iff (x : Place ℂ CyclicThree.curve.functionField) :
    CyclicThree.curve.IsIdealPoint x ↔
      x.ring = (CyclicThree.curvePlace (placeInfty ℂ)).ring :=
  CyclicThree.isIdealPoint_curve_iff x

/-- For `n = 3`: the curve of the representations `t ↦ diag(u, u⁻¹, 1)` has exactly two ideal
points, the points `u = 0` and `u = ∞`. -/
theorem isIdealPoint_cyclicThree_diag_iff (y : Place ℂ CyclicThree.diagCurve.functionField) :
    CyclicThree.diagCurve.IsIdealPoint y ↔
      y.ring = (CyclicThree.diagPlace (placeAt 0)).ring ∨
        y.ring = (CyclicThree.diagPlace (placeInfty ℂ)).ring :=
  CyclicThree.isIdealPoint_diagCurve_iff y

/-- For `n = 3`: a point `u = a` with `a ≠ 0` of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)` is not an ideal point. -/
theorem not_isIdealPoint_cyclicThree_diag_at {a : ℂ} (ha : a ≠ 0) :
    ¬ CyclicThree.diagCurve.IsIdealPoint (CyclicThree.diagPlace (placeAt a)) :=
  CyclicThree.not_isIdealPoint_diagCurve_at ha

/-- For `n = 3`: the points of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` that lie
over the point `x = ∞` of the curve of their characters are the points `u = 0` and `u = ∞`. -/
theorem liesOver_cyclicThree_infty_iff (y : Place ℂ CyclicThree.diagCurve.functionField) :
    LiesOver CyclicThree.diagCurve y CyclicThree.curve
        (CyclicThree.curvePlace (placeInfty ℂ)) ↔
      y.ring = (CyclicThree.diagPlace (placeAt 0)).ring ∨
        y.ring = (CyclicThree.diagPlace (placeInfty ℂ)).ring :=
  CyclicThree.liesOver_infty_iff y

/-- For `n = 3`: the curve of the representations `t ↦ diag(u, u⁻¹, 1)` with its point `u = 0`
is a lift of the curve of their characters with its ideal point `x = ∞`. -/
theorem isLift_cyclicThree_zero :
    IsLift CyclicThree.diagCurve (CyclicThree.diagPlace (placeAt 0)) CyclicThree.curve
      (CyclicThree.curvePlace (placeInfty ℂ)) :=
  CyclicThree.isLift_zero

/-- For `n = 3`: the curve of the representations `t ↦ diag(u, u⁻¹, 1)` with its point `u = ∞`
is a lift of the curve of their characters with its ideal point `x = ∞`. -/
theorem isLift_cyclicThree_infty :
    IsLift CyclicThree.diagCurve (CyclicThree.diagPlace (placeInfty ℂ)) CyclicThree.curve
      (CyclicThree.curvePlace (placeInfty ℂ)) :=
  CyclicThree.isLift_infty

/-- For `n = 3`: the curve of the representations `t ↦ diag(u, u⁻¹, 1)` with a point `u = a`,
`a ≠ 0`, is not a lift of the curve of their characters with its ideal point `x = ∞`: the
point is not an ideal point and does not lie over `x = ∞`. -/
theorem not_isLift_cyclicThree_at {a : ℂ} (ha : a ≠ 0) :
    ¬ IsLift CyclicThree.diagCurve (CyclicThree.diagPlace (placeAt a)) CyclicThree.curve
      (CyclicThree.curvePlace (placeInfty ℂ)) :=
  CyclicThree.not_isLift_at ha

/-- For `n = 3`: the ideal point `x = ∞` of the curve of the characters of the representations
`t ↦ diag(u, u⁻¹, 1)` has exactly two lifts on the curve of these representations, the points
`u = 0` and `u = ∞`. -/
theorem isLift_cyclicThree_iff (y : Place ℂ CyclicThree.diagCurve.functionField) :
    IsLift CyclicThree.diagCurve y CyclicThree.curve (CyclicThree.curvePlace (placeInfty ℂ)) ↔
      y.ring = (CyclicThree.diagPlace (placeAt 0)).ring ∨
        y.ring = (CyclicThree.diagPlace (placeInfty ℂ)).ring :=
  CyclicThree.isLift_iff y

/-- For `n = 3`: a point `u = a` with `a ≠ 0` of the curve of the representations
`t ↦ diag(u, u⁻¹, 1)` lies over the point `x = b` of the curve of their characters exactly when
`b = a + a⁻¹ + 1`. -/
theorem liesOver_cyclicThree_at_iff {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    LiesOver CyclicThree.diagCurve (CyclicThree.diagPlace (placeAt a)) CyclicThree.curve
        (CyclicThree.curvePlace (placeAt b)) ↔ b = a + a⁻¹ + 1 :=
  CyclicThree.liesOver_at_iff ha b

/-- For `n = 3`: the point `u = 0` of the curve of the representations `t ↦ diag(u, u⁻¹, 1)`
does not lie over a point `x = a` of the curve of their characters. -/
theorem not_liesOver_cyclicThree_zero_at (a : ℂ) :
    ¬ LiesOver CyclicThree.diagCurve (CyclicThree.diagPlace (placeAt 0)) CyclicThree.curve
      (CyclicThree.curvePlace (placeAt a)) :=
  CyclicThree.not_liesOver_zero_at a

/-- For `n = 3`: no point of the curve of the representations `t ↦ diag(u, u⁻¹, 1)` is a lift
of the curve of their characters with a point `x = b`, which is not an ideal point, although
the points `u = a` with `a + a⁻¹ + 1 = b` lie over it. -/
theorem not_isLift_cyclicThree_of_at (y : Place ℂ CyclicThree.diagCurve.functionField)
    (b : ℂ) :
    ¬ IsLift CyclicThree.diagCurve y CyclicThree.curve (CyclicThree.curvePlace (placeAt b)) :=
  CyclicThree.not_isLift_of_at y b

end CharacterVariety.IdealPointSanity
