import Canon.AlgebraicGeometry.CharacterVariety.GoldmanPoisson
import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Geometry.Manifold.Teichmuller.TwistFlow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open Matrix Matrix.GeneralLinearGroup Polynomial CategoryTheory
open scoped MatrixGroups

noncomputable section

namespace GoldmanPoisson.Sanity

section Unoriented

variable {G : Type*} [Group G]

lemma invClass_invClass (a : ConjClasses G) :
    FreeLoopModule.invClass (FreeLoopModule.invClass a) = a := by
  obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective a
  exact congrArg ConjClasses.mk (inv_inv x)

/-- The trivial loop, equal to its reverse, goes to `|1|` in `ℤπ̂`, not to `|1| + |1⁻¹| = 2|1|`.
Fails for the basis map `α ↦ α + ι(α)`, which does not give a `ℤ`-basis of the stationary set.
Catalogue: qt-def-goldman-lie-algebra-on-unoriented-curves. -/
theorem ofUnoriented_single_mk_one :
    FreeLoopModule.ofUnoriented
        (Finsupp.single (Quot.mk _ (1 : G) : UnorientedConjClasses G) 1) =
      Finsupp.single (ConjClasses.mk (1 : G)) 1 := by
  classical
  erw [FreeLoopModule.ofUnoriented, Finsupp.linearCombination_single, one_smul]
  ext c
  show ({ConjClasses.mk 1, ConjClasses.mk (1 : G)⁻¹} : Set (ConjClasses G)).indicator 1 c = _
  rw [inv_one, Set.pair_eq_singleton, Set.indicator_apply, Finsupp.single_apply]
  by_cases h : c = ConjClasses.mk 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- In `Multiplicative ℤ` the class of `w = ofAdd 1`, with `|w| ≠ |w⁻¹|`, goes to `|w| + |w⁻¹|`.
Fails for a basis map that drops or keeps one orientation of a class `{|w|, |w⁻¹|}` of two
distinct members.
Catalogue: qt-def-goldman-lie-algebra-on-unoriented-curves. -/
theorem ofUnoriented_single_mk_ofAdd_one :
    FreeLoopModule.ofUnoriented (Finsupp.single
        (Quot.mk _ (Multiplicative.ofAdd (1 : ℤ)) : UnorientedConjClasses (Multiplicative ℤ)) 1) =
      Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ))) 1 +
        Finsupp.single (ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ))) 1 := by
  classical
  erw [FreeLoopModule.ofUnoriented, Finsupp.linearCombination_single, one_smul]
  have hne : ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ)) ≠
      ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
    exact fun h => absurd (Multiplicative.ofAdd.injective h) (by decide)
  ext c
  show ({ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ)),
      ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ))} :
    Set (ConjClasses (Multiplicative ℤ))).indicator 1 c = _
  rw [Set.indicator_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  generalize ConjClasses.mk (Multiplicative.ofAdd (1 : ℤ)) = a at hne ⊢
  generalize ConjClasses.mk (Multiplicative.ofAdd (-1 : ℤ)) = b at hne ⊢
  by_cases h1 : a = c
  · subst h1; simp [hne, Ne.symm hne]
  · by_cases h2 : b = c
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- `ℤ[π̄]` lands in the stationary set `Zπ̂` of the orientation-reversal involution. Fails for a
basis map that keeps one orientation of each unoriented class.
Catalogue: qt-def-goldman-lie-algebra-on-unoriented-curves. -/
theorem ofUnoriented_mem_unoriented (x : UnorientedConjClasses G →₀ ℤ) :
    FreeLoopModule.ofUnoriented x ∈ FreeLoopModule.unoriented := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single u m =>
    erw [FreeLoopModule.ofUnoriented, Finsupp.linearCombination_single]
    refine Submodule.smul_mem _ m ?_
    obtain ⟨w, rfl⟩ := Quot.exists_rep u
    rw [FreeLoopModule.unoriented, LinearMap.mem_eqLocus, LinearMap.id_apply,
      FreeLoopModule.reverse, Finsupp.lmapDomain_apply]
    have hinj : Function.Injective (FreeLoopModule.invClass (G := G)) :=
      Function.Involutive.injective invClass_invClass
    set a : ConjClasses G := ConjClasses.mk w
    ext c
    conv_lhs => rw [← invClass_invClass c]
    rw [Finsupp.mapDomain_apply hinj]
    show ({a, FreeLoopModule.invClass a} : Set (ConjClasses G)).indicator 1
      (FreeLoopModule.invClass c) =
        ({a, FreeLoopModule.invClass a} : Set (ConjClasses G)).indicator 1 c
    have key : ∀ c, (FreeLoopModule.invClass c = a ∨
        FreeLoopModule.invClass c = FreeLoopModule.invClass a) ↔
          (c = a ∨ c = FreeLoopModule.invClass a) := fun c => by
      constructor
      · rintro (h | h)
        · right; rw [← h, invClass_invClass]
        · left; exact hinj h
      · rintro (rfl | rfl)
        · right; rfl
        · left; exact invClass_invClass a
    simp only [Set.indicator_apply, Set.mem_insert_iff, Set.mem_singleton_iff, key, Pi.one_apply]

end Unoriented

/-- `SL₂(ℂ)` as a subgroup of `GL₂(ℂ)`. -/
abbrev SL2 : Subgroup (GL (Fin 2) ℂ) :=
  (SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ).range

/-- The element of `SL2` with matrix `M`. -/
def slMk (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det = 1) : SL2 :=
  ⟨SpecialLinearGroup.toGL ⟨M, h⟩, ⟨_, rfl⟩⟩

@[simp] lemma coe_slMk (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det = 1) :
    (((slMk M h : SL2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = M := rfl

/-- The unipotent `u = [[1, 1], [0, 1]]`. -/
def unip : SL2 := slMk !![1, 1; 0, 1] (by simp [det_fin_two])

/-- `-1₂`. -/
def minusOne : SL2 := slMk (-1) (by simp [det_neg])

/-- `t ↦ diag(t, t⁻¹)`, `ℂˣ → SL₂(ℂ)`. -/
def diagSL : ℂˣ →* SL(2, ℂ) where
  toFun t := ⟨!![(t : ℂ), 0; 0, ((t⁻¹ : ℂˣ) : ℂ)], by simp [det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := Subtype.ext <| show !![((s * t : ℂˣ) : ℂ), 0; 0, (((s * t)⁻¹ : ℂˣ) : ℂ)] =
      !![(s : ℂ), 0; 0, ((s⁻¹ : ℂˣ) : ℂ)] * !![(t : ℂ), 0; 0, ((t⁻¹ : ℂˣ) : ℂ)] by
    simp [mul_comm]

/-- The diagonal representation of `ℂˣ` in `SL2`. -/
def diagRep : ℂˣ →* SL2 := SpecialLinearGroup.toGL.rangeRestrict.comp diagSL

@[simp] lemma coe_diagRep (t : ℂˣ) :
    (((diagRep t : SL2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(t : ℂ), 0; 0, ((t⁻¹ : ℂˣ) : ℂ)] := rfl

/-- The sign representation `n ↦ (-1₂)ⁿ` of `ℤ`. -/
def signRep : Multiplicative ℤ →* SL2 := zpowersHom SL2 minusOne

/-- `2 ∈ ℂˣ`. -/
def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- At `ρ = diag(t, t⁻¹)`, `t = 2`, the trace function `t_γ = f_γ` (`P = X`) is `5/2`.
Fails for a rescaled trace (`tr/2`), a single entry, or the determinant.
Catalogue: qt-con-trace-functions-curve-functions-on-a-character-variety. -/
theorem curveFunction_X_diagRep :
    (curveFunction (G := SL2) (X : ℂ[X]) two : (ℂˣ →* SL2) → ℂ) diagRep = 5 / 2 := by
  simp only [curveFunction, aeval_subalgebra_coe, aeval_fn_apply, coe_aeval_eq_eval, eval_X,
    coe_diagRep, trace_fin_two, two, Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

/-- Degenerate case: the trivial loop has `f_1 = P(tr 1₂) = P(2)` on every `G ≤ GL₂`. Fails for
a normalised trace, which gives `P(1)`.
Catalogue: qt-con-trace-functions-curve-functions-on-a-character-variety. -/
theorem curveFunction_one {k Γ : Type*} [Field k] [IsAlgClosed k] [Group Γ]
    {G : Subgroup (GL (Fin 2) k)} (P : k[X]) (ρ : Γ →* G) :
    (curveFunction (G := G) P (1 : Γ) : (Γ →* G) → k) ρ = P.eval 2 := by
  simp only [curveFunction, aeval_subalgebra_coe, aeval_fn_apply, coe_aeval_eq_eval, map_one,
    OneMemClass.coe_one, Units.val_one, trace_one, Fintype.card_fin]
  norm_num

/-- Characterisation instance (`T₂(t_γ) = t_{γ²}`): on the diagonal representation, `f_γ` for
`P = X² - 2` equals `t_{γ²}`. Fails if `P` is applied to the matrix before the trace, or the
trace is rescaled.
Catalogue: qt-con-trace-functions-curve-functions-on-a-character-variety. -/
theorem curveFunction_chebyshev_two_diagRep (t : ℂˣ) :
    (curveFunction (G := SL2) (X ^ 2 - 2 : ℂ[X]) t : (ℂˣ →* SL2) → ℂ) diagRep =
      (curveFunction (G := SL2) (X : ℂ[X]) (t ^ 2) : (ℂˣ →* SL2) → ℂ) diagRep := by
  simp only [curveFunction, aeval_subalgebra_coe, aeval_fn_apply, coe_aeval_eq_eval, eval_X,
    eval_sub, eval_pow, eval_ofNat, coe_diagRep, trace_fin_two, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  have ht : (t : ℂ) ≠ 0 := t.ne_zero
  field_simp
  ring

/-- Test, entries as (row, column): for `ρ = id` on `SingleObj SL2` and the arrow `u`,
`g_u = u₀₁ = 1` for `g = X₀₁` and `g_u = u₁₀ = 0` for `g = X₁₀`. Fails if the variable `(i, j)`
is read as the entry `(j, i)`, or if `ρ(α)⁻¹` is used.
Catalogue: qt-con-trace-functions-curve-functions-on-a-character-variety. -/
theorem arcFunction_unip :
    arcFunction (MvPolynomial.X (0, 1)) (show SingleObj.star SL2 ⟶ SingleObj.star SL2 from unip)
        (𝟭 (SingleObj SL2)) = 1 ∧
      arcFunction (MvPolynomial.X (1, 0))
        (show SingleObj.star SL2 ⟶ SingleObj.star SL2 from unip) (𝟭 (SingleObj SL2)) = 0 := by
  constructor <;>
  · rw [arcFunction, MvPolynomial.eval_X]
    show (((unip : SL2) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) _ _ = _
    simp [unip]

/-- Degenerate case: along an identity arrow, `g_{1_a}(ρ) = g(1₂)` for every representation.
Fails for a function that does not factor through `ρ(α)`.
Catalogue: qt-con-trace-functions-curve-functions-on-a-character-variety. -/
theorem arcFunction_id {k C : Type*} [Field k] [Category C] {G : Subgroup (GL (Fin 2) k)}
    (g : MvPolynomial (Fin 2 × Fin 2) k) (a : C) (ρ : C ⥤ SingleObj G) :
    arcFunction g (𝟙 a) ρ =
      MvPolynomial.eval (fun ij => (1 : Matrix (Fin 2) (Fin 2) k) ij.1 ij.2) g := by
  rw [arcFunction, CategoryTheory.Functor.map_id]
  rfl

/-- The sign representation `n ↦ (-1₂)ⁿ` is central (its values are `±1₂`, not only `1₂`). Fails
for ⸢central⸣ read as ⸢trivial⸣.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem isCentralRep_signRep : IsCentralRep signRep := by
  have hc : minusOne ∈ Subgroup.center SL2 := Subgroup.mem_center_iff.2 fun y =>
    Subtype.ext (Units.ext (by simp [minusOne]))
  rintro _ ⟨m, rfl⟩
  rw [signRep, zpowersHom_apply]
  exact Subgroup.zpow_mem _ hc _

/-- Non-instance: the diagonal representation `t ↦ diag(t, t⁻¹)` of `ℂˣ` has abelian image but
is not central (`diag(2, 1/2)` does not commute with `u`). Fails for ⸢central⸣ read as ⸢abelian⸣.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem not_isCentralRep_diagRep : ¬IsCentralRep diagRep := fun hc => by
  have := congrArg (fun x : SL2 => ((x : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
    (Subgroup.mem_center_iff.1 (hc ⟨two, rfl⟩) unip)
  norm_num [unip, two, mul_fin_two] at this

lemma isCentralRep_one {k Γ : Type*} [Field k] [Group Γ] {G : Subgroup (GL (Fin 2) k)} :
    IsCentralRep (1 : Γ →* G) := by
  rintro _ ⟨γ, rfl⟩
  exact Subgroup.one_mem _

/-- Non-instance: the trivial representation is central, hence not diagonal. Fails if the
non-centrality condition is dropped (the strata `X¹` and `X²` would overlap).
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem not_isDiagonalRep_one {k Γ : Type*} [Field k] [IsAlgClosed k] [Group Γ]
    {G : Subgroup (GL (Fin 2) k)} : ¬IsDiagonalRep (1 : Γ →* G) := fun h =>
  h.1 (isCentralRep_one (Γ := Γ) (G := G))

/-- The conjugate `u · diag(t, t⁻¹) · u⁻¹` of the diagonal representation, whose matrices are
not diagonal, is a diagonal representation. Fails for ⸢diagonal⸣ read literally, without
conjugation.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem isDiagonalRep_repConj_diagRep : IsDiagonalRep (repConj unip diagRep) := by
  refine ⟨fun hc => not_isCentralRep_diagRep ?_, unip⁻¹, fun t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    have := (Subgroup.instNormalCenter).conj_mem _ (hc ⟨t, rfl⟩) unip⁻¹
    have e : unip⁻¹ * repConj unip diagRep t * unip⁻¹⁻¹ = diagRep t := by
      rw [repConj_apply]; group
    rwa [e] at this
  · have : repConj unip⁻¹ (repConj unip diagRep) t = diagRep t := by
      rw [repConj_apply, repConj_apply, inv_inv]; group
    rw [this, coe_diagRep]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Degenerate case: the trivial representation's point lies in the central stratum `X²`. Fails
under a different indexing of the strata.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem characterVariety_mk_one_mem_stratum_two {k Γ : Type*} [Field k] [IsAlgClosed k]
    [Group Γ] {G : Subgroup (GL (Fin 2) k)} :
    characterVariety.ofRep (1 : Γ →* G) ∈ characterVarietyStratum Γ G 2 :=
  ⟨1, isCentralRep_one, rfl⟩

/-- The tautological representation of `SL₂(ℂ)` is irreducible: its point lies in `X⁰`. Fails
under a different indexing of the strata.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem characterVariety_mk_id_mem_stratum_zero :
    characterVariety.ofRep (MonoidHom.id SL2) ∈ characterVarietyStratum SL2 SL2 0 :=
  ⟨MonoidHom.id SL2, fun _ h =>
    top_le_iff.1 (le_trans (b := (MonoidHom.id SL2).range) (fun x _ => ⟨x, rfl⟩) h), rfl⟩

/-- The conjugated diagonal representation's point lies in the diagonal stratum `X¹`. Fails for
an `X¹` not built from diagonal representations.
Catalogue: qt-def-stratification-of-the-sl2-character-variety-by-representatio. -/
theorem characterVariety_mk_repConj_diagRep_mem_stratum_one :
    characterVariety.ofRep (repConj unip diagRep) ∈ characterVarietyStratum ℂˣ SL2 1 :=
  ⟨_, isDiagonalRep_repConj_diagRep, rfl⟩

end GoldmanPoisson.Sanity

namespace GoldmanPoisson.Sanity

section Agreement

open scoped Manifold ContDiff
open commutatorElement

/-- Goldman's form is the cup product `(u ∪ v)[a|b] = B(u a, Ad φ(a) v b)` paired with the Killing
form `B` and evaluated on the 2-chain `c` (for `c` the fundamental cycle, `∫_Σ`):
`ω_c(u, v) = Σ_{(a, b)} c(a, b) B(u a, Ad φ(a) v b)`.
Catalogue: qt-con-goldman-symplectic-form. -/
theorem goldmanCocycleForm_apply_eq_sum {k 𝔤 π G : Type} [CommRing k] [Group π] [Group G]
    [AddCommGroup 𝔤] [Module k 𝔤] (Ad : Representation k G 𝔤) (B : LinearMap.BilinForm k 𝔤)
    (φ : π →* G) (c : π × π →₀ k)
    (u v : groupCohomology.cocycles₁ (CharacterVariety.adRep Ad φ)) :
    CharacterVariety.goldmanCocycleForm Ad B φ c u v =
      c.sum fun ab r => r * B (u ab.1) (Ad (φ ab.1) (v ab.2)) := by
  simp only [CharacterVariety.goldmanCocycleForm, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp, LinearMap.coe_proj,
    Submodule.coe_subtype, Function.comp_apply, Function.eval, smul_eq_mul]
  rfl

/-- `ω^G` on `H¹` is the cocycle pairing on representatives: on the classes of cocycles `u, v`,
`goldmanForm` is `goldmanCocycleForm u v`.
Catalogue: qt-con-goldman-symplectic-form. -/
theorem goldmanForm_H1π_H1π {k 𝔤 π G : Type} [CommRing k] [Group π] [Group G]
    [AddCommGroup 𝔤] [Module k 𝔤] (Ad : Representation k G 𝔤) (B : LinearMap.BilinForm k 𝔤)
    (hB : ∀ g x y, B (Ad g x) (Ad g y) = B x y) (φ : π →* G)
    (c : groupHomology.cycles₂ (Rep.trivial k π k))
    (u v : groupCohomology.cocycles₁ (CharacterVariety.adRep Ad φ)) :
    CharacterVariety.goldmanForm Ad B hB φ c ((groupCohomology.H1π _).hom u)
        ((groupCohomology.H1π _).hom v) =
      CharacterVariety.goldmanCocycleForm Ad B φ c u v := by
  have he : ∀ w, ((groupCohomology.H1π (CharacterVariety.adRep Ad φ)).hom.quotKerEquivOfSurjective
      fun x => groupCohomology.H1_induction_on x fun u => ⟨u, rfl⟩).symm
        ((groupCohomology.H1π _).hom w) = Submodule.Quotient.mk w := fun w =>
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  simp only [CharacterVariety.goldmanForm, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, he]
  rfl

/-- On the torus (`g = 1`) with trivial coefficients `V = ℤ` and `B(x, y) = xy`, the
Atiyah–Bott–Goldman form `∫_Σ α ∧ β` pairs the duals of `a` and `b` to the intersection number:
`ω(e_a, e_b) = 1` and `ω(e_b, e_a) = -1`, for every `ρ`.
Catalogue: qt-con-atiyah-bott-symplectic-form. -/
theorem flatConnection_goldmanForm_torus {G : Type*} [Group G] (ρ : Fin 1 × Fin 2 → G) :
    FlatConnection.goldmanForm (Representation.trivial ℤ G ℤ) (LinearMap.mul ℤ ℤ) ρ
        (Pi.single (0, 0) 1) (Pi.single (0, 1) 1) = 1 ∧
      FlatConnection.goldmanForm (Representation.trivial ℤ G ℤ) (LinearMap.mul ℤ ℤ) ρ
        (Pi.single (0, 1) 1) (Pi.single (0, 0) 1) = -1 :=
  ⟨rfl, rfl⟩

/-- The carrier of `M(Σ_g, G)`: `ρ ∈ G^{2g}` lies on the relator variety iff
`[ρ(a₁), ρ(b₁)] ⋯ [ρ(a_g), ρ(b_g)] = 1`, i.e. `ρ` is a representation of `π₁(Σ_g)`.
Catalogue: qt-con-moduli-space-of-flat-connections-2. -/
theorem mem_wordVariety_surfaceWord_iff {g : ℕ} {G : Type*} [Group G] (ρ : Fin g × Fin 2 → G) :
    ρ ∈ FlatConnection.wordVariety (FreeGroup.mk (FlatConnection.surfaceWord g))
        (ConjClasses.mk 1) ↔
      (List.ofFn fun i : Fin g => ⁅ρ (i, 0), ρ (i, 1)⁆).prod = 1 := by
  have e : FreeGroup.lift ρ (FreeGroup.mk (FlatConnection.surfaceWord g)) =
      (List.ofFn fun i : Fin g => ⁅ρ (i, 0), ρ (i, 1)⁆).prod := by
    rw [FreeGroup.lift_mk, FlatConnection.surfaceWord, List.ofFn_eq_map]
    simp [List.flatMap, List.prod_flatten, commutatorElement_def, mul_assoc, Function.comp_def]
  show ConjClasses.mk _ = ConjClasses.mk 1 ↔ _
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left, e]

/-- `M(Σ_g, G)` is the set of flat structures modulo gauge: two points of the relator variety
give the same point of the moduli space iff they are simultaneously conjugate by some `h ∈ G`.
Catalogue: qt-con-moduli-space-of-flat-connections-2. -/
theorem moduliSpace_mk_eq_mk_iff {g : ℕ} {G : Type*} [Group G]
    (ρ σ : FlatConnection.wordVariety (FreeGroup.mk (FlatConnection.surfaceWord g))
      (ConjClasses.mk (1 : G))) :
    (Quotient.mk _ ρ : FlatConnection.PrescribedHolonomyModuli g G (ConjClasses.mk 1)) =
        Quotient.mk _ σ ↔
      ∃ h : G, ∀ x, (ρ : Fin g × Fin 2 → G) x = h * (σ : Fin g × Fin 2 → G) x * h⁻¹ := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨ConjAct.ofConjAct k, fun x => by rw [← hk]; rfl⟩
  · rintro ⟨h, hh⟩
    exact ⟨ConjAct.toConjAct h, Subtype.ext (funext fun x => (hh x).symm)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Degenerate case: disjoint curves have no intersection points, so `[α, β] = 0`.
Catalogue: qt-def-goldman-lie-bracket. -/
theorem closedCurve_goldmanBracket_eq_zero [PathConnectedSpace S]
    (o : HQFT.ManifoldOrientation (𝓡 2) S) (α β : ClosedCurve S) (h : ∀ s t, α s ≠ β t) :
    ClosedCurve.goldmanBracket o α β = 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h _ _ st.2⟩
  exact finsum_of_isEmpty _

/-- `{ψ₁, ψ₂} = ω(H_ψ₁, H_ψ₂)` is the derivative `(H_ψ₂) ψ₁ = dψ₁(H_ψ₂)` of `ψ₁` along the
Hamiltonian field of `ψ₂`, wherever `H_ψ₁` exists (always, in finite dimension).
Catalogue: qt-def-poisson-bracket. -/
theorem poissonBracket_eq_mfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : SymplecticForm I M) (ψ₁ ψ₂ : M → ℝ) (x : M)
    (h₁ : ∃ v : TangentSpace I x, ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ₁ x w) :
    σ.poissonBracket ψ₁ ψ₂ x = mfderiv I 𝓘(ℝ, ℝ) ψ₁ x (σ.hamiltonianVectorField ψ₂ x) := by
  have hv : σ.hamiltonianVectorField ψ₁ x = h₁.choose := dif_pos h₁
  rw [SymplecticForm.poissonBracket, hv]
  exact h₁.choose_spec _

/-- A flow `Ξ_t` on `Hom(π, G)` is a generalized twist flow about `α` iff on `π₁(C)` of each
component `C` of `S|α` (the classes `loopClass p ℓ`) it is conjugation by a path `g_t` in `G`:
constant for `g_t = 1`, `exp(t F_α(φ))`-conjugation on the other side.
Catalogue: qt-con-generalized-fenchel-nielsen-twist-flow. -/
theorem exists_generalizedTwistFlow_iff {S : Type*} [TopologicalSpace S] {α : Set S}
    (σ : SplitSurface S α) (x : S) (G : Type*) [Group G] [TopologicalSpace G]
    (F : @Flow ℝ (FundamentalGroup.Concat S x →* G) _
      (CharacterVariety.homTopology (FundamentalGroup.Concat S x) G) _) :
    (∃ Ξ : σ.GeneralizedTwistFlow x G, Ξ.toFlow = F) ↔
      ∀ (φ : FundamentalGroup.Concat S x →* G) (c : σ.carrier) (p : Path x (σ.proj c)),
        ∃ g : C(ℝ, G), ∀ (t : ℝ) (ℓ : Path c c),
          F t φ (σ.loopClass p ℓ) = g t * φ (σ.loopClass p ℓ) * (g t)⁻¹ :=
  ⟨fun ⟨Ξ, h⟩ => h ▸ Ξ.isTrivialOn, fun h => ⟨⟨F, h⟩, rfl⟩⟩

end Agreement

end GoldmanPoisson.Sanity
