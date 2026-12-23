import Canon.RepresentationTheory.Soergel.Bimodule.StandardFiltration

/-!
# Filtration multiplicities of shifted bimodules

A shift by `n` multiplies the multiplicities `h^Δ_x` and `h^∇_x` of a graded bimodule by `vⁿ`. For
the trivial Coxeter group the shifted copies `R(n)` of the polynomial ring have `h^∇_1 = vⁿ`.

## Main results

* `ComplementaryLemmas.StandardFiltration.costandardFiltrationPoly_shift`: `h^∇_x(G(n)) = vⁿ h^∇_x(G)`.
* `ComplementaryLemmas.StandardFiltration.costandardFiltrationPoly_trivial`: `h^∇_1(R(ν)) = v^ν` over the
  trivial group.
-/

universe u

open Module TensorProduct CategoryTheory LaurentPolynomial

namespace ComplementaryLemmas.StandardFiltration

/-- `Σᵢ f(i - n) Tⁱ = Tⁿ Σᵢ f(i) Tⁱ`. -/
theorem multiplicityPoly_shift (f : ℤ → ℕ) (n : ℤ) :
    multiplicityPoly (fun i ↦ f (i - n)) = T n * multiplicityPoly f := by
  have hs : Function.support (fun i ↦ f (i - n)) = (Equiv.subRight n) ⁻¹' Function.support f := rfl
  unfold multiplicityPoly
  by_cases hf : (Function.support f).Finite
  · have hf' : (Function.support fun i ↦ f (i - n)).Finite := by
      rw [hs]; exact hf.preimage (Equiv.injective _).injOn
    rw [dif_pos hf, dif_pos hf']
    refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
    change f (i - n) = (AddMonoidAlgebra.single n 1 * _ : ℕ[T;T⁻¹]).coeff i
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]
    rfl
  · have hf' : ¬ (Function.support fun i ↦ f (i - n)).Finite := fun h ↦ hf (by
      rw [hs] at h
      exact h.of_preimage (Equiv.surjective _))
    rw [dif_neg hf, dif_neg hf', mul_zero]

open CoxeterMatrix CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- Pieces renumbered by `n`: a summand `R_x[μ]` becomes `R_x[μ + n]`. -/
noncomputable def stdDecompositionShift {Q : Type*} [AddCommGroup Q]
    [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) Q]
    {g g' : ℤ → Set Q} (n : ℤ) (hg : ∀ d, g' d = g (d + n)) (D : P.StdDecomposition cs Q g) :
    P.StdDecomposition cs Q g' where
  n := D.n
  x := D.x
  ν j := D.ν j + n
  equiv := D.equiv
  map_piece d := by
    rw [hg, ← D.map_piece (d + n)]
    refine congrArg _ (Set.ext fun f ↦ forall_congr' fun j ↦ ?_)
    rw [show d + (D.ν j + n) = d + n + D.ν j by ring]

/-- Pieces renumbered by `n`: the multiplicity of `R_x[μ]` becomes that of `R_x[μ - n]`. -/
theorem stdMultiplicity_shift {N : Type*} [AddCommGroup N]
    [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N] (g : ℤ → Set N)
    (U V : Submodule (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N) (x : W)
    (n μ : ℤ) :
    P.stdMultiplicity cs (fun d ↦ g (d + n)) U V x μ = P.stdMultiplicity cs g U V x (μ - n) := by
  refine congrArg sInf (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨D, rfl⟩
    refine ⟨stdDecompositionShift P cs (-n) (fun d ↦ ?_) D, ?_⟩
    · simp only [subquotientPiece, neg_add_cancel_right]
    · change _ = Nat.card {j // D.x j = x ∧ D.ν j + -n = μ - n}
      simp only [← sub_eq_add_neg, sub_left_inj]
  · rintro ⟨D, rfl⟩
    refine ⟨stdDecompositionShift P cs n (fun d ↦ rfl) D, ?_⟩
    change _ = Nat.card {j // D.x j = x ∧ D.ν j + n = μ}
    simp only [eq_sub_iff_add_eq]

/-- `h^∇_x(G(n)) = vⁿ h^∇_x(G)`. -/
theorem costandardFiltrationPoly_shift
    (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h))) (n : ℤ) (x : W) :
    P.costandardFiltrationPoly cs (G⟦n⟧) x = T n * P.costandardFiltrationPoly cs G x := by
  unfold CoxeterMatrix.Realization.costandardFiltrationPoly
  rw [← multiplicityPoly_shift]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [show i - n + cs.length x = i + cs.length x - n by ring]
  exact stdMultiplicity_shift P cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod)) _ _ x
    n _

/-- `h^Δ_x(G(n)) = vⁿ h^Δ_x(G)`. -/
theorem standardFiltrationPoly_shift
    (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h))) (n : ℤ) (x : W) :
    P.standardFiltrationPoly cs (G⟦n⟧) x = T n * P.standardFiltrationPoly cs G x := by
  unfold CoxeterMatrix.Realization.standardFiltrationPoly
  rw [← multiplicityPoly_shift]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [show i - n - cs.length x = i - cs.length x - n by ring]
  exact stdMultiplicity_shift P cs (N := G.commBimod) (fun d ↦ (G.grading d : Set G.bimod)) _ _ x
    n _

/-- `Γ_∅ N = 0`. -/
theorem supportSubmodule_empty (N : Type*) [AddCommGroup N]
    [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N] :
    P.supportSubmodule cs N ∅ = ⊥ := by
  refine eq_bot_iff.2 fun n hn ↦ ?_
  have he := Set.subset_empty_iff.1 (hn.trans (by rw [graphLocus, Set.biUnion_empty]))
  have h1 := (Ideal.eq_top_iff_one _).1 (PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 he)
  rw [Ideal.mem_torsionOf_iff, one_smul] at h1
  exact (Submodule.mem_bot _).2 h1

/-- The action of `R ⊗ R` on `R_x[ν]`: `(a ⊗ b) · m = a x(b) m`. -/
theorem smul_gradedStandardBimodule (x : W) (ν : ℤ)
    (t : SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))
    (m : (P.gradedStandardBimodule cs x ν).commBimod) :
    (show SymmetricAlgebra k (Dual k h) from t • m) = Algebra.TensorProduct.productMap
      (AlgHom.id k _) (P.polyAction cs x) t * (show SymmetricAlgebra k (Dual k h) from m) := by
  have e : Algebra.TensorProduct.productMap (AlgHom.id k _) (P.polyAction cs x) =
      (Algebra.TensorProduct.productMap (AlgHom.id k _)
        ((P.polyAction cs x).comp (AlgEquiv.toOpposite k _).symm.toAlgHom)).comp
        (Algebra.TensorProduct.map (AlgHom.id k _) (AlgEquiv.toOpposite k _).toAlgHom) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  rw [e]
  rfl

/-- `Γ_A R_x[ν] = R_x[ν]` for `x ∈ A`. -/
theorem supportSubmodule_eq_top (x : W) (ν : ℤ) {A : Set W} (hx : x ∈ A) :
    P.supportSubmodule cs (P.gradedStandardBimodule cs x ν).commBimod A = ⊤ := by
  refine eq_top_iff.2 fun m _ ↦ ?_
  have hm : RingHom.ker (Algebra.TensorProduct.productMap
      (AlgHom.id k (SymmetricAlgebra k (Dual k h))) (P.polyAction cs x)) ≤
      Ideal.torsionOf _ _ m := fun r hr ↦ by
    rw [RingHom.mem_ker] at hr
    rw [Ideal.mem_torsionOf_iff]
    refine (smul_gradedStandardBimodule P cs x ν r m).trans ?_
    rw [hr, zero_mul]
    rfl
  refine (PrimeSpectrum.zeroLocus_anti_mono_ideal hm).trans ?_
  unfold graphLocus
  exact Set.subset_biUnion_of_mem (u := fun y ↦ PrimeSpectrum.zeroLocus (RingHom.ker
    (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
      (P.polyAction cs y)) : Set (SymmetricAlgebra k (Dual k h) ⊗[k]
        SymmetricAlgebra k (Dual k h)))) hx

/-- `N ≅ N / 0`, written as the subquotient of `N` by `0 ≤ N`. -/
noncomputable def subquotientEquiv (S N : Type*) [CommRing S] [AddCommGroup N] [Module S N] :
    N ≃ₗ[S] (⊤ : Submodule S N).map (⊥ : Submodule S N).mkQ :=
  (Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans ((LinearEquiv.ofTop ⊤ rfl).symm.trans
    (LinearEquiv.ofEq _ _ (by rw [Submodule.map_top, Submodule.range_mkQ])))

/-- `R_x` and `R_x[ν]` are the same bimodule. -/
noncomputable def standardEquiv (x : W) (ν : ℤ) : P.StandardBimodule cs x ≃ₗ[SymmetricAlgebra k
    (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)] (P.gradedStandardBimodule cs x ν).commBimod where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  map_smul' t m := (smul_gradedStandardBimodule P cs x ν t m).symm

/-- The pieces of `R_x[ν] / 0`. -/
abbrev quotientPiece (x : W) (ν : ℤ) :
    ℤ → Set ((⊤ : Submodule (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))
      (P.gradedStandardBimodule cs x ν).commBimod).map (⊥ : Submodule (SymmetricAlgebra k (Dual k h)
        ⊗[k] SymmetricAlgebra k (Dual k h)) (P.gradedStandardBimodule cs x ν).commBimod).mkQ) :=
  subquotientPiece (N := (P.gradedStandardBimodule cs x ν).commBimod)
    (fun d ↦ ((P.gradedStandardBimodule cs x ν).grading d :
      Set (P.gradedStandardBimodule cs x ν).bimod)) ⊥ ⊤

/-- `R_x[ν]`, as the subquotient `R_x[ν] / 0`, is a sum of one shifted standard bimodule. -/
noncomputable def subquotientDecomposition (x : W) (ν : ℤ) :
    P.StdDecomposition cs _ (quotientPiece P cs x ν) where
  n := 1
  x _ := x
  ν _ := ν
  equiv := (LinearEquiv.funUnique (Fin 1) _ (P.StandardBimodule cs x)).trans
    ((standardEquiv P cs x ν).trans (subquotientEquiv _ _))
  map_piece d := by
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f 0, Submodule.mem_top, hf 0, rfl⟩
    · rintro ⟨v, -, hv, hq⟩
      exact ⟨fun _ ↦ v, fun _ ↦ hv, Subtype.ext hq⟩

omit [Module.Free k h] [Module.Finite k h] in
/-- `R` vanishes in negative degrees. -/
theorem degree_nonneg {i : ℤ} {r : SymmetricAlgebra k (Dual k h)}
    (hr : r ∈ SymmetricAlgebra.evenGrading k (Dual k h) i) (hr0 : r ≠ 0) : 0 ≤ i := by
  by_contra hi
  rw [SymmetricAlgebra.evenGrading, if_neg fun h' ↦ hi h'.1, Submodule.mem_bot] at hr
  exact hr0 hr

/-- The generator `1` of `R_x`. -/
noncomputable def generator (x : W) : P.StandardBimodule cs x := (1 : SymmetricAlgebra k (Dual k h))

/-- In a sum of shifted standard bimodules, the generator of the `j`-th summand has degree `-νⱼ`. -/
theorem equiv_generator_mem {Q : Type*} [AddCommGroup Q]
    [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) Q]
    {g : ℤ → Set Q} (D : P.StdDecomposition cs Q g) [DecidableEq (Fin D.n)] (j : Fin D.n) :
    D.equiv (Pi.single j (generator P cs (D.x j))) ∈ g (-D.ν j) := by
  rw [← D.map_piece]
  refine ⟨_, fun i ↦ ?_, rfl⟩
  dsimp only
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, neg_add_cancel]
    exact SetLike.one_mem_graded _
  · rw [Pi.single_eq_of_ne hij]
    exact zero_mem _

/-- `R ≠ 0`: the generator of `R_x` is not zero. -/
theorem generator_ne_zero [Nontrivial k] (x : W) : generator P cs x ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (SymmetricAlgebra.lift (0 : Dual k h →ₗ[k] k))
    (show (1 : SymmetricAlgebra k (Dual k h)) = 0 from h0)
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- The generator of `R_x[ν] / 0`. -/
noncomputable def quotientGenerator (x : W) (ν : ℤ) :
    (⊤ : Submodule (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))
      (P.gradedStandardBimodule cs x ν).commBimod).map (⊥ : Submodule (SymmetricAlgebra k (Dual k h)
        ⊗[k] SymmetricAlgebra k (Dual k h)) (P.gradedStandardBimodule cs x ν).commBimod).mkQ :=
  subquotientEquiv _ _ (standardEquiv P cs x ν (generator P cs x))

theorem quotientGenerator_ne_zero [Nontrivial k] (x : W) (ν : ℤ) :
    quotientGenerator P cs x ν ≠ 0 := by
  rw [quotientGenerator, Ne, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact generator_ne_zero P cs _

theorem quotientGenerator_mem (x : W) (ν : ℤ) :
    quotientGenerator P cs x ν ∈ quotientPiece P cs x ν (-ν) := by
  refine ⟨standardEquiv P cs x ν (generator P cs x), Submodule.mem_top, ?_, rfl⟩
  change (1 : SymmetricAlgebra k (Dual k h)) ∈ SymmetricAlgebra.evenGrading k _ (-ν + ν)
  rw [neg_add_cancel]
  exact SetLike.one_mem_graded _

/-- In a decomposition of `R_x[ν] / 0` into shifted standard bimodules, every shift is at most
`ν`. -/
theorem shift_le [Nontrivial k] (x : W) (ν : ℤ)
    (D : P.StdDecomposition cs _ (quotientPiece P cs x ν)) (j : Fin D.n) : D.ν j ≤ ν := by
  classical
  have hne : D.equiv (Pi.single j (generator P cs (D.x j))) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff, Pi.single_eq_zero_iff]
    exact generator_ne_zero P cs _
  obtain ⟨v, -, hv, hvq⟩ := equiv_generator_mem P cs D j
  have := degree_nonneg (i := -D.ν j + ν) hv fun h0 ↦ hne (Subtype.ext (hvq.symm.trans
    ((congrArg (Submodule.mkQ (⊥ : Submodule (SymmetricAlgebra k (Dual k h) ⊗[k]
      SymmetricAlgebra k (Dual k h)) (P.gradedStandardBimodule cs x ν).commBimod)) h0).trans
        (map_zero _))))
  omega

/-- Every decomposition of `R_x[ν] / 0` into shifted standard bimodules has one of shift `ν`. -/
theorem exists_shift_eq [Nontrivial k] (x : W) (ν : ℤ)
    (D : P.StdDecomposition cs _ (quotientPiece P cs x ν)) : ∃ j, D.ν j = ν := by
  obtain ⟨f, hf, hfq⟩ := (Set.ext_iff.1 (D.map_piece (-ν)) _).2 (quotientGenerator_mem P cs x ν)
  have hf0 : f ≠ 0 := fun h0 ↦ quotientGenerator_ne_zero P cs x ν
    ((hfq.symm.trans (congrArg D.equiv h0)).trans (map_zero D.equiv))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hf0
  have := degree_nonneg (i := -ν + D.ν j) (hf j) hj
  exact ⟨j, le_antisymm (shift_le P cs x ν D j) (by omega)⟩

/-- The function that is `1` at `ν` and `0` elsewhere has the Laurent polynomial `T^ν`. -/
theorem multiplicityPoly_single (ν : ℤ) :
    multiplicityPoly (fun i ↦ if i = ν then 1 else 0) = T ν := by
  have hf : (Function.support fun i : ℤ ↦ if i = ν then 1 else 0).Finite :=
    (Set.finite_singleton ν).subset fun i hi ↦ by_contra fun h ↦ hi (if_neg h)
  unfold multiplicityPoly
  rw [dif_pos hf]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  change (if i = ν then 1 else 0) = (AddMonoidAlgebra.single ν 1 : ℕ[T;T⁻¹]).coeff i
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- For the trivial group, `h^∇_1(R(ν)) = v^ν`. -/
theorem costandardFiltrationPoly_trivial [Nontrivial k] [Subsingleton W] (ν : ℤ) :
    P.costandardFiltrationPoly cs (P.gradedStandardBimodule cs 1 ν) 1 = T ν := by
  have hU : P.gammaLT cs (P.gradedStandardBimodule cs 1 ν).commBimod 1 = ⊥ := by
    rw [gammaLT, Set.eq_empty_of_forall_notMem (s := {y | cs.BruhatLE y 1 ∧ y ≠ 1}) fun y hy ↦
      hy.2 (Subsingleton.elim y 1), supportSubmodule_empty]
  have hV : P.gammaLE cs (P.gradedStandardBimodule cs 1 ν).commBimod 1 = ⊤ :=
    supportSubmodule_eq_top P cs 1 ν (A := {y | cs.BruhatLE y 1}) Relation.ReflTransGen.refl
  unfold CoxeterMatrix.Realization.costandardFiltrationPoly
  rw [hU, hV, ← multiplicityPoly_single]
  refine congrArg _ (funext fun i ↦ ?_)
  rw [cs.length_one, Nat.cast_zero, add_zero]
  split_ifs with hi
  · subst hi
    refine le_antisymm (Nat.sInf_le ⟨subquotientDecomposition P cs 1 i, ?_⟩) ?_
    · change 1 = Nat.card {j : Fin 1 // (1 : W) = 1 ∧ i = i}
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ ⟨rfl, rfl⟩), Nat.card_fin]
    · refine le_csInf ⟨_, subquotientDecomposition P cs 1 i, rfl⟩ ?_
      rintro c ⟨D, rfl⟩
      obtain ⟨j, hj⟩ := exists_shift_eq P cs 1 i D
      have : Nonempty {j // D.x j = 1 ∧ D.ν j = i} := ⟨⟨j, Subsingleton.elim _ _, hj⟩⟩
      exact Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
  · refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨subquotientDecomposition P cs 1 ν, ?_⟩)
    exact (Nat.card_eq_zero.2 (Or.inl ⟨fun j ↦ hi j.2.2.symm⟩)).symm

/-- The realization of the trivial Coxeter group on `ℚ`: no roots. -/
def trivialRealization : (CoxeterMatrix.A 0).Realization ℚ ℚ where
  coroot := Fin.elim0
  root := Fin.elim0
  root_coroot i := i.elim0
  isLiftable i := i.elim0
  twoColorQuantum_eq_zero i := i.elim0

/-- The Coxeter group without generators is trivial. -/
theorem subsingleton_group : Subsingleton (CoxeterMatrix.A 0).Group :=
  ⟨fun a b ↦ by
    have h : ∀ w : (CoxeterMatrix.A 0).Group, w = 1 := fun w ↦
      (CoxeterMatrix.A 0).toCoxeterSystem.simple_induction_left (p := fun w ↦ w = 1) w rfl
        fun _ i _ ↦ i.elim0
    rw [h a, h b]⟩

end ComplementaryLemmas.StandardFiltration
