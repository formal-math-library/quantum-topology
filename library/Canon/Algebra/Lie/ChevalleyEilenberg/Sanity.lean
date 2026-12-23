import Canon.Algebra.Lie.ChevalleyEilenberg
import Mathlib.Algebra.Lie.Cochain
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Order

noncomputable section

open scoped TensorProduct

/-- If `α` is empty, every permutation of `α ⊕ β` is a block permutation. -/
theorem Equiv.Perm.modSumCongr_subsingleton (α β : Type*) [IsEmpty α] :
    Subsingleton (Equiv.Perm.ModSumCongr α β) := by
  have hsurj : ∀ σ : Equiv.Perm (α ⊕ β), σ ∈ (Equiv.Perm.sumCongrHom α β).range := fun σ =>
    ⟨(1, (Equiv.emptySum α β).permCongr σ), Equiv.ext fun x => by
      rcases x with i | j
      · exact isEmptyElim i
      · rcases h : σ (Sum.inr j) with k | k
        · exact isEmptyElim k
        · simp [Equiv.permCongr_apply, h]⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective b
  exact QuotientGroup.eq.mpr (hsurj _)

/-- The shuffle product with an empty first block is the plain tensor product. -/
theorem AlternatingMap.domCoprod_apply_of_isEmpty {ιa ιb : Type*} [Fintype ιa] [Fintype ιb]
    [DecidableEq ιa] [DecidableEq ιb] [IsEmpty ιa] {R Mᵢ N₁ N₂ : Type*} [CommRing R]
    [AddCommGroup Mᵢ] [Module R Mᵢ] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
    [Module R N₂] (a : Mᵢ [⋀^ιa]→ₗ[R] N₁) (b : Mᵢ [⋀^ιb]→ₗ[R] N₂) (v : ιa ⊕ ιb → Mᵢ) :
    a.domCoprod b v = a (fun i => v (Sum.inl i)) ⊗ₜ b (fun i => v (Sum.inr i)) := by
  have := Equiv.Perm.modSumCongr_subsingleton ιa ιb
  rw [AlternatingMap.domCoprod_apply]
  refine Eq.trans (congrArg (fun F : MultilinearMap R (fun _ : ιa ⊕ ιb => Mᵢ) (N₁ ⊗[R] N₂) => F v)
    (Finset.sum_eq_single (Quotient.mk'' 1 : Equiv.Perm.ModSumCongr ιa ιb)
      (fun b _ hb => absurd (Subsingleton.elim b _) hb) (fun h => absurd (by simp) h))) ?_
  rw [AlternatingMap.domCoprod.summand_mk'']
  simp

namespace LieModule.Cohomology

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- The cup product of two `0`-cochains is the product in `A`, in this order (`A` noncommutative).
Catalogue: rt-def-chevalley-eilenberg-complex. -/
theorem cup_zero_zero {A : Type*} [Ring A] [Algebra R A] (a b : L [⋀^Fin 0]→ₗ[R] A)
    (v : Fin (0 + 0) → L) : cup R L a b v = a ![] * b ![] := by
  rw [cup, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply_of_isEmpty, LinearMap.mul'_apply]
  exact congrArg₂ (· * ·) (congrArg a (Subsingleton.elim _ _)) (congrArg b (Subsingleton.elim _ _))

/-- The cup product of two `1`-cochains: `(a ∪ b)(x, y) = a(x) b(y) - a(y) b(x)`, the first degree
in which the shuffle signs are visible.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
theorem cup_one_one {A : Type*} [Ring A] [Algebra R A] (a b : L [⋀^Fin 1]→ₗ[R] A) (x y : L) :
    cup R L a b ![x, y] = a ![x] * b ![y] - a ![y] * b ![x] := by
  have hperm : ∀ σ : Equiv.Perm (Fin 1 ⊕ Fin 1),
      σ = 1 ∨ σ = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by decide
  have hne : (Quotient.mk'' 1 : Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)) ≠
      Quotient.mk'' (Equiv.swap (Sum.inl 0) (Sum.inr 0)) := by
    intro h
    obtain ⟨⟨σ, τ⟩, hστ⟩ := QuotientGroup.eq.mp h
    have := congrArg (fun e : Equiv.Perm (Fin 1 ⊕ Fin 1) => e (Sum.inl 0)) hστ
    simp at this
  have hsum : ∑ σ, AlternatingMap.domCoprod.summand a b σ =
      AlternatingMap.domCoprod.summand a b (Quotient.mk'' 1) +
        AlternatingMap.domCoprod.summand a b
          (Quotient.mk'' (Equiv.swap (Sum.inl 0) (Sum.inr 0))) :=
    Finset.sum_eq_add _ _ hne (fun q _ hq => by
      induction q using Quotient.inductionOn' with
      | h σ => rcases hperm σ with rfl | rfl <;> simp at hq)
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)
  rw [cup, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, hsum]
  have h : ∀ (f : Fin 1 → Fin 1 ⊕ Fin 1) (z : Fin 2), finSumFinEquiv (f 0) = z →
      (fun i => ![x, y] (finSumFinEquiv (f i))) = ![![x, y] z] :=
    fun f z hz => funext fun i => by rw [Subsingleton.elim i 0, hz]; rfl
  simp [AlternatingMap.domCoprod.summand_mk'']
  rw [h _ 0 rfl, h _ 1 rfl, h (fun i => Equiv.swap _ _ (Sum.inl i)) 1 rfl,
    h (fun i => Equiv.swap _ _ (Sum.inr i)) 0 rfl, ← sub_eq_add_neg]
  rfl

/-- For a discrete Lie algebra every cochain is continuous.
Catalogue: rt-def-chevalley-eilenberg-cochain-complex-lie-algebra. -/
theorem continuousCochains_eq_top [TopologicalSpace L] [DiscreteTopology L] (n : ℕ) :
    continuousCochains R L M n = ⊤ :=
  eq_top_iff.2 fun c _ => show IsLocallyConstant c from IsLocallyConstant.of_discrete c

/-- For an indiscrete Lie algebra the only continuous `1`-cochain is `0`.
Catalogue: rt-def-chevalley-eilenberg-cochain-complex-lie-algebra. -/
theorem eq_zero_of_mem_continuousCochains_of_indiscrete [TopologicalSpace L]
    [IndiscreteTopology L] (c : L [⋀^Fin 1]→ₗ[R] M) (hc : c ∈ continuousCochains R L M 1) :
    c = 0 := by
  have hc' : IsLocallyConstant fun x : L => c fun _ => x :=
    IsLocallyConstant.comp_continuous (show IsLocallyConstant c from hc)
      (continuous_pi fun _ => continuous_id)
  have hU := ((IndiscreteTopology.isOpen_iff _).1 (hc' {c fun _ => 0})).resolve_left
    (Set.nonempty_iff_ne_empty.1 ⟨0, rfl⟩)
  ext v
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [AlternatingMap.zero_apply, hv,
    show c (fun _ => v 0) = c fun _ => 0 from (hU ▸ Set.mem_univ (v 0) :)]
  exact c.map_coord_zero 0 rfl

section Residue

attribute [local instance 100] LieRing.ofAssociativeRing

open LaurentSeries

/-- Coefficients of a product of Laurent series vanish below the sum of the bounds. -/
theorem _root_.LaurentSeries.coeff_mul_eq_zero_of_lt_add {K : Type*} [Field K] {f g : K⸨X⸩}
    {D E n : ℤ} (hf : ∀ m < D, f.coeff m = 0) (hg : ∀ m < E, g.coeff m = 0) (hn : n < D + E) :
    (f * g).coeff n = 0 := by
  refine coeff_zero_of_lt_valuation K ?_ hn
  rw [map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' ((valuation_le_iff_coeff_lt_eq_zero K).2 hf)
    ((valuation_le_iff_coeff_lt_eq_zero K).2 hg)

/-- `Res(f dg) = 0` when the bounds below which `f` and `g` vanish have positive sum. -/
theorem _root_.LaurentSeries.coeff_mul_derivative_neg_one {K : Type*} [Field K] {f g : K⸨X⸩}
    {D E : ℤ} (hf : ∀ m < D, f.coeff m = 0) (hg : ∀ m < E, g.coeff m = 0) (h : 0 < D + E) :
    (f * derivative K g).coeff (-1) = 0 :=
  LaurentSeries.coeff_mul_eq_zero_of_lt_add (E := E - 1) hf
    (fun m hm => by
      rw [derivative_apply, hasseDeriv_coeff, hg _ (by push_cast; omega), smul_zero])
    (by omega)

/-- `ℚ((t))` as an abelian Lie algebra, with its coefficientwise `ℚ`-module structure. -/
@[instance_reducible]
def laurentSeriesLieAlgebra : LieAlgebra ℚ ℚ⸨X⸩ where
  __ := (HahnSeries.instModule : Module ℚ ℚ⸨X⸩)
  lie_smul r x y := by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

attribute [local instance] laurentSeriesLieAlgebra

/-- A residue-type `2`-cochain is continuous: `c(x, y) = Res(x dy) - Res(y dx)` on `ℚ((t))`
(`t`-adic topology, `ℚ` discrete), although `c(tᴺ, t⁻ᴺ) = -2N ≠ 0` for every `N ≥ 1`, so no
single open subspace kills `c` as soon as one argument lies in it.
Catalogue: rt-def-chevalley-eilenberg-cochain-complex-lie-algebra. -/
theorem exists_residue_mem_continuousCochains :
    ∃ c ∈ continuousCochains ℚ ℚ⸨X⸩ ℚ 2, ∀ N : ℕ,
      c ![HahnSeries.single (N : ℤ) 1, HahnSeries.single (-N : ℤ) 1] = -2 * N := by
  let c : ℚ⸨X⸩ [⋀^Fin 2]→ₗ[ℚ] ℚ :=
    { toFun := fun v => (v 0 * derivative ℚ (v 1)).coeff (-1) -
        (v 1 * derivative ℚ (v 0)).coeff (-1)
      map_update_add' := fun v i x y => by
        fin_cases i <;> simp [mul_add, add_mul] <;> ring
      map_update_smul' := fun v i r x => by
        fin_cases i <;> simp [smul_mul_assoc, mul_smul_comm] <;> ring
      map_eq_zero_of_eq' := fun v i j h hij => by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hc : ∀ v, c v = (v 0 * derivative ℚ (v 1)).coeff (-1) -
      (v 1 * derivative ℚ (v 0)).coeff (-1) := fun _ => rfl
  refine ⟨c, ?_, fun N => ?_⟩
  · show IsLocallyConstant c
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    set N : ℤ := 1 + |(v 0).order| + |(v 1).order| with hN
    have hN0 := neg_abs_le (v 0).order
    have hN1 := neg_abs_le (v 1).order
    have habs0 := abs_nonneg (v 0).order
    have habs1 := abs_nonneg (v 1).order
    set S : Set ℚ⸨X⸩ := {a | ∀ m < N, a.coeff m = 0}
    have hS : S ∈ nhds (0 : ℚ⸨X⸩) := by
      refine Filter.mem_of_superset (IsOpen.mem_nhds ((Valued.isOpen_integer _).preimage
        (continuous_const_mul (HahnSeries.single (-N) (1 : ℚ)))) (by simp)) ?_
      intro a ha m hm
      have ha' : Valued.v (HahnSeries.single (-N) (1 : ℚ) * a) ≤ WithZero.exp (-(0 : ℤ)) := by
        rw [neg_zero, WithZero.exp_zero]
        exact (Valuation.mem_integer_iff _ _).1 ha
      have := (valuation_le_iff_coeff_lt_eq_zero ℚ).1 ha' (m + -N) (by omega)
      rwa [HahnSeries.coeff_single_mul_add, one_mul] at this
    have hev : ∀ i, ∀ᶠ w in nhds v, w i - v i ∈ S := fun i => by
      have ht : Filter.Tendsto (fun w : Fin 2 → ℚ⸨X⸩ => w i - v i) (nhds v) (nhds 0) :=
        ((continuous_apply i).sub continuous_const).tendsto' v 0 (sub_self _)
      exact ht.eventually hS
    filter_upwards [hev 0, hev 1] with w hw0 hw1
    have e0 : w 0 = v 0 + (w 0 - v 0) := (add_sub_cancel _ _).symm
    have e1 : w 1 = v 1 + (w 1 - v 1) := (add_sub_cancel _ _).symm
    have o0 : ∀ m < (v 0).order, (v 0).coeff m = 0 := fun _ hm =>
      HahnSeries.coeff_eq_zero_of_lt_order hm
    have o1 : ∀ m < (v 1).order, (v 1).coeff m = 0 := fun _ hm =>
      HahnSeries.coeff_eq_zero_of_lt_order hm
    refine (hc w).trans (Eq.trans ?_ (hc v).symm)
    rw [e0, e1]
    simp only [map_add, mul_add, add_mul, HahnSeries.coeff_add,
      LaurentSeries.coeff_mul_derivative_neg_one o0 hw1 (by linarith),
      LaurentSeries.coeff_mul_derivative_neg_one o1 hw0 (by linarith),
      LaurentSeries.coeff_mul_derivative_neg_one hw0 o1 (by linarith),
      LaurentSeries.coeff_mul_derivative_neg_one hw1 o0 (by linarith),
      LaurentSeries.coeff_mul_derivative_neg_one hw0 hw1 (by linarith),
      LaurentSeries.coeff_mul_derivative_neg_one hw1 hw0 (by linarith), add_zero]
  · refine (hc _).trans ?_
    simp [HahnSeries.single_mul_single, HahnSeries.coeff_single]
    rw [if_pos (by ring), if_pos (by ring)]
    ring

end Residue

/-- Below the truncation degree the `N`-step stage is the full cochain space.
Catalogue: rt-def-n-step-cohomological-chevalley-complex. -/
theorem eq_zero_of_mk_truncation_eq_zero {N k : ℕ} (hk : k ≤ N) (x : L [⋀^Fin k]→ₗ[R] M)
    (hx : Submodule.Quotient.mk (p := truncation R L M N k) x = 0) : x = 0 := by
  rw [Submodule.Quotient.mk_eq_zero] at hx
  simpa [truncation, not_lt.mpr hk] using hx

/-- Above the truncation degree the `N`-step stage is zero.
Catalogue: rt-def-n-step-cohomological-chevalley-complex. -/
theorem eq_zero_of_lt_truncation {N k : ℕ} (hk : N < k)
    (x : (L [⋀^Fin k]→ₗ[R] M) ⧸ truncation R L M N k) : x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero]
  simp [truncation, hk]

/-- On `1`-cochains, `(Tc)(x) = D(c(x)) + c(τx)`.
Catalogue: rt-con-superderivation-t-c. -/
theorem cochainDerivation_one (τ : L →ₗ[R] L) (D : M →ₗ[R] M) (c : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    cochainDerivation R L M τ D 1 c ![x] = D (c ![x]) + c ![τ x] := by
  simp [cochainDerivation, AlternatingMap.alternatizeUncurryFin_apply]

variable [LieRingModule L M] [LieModule R L M]

/-- In degree `0`, `d m = (x ↦ x·m)`: `H⁰` is the invariants.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
theorem differential_zero_apply (c : L [⋀^Fin 0]→ₗ[R] M) (x : L) :
    alternatingDifferential R L M 0 c ![x] = ⁅x, c ![]⁆ := by
  simp [alternatingDifferential, AlternatingMap.alternatizeUncurryFin_apply]

/-- On `1`-cochains `d` is Mathlib's `d₁₂`: `(df)(x, y) = x·f(y) - y·f(x) - f⁅x, y⁆`.
Catalogue: rt-def-chevalley-eilenberg-complex. -/
theorem differential_one_ofSubsingleton (f : L →ₗ[R] M) (x y : L) :
    alternatingDifferential R L M 1 (AlternatingMap.ofSubsingleton R L M (0 : Fin 1) f) ![x, y] =
      d₁₂ R L M f x y := by
  have h0 : (finSumFinEquiv (Sum.inr 0 : Fin 0 ⊕ Fin 2) : Fin 2) = 0 := rfl
  have h1 : (finSumFinEquiv (Sum.inr 1 : Fin 0 ⊕ Fin 2) : Fin 2) = 1 := rfl
  have h2 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by ext i; fin_cases i; rfl
  have key :
      alternatingDifferential R L M 1 (AlternatingMap.ofSubsingleton R L M (0 : Fin 1) f) ![x, y] =
        ⁅x, f y⁆ + -⁅y, f x⁆ + -f ⁅x, y⁆ := by
    simp [-finSumFinEquiv_apply_right, -AlternatingMap.domCoprod_apply, alternatingDifferential,
      AlternatingMap.alternatizeUncurryFin_apply, AlternatingMap.domCoprod_apply_of_isEmpty,
      bracketAlt, Fin.sum_univ_two, h0, h1, h2]
  rw [key, d₁₂_apply_apply]
  abel

/-- With trivial coefficients `d : C⁰ → C¹` vanishes (`H⁰(𝔫, R) = R`).
Catalogue: rt-def-cohomological-chevalley-complex-lie-algebra-cohomology-nilra. -/
theorem differential_trivialCochain_zero (c : trivialCochain R L 0) :
    alternatingDifferential R L _ 0 c = 0 := by
  ext v
  simp [alternatingDifferential, AlternatingMap.alternatizeUncurryFin_apply, trivial_lie_zero]

/-- With trivial coefficients `(dc)(x, y) = -c(⁅x, y⁆)` on `1`-cochains.
Catalogue: rt-def-cohomological-chevalley-complex-lie-algebra-cohomology-nilra. -/
theorem differential_trivialCochain_one (c : trivialCochain R L 1) (x y : L) :
    alternatingDifferential R L _ 1 c ![x, y] = -c ![⁅x, y⁆] := by
  obtain ⟨f, rfl⟩ := (AlternatingMap.ofSubsingleton R L _ (0 : Fin 1)).surjective c
  rw [differential_one_ofSubsingleton, d₁₂_apply_apply_ofTrivial]
  rfl

/-- Below the top degree a class is a truncated cocycle iff its representative is a cocycle.
Catalogue: rt-def-n-step-cohomological-chevalley-complex. -/
theorem truncatedDifferential_mk_eq_zero_iff {N k : ℕ} (hk : k + 1 ≤ N)
    (c : L [⋀^Fin k]→ₗ[R] M) :
    truncatedDifferential R L M N k (Submodule.Quotient.mk c) = 0 ↔
      alternatingDifferential R L M k c = 0 := by
  rw [truncatedDifferential, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
  simp [truncation, not_lt.mpr hk]

end LieModule.Cohomology

namespace LieSubalgebra

attribute [local instance] UniversalEnvelopingAlgebra.instLieRingModuleDual
  UniversalEnvelopingAlgebra.instLieModuleDual

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- An element of `Coind^𝔤_𝔟 R` kills `ι(𝔟) ⊂ U(𝔤)` (`𝔟` acts trivially on `R`).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem restrictedCoinduced_apply_ι (B : LieSubalgebra R L) {ι : Type*} [DecidableEq ι]
    (V : ι → Submodule R (UniversalEnvelopingAlgebra R L)) (hV : DirectSum.IsInternal V)
    (φ : Module.Dual R _) (hφ : φ ∈ B.restrictedCoinduced V hV) (x : L) (hx : x ∈ B) :
    φ (UniversalEnvelopingAlgebra.ι R x) = 0 :=
  (Submodule.mem_dualAnnihilator φ).1 (Submodule.mem_inf.1 hφ).1 _
    (Submodule.subset_span ⟨x, hx, 1, (mul_one _).symm⟩)

/-- An element of `Coind^𝔤_𝔟 R` vanishes on all but finitely many summands `Vⱼ` (the restriction:
not every functional killing `𝔟·U(𝔤)` is in `Coind` once the decomposition is infinite).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem finite_setOf_notMem_dualAnnihilator_of_mem_restrictedCoinduced (B : LieSubalgebra R L)
    {ι : Type*} [DecidableEq ι] (V : ι → Submodule R (UniversalEnvelopingAlgebra R L))
    (hV : DirectSum.IsInternal V) (φ : Module.Dual R (UniversalEnvelopingAlgebra R L))
    (hφ : φ ∈ B.restrictedCoinduced V hV) :
    {j | φ ∉ (V j).dualAnnihilator}.Finite := by
  refine Submodule.iSup_induction _ (motive := fun ψ => {j | ψ ∉ (V j).dualAnnihilator}.Finite)
    (Submodule.mem_inf.1 hφ).2 (fun i ψ hψ => (Set.finite_singleton i).subset fun j hj => ?_)
    (by simp) (fun ψ χ hψ hχ => (hψ.union hχ).subset fun j hj => ?_)
  · by_contra hji
    exact hj ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hψ j) hji)
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hj (add_mem h.1 h.2)

/-- The single summand `⊤` is a direct-sum decomposition of `U(𝔤)`. -/
theorem isInternal_unique_top :
    DirectSum.IsInternal fun _ : Unit => (⊤ : Submodule R (UniversalEnvelopingAlgebra R L)) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_subsingleton _, iSup_const⟩

/-- Degenerate decomposition: with the single summand `U(𝔤)` the restriction is vacuous, and
`Coind^𝔤_𝔟 R` is all of `Hom_{U(𝔟)}(U(𝔤), R)`, the functionals killing `𝔟·U(𝔤)`.
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem restrictedCoinduced_unique_top (B : LieSubalgebra R L) :
    B.restrictedCoinduced (fun _ : Unit => ⊤) isInternal_unique_top =
      (Submodule.span R
        {w | ∃ x ∈ B, ∃ u, w = UniversalEnvelopingAlgebra.ι R x * u}).dualAnnihilator := by
  simp [restrictedCoinduced]

/-- Stability of `Coind^𝔤_𝔟 R` under `(y·φ)(u) = φ(u·ι y)` for a decomposition compatible with
right multiplication.
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem lie_mem_restrictedCoinduced (B : LieSubalgebra R L) {ι : Type*} [DecidableEq ι]
    (V : ι → Submodule R (UniversalEnvelopingAlgebra R L)) (hV : DirectSum.IsInternal V)
    (hcompat : ∀ (y : L) (i : ι), {j | ¬ ∀ u ∈ V j,
      u * UniversalEnvelopingAlgebra.ι R y ∈ ⨆ (k) (_ : k ≠ i), V k}.Finite)
    (y : L) (φ : Module.Dual R _) (hφ : φ ∈ B.restrictedCoinduced V hV) :
    ⁅y, φ⁆ ∈ B.restrictedCoinduced V hV :=
  (B.restrictedCoinducedLieSubmodule V hV hcompat).lie_mem hφ

end LieSubalgebra

namespace UniversalEnvelopingAlgebra

attribute [local instance] instLieRingModuleDual

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- The value of `y·φ` at `1` is `φ(ι y)`.
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem lie_dual_apply_one (y : L) (φ : Module.Dual R (UniversalEnvelopingAlgebra R L)) :
    ⁅y, φ⁆ 1 = φ (ι R y) := by
  change φ (1 * ι R y) = _
  rw [one_mul]

/-- Order of the factors: `(x·(y·φ))(1) = φ(ι x · ι y)` (a left action from right translation).
Catalogue: rt-con-restricted-coinduced-module-coind-l-g-l-b. -/
theorem lie_lie_dual_apply_one (x y : L) (φ : Module.Dual R (UniversalEnvelopingAlgebra R L)) :
    ⁅x, ⁅y, φ⁆⁆ 1 = φ (ι R x * ι R y) := by
  change φ (1 * ι R x * ι R y) = _
  rw [one_mul]

end UniversalEnvelopingAlgebra

namespace LieAlgebra.JetSpace

variable {R : Type*} [CommRing R] {C : Type*}

/-- The jet coordinates `y_{α,0}` and `y_{α,1}` are distinct: `M_{𝔤,C}` is functions on `U[[t]]`,
not on `U`.
Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g. -/
theorem coordinateRing_X_zero_ne_X_one [Nontrivial R] :
    (MvPolynomial.X ((), 0) : coordinateRing R Unit) ≠ MvPolynomial.X ((), 1) :=
  (MvPolynomial.X_injective (R := R)).ne (by simp)

/-- Degenerate case: for `C` empty (`U` trivial) `M_{𝔤,C}` is the ground ring.
Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g. -/
theorem nonempty_coordinateRing_algEquiv_of_isEmpty [IsEmpty C] :
    Nonempty (coordinateRing R C ≃ₐ[R] R) :=
  ⟨MvPolynomial.isEmptyAlgEquiv R (C × ℕ)⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Model value: `𝔤 = R` acting on `M_{𝔤,C}` by the infinitesimal translation `∂/∂y_{α,0}` of the
constant term of the `α`-th coordinate of `U[[t]]` is an `Action`, and it moves `y_{α,0}` by `1`.
Catalogue: rt-con-ring-m-g-c-functions-jet-space-u-t-action-l-g. -/
theorem exists_action_X_zero (α : C) :
    ∃ a : Action R C R, a.toLieHom 1 (MvPolynomial.X (α, 0)) = 1 := by
  refine ⟨⟨{ (LinearMap.id : R →ₗ[R] R).smulRight (MvPolynomial.pderiv (α, 0)) with
    map_lie' := fun {r s} => ?_ }⟩, ?_⟩
  · simp [Ring.lie_def, mul_comm]
  · change ((1 : R) • MvPolynomial.pderiv (α, 0) : Derivation R _ _) (MvPolynomial.X (α, 0)) = 1
    rw [one_smul, MvPolynomial.pderiv_X_self]

/-- `T(y_{α,m}) = (m+1) · y_{α,m+1}`, the source's `T(a*_{α,n}) = -(n-1) a*_{α,n-1}` with
`a*_{α,n} = y_{α,-n}`, `n = -m ≤ 0`.
Catalogue: rt-con-superderivation-t-c. -/
theorem translation_X (α : C) (m : ℕ) :
    translation R C (MvPolynomial.X (α, m)) = ((m : R) + 1) • MvPolynomial.X (α, m + 1) := by
  rw [translation, MvPolynomial.mkDerivation_X]

/-- `T(y_{α,0}) = y_{α,1}`: the source's `T(a*_{α,0}) = a*_{α,-1}` (not `0`: `a*_{α,-1}` exists).
Catalogue: rt-con-superderivation-t-c. -/
theorem translation_X_zero (α : C) :
    translation R C (MvPolynomial.X (α, 0)) = MvPolynomial.X (α, 1) := by
  rw [translation_X, Nat.cast_zero, zero_add, one_smul]

/-- `T` acts on `L₊𝔤` by `∂_t`: `T(t ⊗ x) = 1 ⊗ x`, so `(Tc)(t ⊗ x) = T(c(t ⊗ x)) + c(1 ⊗ x)`.
Catalogue: rt-con-superderivation-t-c. -/
theorem superderivation_one_X {g : Type*} [LieRing g] [LieAlgebra R g]
    (c : (PowerSeries R ⊗[R] g) [⋀^Fin 1]→ₗ[R] coordinateRing R C) (x : g) :
    superderivation R C g 1 c ![PowerSeries.X ⊗ₜ x] =
      translation R C (c ![PowerSeries.X ⊗ₜ x]) + c ![1 ⊗ₜ x] := by
  rw [superderivation, LieModule.Cohomology.cochainDerivation_one]
  simp

/-- On `ψ*`: `(Tc)(t^{m+1} ⊗ x) = T(c(t^{m+1} ⊗ x)) + (m+1) c(t^m ⊗ x)`. For `c = ψ*_{a,n}`
(dual to `J^a ⊗ t^{-n}`, `n ≤ 0`, constant values) this is `T ψ*_{a,n} = -(n-1) ψ*_{a,n-1}`.
Catalogue: rt-con-superderivation-t-c. -/
theorem superderivation_one_X_pow_succ {g : Type*} [LieRing g] [LieAlgebra R g]
    (c : (PowerSeries R ⊗[R] g) [⋀^Fin 1]→ₗ[R] coordinateRing R C) (x : g) (m : ℕ) :
    superderivation R C g 1 c ![(PowerSeries.X ^ (m + 1)) ⊗ₜ x] =
      translation R C (c ![(PowerSeries.X ^ (m + 1)) ⊗ₜ x]) +
        ((m : R) + 1) • c ![(PowerSeries.X ^ m) ⊗ₜ x] := by
  have hd : PowerSeries.derivative R (PowerSeries.X ^ (m + 1) : PowerSeries R) =
      ((m : R) + 1) • PowerSeries.X ^ m := by
    rw [PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel,
      Algebra.smul_def]
    simp
  have hc := c.map_update_smul ![(PowerSeries.X ^ m) ⊗ₜ[R] x] 0 ((m : R) + 1)
    ((PowerSeries.X ^ m) ⊗ₜ[R] x)
  simp only [Matrix.vecCons, Fin.update_cons_zero] at hc
  rw [superderivation, LieModule.Cohomology.cochainDerivation_one, LinearMap.rTensor_tmul]
  simp only [Derivation.coeFn_coe]
  rw [hd, ← TensorProduct.smul_tmul']
  exact congrArg (translation R C (c ![(PowerSeries.X ^ (m + 1)) ⊗ₜ x]) + ·) hc

/-- Degenerate case: `∂_t` kills the constants `1 ⊗ x`, so `(Tc)(1 ⊗ x) = T(c(1 ⊗ x))`: no
`ψ*_{a,n}` with `n ≤ 0` is sent onto `ψ*_{a,0}` (that would need `n = 1`).
Catalogue: rt-con-superderivation-t-c. -/
theorem superderivation_one_one {g : Type*} [LieRing g] [LieAlgebra R g]
    (c : (PowerSeries R ⊗[R] g) [⋀^Fin 1]→ₗ[R] coordinateRing R C) (x : g) :
    superderivation R C g 1 c ![1 ⊗ₜ x] = translation R C (c ![1 ⊗ₜ x]) := by
  rw [superderivation, LieModule.Cohomology.cochainDerivation_one]
  simp only [LinearMap.rTensor_tmul, Derivation.coeFn_coe, PowerSeries.derivative_one,
    TensorProduct.zero_tmul]
  rw [c.map_coord_zero (m := ![0]) (0 : Fin 1) rfl, add_zero]

end LieAlgebra.JetSpace

