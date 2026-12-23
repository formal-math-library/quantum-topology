/-
Examples for the tests of the link Floer complex.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct.Sanity
import Canon.Grid.Complex
import Canon.Grid.Filtered
import Canon.Grid.Homology
import Canon.Grid.TensorV
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.CapModel
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.DoubleCap
import Canon.Lemmas.HeegaardFloer.GradingTransport
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.SphereComplex
import Canon.Lemmas.HeegaardFloer.SquareModel
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.HeegaardFloer.TorusMultiplicity
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Lemmas.HeegaardFloer.VietaCap
import Canon.Lemmas.HeegaardFloer.VietaDiagonal
import Canon.Lemmas.HeegaardFloer.VietaModel
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation
import Mathlib.Tactic
import Mathlib.Topology.Separation.Lemmas

/-!
# Examples for the tests of the link Floer complex

The curves, generators and classes of disks of the examples, with the facts about them from which
the tests are proved: common points of the tori, angles at the corners, Maslov indices and
multiplicities of single classes, and the general facts about differentials and gradings.
-/

namespace HeegaardFloer

namespace LinkComplexSanity

open scoped Manifold ContDiff

/-! ### Maslov pieces and Alexander levels of a free module -/

section Algebra

variable {G : Type*} {l : ℕ} (M : G → ℤ) {ι : Type*} [DecidableEq ι] (comp : Fin l → ι)
  (A : G → ι → ℚ)

/-- In the field with two elements a non-zero element is one. -/
theorem eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert h; revert a; decide

/-- An element of the free module is the sum of its monomials `U^m · x`. -/
theorem eq_sum_monomials (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    c = ∑ x ∈ c.support, ∑ m ∈ (c x).support,
      Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (c x)]
  rw [← Finsupp.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.singleAddHom_apply, eq_one_of_ne_zero _ (MvPolynomial.mem_support_iff.mp hm)]

/-- The monomials of `U^m · x`: it has the single monomial `m` at the generator `x`. -/
theorem mem_support_single_monomial {x x' : G} {m m' : Fin l →₀ ℕ}
    (h : m' ∈ ((Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) :
      G →₀ MvPolynomial (Fin l) (ZMod 2)) x').support) : x' = x ∧ m' = m := by
  classical
  by_cases hx : x = x'
  · subst hx
    rw [Finsupp.single_eq_same] at h
    exact ⟨rfl, Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hx)] at h
    simp at h

/-- An element lies in the Maslov piece of grading `e` exactly when each of its monomials
`U^m · x` has `M(x) - 2 (m_1 + ⋯ + m_l) = e`. -/
theorem mem_maslovPiece_iff (e : ℤ) (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    c ∈ maslovPiece M e ↔
      ∀ x, ∀ m ∈ (c x).support, M x - 2 * ∑ i, (m i : ℤ) = e := by
  classical
  constructor
  · intro h
    refine AddSubgroup.closure_induction (p := fun c _ => ∀ x, ∀ m ∈ (c x).support,
      M x - 2 * ∑ i, (m i : ℤ) = e) ?_ ?_ ?_ ?_ h
    · rintro c ⟨x, m, hxm, rfl⟩ x' m' hm'
      obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
      exact hxm
    · intro x m hm
      simp at hm
    · intro c c' _ _ hc hc' x m hm
      rw [Finsupp.add_apply] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hc x m h
      · exact hc' x m h
    · intro c _ hc x m hm
      rw [Finsupp.neg_apply, MvPolynomial.support_neg] at hm
      exact hc x m hm
  · intro h
    rw [eq_sum_monomials c]
    refine AddSubgroup.sum_mem _ fun x _ => AddSubgroup.sum_mem _ fun m hm => ?_
    exact AddSubgroup.subset_closure ⟨x, m, h x m hm, rfl⟩

/-- An element lies in the level `s` of the Alexander filtration exactly when each of its
monomials `U^m · x` has, for every component `j`, the number `A_j(x)` minus the sum of the
exponents of the variables of `j` at most `s_j`. -/
theorem mem_alexanderLevel_iff (s : ι → ℚ) (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    c ∈ alexanderLevel comp A s ↔
      ∀ x, ∀ m ∈ (c x).support, ∀ j,
        A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j := by
  classical
  constructor
  · intro h
    refine Submodule.span_induction (p := fun c _ => ∀ x, ∀ m ∈ (c x).support, ∀ j,
      A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j) ?_ ?_ ?_ ?_ h
    · rintro c ⟨x, m, hxm, rfl⟩ x' m' hm'
      obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
      exact hxm
    · intro x m hm
      simp at hm
    · intro c c' _ _ hc hc' x m hm
      rw [Finsupp.add_apply] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hc x m h
      · exact hc' x m h
    · intro p c _ hc x m hm j
      rw [Finsupp.smul_apply, smul_eq_mul] at hm
      obtain ⟨m₁, -, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p (c x) hm)
      have := hc x m₂ hm₂ j
      have h0 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m₁ i : ℚ) :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
      linarith
  · intro h
    rw [eq_sum_monomials c]
    refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun m hm => ?_
    exact Submodule.subset_span ⟨x, m, h x m hm, rfl⟩

/-- The element `U^m · x` lies in the level `s` exactly when, for every component `j`, the
number `A_j(x)` minus the sum of the exponents of the variables of `j` is at most `s_j`. -/
theorem single_monomial_mem_alexanderLevel_iff (s : ι → ℚ) (x : G) (m : Fin l →₀ ℕ) :
    (Finsupp.single x (MvPolynomial.monomial m 1) : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈
      alexanderLevel comp A s ↔
        ∀ j, A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ s j := by
  classical
  rw [mem_alexanderLevel_iff]
  constructor
  · intro h
    refine h x m ?_
    rw [Finsupp.single_eq_same, MvPolynomial.support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self m
  · intro h x' m' hm'
    obtain ⟨rfl, rfl⟩ := mem_support_single_monomial hm'
    exact h

/-- The sum of the exponents of the monomial `U_i` over the variables of a component `j` is
one when `U_i` belongs to `j` and zero otherwise. -/
theorem sum_filter_single (i : Fin l) (j : ι) :
    ∑ k ∈ Finset.univ.filter (fun k => comp k = j), ((Finsupp.single i 1 : Fin l →₀ ℕ) k : ℚ) =
      if comp i = j then 1 else 0 := by
  classical
  rw [Finset.sum_filter, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Finsupp.single_eq_of_ne hk]
  · simp

/-- The variable `U_i` lowers the level of its component in the Alexander filtration by one and
keeps the other levels. -/
theorem X_smul_mem_alexanderLevel (i : Fin l) (s : ι → ℚ)
    (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) (h : c ∈ alexanderLevel comp A s) :
    (MvPolynomial.X i : MvPolynomial (Fin l) (ZMod 2)) • c ∈
      alexanderLevel comp A (s - Pi.single (comp i) 1) := by
  classical
  rw [mem_alexanderLevel_iff] at h ⊢
  intro x m hm j
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at hm
  obtain ⟨m', hm', rfl⟩ := Finset.mem_map.mp hm
  have := h x m' hm' j
  simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Pi.sub_apply,
    Finset.sum_add_distrib, sum_filter_single]
  by_cases hj : comp i = j
  · subst hj
    rw [if_pos rfl, Pi.single_eq_same]
    linarith
  · rw [if_neg hj, Pi.single_eq_of_ne (Ne.symm hj)]
    linarith

/-- The levels of the Alexander filtration increase with `s`. -/
theorem alexanderLevel_mono {s t : ι → ℚ} (h : s ≤ t) :
    (alexanderLevel comp A s : Submodule _ (G →₀ MvPolynomial (Fin l) (ZMod 2))) ≤
      alexanderLevel comp A t := by
  intro c hc
  rw [mem_alexanderLevel_iff] at hc ⊢
  exact fun x m hm j => (hc x m hm j).trans (h j)

/-- The filtration is exhaustive when there are finitely many generators: all levels above some
level are the whole module. -/
theorem exists_alexanderLevel_eq_top [Finite G] :
    ∃ s₀ : ι → ℚ, ∀ s, s₀ ≤ s →
      (alexanderLevel comp A s : Submodule _ (G →₀ MvPolynomial (Fin l) (ZMod 2))) = ⊤ := by
  classical
  cases nonempty_fintype G
  refine ⟨fun j => ∑ x, |A x j|, fun s hs => ?_⟩
  rw [eq_top_iff]
  intro c _
  rw [mem_alexanderLevel_iff]
  intro x m _ j
  have h1 : A x j ≤ ∑ x, |A x j| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |A x j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
  have h2 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) :=
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have := hs j
  linarith

/-- With one pair of basepoints on every component, the difference of the Alexander gradings of
the component `i` is `n_{z_i} - n_{w_i}`. -/
theorem alexanderDifference_id (nw nz : Fin l → ℤ) (i : Fin l) :
    alexanderDifference id nw nz i = nz i - nw i := by
  simp [alexanderDifference, Finset.filter_eq']

/-- For a knot, where all pairs of basepoints lie on the one component, the difference of the
Alexander gradings is `∑ᵢ n_{z_i} - ∑ᵢ n_{w_i}`. -/
theorem alexanderDifference_knot (nw nz : Fin l → ℤ) :
    alexanderDifference (fun _ => (0 : Fin 1)) nw nz 0 = ∑ i, (nz i : ℚ) - ∑ i, (nw i : ℚ) := by
  simp [alexanderDifference, Finset.sum_sub_distrib]

/-- For a knot with `l` pairs of basepoints, the symmetric grading is `-s - (l - 1)`: the
centre of symmetry of the exponents of `Δ_K(T) · (1 - T⁻¹)^(l - 1)`. -/
theorem alexanderReflection_knot (s : Fin 1 → ℚ) :
    alexanderReflection (fun _ : Fin l => (0 : Fin 1)) s 0 = -s 0 - (l - 1) := by
  simp [alexanderReflection]

end Algebra

/-! ### Homology in one bidegree -/

section BigradedHomology

/-- The differential of the complex with two generators `0` and `1` that sends the generator `1`
to the generator `0` and the generator `0` to zero. -/
noncomputable def twoStep : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  (Finsupp.lsingle (0 : Fin 2)).comp (Finsupp.lapply (1 : Fin 2))

/-- The map on the same generators that sends the generator `0` to the generator `1`. -/
noncomputable def twoStepUp : (Fin 2 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 2 →₀ ZMod 2) :=
  (Finsupp.lsingle (1 : Fin 2)).comp (Finsupp.lapply (0 : Fin 2))

/-- The homology vanishes in a bidegree in which there is no generator. -/
theorem subsingleton_bigradedHomology {G : Type*} {l : ℕ}
    (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) (A : G → Fin l → ℚ) (e : ℤ)
    (s : Fin l → ℚ) (h : ∀ x, ¬ (M x = e ∧ A x = s)) :
    Subsingleton (bigradedHomology δ M A e s) := by
  have h1 : bigradedPiece M A e s = ⊥ := by
    unfold bigradedPiece
    have : {x | M x = e ∧ A x = s} = (∅ : Set G) := Set.eq_empty_of_forall_notMem h
    rw [this, Finsupp.supported_empty]
  have h2 : Subsingleton ↥(bigradedPiece M A e s ⊓ LinearMap.ker δ) := by
    rw [h1, bot_inf_eq]
    infer_instance
  unfold bigradedHomology
  infer_instance

/-- In grading `1` the homology of the same complex vanishes too: the generator of grading `1`
is not a cycle. -/
theorem subsingleton_bigradedHomology_twoStep_one :
    Subsingleton (bigradedHomology twoStep (fun x : Fin 2 => (x : ℤ))
      (0 : Fin 2 → Fin 0 → ℚ) 1 0) := by
  have h : (bigradedPiece (fun x : Fin 2 => (x : ℤ)) (0 : Fin 2 → Fin 0 → ℚ) 1 0 ⊓
      LinearMap.ker twoStep : Submodule (ZMod 2) (Fin 2 →₀ ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    obtain ⟨hc1, hc2⟩ := Submodule.mem_inf.mp hc
    have hsupp := (Finsupp.mem_supported _ _).mp hc1
    have h0 : c 0 = 0 := by
      by_contra hne
      have := hsupp (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
      simp at this
    have h1 : c 1 = 0 := by
      have := DFunLike.congr_fun (LinearMap.mem_ker.mp hc2) 0
      simpa [twoStep] using this
    rw [Submodule.mem_bot]
    ext x
    fin_cases x
    · simpa using h0
    · simpa using h1
  have h2 : Subsingleton ↥(bigradedPiece (fun x : Fin 2 => (x : ℤ)) (0 : Fin 2 → Fin 0 → ℚ) 1 0 ⊓
      LinearMap.ker twoStep) := by
    rw [h]
    infer_instance
  unfold bigradedHomology
  infer_instance

/-- With the zero differential, the homology in a bidegree with exactly one generator has
dimension one. -/
theorem finrank_bigradedHomology_zero_of_unique {G : Type*} {l : ℕ} (M : G → ℤ)
    (A : G → Fin l → ℚ) (e : ℤ) (s : Fin l → ℚ) (x₀ : G)
    (h : ∀ x, (M x = e ∧ A x = s) ↔ x = x₀) :
    Module.finrank (ZMod 2)
      (bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s) = 1 := by
  have h1 : bigradedPiece M A e s ⊓
      LinearMap.ker (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) =
      Finsupp.supported (ZMod 2) (ZMod 2) {x₀} := by
    unfold bigradedPiece
    have : {x | M x = e ∧ A x = s} = ({x₀} : Set G) := Set.ext fun x => h x
    rw [this, LinearMap.ker_zero, inf_top_eq]
  have h2 : (((bigradedPiece M A (e + 1) s).map
      (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))).comap
      (bigradedPiece M A e s ⊓
        LinearMap.ker (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))).subtype :
      Submodule (ZMod 2) ↥(bigradedPiece M A e s ⊓
        LinearMap.ker (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)))) = ⊥ := by
    rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  have f : bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s ≃ₗ[ZMod 2]
      ZMod 2 :=
    (Submodule.quotEquivOfEqBot _ h2).trans ((LinearEquiv.ofEq _ _ h1).trans
      ((Finsupp.supportedEquivFinsupp ({x₀} : Set G)).trans
        (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) (⟨x₀, rfl⟩ : ↥({x₀} : Set G)))))
  rw [f.finrank_eq, Module.finrank_self]

/-- With the zero differential, the homology in an Alexander multi-grading carried by exactly
one generator has total dimension one. -/
theorem finsum_finrank_bigradedHomology_zero_of_unique {G : Type*} {l : ℕ} (M : G → ℤ)
    (A : G → Fin l → ℚ) (s : Fin l → ℚ) (x₀ : G) (h : ∀ x, A x = s ↔ x = x₀) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
      (bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s) = 1 := by
  rw [finsum_eq_single _ (M x₀)]
  · exact finrank_bigradedHomology_zero_of_unique M A (M x₀) s x₀ fun x =>
      ⟨fun hx => (h x).1 hx.2, fun hx => by subst hx; exact ⟨rfl, (h _).2 rfl⟩⟩
  · intro e he
    have := subsingleton_bigradedHomology (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) M A e s
      fun x hx => he (by rw [← hx.1, (h x).1 hx.2])
    exact Module.finrank_zero_of_subsingleton

/-- The homology in an Alexander multi-grading that no generator has is zero. -/
theorem finsum_finrank_bigradedHomology_of_forall_ne {G : Type*} {l : ℕ}
    (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (M : G → ℤ) (A : G → Fin l → ℚ)
    (s : Fin l → ℚ) (h : ∀ x, A x ≠ s) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology δ M A e s) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  have := subsingleton_bigradedHomology δ M A e s fun x hx => h x hx.2
  exact Module.finrank_zero_of_subsingleton

end BigradedHomology

/-! ### The differentials and the gradings -/

section Homogeneous

/-- A value of a sum of elements of a free module, each supported at its own generator: zero,
or the coefficient of that generator. -/
theorem finsum_single_apply {α R : Type*} [AddCommMonoid R] (f : α → R) (y : α) :
    (∑ᶠ x, Finsupp.single x (f x) : α →₀ R) y = 0 ∨
      (∑ᶠ x, Finsupp.single x (f x) : α →₀ R) y = f y := by
  classical
  by_cases hfin : (Function.support fun x => (Finsupp.single x (f x) : α →₀ R)).Finite
  · rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp),
      Finsupp.finsetSum_apply]
    by_cases hy : y ∈ hfin.toFinset
    · right
      rw [Finset.sum_eq_single y]
      · exact Finsupp.single_eq_same
      · exact fun x _ hx => Finsupp.single_eq_of_ne (Ne.symm hx)
      · exact fun h => absurd hy h
    · by_cases hfy : f y = 0
      · right
        rw [hfy]
        exact Finset.sum_eq_zero fun x hx => by
          by_cases hxy : x = y
          · rw [hxy, hfy, Finsupp.single_zero, Finsupp.zero_apply]
          · exact Finsupp.single_eq_of_ne (Ne.symm hxy)
      · exfalso
        apply hy
        rw [Set.Finite.mem_toFinset, Function.mem_support, Ne, Finsupp.single_eq_zero]
        exact hfy
  · left
    rw [finsum_of_infinite_support hfin, Finsupp.zero_apply]

/-- A coefficient of a sum of monomials, one for each exponent: zero, or the coefficient of the
monomial with that exponent. -/
theorem coeff_finsum_monomial {l : ℕ} (f : (Fin l →₀ ℕ) → ZMod 2) (m : Fin l →₀ ℕ) :
    MvPolynomial.coeff m (∑ᶠ k, MvPolynomial.monomial k (f k)) = 0 ∨
      MvPolynomial.coeff m (∑ᶠ k, MvPolynomial.monomial k (f k)) = f m := by
  classical
  by_cases hfin : (Function.support fun k =>
      (MvPolynomial.monomial k (f k) : MvPolynomial (Fin l) (ZMod 2))).Finite
  · rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp),
      MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ hfin.toFinset
    · right
      rw [Finset.sum_ite_eq' hfin.toFinset m, if_pos hm]
    · by_cases hfm : f m = 0
      · right
        rw [Finset.sum_ite_eq' hfin.toFinset m, if_neg hm, hfm]
      · exfalso
        apply hm
        rw [Set.Finite.mem_toFinset, Function.mem_support, Ne, MvPolynomial.monomial_eq_zero]
        exact hfm
  · left
    rw [finsum_of_infinite_support hfin, MvPolynomial.coeff_zero]

/-- A value of a finite sum of elements of a free module, each supported at its own generator:
the coefficient of that generator. -/
theorem finsum_single_apply_of_finite {α R : Type*} [Finite α] [AddCommMonoid R] (f : α → R)
    (y : α) : (∑ᶠ x, Finsupp.single x (f x) : α →₀ R) y = f y := by
  classical
  have := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · exact Finsupp.single_eq_same
  · exact fun x _ hx => Finsupp.single_eq_of_ne (Ne.symm hx)
  · exact fun h => absurd (Finset.mem_univ y) h

/-- A coefficient of a sum of monomials, one for each exponent, finitely many of them not
zero: the coefficient of the monomial with that exponent. -/
theorem coeff_finsum_monomial_of_finite {l : ℕ} (f : (Fin l →₀ ℕ) → ZMod 2)
    (hf : (Function.support f).Finite) (m : Fin l →₀ ℕ) :
    MvPolynomial.coeff m (∑ᶠ k, MvPolynomial.monomial k (f k)) = f m := by
  classical
  have hsub : (Function.support fun k =>
      (MvPolynomial.monomial k (f k) : MvPolynomial (Fin l) (ZMod 2))) ⊆ ↑hf.toFinset := by
    intro k hk
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hk (by simp [h0])
  rw [finsum_eq_sum_of_support_subset _ hsub, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' hf.toFinset m]
  by_cases hm : m ∈ hf.toFinset
  · rw [if_pos hm]
  · rw [if_neg hm]
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
    exact hm.symm

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {r : ℕ} (comp : Fin l → Fin r)
  (M : ↥(torus.model q a ∩ torus.model q b) → ℤ) (A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ)

/-- A count of disks that is not zero comes from a class of Maslov index one with the counted
property. -/
theorem exists_class_of_diskCount_ne_zero {x y : X}
    {P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop} (h : diskCount q a b J x y P ≠ 0) :
    ∃ φ, HasClassMaslovIndex q a b φ 1 ∧ P φ := by
  by_contra hne
  apply h
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  exact fun hφ => hne ⟨φ, hφ⟩

/-- A count of disks depends on the counted property only through the classes of Maslov index
one. -/
theorem diskCount_congr {x y : X} {P P' : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    (h : ∀ φ, HasClassMaslovIndex q a b φ 1 → (P φ ↔ P' φ)) :
    diskCount q a b J x y P = diskCount q a b J x y P' := by
  classical
  unfold diskCount
  exact finsum_congr fun φ => if_congr (and_congr_right fun h1 => h φ h1) rfl rfl

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A class of disks enters at most one monomial of `∂⁻`: two families of exponents that are
both the multiplicities of the class at the points `w_i`, and its only ones, are equal. -/
theorem eq_of_forall_hasClassMultiplicity_iff {x y : X}
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y} {k k' : Fin l →₀ ℕ}
    (h : ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i)
    (h' : ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k' i) : k = k' :=
  Finsupp.ext fun i => Nat.cast_injective ((h' i _).1 ((h i _).2 rfl))

/-- The differential `∂⁻` lowers by one every grading whose differences along the classes are
`μ - 2 ∑ᵢ n_{w_i}`, however its constant is fixed. -/
theorem minusDifferential_mem_maslovPiece_of_difference
    (hM : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ : ℤ)
      (nw : Fin l → ℤ),
      HasClassMaslovIndex q a b φ μ → (∀ i, HasClassMultiplicity q a b (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw) (e : ℤ)
    (c : ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) (hc : c ∈ maslovPiece M e) :
    minusDifferential.model q a b w J c ∈ maslovPiece M (e - 1) := by
  classical
  refine AddSubgroup.closure_induction
    (p := fun c _ => minusDifferential.model q a b w J c ∈ maslovPiece M (e - 1)) ?_ ?_ ?_ ?_ hc
  · rintro c ⟨x, m, hxm, rfl⟩
    have h1 : (Finsupp.single x (MvPolynomial.monomial m 1) :
        ↥(torus.model q a ∩ torus.model q b) →₀ MvPolynomial (Fin l) (ZMod 2)) =
        (MvPolynomial.monomial m 1 : MvPolynomial (Fin l) (ZMod 2)) • Finsupp.single x 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    unfold minusDifferential.model
    rw [Finsupp.linearCombination_single, one_smul, mem_maslovPiece_iff]
    intro y m' hm'
    rw [Finsupp.smul_apply, smul_eq_mul] at hm'
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm')
    obtain rfl : m₁ = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁)
    rcases finsum_single_apply (fun y : ↥(torus.model q a ∩ torus.model q b) =>
      ∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
        (diskCount q a b J (x : X) (y : X) fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i)) y with h0 | h0
    · rw [h0] at hm₂
      simp at hm₂
    · rw [h0] at hm₂
      have hcoeff := MvPolynomial.mem_support_iff.mp hm₂
      rcases coeff_finsum_monomial (fun k : Fin l →₀ ℕ =>
        diskCount q a b J (x : X) (y : X) fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i) m₂ with h0' | h0'
      · exact absurd h0' hcoeff
      · rw [h0'] at hcoeff
        obtain ⟨φ, hφ, -, hφw⟩ := exists_class_of_diskCount_ne_zero q a b J hcoeff
        have h2 := hM x y φ 1 (fun i => (m₂ i : ℤ)) hφ fun i => (hφw i _).2 rfl
        rw [maslovDifference] at h2
        simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
        linarith
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro c c' _ _ hc hc'
    rw [map_add]
    exact AddSubgroup.add_mem _ hc hc'
  · intro c _ hc
    rw [map_neg]
    exact AddSubgroup.neg_mem _ hc

/-- With one pair of basepoints on every component, the Alexander grading of the component `i`
changes along a class of disks by its multiplicity at `z_i` minus its multiplicity at `w_i`. -/
theorem alexander_sub_of_isGrading_id {A : ↥(torus.model q a ∩ torus.model q b) → Fin l → ℚ}
    (h : IsGrading.model q a b w z J id M A) (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (i : Fin l) (nw nz : ℤ)
    (hw : HasClassMultiplicity q a b (w i) φ nw) (hz : HasClassMultiplicity q a b (z i) φ nz) :
    A x i - A y i = nz - nw := by
  have h1 := h.2.1 x y φ i (fun _ => nw) (fun _ => nz) (fun k hk => by
    rw [show k = i from hk]
    exact hw) fun k hk => by
    rw [show k = i from hk]
    exact hz
  rw [h1, alexanderDifference_id]

/-- For a knot with `l` pairs of basepoints, all on the one component, the Alexander grading
changes along a class of disks by the sum of its multiplicities at the `z_i` minus the sum of
its multiplicities at the `w_i`. -/
theorem alexander_sub_of_isGrading_knot {A : ↥(torus.model q a ∩ torus.model q b) → Fin 1 → ℚ}
    (h : IsGrading.model q a b w z J (fun _ => 0) M A) (x y : ↥(torus.model q a ∩ torus.model q b))
    (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (nw nz : Fin l → ℤ)
    (hw : ∀ i, HasClassMultiplicity q a b (w i) φ (nw i))
    (hz : ∀ i, HasClassMultiplicity q a b (z i) φ (nz i)) :
    A x 0 - A y 0 = ∑ i, (nz i : ℚ) - ∑ i, (nw i : ℚ) := by
  have h1 := h.2.1 x y φ 0 nw nz (fun i _ => hw i) fun i _ => hz i
  rw [h1, alexanderDifference_knot]

/-- Property.  With finitely many generators and, between any two of them, finitely many
exponents `k` with a non-zero count, the coefficient of `U^k · y` in `∂⁻ x` is the number
modulo two of the holomorphic disks from `x` to `y` in the classes whose only Maslov index is
one and whose only multiplicity at `w_i` is `k_i`, for every `i`. -/
theorem coeff_minusDifferential_single [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b), (Function.support fun k : Fin l →₀ ℕ =>
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i).Finite)
    (x y : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (minusDifferential.model q a b w J (Finsupp.single x 1) y) =
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i := by
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul, finsum_single_apply_of_finite,
    coeff_finsum_monomial_of_finite _ (hfin x y)]

end Homogeneous

/-! ### The diagram of genus zero of the unknot -/

section GenusZero

variable {S : Type*}

/-- The zero-fold symmetric product of a surface `S`: the one-point space `ℂ^0`, with the only
map from the set of the empty tuples of points of `S`. -/
def q₀ (S : Type*) : (Fin 0 → S) → (Fin 0 → ℂ) := fun _ => 0

/-- With no curves, each of the two tori is the whole one-point symmetric product. -/
theorem torus_q₀ (a : Fin 0 → Set S) : torus.model (q₀ S) a = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  exact ⟨fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _⟩

/-- There is exactly one generator. -/
theorem generators_unique (a b : Fin 0 → Set S) :
    Nonempty (Unique ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)) := by
  refine ⟨⟨⟨⟨0, ?_⟩⟩, fun x => Subtype.ext (Subsingleton.elim _ _)⟩⟩
  rw [torus_q₀, torus_q₀]
  exact ⟨trivial, trivial⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] {l : ℕ}

/-- Along a boundary arc, the angle of rotation of the tangent spaces of a torus of dimension
zero does not change. -/
theorem boundaryAngle_eq {c : Fin 0 → Set S} {u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)}
    {Ψ : ℂ → (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} (ht : t₀ ≤ t₁)
    (h : IsBoundaryAngle (q₀ S) c u Ψ t₀ t₁ ϑ) : ϑ t₁ = ϑ t₀ := by
  obtain ⟨hcont, P, τ, D, hD⟩ := h
  have hval : ∀ t ∈ Set.Icc t₀ t₁, ϑ t ∈ Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := by
    intro t ht
    obtain ⟨-, -, hdet, -, hsq⟩ := hD t ht
    rw [Matrix.det_fin_zero] at hdet
    rw [hdet] at hsq
    have h1 : Complex.exp (ϑ t * Complex.I) = 1 := by simpa using hsq.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have h2 := congrArg Complex.im hn
    simp at h2
    linarith
  have hpre : IsPreconnected (ϑ '' Set.Icc t₀ t₁) := isPreconnected_Icc.image _ hcont
  have hsub' : ϑ '' Set.Icc t₀ t₁ ⊆ Set.range (fun n : ℤ => (n : ℝ) * (2 * Real.pi)) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hval t ht
  have hsub : (ϑ '' Set.Icc t₀ t₁).Subsingleton :=
    Set.Countable.isTotallyDisconnected ((Set.countable_range _).mono hsub') _ subset_rfl hpre
  exact hsub ⟨t₁, Set.right_mem_Icc.mpr ht, rfl⟩ ⟨t₀, Set.left_mem_Icc.mpr ht, rfl⟩

/-- In the symmetric product of dimension zero every disk has Maslov index zero, and no other
Maslov index. -/
theorem hasMaslovIndex_q₀_iff (a b : Fin 0 → Set S) (x y : Fin 0 → ℂ)
    (u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) (μ : ℤ) :
    HasMaslovIndex (q₀ S) a b x y u μ ↔ μ = 0 := by
  constructor
  · rintro ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, hα, hβ, hx, hy, h⟩
    have h1 := boundaryAngle_eq (by linarith [Real.pi_pos]) hα
    have h2 := boundaryAngle_eq (by linarith [Real.pi_pos]) hβ
    obtain ⟨px, tax, tbx, -, -, rfl⟩ := hx
    obtain ⟨py, tay, tby, -, -, rfl⟩ := hy
    rw [h1, h2] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, add_zero, mul_zero] at h
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi
  · rintro rfl
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · intro z₀ _
      refine ⟨⟨0, Subsingleton.elim _ _⟩, ?_⟩
      exact continuousWithinAt_const
    · refine ⟨continuousOn_const, fun _ k => k.elim0, fun _ k => k.elim0, fun _ => 1,
        fun t _ => ⟨Subsingleton.elim _ _, fun k => k.elim0, ?_, one_ne_zero, by simp⟩⟩
      rw [Matrix.det_fin_zero]
    · refine ⟨continuousOn_const, fun _ k => k.elim0, fun _ k => k.elim0, fun _ => 1,
        fun t _ => ⟨Subsingleton.elim _ _, fun k => k.elim0, ?_, one_ne_zero, by simp⟩⟩
      rw [Matrix.det_fin_zero]
    · exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
        fun k => k.elim0, by simp⟩
    · exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
        fun k => k.elim0, by simp⟩

/-- In the symmetric product of dimension zero the divisor of a point of the surface is empty,
so every disk has multiplicity zero there, and no other multiplicity. -/
theorem hasMultiplicity_q₀_iff (p : S) (u : C(Metric.closedBall (0 : ℂ) 1, Fin 0 → ℂ)) (n : ℤ) :
    HasMultiplicity (q₀ S) p u n ↔ n = 0 := by
  constructor
  · rintro ⟨Z, ε, hZ, hcross, rfl⟩
    have hempty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z₀ hz₀
      have hmem : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]
        exact (hcross z₀ hz₀).1.le
      obtain ⟨-, -, k, -⟩ := (hZ z₀ hmem).mpr hz₀
      exact k.elim0
    rw [hempty, Finset.sum_empty]
  · rintro rfl
    refine ⟨∅, fun _ => 0, fun z _ => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
    exact fun _ _ k => k.elim0

variable (a b : Fin 0 → Set S)

/-- Every class of Whitney disks has Maslov index zero, and no other Maslov index. -/
theorem hasClassMaslovIndex_q₀_iff {x y : Fin 0 → ℂ}
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) (μ : ℤ) :
    HasClassMaslovIndex (q₀ S) a b φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨u, h, -, hμ⟩
    exact (hasMaslovIndex_q₀_iff a b x y u μ).mp hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMaslovIndex_q₀_iff a b x y uh.1 0).mpr rfl⟩

/-- Every class of Whitney disks has multiplicity zero at every point of the surface, and no
other multiplicity. -/
theorem hasClassMultiplicity_q₀_iff {x y : Fin 0 → ℂ} (p : S)
    (φ : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y) (n : ℤ) :
    HasClassMultiplicity (q₀ S) a b p φ n ↔ n = 0 := by
  constructor
  · rintro ⟨u, h, -, hn⟩
    exact (hasMultiplicity_q₀_iff p u n).mp hn
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh => exact ⟨uh.1, uh.2, rfl, (hasMultiplicity_q₀_iff p uh.1 0).mpr rfl⟩

variable (w z : Fin l → S)
  (J : ℝ → ∀ x : Fin 0 → ℂ, TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

/-- No disk is counted: there is no class of Maslov index one. -/
theorem diskCount_q₀ (x y : Fin 0 → ℂ)
    (P : WhitneyClass (torus.model (q₀ S) a) (torus.model (q₀ S) b) x y → Prop) :
    diskCount (q₀ S) a b J x y P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact one_ne_zero ((hasClassMaslovIndex_q₀_iff a b φ 1).mp h)

/-- The differential of `CF⁻` of the diagram of genus zero vanishes. -/
theorem minusDifferential_q₀ : minusDifferential.model (q₀ S) a b w J = 0 := by
  unfold minusDifferential.model
  have h : (fun x : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) =>
      ∑ᶠ y : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b), Finsupp.single y
        (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
          (diskCount (q₀ S) a b J (x : Fin 0 → ℂ) (y : Fin 0 → ℂ) fun φ =>
            (∀ μ, HasClassMaslovIndex (q₀ S) a b φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity (q₀ S) a b (w i) φ n ↔ n = k i))) = 0 := by
    funext x
    simp [diskCount_q₀]
  rw [h, Finsupp.linearCombination_zero]

/-- The differential of the hat complex of the diagram of genus zero vanishes. -/
theorem hatFloerDifferential_q₀ : hatFloerDifferential (q₀ S) a b w z J = 0 := by
  unfold hatFloerDifferential
  have h : (fun x : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) =>
      ∑ᶠ y : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b), Finsupp.single y
        (diskCount (q₀ S) a b J (x : Fin 0 → ℂ) (y : Fin 0 → ℂ) fun φ =>
          (∀ μ, HasClassMaslovIndex (q₀ S) a b φ μ → μ = 1) ∧ ∀ i,
            (∀ n, HasClassMultiplicity (q₀ S) a b (w i) φ n ↔ n = 0) ∧
              ∀ n, HasClassMultiplicity (q₀ S) a b (z i) φ n ↔ n = 0)) = 0 := by
    funext x
    simp [diskCount_q₀]
  rw [h, Finsupp.linearCombination_zero]

variable (M : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) → ℤ)
  (A : ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b) → Fin l → ℚ)

/-- The hat homology vanishes in a bidegree in which there is no generator. -/
theorem subsingleton_hatHomology_q₀ (e : ℤ) (s : Fin l → ℚ)
    (h : ∀ x, ¬ (M x = e ∧ A x = s)) :
    Subsingleton (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) M A e s) := by
  have h1 : bigradedPiece M A e s = ⊥ := by
    unfold bigradedPiece
    have : {x | M x = e ∧ A x = s} = (∅ : Set ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)) :=
      Set.eq_empty_of_forall_notMem h
    rw [this, Finsupp.supported_empty]
  have h2 : Subsingleton ↥(bigradedPiece M A e s ⊓
      LinearMap.ker (hatFloerDifferential (q₀ S) a b w z J)) := by
    rw [h1, bot_inf_eq]
    infer_instance
  unfold bigradedHomology
  infer_instance

/-- The hat homology is the field with two elements in the bidegree of the generator. -/
theorem hatHomology_q₀_equiv (e : ℤ) (s : Fin l → ℚ) (h : ∀ x, M x = e ∧ A x = s) :
    Nonempty (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) M A e s ≃ₗ[ZMod 2]
      ZMod 2) := by
  obtain ⟨hU⟩ := generators_unique a b
  have h1 : bigradedPiece M A e s ⊓
      LinearMap.ker (hatFloerDifferential (q₀ S) a b w z J) = ⊤ := by
    unfold bigradedPiece
    have : {x | M x = e ∧ A x = s} = (Set.univ : Set ↥(torus.model (q₀ S) a ∩ torus.model (q₀ S) b)) :=
      Set.eq_univ_of_forall h
    rw [this, Finsupp.supported_univ, hatFloerDifferential_q₀, LinearMap.ker_zero, top_inf_eq]
  have h2 : (((bigradedPiece M A (e + 1) s).map
      (hatFloerDifferential (q₀ S) a b w z J)).comap
      (bigradedPiece M A e s ⊓
        LinearMap.ker (hatFloerDifferential (q₀ S) a b w z J)).subtype :
      Submodule (ZMod 2) ↥(bigradedPiece M A e s ⊓
        LinearMap.ker (hatFloerDifferential (q₀ S) a b w z J))) = ⊥ := by
    rw [hatFloerDifferential_q₀, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ h2).trans ((LinearEquiv.ofEq _ _ h1).trans
    (Submodule.topEquiv.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) default)))⟩

/-- The hat homology is finite dimensional in every bidegree. -/
theorem finite_hatHomology_q₀ (e : ℤ) (s : Fin l → ℚ) :
    Module.Finite (ZMod 2) (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) M A e s) := by
  obtain ⟨hU⟩ := generators_unique a b
  by_cases h : M default = e ∧ A default = s
  · obtain ⟨f⟩ := hatHomology_q₀_equiv a b w z J M A e s
      (fun x => by rw [Unique.eq_default x]; exact h)
    exact Module.Finite.equiv f.symm
  · have := subsingleton_hatHomology_q₀ a b w z J M A e s
      (fun x => by rw [Unique.eq_default x]; exact h)
    exact Module.Finite.of_finite

/-- The hat knot Floer homology of the unknot, from its diagram of genus zero with the gradings
zero: of dimension one in the bidegree `(0, 0)` and zero in all other bidegrees. -/
theorem finrank_hatHomology_q₀ (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology (hatFloerDifferential (q₀ S) a b w z J) 0 0 e s) =
      if e = 0 ∧ s = 0 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨f⟩ := hatHomology_q₀_equiv a b w z J 0 0 e s
      (fun x => ⟨h.1.symm, h.2.symm⟩)
    rw [f.finrank_eq, Module.finrank_self]
  · have := subsingleton_hatHomology_q₀ a b w z J 0 0 e s
      (fun x hx => h ⟨hx.1.symm, hx.2.symm⟩)
    exact Module.finrank_zero_of_subsingleton

end GenusZero

/-! ### Disks in the plane -/

section Plane

open Complex Metric ModelDisk PlaneModel

/-- The quotient map of the first symmetric product of the plane: the identity of `ℂ^1`. -/
abbrev q₁ : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun p => p

/-- The real axis, as a family of one curve in the plane. -/
abbrev realAxis : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.im = 0}

/-- The imaginary axis, as a family of one curve in the plane. -/
abbrev imagAxis : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.re = 0}

/-- The unit circle, as a family of one curve in the plane. -/
abbrev unitCircle : Fin 1 → Set ℂ := fun _ => sphere (0 : ℂ) 1

variable {l : ℕ}
  (J : ℝ → ∀ x : Fin 1 → ℂ, TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-! #### Two lines -/

/-- The real and the imaginary axis of the plane, as tori in its first symmetric product, meet
in the origin only: there is one generator. -/
theorem torus_axes_inter : torus.model q₁ realAxis ∩ torus.model q₁ imagAxis = {0} := by
  rw [torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    ext k
    rw [Subsingleton.elim k 0]
    exact Complex.ext h2 h1
  · rintro rfl
    simp

/-- There is exactly one generator. -/
theorem generators_axes_unique : Nonempty (Unique ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)) := by
  rw [torus_axes_inter]
  exact ⟨Set.uniqueSingleton 0⟩

/-- Every class of Whitney disks between the two axes has Maslov index zero, and no other
Maslov index: along the boundary of a disk the tangent lines of the axes do not turn, and the
two corners cancel. -/
theorem hasClassMaslovIndex_axes_iff {x y : Fin 1 → ℂ}
    (hx : x ∈ torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)
    (hy : y ∈ torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ imagAxis) x y) (μ : ℤ) :
    HasClassMaslovIndex q₁ realAxis imagAxis φ μ ↔ μ = 0 := by
  rw [torus_axes_inter, Set.mem_singleton_iff] at hx hy
  subst hx hy
  constructor
  · rintro ⟨U, h, -, hμ⟩
    rw [← planeDisk_eval U] at h hμ
    exact (hasMaslovIndex_iff_of_isWhitneyDisk_axes (isWhitneyDisk_planeDisk_iff.1 h)).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      refine ⟨U, h, rfl, ?_⟩
      rw [← planeDisk_eval U] at h ⊢
      exact (hasMaslovIndex_iff_of_isWhitneyDisk_axes (isWhitneyDisk_planeDisk_iff.1 h)).2 rfl

/-- No disk between the two axes is counted: there is no class of Maslov index one. -/
theorem diskCount_axes {x y : Fin 1 → ℂ} (hx : x ∈ torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)
    (hy : y ∈ torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)
    (P : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ imagAxis) x y → Prop) :
    diskCount q₁ realAxis imagAxis J x y P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact one_ne_zero ((hasClassMaslovIndex_axes_iff hx hy φ 1).1 h)

/-- For two lines in the plane the differential of `CF⁻` vanishes, whatever the basepoints and
the path of almost complex structures. -/
theorem minusDifferential_axes (w : Fin l → ℂ) :
    minusDifferential.model q₁ realAxis imagAxis w J = 0 := by
  unfold minusDifferential.model
  have h : (fun x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) =>
      ∑ᶠ y : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis), Finsupp.single y
        (∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
          (diskCount q₁ realAxis imagAxis J (x : Fin 1 → ℂ) (y : Fin 1 → ℂ) fun φ =>
            (∀ μ, HasClassMaslovIndex q₁ realAxis imagAxis φ μ → μ = 1) ∧
              ∀ i n, HasClassMultiplicity q₁ realAxis imagAxis (w i) φ n ↔ n = k i))) = 0 := by
    funext x
    have : ∀ (y : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)) (k : Fin l →₀ ℕ),
        diskCount q₁ realAxis imagAxis J (x : Fin 1 → ℂ) (y : Fin 1 → ℂ) (fun φ =>
          (∀ μ, HasClassMaslovIndex q₁ realAxis imagAxis φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q₁ realAxis imagAxis (w i) φ n ↔ n = k i) = 0 :=
      fun y k => diskCount_axes J x.2 y.2 _
    simp [this]
  rw [h, Finsupp.linearCombination_zero]

/-- For two lines in the plane the differential of the hat complex vanishes. -/
theorem hatFloerDifferential_axes (w z : Fin l → ℂ) :
    hatFloerDifferential q₁ realAxis imagAxis w z J = 0 := by
  unfold hatFloerDifferential
  have h : (fun x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis) =>
      ∑ᶠ y : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis), Finsupp.single y
        (diskCount q₁ realAxis imagAxis J (x : Fin 1 → ℂ) (y : Fin 1 → ℂ) fun φ =>
          (∀ μ, HasClassMaslovIndex q₁ realAxis imagAxis φ μ → μ = 1) ∧ ∀ i,
            (∀ n, HasClassMultiplicity q₁ realAxis imagAxis (w i) φ n ↔ n = 0) ∧
              ∀ n, HasClassMultiplicity q₁ realAxis imagAxis (z i) φ n ↔ n = 0)) = 0 := by
    funext x
    have : ∀ (y : ↥(torus.model q₁ realAxis ∩ torus.model q₁ imagAxis)),
        diskCount q₁ realAxis imagAxis J (x : Fin 1 → ℂ) (y : Fin 1 → ℂ) (fun φ =>
          (∀ μ, HasClassMaslovIndex q₁ realAxis imagAxis φ μ → μ = 1) ∧ ∀ i,
            (∀ n, HasClassMultiplicity q₁ realAxis imagAxis (w i) φ n ↔ n = 0) ∧
              ∀ n, HasClassMultiplicity q₁ realAxis imagAxis (z i) φ n ↔ n = 0) = 0 :=
      fun y => diskCount_axes J x.2 y.2 _
    simp [this]
  rw [h, Finsupp.linearCombination_zero]

/-! #### A circle and a line -/

/-- The unit circle and the imaginary axis, as tori in the first symmetric product of the
plane, meet in the two points `i` and `-i`: there are two generators. -/
theorem torus_circle_inter :
    torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis = {fun _ => I, fun _ => -I} := by
  rw [torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_iff_norm, sub_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((p 0).im - 1) * ((p 0).im + 1) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h1, normSq_apply, h2] at this
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      ext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [h2]) (by simp; linarith)
    · right
      ext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp [h2]) (by simp; linarith)
  · rintro (rfl | rfl) <;> simp

/-- The point `-i` is a generator. -/
theorem neg_I_mem : (fun _ => -I : Fin 1 → ℂ) ∈ torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis := by
  rw [torus_circle_inter]
  exact Or.inr rfl

/-- The point `i` is a generator. -/
theorem I_mem : (fun _ => I : Fin 1 → ℂ) ∈ torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis := by
  rw [torus_circle_inter]
  exact Or.inl rfl

/-- The class, from `-i` to `i`, of the bigon between the unit circle and the imaginary axis on
the side of `1`. -/
noncomputable def rightClass :
    WhitneyClass (torus.model q₁ unitCircle) (torus.model q₁ imagAxis) (fun _ => -I) (fun _ => I) :=
  Quot.mk _ ⟨planeDisk rightBigon, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_rightBigon⟩

/-- The class, from `-i` to `i`, of the bigon on the side of `-1` run backwards: the right
bigon reflected in the imaginary axis. -/
noncomputable def leftClass :
    WhitneyClass (torus.model q₁ unitCircle) (torus.model q₁ imagAxis) (fun _ => -I) (fun _ => I) :=
  Quot.mk _ ⟨planeDisk leftBigon, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_leftBigon⟩

/-- The bigon on the side of `1` has Maslov index one: the tangent line of the circle makes
half a turn along the arc from `-i` to `i`, the line does not turn, and the two right angles at
the corners cancel. -/
theorem hasClassMaslovIndex_rightClass :
    HasClassMaslovIndex q₁ unitCircle imagAxis rightClass 1 :=
  ⟨_, _, rfl, hasMaslovIndex_rightBigon_iff.2 rfl⟩

/-- The reflected bigon, which runs through the bigon on the side of `-1` backwards, has Maslov
index minus one. -/
theorem hasClassMaslovIndex_leftClass :
    HasClassMaslovIndex q₁ unitCircle imagAxis leftClass (-1) :=
  ⟨_, _, rfl, hasMaslovIndex_leftBigon_iff.2 rfl⟩

/-- For the unit circle and the imaginary axis a class of Whitney disks has at most one Maslov
index: the index of a disk is read off from the turning of its boundary arc on the circle, which
does not change under homotopies through Whitney disks. -/
theorem hasClassMaslovIndex_circle_unique {x y : Fin 1 → ℂ}
    (φ : WhitneyClass (torus.model q₁ unitCircle) (torus.model q₁ imagAxis) x y) {μ μ' : ℤ}
    (h : HasClassMaslovIndex q₁ unitCircle imagAxis φ μ)
    (h' : HasClassMaslovIndex q₁ unitCircle imagAxis φ μ') : μ = μ' := by
  obtain ⟨U, hU, rfl, hμ⟩ := h
  obtain ⟨V, hV, hVU, hμ'⟩ := h'
  have hom := (WhitneyClass.mk_eq_mk_iff ⟨V, hV⟩ ⟨U, hU⟩).1 hVU
  exact hasMaslovIndex_unique hU hμ ((hasMaslovIndex_congr_of_homotopicWith hom).1 hμ')

/-- The class of the bigon on the side of `1` has Maslov index one, and no other Maslov
index. -/
theorem hasClassMaslovIndex_rightClass_iff (μ : ℤ) :
    HasClassMaslovIndex q₁ unitCircle imagAxis rightClass μ ↔ μ = 1 :=
  ⟨fun h => hasClassMaslovIndex_circle_unique rightClass h hasClassMaslovIndex_rightClass,
    fun h => h ▸ hasClassMaslovIndex_rightClass⟩

/-- The class of the reflected bigon has Maslov index minus one, and no other Maslov index. -/
theorem hasClassMaslovIndex_leftClass_iff (μ : ℤ) :
    HasClassMaslovIndex q₁ unitCircle imagAxis leftClass μ ↔ μ = -1 :=
  ⟨fun h => hasClassMaslovIndex_circle_unique leftClass h hasClassMaslovIndex_leftClass,
    fun h => h ▸ hasClassMaslovIndex_leftClass⟩

/-- The two bigons lie in different classes of Whitney disks from `-i` to `i`: their Maslov
indices differ. -/
theorem rightClass_ne_leftClass : rightClass ≠ leftClass := by
  intro h
  have h1 := hasClassMaslovIndex_leftClass
  rw [← h, hasClassMaslovIndex_rightClass_iff] at h1
  norm_num at h1

/-- The bigon on the side of `1` has multiplicity one at the points inside it. -/
theorem hasClassMultiplicity_rightClass_one {p : ℂ} (hp : 0 < p.re) (hn : ‖p‖ < 1) :
    HasClassMultiplicity q₁ unitCircle imagAxis p rightClass 1 :=
  ⟨_, _, rfl, (hasMultiplicity_rightBigon_iff hp hn).2 rfl⟩

/-- The bigon on the side of `1` has multiplicity zero at the points on the other side of the
line and at the points outside the circle. -/
theorem hasClassMultiplicity_rightClass_zero {p : ℂ} (hp : p.re < 0 ∨ 1 < ‖p‖) :
    HasClassMultiplicity q₁ unitCircle imagAxis p rightClass 0 :=
  ⟨_, _, rfl, (hasMultiplicity_rightBigon_iff_of_notMem hp).2 rfl⟩

/-- The reflected bigon has multiplicity minus one at the points inside the bigon on the side
of `-1`: it covers them once, with the orientation reversed. -/
theorem hasClassMultiplicity_leftClass_neg_one {p : ℂ} (hp : p.re < 0) (hn : ‖p‖ < 1) :
    HasClassMultiplicity q₁ unitCircle imagAxis p leftClass (-1) :=
  ⟨_, _, rfl, (hasMultiplicity_leftBigon_iff hp hn).2 rfl⟩

/-- The reflected bigon has multiplicity zero at the points on the side of `1` and at the
points outside the circle. -/
theorem hasClassMultiplicity_leftClass_zero {p : ℂ} (hp : 0 < p.re ∨ 1 < ‖p‖) :
    HasClassMultiplicity q₁ unitCircle imagAxis p leftClass 0 :=
  ⟨_, _, rfl, (hasMultiplicity_leftBigon_iff_of_notMem hp).2 rfl⟩

/-- For the unit circle and the imaginary axis with one pair of basepoints, `w` inside the
bigon on the side of `1` and `z` inside the bigon on the side of `-1`, every Maslov grading is
one less at `-i` than at `i`, and so is every Alexander grading.  The bigon on the side of `1`
gives `M(-i) - M(i) = 1 - 2 · 1` and `A(-i) - A(i) = 0 - 1`. -/
theorem isGrading_circle_sub {w z : Fin 1 → ℂ} (hw : 0 < (w 0).re) (hwn : ‖w 0‖ < 1)
    (hz : (z 0).re < 0)
    {M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ}
    {A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 1 → ℚ}
    (h : IsGrading.model q₁ unitCircle imagAxis w z J id M A) :
    M ⟨fun _ => -I, neg_I_mem⟩ - M ⟨fun _ => I, I_mem⟩ = -1 ∧
      A ⟨fun _ => -I, neg_I_mem⟩ 0 - A ⟨fun _ => I, I_mem⟩ 0 = -1 := by
  constructor
  · have h1 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass 1 (fun _ => 1)
      hasClassMaslovIndex_rightClass (fun i => by
        rw [Subsingleton.elim i 0]
        exact hasClassMultiplicity_rightClass_one hw hwn)
    rw [h1]
    simp [maslovDifference]
  · have h2 := alexander_sub_of_isGrading_id q₁ unitCircle imagAxis w z J M h
      ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ rightClass 0 1 0
      (hasClassMultiplicity_rightClass_one hw hwn)
      (hasClassMultiplicity_rightClass_zero (Or.inl hz))
    rw [h2]
    norm_num

/-- The same differences, read off from the reflected bigon: `M(-i) - M(i) = -1 - 2 · 0` and
`A(-i) - A(i) = -1 - 0`.  The two bigons agree. -/
theorem isGrading_circle_sub_of_leftClass {w z : Fin 1 → ℂ} (hw : 0 < (w 0).re) (hz : (z 0).re < 0)
    (hzn : ‖z 0‖ < 1)
    {M : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → ℤ}
    {A : ↥(torus.model q₁ unitCircle ∩ torus.model q₁ imagAxis) → Fin 1 → ℚ}
    (h : IsGrading.model q₁ unitCircle imagAxis w z J id M A) :
    M ⟨fun _ => -I, neg_I_mem⟩ - M ⟨fun _ => I, I_mem⟩ = -1 ∧
      A ⟨fun _ => -I, neg_I_mem⟩ 0 - A ⟨fun _ => I, I_mem⟩ 0 = -1 := by
  constructor
  · have h1 := h.1 ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ leftClass (-1) (fun _ => 0)
      hasClassMaslovIndex_leftClass (fun i => by
        rw [Subsingleton.elim i 0]
        exact hasClassMultiplicity_leftClass_zero (Or.inl hw))
    rw [h1]
    simp [maslovDifference]
  · have h2 := alexander_sub_of_isGrading_id q₁ unitCircle imagAxis w z J M h
      ⟨fun _ => -I, neg_I_mem⟩ ⟨fun _ => I, I_mem⟩ leftClass 0 0 (-1)
      (hasClassMultiplicity_leftClass_zero (Or.inl hw))
      (hasClassMultiplicity_leftClass_neg_one hz hzn)
    rw [h2]
    norm_num

/-! #### A line and a punctured circle: a holomorphic bigon is counted -/

/-- The unit circle without the point `-i`, as a family of one curve in the plane. -/
abbrev puncturedCircle : Fin 1 → Set ℂ := fun _ => {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}

/-- The real axis and the unit circle without `-i`, as tori in the first symmetric product of
the plane, meet in the points `-1` and `1`: there are two generators. -/
theorem torus_real_puncturedCircle_inter :
    torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle = {fun _ => -1, fun _ => 1} := by
  rw [torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 : ((p 0).re + 1) * ((p 0).re - 1) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h2, Complex.normSq_apply, h1] at this
      nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · left
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp; linarith) (by simp [h1])
    · right
      funext k
      rw [Subsingleton.elim k 0]
      exact Complex.ext (by simp; linarith) (by simp [h1])
  · rintro (rfl | rfl)
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this
    · refine ⟨by simp, by simp, fun h => ?_⟩
      have := congrArg Complex.re h
      simp at this

/-- The generator `-1`. -/
noncomputable abbrev genMinus : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) :=
  ⟨fun _ => -1, by rw [torus_real_puncturedCircle_inter]; simp⟩

/-- The generator `1`. -/
noncomputable abbrev genPlus : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) :=
  ⟨fun _ => 1, by rw [torus_real_puncturedCircle_inter]; simp⟩

theorem genMinus_ne_genPlus : genMinus ≠ genPlus := by
  intro h
  have := congrFun (congrArg Subtype.val h) 0
  norm_num at this

/-- There are exactly two generators. -/
theorem eq_genMinus_or_eq_genPlus (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) :
    x = genMinus ∨ x = genPlus := by
  have hx : (x : Fin 1 → ℂ) ∈ ({fun _ => -1, fun _ => 1} : Set (Fin 1 → ℂ)) := by
    rw [← torus_real_puncturedCircle_inter]
    exact x.2
  rcases hx with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- Every class of Whitney disks from `-1` to `1` has Maslov index one, and no other Maslov
index. -/
theorem hasClassMaslovIndex_bigon_iff
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => -1) (fun _ => 1))
    (μ : ℤ) : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- Every class of Whitney disks from a generator to itself has Maslov index zero, and no other
Maslov index. -/
theorem hasClassMaslovIndex_same_iff (x : ℂ)
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x) (fun _ => x))
    (μ : ℤ) : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_zero_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_zero_of_isWhitneyDisk h).2 rfl⟩

/-- Every class of Whitney disks from `1` to `-1` has Maslov index minus one, and no other
Maslov index. -/
theorem hasClassMaslovIndex_reversed_iff
    (φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => 1) (fun _ => -1))
    (μ : ℤ) : HasClassMaslovIndex q₁ realAxis puncturedCircle φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-- The bigon is counted once: for the standard complex structure, the number of holomorphic
disks from `-1` to `1` in the classes of Maslov index one that satisfy `P` is one when the
class of the bigon satisfies `P`.  Every holomorphic disk from `-1` to `1` is a translate of the
bigon map, so the class of the bigon has one unparametrised disk and the other classes none. -/
theorem diskCount_bigon_of_pos
    {P : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => -1)
      (fun _ => 1) → Prop} (hP : P bigonClass) :
    diskCount q₁ realAxis puncturedCircle standardStructure (fun _ => -1) (fun _ => 1) P = 1 := by
  unfold diskCount
  rw [finsum_eq_single _ bigonClass]
  · rw [if_pos ⟨(hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl, hP⟩]
    rw [ncard_unparametrizedModuli_bigonClass, Nat.cast_one]
  · intro φ hφ
    split_ifs
    · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, Set.ncard_empty, Nat.cast_zero]
    · rfl

/-- When the class of the bigon does not satisfy `P`, no disk from `-1` to `1` is counted. -/
theorem diskCount_bigon_of_neg
    {P : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => -1)
      (fun _ => 1) → Prop} (hP : ¬ P bigonClass) :
    diskCount q₁ realAxis puncturedCircle standardStructure (fun _ => -1) (fun _ => 1) P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · have hφ : φ ≠ bigonClass := fun e => hP (e ▸ h.2)
    rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ, Set.ncard_empty, Nat.cast_zero]
  · rfl

/-- No disk from `1` to `-1` is counted: there is no holomorphic disk in this direction. -/
theorem diskCount_reversed
    (P : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => 1)
      (fun _ => -1) → Prop) :
    diskCount q₁ realAxis puncturedCircle standardStructure (fun _ => 1) (fun _ => -1) P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · rw [unparametrizedModuli_reversed_eq_empty φ, Set.ncard_empty, Nat.cast_zero]
  · rfl

/-- No disk from a generator to itself is counted: these classes have Maslov index zero. -/
theorem diskCount_same (x : ℂ)
    (P : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x)
      (fun _ => x) → Prop) :
    diskCount q₁ realAxis puncturedCircle standardStructure (fun _ => x) (fun _ => x) P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  rintro ⟨h, -⟩
  exact one_ne_zero ((hasClassMaslovIndex_same_iff x φ 1).1 h)

/-- A class of Whitney disks from `-1` to `1` has multiplicity one at a point of the open upper
half of the unit disc, the region between the line and the circle, if it has a multiplicity
there: the boundary of every such disk winds once around the point. -/
theorem eq_one_of_hasClassMultiplicity_bigon
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => -1) (fun _ => 1)}
    {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n) : n = 1 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_one_of_hasMultiplicity_of_im_pos hU hp him hn

/-- A class of Whitney disks from `1` to `-1` has multiplicity minus one at a point of the open
upper half of the unit disc, if it has a multiplicity there. -/
theorem eq_neg_one_of_hasClassMultiplicity_reversed
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => 1) (fun _ => -1)}
    {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n) : n = -1 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_neg_one_of_hasMultiplicity_of_im_pos hU hp him hn

/-- A class of Whitney disks from a generator to itself has multiplicity zero at a point of the
open upper half of the unit disc, if it has a multiplicity there. -/
theorem eq_zero_of_hasClassMultiplicity_same {x : ℂ}
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x) (fun _ => x)}
    {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n) : n = 0 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_zero_of_hasMultiplicity_of_im_pos hU hp him hn

/-- Every class of Whitney disks has multiplicity zero at a point of the open lower half of the
unit disc, and at a point outside the closed unit disc and off the real axis, if it has a
multiplicity there: the circle is cut at `-i`, so no boundary winds around these points. -/
theorem eq_zero_of_hasClassMultiplicity_off {x y : ℂ}
    {φ : WhitneyClass (torus.model q₁ realAxis) (torus.model q₁ puncturedCircle) (fun _ => x) (fun _ => y)}
    {p : ℂ} (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {n : ℤ}
    (h : HasClassMultiplicity q₁ realAxis puncturedCircle p φ n) : n = 0 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_zero_of_hasMultiplicity_of_off hU hp hn

/-- The class of the bigon has multiplicity one at every point of the open upper half of the
unit disc, and no other multiplicity: the bigon map takes the value once, with a complex
derivative other than zero. -/
theorem hasClassMultiplicity_bigonClass_iff {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) (n : ℤ) :
    HasClassMultiplicity q₁ realAxis puncturedCircle p bigonClass n ↔ n = 1 :=
  ⟨eq_one_of_hasClassMultiplicity_bigon hp him, fun h =>
    ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk, rfl,
      (hasMultiplicity_bigonDisk_iff_of_im_pos hp him).2 h⟩⟩

/-- The class of the bigon has multiplicity zero at every point of the open lower half of the
unit disc and at every point outside the closed unit disc and off the real axis, and no other
multiplicity: the bigon map does not take the value. -/
theorem hasClassMultiplicity_bigonClass_iff_of_off {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) (n : ℤ) :
    HasClassMultiplicity q₁ realAxis puncturedCircle p bigonClass n ↔ n = 0 :=
  ⟨eq_zero_of_hasClassMultiplicity_off hp, fun h =>
    ⟨planeDisk bigonDisk, isWhitneyDisk_planeDisk_bigonDisk, rfl,
      (hasMultiplicity_bigonDisk_iff_of_off hp).2 h⟩⟩

/-- An element of a free module on the two generators is the sum of its two terms. -/
theorem eq_single_add_single {R : Type*} [Semiring R]
    (c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ R) :
    c = Finsupp.single genMinus (c genMinus) + Finsupp.single genPlus (c genPlus) := by
  refine Finsupp.ext fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne genMinus_ne_genPlus, add_zero]
  · rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne genMinus_ne_genPlus.symm, zero_add]

/-- The differential of `CF⁻` for the standard complex structure sends the generator `-1` to
`U_1^{k_1} ⋯ U_l^{k_l}` times the generator `1`, where `k_i` is the multiplicity of the bigon at
the basepoint `w_i`: the bigon is the one holomorphic disk of Maslov index one from `-1`, up to
translation. -/
theorem minusDifferential_genMinus (w : Fin l → ℂ) (k : Fin l →₀ ℕ)
    (hk : ∀ i (n : ℤ),
      HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = k i) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genMinus 1) = Finsupp.single genPlus (MvPolynomial.monomial k 1) := by
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ genPlus]
  · congr 1
    rw [finsum_eq_single _ k, diskCount_bigon_of_pos
      ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 hμ, hk⟩]
    intro k' hk'
    rw [diskCount_bigon_of_neg, map_zero]
    intro h
    exact hk' (eq_of_forall_hasClassMultiplicity_iff q₁ realAxis puncturedCircle w h.2 hk)
  · intro y hy
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · simp [diskCount_same]
    · exact (hy rfl).elim

/-- The differential of `CF⁻` vanishes on the generator `1`: there is no holomorphic disk from
`1` to `-1`, and the disks from `1` to `1` have Maslov index zero. -/
theorem minusDifferential_genPlus (w : Fin l → ℂ) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure
      (Finsupp.single genPlus 1) = 0 := by
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · simp [diskCount_reversed]
  · simp [diskCount_same]

/-- The differential of `CF⁻`: the coefficient of the generator `-1` is multiplied by
`U_1^{k_1} ⋯ U_l^{k_l}` and moved to the generator `1`. -/
theorem minusDifferential_apply (w : Fin l → ℂ) (k : Fin l →₀ ℕ)
    (hk : ∀ i (n : ℤ),
      HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = k i)
    (c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure c =
      Finsupp.single genPlus (c genMinus * MvPolynomial.monomial k 1) := by
  have hs : ∀ (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle))
      (α : MvPolynomial (Fin l) (ZMod 2)),
      Finsupp.single x α = α • Finsupp.single x (1 : MvPolynomial (Fin l) (ZMod 2)) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [eq_single_add_single c]
  rw [map_add, hs genMinus, hs genPlus, map_smul, map_smul, minusDifferential_genMinus w k hk,
    minusDifferential_genPlus, smul_zero, add_zero, Finsupp.smul_single, smul_eq_mul]

/-- When the basepoints avoid the bigon, the differential of the hat complex sends the
generator `-1` to the generator `1`. -/
theorem hatFloerDifferential_genMinus (w z : Fin l → ℂ)
    (h : ∀ i, (∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0) ∧
      ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass n ↔ n = 0) :
    hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure
      (Finsupp.single genMinus 1) = Finsupp.single genPlus 1 := by
  unfold hatFloerDifferential
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ genPlus]
  · congr 1
    exact diskCount_bigon_of_pos ⟨fun μ hμ => (hasClassMaslovIndex_bigon_iff bigonClass μ).1 hμ, h⟩
  · intro y hy
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · simp [diskCount_same]
    · exact (hy rfl).elim

/-- The differential of the hat complex vanishes on the generator `1`. -/
theorem hatFloerDifferential_genPlus (w z : Fin l → ℂ) :
    hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure
      (Finsupp.single genPlus 1) = 0 := by
  unfold hatFloerDifferential
  rw [Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
  rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
  · simp [diskCount_reversed]
  · simp [diskCount_same]

/-- When no basepoint `w_i` lies in the bigon, the homology of `CF⁻` vanishes for the line and
the punctured circle: every cycle is a boundary, the two generators cancel. -/
theorem mem_range_minusDifferential_of_eq_zero (w : Fin l → ℂ)
    (hw : ∀ i (n : ℤ),
      HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0)
    {c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hc : minusDifferential.model q₁ realAxis puncturedCircle w standardStructure c = 0) :
    c ∈ LinearMap.range (minusDifferential.model q₁ realAxis puncturedCircle w standardStructure) := by
  have hk : ∀ i (n : ℤ), HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔
      n = (0 : Fin l →₀ ℕ) i := fun i n => by simpa using hw i n
  have happ := minusDifferential_apply w 0 hk
  have h1 : (MvPolynomial.monomial (0 : Fin l →₀ ℕ)) (1 : ZMod 2) = 1 := rfl
  simp only [h1, mul_one] at happ
  rw [happ, Finsupp.single_eq_zero] at hc
  refine ⟨Finsupp.single genMinus (c genPlus), ?_⟩
  rw [happ, Finsupp.single_eq_same]
  conv_rhs => rw [eq_single_add_single c, hc]
  simp

/-- When no basepoint lies in the bigon, the homology of the hat complex vanishes as well. -/
theorem mem_range_hatFloerDifferential_of_eq_zero (w z : Fin l → ℂ)
    (h : ∀ i, (∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0) ∧
      ∀ n, HasClassMultiplicity q₁ realAxis puncturedCircle (z i) bigonClass n ↔ n = 0)
    {c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ ZMod 2}
    (hc : hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure c = 0) :
    c ∈ LinearMap.range
      (hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure) := by
  have hs : ∀ (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) (α : ZMod 2),
      Finsupp.single x α = α • Finsupp.single x (1 : ZMod 2) :=
    fun x α => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : hatFloerDifferential q₁ realAxis puncturedCircle w z standardStructure c =
      Finsupp.single genPlus (c genMinus) := by
    conv_lhs => rw [eq_single_add_single c]
    rw [map_add, hs genMinus, hs genPlus, map_smul, map_smul,
      hatFloerDifferential_genMinus w z h, hatFloerDifferential_genPlus, smul_zero, add_zero,
      ← hs]
  rw [h1, Finsupp.single_eq_zero] at hc
  refine ⟨Finsupp.single genMinus (c genPlus), ?_⟩
  rw [hs genMinus, map_smul, hatFloerDifferential_genMinus w z h, ← hs]
  conv_rhs => rw [eq_single_add_single c, hc]
  simp

/-- The line and the punctured circle with no basepoint `w_i` in the bigon have no Maslov
grading in the sense of `IsGrading`: the normalisation asks for a cycle of grading zero that is
not a boundary, and here the homology of `CF⁻` vanishes. -/
theorem not_isGrading_bigon (w z : Fin l → ℂ)
    (hw : ∀ i (n : ℤ),
      HasClassMultiplicity q₁ realAxis puncturedCircle (w i) bigonClass n ↔ n = 0)
    {r : ℕ} (comp : Fin l → Fin r)
    (M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ) :
    ¬ IsGrading.model q₁ realAxis puncturedCircle w z standardStructure comp M A := by
  rintro ⟨-, -, ⟨c, -, hc, hnot⟩, -⟩
  exact hnot (mem_range_minusDifferential_of_eq_zero w hw hc)

/-- Without basepoints there is no grading: the bigon is counted, and the homology of `CF⁻`
vanishes. -/
theorem not_isGrading_bigon_of_no_basepoint (w z : Fin 0 → ℂ) {r : ℕ} (comp : Fin 0 → Fin r)
    (M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ) :
    ¬ IsGrading.model q₁ realAxis puncturedCircle w z standardStructure comp M A :=
  not_isGrading_bigon w z (fun i => i.elim0) comp M A

/-! ##### One pair of basepoints, the first of them in the bigon -/

/-- With one basepoint `w` in the bigon, the differential of `CF⁻` multiplies the coefficient
of the generator `-1` by `U` and moves it to the generator `1`. -/
theorem minusDifferential_apply_inside {w : Fin 1 → ℂ} (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure c =
      Finsupp.single genPlus (c genMinus * MvPolynomial.X 0) :=
  minusDifferential_apply w (Finsupp.single 0 1) (fun i n => by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same, Nat.cast_one]
    exact hasClassMultiplicity_bigonClass_iff hw hwi n) c

/-- With one basepoint `w` in the bigon, the generator `1` is a cycle of `CF⁻` that is not a
boundary: the boundaries are the multiples of `U` times this generator. -/
theorem single_genPlus_notMem_range {w : Fin 1 → ℂ} (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im) :
    (Finsupp.single genPlus 1 :
        ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin 1) (ZMod 2)) ∉
      LinearMap.range (minusDifferential.model q₁ realAxis puncturedCircle w standardStructure) := by
  rintro ⟨c, hc⟩
  rw [minusDifferential_apply_inside hw hwi] at hc
  have h1 := congrArg MvPolynomial.constantCoeff (Finsupp.single_injective _ hc)
  rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_one] at h1
  exact zero_ne_one h1

/-- A function on the two generators takes a value at the generator `1` only, when it takes it
there and not at the generator `-1`. -/
theorem eq_iff_eq_genPlus {α : Type*} {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → α}
    {s : α} (hp : A genPlus = s) (hm : A genMinus ≠ s)
    (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) : A x = s ↔ x = genPlus := by
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · exact ⟨fun e => (hm e).elim, fun e => (genMinus_ne_genPlus e).elim⟩
  · exact ⟨fun _ => rfl, fun _ => hp⟩

/-- A function on the two generators takes a value at the generator `-1` only, when it takes it
there and not at the generator `1`. -/
theorem eq_iff_eq_genMinus {α : Type*} {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → α}
    {s : α} (hm : A genMinus = s) (hp : A genPlus ≠ s)
    (x : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle)) : A x = s ↔ x = genMinus := by
  rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => hm⟩
  · exact ⟨fun e => (hp e).elim, fun e => (genMinus_ne_genPlus e.symm).elim⟩

section Inside

variable {w z : Fin 1 → ℂ} {M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ}
  {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ}

/-- With `w` in the bigon, a Maslov grading drops by one from the generator `1` to the generator
`-1`: the bigon has Maslov index one and crosses `w` once. -/
theorem maslov_sub_of_isGrading_bigon (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A) :
    M genMinus - M genPlus = -1 := by
  have h1 := h.1 genMinus genPlus bigonClass 1 (fun _ => 1)
    ((hasClassMaslovIndex_bigon_iff bigonClass 1).2 rfl) fun i => by
      rw [Subsingleton.elim i 0]
      exact (hasClassMultiplicity_bigonClass_iff hw hwi 1).2 rfl
  rw [h1]
  simp [maslovDifference]

/-- With `w` in the bigon and `z` off it, an Alexander grading drops by one from the generator
`1` to the generator `-1`. -/
theorem alexander_sub_of_isGrading_bigon (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hz : ‖z 0‖ < 1 ∧ (z 0).im < 0 ∨ 1 < ‖z 0‖ ∧ (z 0).im ≠ 0)
    (h : IsGrading.model q₁ realAxis puncturedCircle w z standardStructure id M A) :
    A genMinus 0 - A genPlus 0 = -1 := by
  have h1 := h.2.1 genMinus genPlus bigonClass 0 (fun _ => 1) (fun _ => 0)
    (fun i _ => by
      rw [Subsingleton.elim i 0]
      exact (hasClassMultiplicity_bigonClass_iff hw hwi 1).2 rfl)
    (fun i _ => by
      rw [Subsingleton.elim i 0]
      exact (hasClassMultiplicity_bigonClass_iff_of_off hz 0).2 rfl)
  rw [h1, alexanderDifference_id]
  norm_num

/-- The two generators of the bigon complex form a finite set. -/
theorem finite_generators_bigon : Finite ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) :=
  Finite.of_surjective (fun b : Bool => if b then genPlus else genMinus) fun x => by
    rcases eq_genMinus_or_eq_genPlus x with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

end Inside

/-! ##### Two pairs of basepoints on one component, the first basepoint in the bigon -/

section TwoPairs

variable {w z : Fin 2 → ℂ} {M : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → ℤ}
  {A : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) → Fin 1 → ℚ}

/-- With two basepoints, the first in the bigon and the second off it, the differential of
`CF⁻` multiplies the coefficient of the generator `-1` by `U_1` and moves it to the generator
`1`. -/
theorem minusDifferential_apply_two_of_off (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0)
    (c : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin 2) (ZMod 2)) :
    minusDifferential.model q₁ realAxis puncturedCircle w standardStructure c =
      Finsupp.single genPlus (c genMinus * MvPolynomial.X 0) :=
  minusDifferential_apply w (Finsupp.single 0 1) (fun i n => by
    fin_cases i
    · simpa using hasClassMultiplicity_bigonClass_iff hw hwi n
    · simpa using hasClassMultiplicity_bigonClass_iff_of_off hw' n) c

/-- With two basepoints, the first in the bigon and the second off it, the generator `1` is a
cycle of `CF⁻` that is not a boundary. -/
theorem single_genPlus_notMem_range_two (hw : ‖w 0‖ < 1) (hwi : 0 < (w 0).im)
    (hw' : ‖w 1‖ < 1 ∧ (w 1).im < 0 ∨ 1 < ‖w 1‖ ∧ (w 1).im ≠ 0) :
    (Finsupp.single genPlus 1 :
        ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀ MvPolynomial (Fin 2) (ZMod 2)) ∉
      LinearMap.range (minusDifferential.model q₁ realAxis puncturedCircle w standardStructure) := by
  rintro ⟨c, hc⟩
  rw [minusDifferential_apply_two_of_off hw hwi hw'] at hc
  have h1 := congrArg MvPolynomial.constantCoeff (Finsupp.single_injective _ hc)
  rw [map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_one] at h1
  exact zero_ne_one h1

/-- With two basepoints `w`, the difference of the Maslov gradings along a class of disks is
`μ - 2 (n_{w_1} + n_{w_2})`. -/
theorem maslovDifference_two (μ : ℤ) (nw : Fin 2 → ℤ) :
    maslovDifference μ nw = μ - 2 * (nw 0 + nw 1) := by
  simp [maslovDifference, Fin.sum_univ_two]

/-- With two pairs of basepoints on the one component, the symmetric grading is `-s - 1`. -/
theorem alexanderReflection_two (s : Fin 1 → ℚ) :
    alexanderReflection (fun _ : Fin 2 => (0 : Fin 1)) s = fun _ => -s 0 - 1 := by
  funext j
  rw [Subsingleton.elim j 0, alexanderReflection_knot]
  norm_num

end TwoPairs

/-! #### A line and a punctured circle meeting at unequal angles: the corners of the index -/

/-- The line of the complex numbers of imaginary part `1 / 2`, as a family of one curve in the
plane.  It meets the unit circle at `capLeft = exp (5πi/6)` and `capRight = exp (πi/6)`, the
corners of the cap of the unit disk above the line; the angle from the line to the circle is
`π / 3` at the left corner and `2π / 3` at the right one. -/
abbrev chordLine : Fin 1 → Set ℂ := fun _ => {w : ℂ | w.im = 1 / 2}

/-- The two corner angles of the cap are different: `π / 3` at the left corner and `2π / 3` at
the right one, and no other numbers are corner angles there. -/
theorem isCornerAngle_cap_iff (Θ : ℝ) :
    (IsCornerAngle q₁ chordLine puncturedCircle (fun _ => capLeft) Θ ↔ Θ = Real.pi / 3) ∧
      (IsCornerAngle q₁ chordLine puncturedCircle (fun _ => capRight) Θ ↔
        Θ = 2 * Real.pi / 3) :=
  ⟨isCornerAngle_cap_left_iff, isCornerAngle_cap_right_iff⟩

/-- Every class of Whitney disks from the left corner of the cap to the right one has Maslov
index one, and no other Maslov index.  Along the boundary of such a disk the tangent lines of
the two curves turn by `4π / 3` only; the missing `2π / 3` is twice the difference of the two
corner angles, so the corner term of the Maslov index is needed for the value. -/
theorem hasClassMaslovIndex_cap_iff
    (φ : WhitneyClass (torus.model q₁ chordLine) (torus.model q₁ puncturedCircle) (fun _ => capLeft)
      (fun _ => capRight)) (μ : ℤ) :
    HasClassMaslovIndex q₁ chordLine puncturedCircle φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_cap_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_cap_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- In the other direction, from the right corner of the cap to the left one, every class of
Whitney disks has Maslov index minus one, and no other Maslov index. -/
theorem hasClassMaslovIndex_cap_reversed_iff
    (φ : WhitneyClass (torus.model q₁ chordLine) (torus.model q₁ puncturedCircle) (fun _ => capRight)
      (fun _ => capLeft)) (μ : ℤ) :
    HasClassMaslovIndex q₁ chordLine puncturedCircle φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_cap_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_cap_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-! #### The cap: a holomorphic disk between curves that meet at unequal angles is counted

The map `capFun (x + iy) = a(y) x + i φ(y)` of the plane, with `φ` an increasing bijection of
the real line and `a` positive, is a diffeomorphism that preserves the orientation.  It carries
the real axis to the line of imaginary part `1 / 2`, the punctured circle to itself, and the
points `-1` and `1` to the corners of the cap, where the curves meet at the angles `π / 3` and
`2π / 3`.  The almost complex structure `capStructure` is the one that it makes of
multiplication by `i`.  So the holomorphic disks of the cap, for this structure, are the images
of those of the bigon, while their Maslov indices are computed from the curves of the cap, and
need the corner term.
-/

/-- The line of imaginary part `1 / 2` and the unit circle without `-i`, as tori in the first
symmetric product of the plane, meet in the two corners of the cap: there are two generators. -/
theorem torus_chord_puncturedCircle_inter :
    torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle =
      {fun _ => capLeft, fun _ => capRight} :=
  chordTorus_inter_puncturedCircleTorus

/-- The generator at the left corner of the cap. -/
noncomputable abbrev genLeft : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) :=
  ⟨fun _ => capLeft, by rw [torus_chord_puncturedCircle_inter]; simp⟩

/-- The generator at the right corner of the cap. -/
noncomputable abbrev genRight : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) :=
  ⟨fun _ => capRight, by rw [torus_chord_puncturedCircle_inter]; simp⟩

/-- The diffeomorphism of the cap sends the generator `-1` of the bigon to the left corner and
the generator `1` to the right corner. -/
theorem capGeneratorEquiv_gen :
    capGeneratorEquiv genMinus = genLeft ∧ capGeneratorEquiv genPlus = genRight :=
  ⟨Subtype.ext capDiffeomorph_neg_one, Subtype.ext capDiffeomorph_one⟩

/-- Example.  The structure of the cap is a smooth path of almost complex structures on the
plane. -/
theorem isAlmostComplexPath_cap :
    IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) (X := Fin 1 → ℂ) capStructure :=
  isAlmostComplexPath_capStructure

/-- Property (the complex of the cap).  For the structure of the cap, the differential `∂⁻` of
the line of imaginary part `1 / 2` and the punctured circle, with any basepoints, is the
differential of the real axis and the punctured circle for the standard complex structure,
with the basepoints carried back by the diffeomorphism: the holomorphic disks correspond, the
Maslov indices of corresponding classes agree, one from the left generator to the right one,
minus one backwards and zero from a generator to itself, and so do their multiplicities. -/
theorem minusDifferential_cap (w : Fin l → ℂ)
    (v : ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) →₀
      MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential.model q₁ chordLine puncturedCircle w capStructure
        ((Finsupp.domLCongr capGeneratorEquiv :
          (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _) v) =
      (Finsupp.domLCongr capGeneratorEquiv :
        (_ →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)] _)
        (minusDifferential.model q₁ realAxis puncturedCircle (fun i => capInv (w i))
          standardStructure v) := by
  have h := ComplexTransport.minusDifferential_model_domLCongr_of_matchesDisks matchesDisks_cap
    (w := fun i => capInv (w i)) (w' := fun i => capFun (capInv (w i)))
    (fun i => matchesMultiplicity_cap _) v
  simp only [capFun_capInv] at h
  exact h

/-- Property (the gradings of the cap).  The gradings of the complex of the cap are those of
the complex of the bigon with the basepoints carried back. -/
theorem isGrading_cap_iff_bigon (w z : Fin l → ℂ) {r : ℕ} (comp : Fin l → Fin r)
    (M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ) :
    IsGrading.model q₁ chordLine puncturedCircle w z capStructure comp M A ↔
      IsGrading.model q₁ realAxis puncturedCircle (fun i => capInv (w i))
        (fun i => capInv (z i)) standardStructure comp (M ∘ capGeneratorEquiv)
        (A ∘ capGeneratorEquiv) := by
  have h := ComplexTransport.isGrading_model_iff_of_matchesDisks matchesDisks_cap
    (w := fun i => capInv (w i)) (z := fun i => capInv (z i))
    (w' := fun i => capFun (capInv (w i))) (z' := fun i => capFun (capInv (z i)))
    (fun i => matchesMultiplicity_cap _) (fun i => matchesMultiplicity_cap _) comp M A
  simp only [capFun_capInv] at h
  exact h

/-- Property (the hat homology of the cap).  The hat homology of the complex of the cap is that
of the complex of the bigon with the basepoints carried back, in every bidegree. -/
theorem hatLinkHomology_cap_equiv (w z : Fin l → ℂ) {r : ℕ}
    (M : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → ℤ)
    (A : ↥(torus.model q₁ chordLine ∩ torus.model q₁ puncturedCircle) → Fin r → ℚ)
    (e : ℤ) (s : Fin r → ℚ) :
    Nonempty (hatLinkHomology.model q₁ realAxis puncturedCircle (fun i => capInv (w i))
        (fun i => capInv (z i)) standardStructure (M ∘ capGeneratorEquiv)
        (A ∘ capGeneratorEquiv) e s ≃ₗ[ZMod 2]
      hatLinkHomology.model q₁ chordLine puncturedCircle w z capStructure M A e s) := by
  have hw : (fun i => capFun (capInv (w i))) = w := funext fun i => capFun_capInv _
  have hz : (fun i => capFun (capInv (z i))) = z := funext fun i => capFun_capInv _
  have h := ComplexTransport.hatLinkHomologyEquivOfMatchesDisks matchesDisks_cap
    (w := fun i => capInv (w i)) (z := fun i => capInv (z i))
    (w' := fun i => capFun (capInv (w i))) (z' := fun i => capFun (capInv (z i)))
    (fun i => matchesMultiplicity_cap _) (fun i => matchesMultiplicity_cap _) M A e s
  rw [hw, hz] at h
  exact ⟨h⟩

/-- The differential of `CF⁻` of the cap vanishes on the generator at the right corner: the
classes of disks from the right corner to the left one have Maslov index minus one, and those
from the right corner to itself have Maslov index zero. -/
theorem minusDifferential_genRight (w : Fin l → ℂ) :
    minusDifferential.model q₁ chordLine puncturedCircle w capStructure
      (Finsupp.single genRight 1) = 0 := by
  have h := minusDifferential_cap w (Finsupp.single genPlus 1)
  rw [minusDifferential_genPlus, Finsupp.domLCongr_single, capGeneratorEquiv_gen.2,
    map_zero] at h
  exact h

end Plane

/-! ### The symmetric square of the plane: curves matched crosswise

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the lines
`Im w = 0` and `Im w = 2` as the first family of curves and the line `Re w = 2` and the unit
circle without the point `-i` as the second.  The two tori meet in the unordered pairs
`{1, 2 + 2i}` and `{-1, 2 + 2i}`; each of them has one point on the first line and on the circle
and the other on the second line and on the vertical line, so the curves of the two families are
matched crosswise.  Here the quotient map of the symmetric product, the determinant of the images
of two tangent vectors and the sum of two corner angles enter the Maslov index.
-/

section SymmetricSquare

open Complex Metric VietaModel

open VietaModel (vieta)

/-- The lines `Im w = 0` and `Im w = 2` of the plane. -/
abbrev twoLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 2}]

/-- The line `Re w = 2` of the plane and the unit circle without the point `-i`. -/
abbrev lineAndCircle : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 2}, {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}]

/-- The two tori meet in exactly two points of the symmetric square: the unordered pairs
`{1, 2 + 2i}` and `{-1, 2 + 2i}`. -/
theorem torus_twoLines_inter_torus_lineAndCircle :
    torus.model vieta twoLines ∩ torus.model vieta lineAndCircle =
      {vieta ![1, 2 + 2 * I], vieta ![-1, 2 + 2 * I]} :=
  torus_alphaLines_inter_torus_betaCurves

/-- At both points the curves are matched crosswise: `±1` lies on the first line and on the
circle, which is the second curve of its family, and not on the first curve of that family;
`2 + 2i` lies on the second line and on the vertical line. -/
theorem mem_twoLines_inter_lineAndCircle {e : ℂ} (he : e = 1 ∨ e = -1) :
    e ∈ twoLines 0 ∩ lineAndCircle 1 ∧ e ∉ lineAndCircle 0 ∧
      (2 + 2 * I : ℂ) ∈ twoLines 1 ∩ lineAndCircle 0 := by
  rcases he with rfl | rfl
  · refine ⟨⟨by simp, by simp, fun h => ?_⟩, by norm_num, by simp, by simp⟩
    simpa using congrArg Complex.re h
  · refine ⟨⟨by simp, by simp, fun h => ?_⟩, by norm_num, by simp, by simp⟩
    simpa using congrArg Complex.re h

/-- In the other direction, from `{1, 2 + 2i}` to `{-1, 2 + 2i}`, every class has Maslov index
minus one, and no other Maslov index. -/
theorem hasClassMaslovIndex_pair_reversed_iff
    (φ : WhitneyClass (torus.model vieta twoLines) (torus.model vieta lineAndCircle)
      (vieta ![1, 2 + 2 * I]) (vieta ![-1, 2 + 2 * I])) (μ : ℤ) :
    HasClassMaslovIndex vieta twoLines lineAndCircle φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-- From one of the two points to itself, every class has Maslov index zero, and no other
Maslov index. -/
theorem hasClassMaslovIndex_pair_same_iff {e : ℂ} (he : e = 1 ∨ e = -1)
    (φ : WhitneyClass (torus.model vieta twoLines) (torus.model vieta lineAndCircle)
      (vieta ![e, 2 + 2 * I]) (vieta ![e, 2 + 2 * I])) (μ : ℤ) :
    HasClassMaslovIndex vieta twoLines lineAndCircle φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_zero_of_isWhitneyDisk he h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_zero_of_isWhitneyDisk he h).2 rfl⟩

end SymmetricSquare

/-! ### The symmetric square of the plane: a disk through the diagonal

Take the lines `Im w = 0` and `Im w = 1 / 2` as the first family of curves, and the vertical
diameter of the open unit disk and the unit circle without the point `-i` as the second.  The
point `i / 2`, on the second line and on the diameter, lies inside the upper half disk, the bigon
between the first line and the circle with the corners `±1`.  A disk from `{-1, i / 2}` to
`{1, i / 2}` whose first point sweeps the bigon while the second stays at `i / 2` passes through
the diagonal of the symmetric square, where the two points of a pair coincide and the derivative
of the quotient map is not invertible.  Along its boundary the difference of the two points
turns once around zero.  This enters the rotation of the tangent planes of the tori through the
derivative of the quotient map and adds two to the Maslov index one of the bigon.
-/

section Diagonal

open Complex Metric VietaModel

open VietaModel (vieta)

/-- The lines `Im w = 0` and `Im w = 1 / 2` of the plane. -/
abbrev closeLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 1 / 2}]

/-- The vertical diameter of the open unit disk and the unit circle without the point `-i`. -/
abbrev diameterAndCircle : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 0 ∧ ‖w‖ < 1}, {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}]

/-- The unordered pairs `{1, i / 2}` and `{-1, i / 2}` lie on both tori: `±1` is on the first
line and on the circle, `i / 2` on the second line and on the diameter. -/
theorem mem_torus_closeLines_inter_torus_diameterAndCircle {e : ℂ} (he : e = 1 ∨ e = -1) :
    vieta ![e, I / 2] ∈ torus.model vieta closeLines ∩ torus.model vieta diameterAndCircle := by
  have hem : e ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rcases he with rfl | rfl
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
  refine ⟨⟨![e, I / 2], forall_mem_nearLines_iff.2 ⟨?_, by simp⟩, rfl⟩,
    ![I / 2, e], forall_mem_diameterCurves_iff.2 ⟨I_div_two_mem_diameter, hem⟩, vieta_swap _ _⟩
  rcases he with rfl | rfl <;> simp

/-- In the other direction, from `{1, i / 2}` to `{-1, i / 2}`, every class has Maslov index
minus three, and no other Maslov index. -/
theorem hasClassMaslovIndex_inside_reversed_iff
    (φ : WhitneyClass (torus.model vieta closeLines) (torus.model vieta diameterAndCircle)
      (vieta ![1, I / 2]) (vieta ![-1, I / 2])) (μ : ℤ) :
    HasClassMaslovIndex vieta closeLines diameterAndCircle φ μ ↔ μ = -3 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_inside_iff_neg_three_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_inside_iff_neg_three_of_isWhitneyDisk h).2 rfl⟩

end Diagonal

/-! ### The symmetric square of the plane: a rectangle of a grid

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the
horizontal lines `Im w = 0`, `Im w = 1` as the first family of curves and the vertical lines
`Re w = 0`, `Re w = 1` as the second, as in a grid diagram.  The two tori meet in the two
unordered pairs of opposite corners of the unit square, `{0, 1 + i}` and `{1, i}`.  The domain
of a disk from the first pair to the second is the unit square: along the first boundary arc
its two points run along the lower and the upper side, along the second arc along the left and
the right side.  Such a disk has Maslov index one, the index of an empty rectangle of a grid
diagram.  Along its boundary the square `(P₀ - P₁)²` of the difference of the two points turns
once around zero; this enters the index through the derivative of the quotient map, and the
tangent vectors of the lines, which are constant, do not see it.
-/

section GridRectangle

open Complex Metric VietaModel SquareModel

open VietaModel (vieta)

/-- The horizontal lines `Im w = 0` and `Im w = 1` of the plane. -/
abbrev horizontalLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 1}]

/-- The vertical lines `Re w = 0` and `Re w = 1` of the plane. -/
abbrev verticalLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 0}, {w : ℂ | w.re = 1}]

/-- The two tori meet in exactly two points of the symmetric square: the unordered pairs
`{0, 1 + i}` and `{1, i}` of opposite corners of the unit square. -/
theorem torus_horizontalLines_inter_torus_verticalLines :
    torus.model vieta horizontalLines ∩ torus.model vieta verticalLines =
      {vieta ![0, 1 + I], vieta ![1, I]} :=
  torus_hLines_inter_torus_vLines

/-- The two points are different: the products of the two pairs are `0` and `i`. -/
theorem vieta_corners_ne : vieta ![0, 1 + I] ≠ vieta ![1, I] := by
  intro h
  have h1 := congrFun h 1
  simp [vieta] at h1
  exact I_ne_zero h1.symm

/-- Every class of Whitney disks from `{0, 1 + i}` to `{1, i}` has Maslov index one, and no
other Maslov index: the Maslov index of a rectangle. -/
theorem hasClassMaslovIndex_rectangle_iff
    (φ : WhitneyClass (torus.model vieta horizontalLines) (torus.model vieta verticalLines)
      (vieta ![0, 1 + I]) (vieta ![1, I])) (μ : ℤ) :
    HasClassMaslovIndex vieta horizontalLines verticalLines φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- There is such a class: the class of the disk with the sum `1 + i` and the product
`x √(1 - y²) / 4 + i (1 + y) / 2` at `z = x + i y`, whose two points are `m` and `1 - m + i`
along the first boundary arc and `i m` and `1 + i (1 - m)` along the second, for
`m = (1 + y) / 2`. -/
theorem exists_hasClassMaslovIndex_rectangle :
    ∃ φ : WhitneyClass (torus.model vieta horizontalLines) (torus.model vieta verticalLines)
      (vieta ![0, 1 + I]) (vieta ![1, I]),
      HasClassMaslovIndex vieta horizontalLines verticalLines φ 1 :=
  ⟨Quot.mk _ ⟨squareDisk, isWhitneyDisk_squareDisk⟩,
    (hasClassMaslovIndex_rectangle_iff _ 1).2 rfl⟩

/-- In the other direction, from `{1, i}` to `{0, 1 + i}`, every class has Maslov index minus
one, and no other Maslov index. -/
theorem hasClassMaslovIndex_rectangle_reversed_iff
    (φ : WhitneyClass (torus.model vieta horizontalLines) (torus.model vieta verticalLines)
      (vieta ![1, I]) (vieta ![0, 1 + I])) (μ : ℤ) :
    HasClassMaslovIndex vieta horizontalLines verticalLines φ μ ↔ μ = -1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_neg_one_of_isWhitneyDisk h).2 rfl⟩

/-- From one of the two pairs of corners to itself, every class has Maslov index zero, and no
other Maslov index. -/
theorem hasClassMaslovIndex_rectangle_same_iff {e : Fin 2 → ℂ}
    (he : e = ![0, 1 + I] ∨ e = ![1, I])
    (φ : WhitneyClass (torus.model vieta horizontalLines) (torus.model vieta verticalLines)
      (vieta e) (vieta e)) (μ : ℤ) :
    HasClassMaslovIndex vieta horizontalLines verticalLines φ μ ↔ μ = 0 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_iff_zero_of_isWhitneyDisk he h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_iff_zero_of_isWhitneyDisk he h).2 rfl⟩

end GridRectangle

/-! ### The symmetric square of the plane: the sum of two corner angles

Take the line `Im w = 1 / 2`, which cuts a cap from the unit disk, and the line `Im w = 2` as
the first family of curves, and the line `Re w = 2` and the unit circle without the point `-i`
as the second.  At the pair `{e, 2 + 2i}`, for `e` one of the corners `capLeft`, `capRight` of
the cap, the corner angle is the sum of the angle from the line to the circle at `e`, which is
`π / 3` on the left and `2π / 3` on the right, and of the right angle at `2 + 2i`.  Along a disk
from the left pair to the right pair the boundary arcs contribute `4π / 3` to `2π` times the
Maslov index and the corners the remaining `2π / 3`, all of it at the point of the pair on the
first line.  The two lines are listed in both orders, so that this point is the first or the
second of the pair: a corner term taken at one of the two points only would lose it in one of
the two cases.
-/

section CornerSum

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- The line `Im w = 1 / 2` of the cap and the line `Im w = 2`. -/
abbrev chordAndLine : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 1 / 2}, {w : ℂ | w.im = 2}]

/-- The line `Im w = 2` and the line `Im w = 1 / 2` of the cap: the same lines in the other
order. -/
abbrev lineAndChord : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 2}, {w : ℂ | w.im = 1 / 2}]

/-- The corner angles in the symmetric square are sums over the two points of a pair: at
`{capLeft, 2 + 2i}` the angle `π / 3` of the cap plus a right angle, at `{capRight, 2 + 2i}` the
angle `2π / 3` plus a right angle, and no other numbers are corner angles there. -/
theorem isCornerAngle_chordAndLine_iff (Θ : ℝ) :
    (IsCornerAngle vieta chordAndLine lineAndCircle (vieta ![capLeft, 2 + 2 * I]) Θ ↔
        Θ = 5 * Real.pi / 6) ∧
      (IsCornerAngle vieta chordAndLine lineAndCircle (vieta ![capRight, 2 + 2 * I]) Θ ↔
        Θ = 7 * Real.pi / 6) := by
  constructor
  · rw [show 5 * Real.pi / 6 = Real.pi / 3 + Real.pi / 2 by ring, ← lineAngle_one_I_mul_capLeft]
    exact isCornerAngle_capLines_iff (Or.inl rfl)
  · rw [show 7 * Real.pi / 6 = 2 * Real.pi / 3 + Real.pi / 2 by ring,
      ← lineAngle_one_I_mul_capRight]
    exact isCornerAngle_capLines_iff (Or.inr rfl)

/-- With the two lines in the other order the corner angles are the same sums, the cap now
contributing the second term. -/
theorem isCornerAngle_lineAndChord_iff (Θ : ℝ) :
    (IsCornerAngle vieta lineAndChord lineAndCircle (vieta ![2 + 2 * I, capLeft]) Θ ↔
        Θ = 5 * Real.pi / 6) ∧
      (IsCornerAngle vieta lineAndChord lineAndCircle (vieta ![2 + 2 * I, capRight]) Θ ↔
        Θ = 7 * Real.pi / 6) := by
  constructor
  · rw [show 5 * Real.pi / 6 = Real.pi / 2 + Real.pi / 3 by ring, ← lineAngle_one_I_mul_capLeft]
    exact isCornerAngle_capLinesSwap_iff (Or.inl rfl)
  · rw [show 7 * Real.pi / 6 = Real.pi / 2 + 2 * Real.pi / 3 by ring,
      ← lineAngle_one_I_mul_capRight]
    exact isCornerAngle_capLinesSwap_iff (Or.inr rfl)

/-- Every class of Whitney disks from `{capLeft, 2 + 2i}` to `{capRight, 2 + 2i}` has Maslov
index one, and no other Maslov index: the boundary arcs give two thirds of it and the two
corner angles at the corners of the cap, the first terms of the sums, one third. -/
theorem hasClassMaslovIndex_chordAndLine_iff
    (φ : WhitneyClass (torus.model vieta chordAndLine) (torus.model vieta lineAndCircle)
      (vieta ![capLeft, 2 + 2 * I]) (vieta ![capRight, 2 + 2 * I])) (μ : ℤ) :
    HasClassMaslovIndex vieta chordAndLine lineAndCircle φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_capLines_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_capLines_iff_one_of_isWhitneyDisk h).2 rfl⟩

/-- With the two lines in the other order, every class of Whitney disks from
`{2 + 2i, capLeft}` to `{2 + 2i, capRight}` has Maslov index one, and no other Maslov index:
here the corners of the cap give the second terms of the sums. -/
theorem hasClassMaslovIndex_lineAndChord_iff
    (φ : WhitneyClass (torus.model vieta lineAndChord) (torus.model vieta lineAndCircle)
      (vieta ![2 + 2 * I, capLeft]) (vieta ![2 + 2 * I, capRight])) (μ : ℤ) :
    HasClassMaslovIndex vieta lineAndChord lineAndCircle φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (hasMaslovIndex_capLinesSwap_iff_one_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (hasMaslovIndex_capLinesSwap_iff_one_of_isWhitneyDisk h).2 rfl⟩

end CornerSum

/-! ### The symmetric square of the plane: two caps at once

Take the lines `Im w = 1 / 2` and `Im w = 11 / 2` as the first family of curves, and the unit
circle without the point `-i` and its translate by `10 + 5i` as the second: each line cuts a cap
from its circle, and the two caps are far apart.  The two tori meet in the four unordered pairs
of a corner of the first cap and a corner of the second.  The corner angle at such a pair is
the sum of the angles at its two points, `π / 3` at a left corner and `2π / 3` at a right one.
Along a disk from the pair of the left corners to the pair of the right corners each of the two
points gives `4π / 3` along the boundary arcs and `2π / 3` at its corners, so that the Maslov
index is two, the sum of the indices of the two caps; a disk that moves one of the two points
only has Maslov index one, whichever point it moves.
-/

section TwoCaps

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- The lines `Im w = 1 / 2` and `Im w = 11 / 2`, the chords of the two caps. -/
abbrev twoChords : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 1 / 2}, {w : ℂ | w.im = 11 / 2}]

/-- The unit circle without the point `-i`, and its translate by `10 + 5i`. -/
abbrev twoCircles : Fin 2 → Set ℂ :=
  ![{w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}, {w : ℂ | ‖w - (10 + 5 * I)‖ = 1 ∧ w - (10 + 5 * I) ≠ -I}]

/-- The corner angles at three of the four pairs of corners, and no other numbers are corner
angles there: `π / 3 + π / 3` at the two left corners, `2π / 3 + 2π / 3` at the two right
corners, and `2π / 3 + π / 3` at the right corner of the first cap and the left corner of the
second. -/
theorem isCornerAngle_twoCaps_iff (Θ : ℝ) :
    (IsCornerAngle vieta twoChords twoCircles (vieta ![capLeft, 10 + 5 * I + capLeft]) Θ ↔
        Θ = 2 * Real.pi / 3) ∧
      (IsCornerAngle vieta twoChords twoCircles
          (vieta ![capRight, 10 + 5 * I + capRight]) Θ ↔ Θ = 4 * Real.pi / 3) ∧
      (IsCornerAngle vieta twoChords twoCircles
          (vieta ![capRight, 10 + 5 * I + capLeft]) Θ ↔ Θ = Real.pi) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 by ring, ← lineAngle_one_I_mul_capLeft]
    exact DoubleCap.isCornerAngle_iff (Or.inl rfl) (Or.inl rfl)
  · rw [show 4 * Real.pi / 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 by ring,
      ← lineAngle_one_I_mul_capRight]
    exact DoubleCap.isCornerAngle_iff (Or.inr rfl) (Or.inr rfl)
  · rw [show Real.pi = 2 * Real.pi / 3 + Real.pi / 3 by ring, ← lineAngle_one_I_mul_capRight,
      ← lineAngle_one_I_mul_capLeft]
    exact DoubleCap.isCornerAngle_iff (Or.inr rfl) (Or.inl rfl)

/-- Every class of Whitney disks from the pair of the left corners of the two caps to the pair
of their right corners has Maslov index two, and no other Maslov index. -/
theorem hasClassMaslovIndex_twoCaps_iff
    (φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capRight, 10 + 5 * I + capRight]))
    (μ : ℤ) : HasClassMaslovIndex vieta twoChords twoCircles φ μ ↔ μ = 2 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (DoubleCap.hasMaslovIndex_iff_two_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (DoubleCap.hasMaslovIndex_iff_two_of_isWhitneyDisk h).2 rfl⟩

/-- There is such a class: the class of the disk whose two points sweep the two caps at the
same time. -/
theorem exists_hasClassMaslovIndex_twoCaps :
    ∃ φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capRight, 10 + 5 * I + capRight]),
      HasClassMaslovIndex vieta twoChords twoCircles φ 2 :=
  ⟨Quot.mk _ ⟨DoubleCap.translatePairDisk capDisk capDisk, DoubleCap.isWhitneyDisk_doubleCapDisk⟩,
    (hasClassMaslovIndex_twoCaps_iff _ 2).2 rfl⟩

/-- In the other direction, from the pair of the right corners to the pair of the left corners,
every class has Maslov index minus two, and no other Maslov index. -/
theorem hasClassMaslovIndex_twoCaps_reversed_iff
    (φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capRight, 10 + 5 * I + capRight]) (vieta ![capLeft, 10 + 5 * I + capLeft]))
    (μ : ℤ) : HasClassMaslovIndex vieta twoChords twoCircles φ μ ↔ μ = -2 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (DoubleCap.hasMaslovIndex_iff_neg_two_of_isWhitneyDisk h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (DoubleCap.hasMaslovIndex_iff_neg_two_of_isWhitneyDisk h).2 rfl⟩

/-- Every class of Whitney disks that takes the point of the first cap from its left corner to
its right corner, and the point of the second cap from its left corner back to it, has Maslov
index one, and no other Maslov index. -/
theorem hasClassMaslovIndex_firstCap_iff
    (φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capRight, 10 + 5 * I + capLeft]))
    (μ : ℤ) : HasClassMaslovIndex vieta twoChords twoCircles φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (DoubleCap.hasMaslovIndex_iff_one_of_isWhitneyDisk_first h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (DoubleCap.hasMaslovIndex_iff_one_of_isWhitneyDisk_first h).2 rfl⟩

/-- There is such a class: the first point sweeps its cap and the second stays at its corner. -/
theorem exists_hasClassMaslovIndex_firstCap :
    ∃ φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capRight, 10 + 5 * I + capLeft]),
      HasClassMaslovIndex vieta twoChords twoCircles φ 1 :=
  ⟨Quot.mk _ ⟨DoubleCap.translatePairDisk capDisk (ContinuousMap.const _ capLeft),
    DoubleCap.isWhitneyDisk_firstCapDisk⟩, (hasClassMaslovIndex_firstCap_iff _ 1).2 rfl⟩

/-- The same for the second cap: every class of Whitney disks that takes the point of the
second cap from its left corner to its right corner, and the point of the first cap from its
left corner back to it, has Maslov index one, and no other Maslov index. -/
theorem hasClassMaslovIndex_secondCap_iff
    (φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capLeft, 10 + 5 * I + capRight]))
    (μ : ℤ) : HasClassMaslovIndex vieta twoChords twoCircles φ μ ↔ μ = 1 := by
  constructor
  · rintro ⟨U, h, -, hμ⟩
    exact (DoubleCap.hasMaslovIndex_iff_one_of_isWhitneyDisk_second h).1 hμ
  · rintro rfl
    induction φ using Quot.ind with
    | _ uh =>
      obtain ⟨U, h⟩ := uh
      exact ⟨U, h, rfl, (DoubleCap.hasMaslovIndex_iff_one_of_isWhitneyDisk_second h).2 rfl⟩

/-- There is such a class: the second point sweeps its cap and the first stays at its corner. -/
theorem exists_hasClassMaslovIndex_secondCap :
    ∃ φ : WhitneyClass (torus.model vieta twoChords) (torus.model vieta twoCircles)
      (vieta ![capLeft, 10 + 5 * I + capLeft]) (vieta ![capLeft, 10 + 5 * I + capRight]),
      HasClassMaslovIndex vieta twoChords twoCircles φ 1 :=
  ⟨Quot.mk _ ⟨DoubleCap.translatePairDisk (ContinuousMap.const _ capLeft) capDisk,
    DoubleCap.isWhitneyDisk_secondCapDisk⟩, (hasClassMaslovIndex_secondCap_iff _ 1).2 rfl⟩

end TwoCaps

/-! ### The relative Maslov grading in these models

With no basepoints, the first clause of a grading says that the Maslov gradings of two
generators differ by the Maslov index of every class of Whitney disks that joins them.  So the
values of the Maslov index found above are values of the relative Maslov grading of the
complexes without basepoints: in the plane for the cap, and in the symmetric square for the
curves matched crosswise, the disk through the diagonal, the rectangle of a grid, the two
corner angles in either order of the lines, and the two caps.
-/

section RelativeGrading

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- Property.  Without basepoints, the Maslov gradings of two generators that are joined by a
class of Whitney disks differ by the Maslov index of the class. -/
theorem maslov_sub_eq_of_isGrading {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X}
    {a b : Fin d → Set S} {w z : Fin 0 → S}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {r : ℕ} {comp : Fin 0 → Fin r} {M : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    {A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ} (h : IsGrading.model q a b w z J comp M A)
    {p p' : X} {μ : ℤ}
    (hφ : ∃ φ : WhitneyClass (torus.model q a) (torus.model q b) p p', HasClassMaslovIndex q a b φ μ)
    {x y : ↥(torus.model q a ∩ torus.model q b)} (hx : (x : X) = p) (hy : (y : X) = p') :
    M x - M y = μ := by
  obtain ⟨φ, hφ⟩ := hφ
  subst hx hy
  rw [h.1 x y φ μ (fun i => i.elim0) hφ fun i => i.elim0]
  simp [maslovDifference]

variable {r : ℕ} {comp : Fin 0 → Fin r}

variable {J : ℝ → ∀ x : Fin 2 → ℂ,
  TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x} {w z : Fin 0 → ℂ}

end RelativeGrading

/-! ### A disk has at most one Maslov index

The Maslov index of a disk is computed from a trivialisation of the tangent bundle along the
disk, from tuples of points of the curves over its boundary with tangent vectors there, from
continuous lifts of the angles of the resulting determinants, and from tangent vectors at the
two corners.  For curves as in a Heegaard diagram none of these choices matters.  The tuple over
a boundary point is determined, the curves of a family being disjoint; tangent vectors of a
curve at a point are real multiples of each other, which changes the determinant by a real
factor; and the quotient of the determinants of two trivialisations is continuous and without
zeros on the closed disk, so that its argument does not turn along the boundary circle.
-/

section Unique

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- Property.  For a symmetric product and two families of curves, each of pairwise disjoint
curves, such that the curves of the first family and the union of the curves of the second have
tangent lines and cross transversally, a disk has at most one Maslov index: the index does not
depend on the trivialisation, on the tuples of points and the tangent vectors over the
boundary, on the lifts of the angles or on the tangent vectors at the corners. -/
theorem hasMaslovIndex_unique_of_transverse {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → S) → X}
    (hq : IsSymmetricProduct q) {a b : Fin d → Set S}
    (ha : Pairwise (Function.onFun Disjoint a)) (hb : Pairwise (Function.onFun Disjoint b))
    (hta : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (a k) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htb : ∀ p τ τ', IsTangentVector (⋃ j, b j) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      ∃ r : ℝ, τ' = r * τ)
    (htr : ∀ k p τ τ', IsTangentVector (a k) p τ → IsTangentVector (⋃ j, b j) p τ' → τ ≠ 0 →
      τ' ≠ 0 → (τ' / τ).im ≠ 0)
    {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ μ' : ℤ}
    (h : HasMaslovIndex q a b x y u μ) (h' : HasMaslovIndex q a b x y u μ') : μ = μ' :=
  MaslovUnique.hasMaslovIndex_unique hq ha hb hta htb htr h h'

/-- The tangent vectors of the horizontal lines `Im w = 0` and `Im w = 1` are the real
numbers. -/
theorem isTangentVector_horizontalLines {k : Fin 2} {p τ : ℂ}
    (h : IsTangentVector (horizontalLines k) p τ) : ∃ r : ℝ, τ = r * 1 := by
  have hp : p ∈ horizontalLines k := by
    obtain ⟨γ, h0, hγ, -, -⟩ := h
    rw [← h0]
    exact hγ 0
  fin_cases k
  · exact (isTangentVector_horizontal_iff_exists (c := 0) hp).1 h
  · exact (isTangentVector_horizontal_iff_exists (c := 1) hp).1 h

/-- The tangent vectors of the union of the vertical lines `Re w = 0` and `Re w = 1` are the
real multiples of `i`. -/
theorem isTangentVector_iUnion_verticalLines {p τ : ℂ}
    (h : IsTangentVector (⋃ j, verticalLines j) p τ) : ∃ r : ℝ, τ = r * I := by
  have hp : p ∈ ⋃ j, verticalLines j := by
    obtain ⟨γ, h0, hγ, -, -⟩ := h
    rw [← h0]
    exact hγ 0
  have hc : ∀ c : ℝ, closure {w : ℂ | w.re = c} = {w : ℂ | w.re = c} := fun c =>
    (isClosed_eq Complex.continuous_re continuous_const).closure_eq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hp
  fin_cases j
  · have hp0 : p.re = 0 := hj
    refine (isTangentVector_vertical_iff_exists (c := 0) hp0).1
      ((isTangentVector_iUnion_iff_zero (b := verticalLines) hj ?_).1 h)
    change p ∉ closure {w : ℂ | w.re = 1}
    rw [hc]
    change ¬ p.re = 1
    rw [hp0]
    exact zero_ne_one
  · have hp1 : p.re = 1 := hj
    refine (isTangentVector_vertical_iff_exists (c := 1) hp1).1
      ((isTangentVector_iUnion_iff_one (b := verticalLines) hj ?_).1 h)
    change p ∉ closure {w : ℂ | w.re = 0}
    rw [hc]
    change ¬ p.re = 0
    rw [hp1]
    exact one_ne_zero

/-- Example.  The horizontal lines `Im w = 0`, `Im w = 1` and the vertical lines `Re w = 0`,
`Re w = 1` of a grid, in the symmetric square of the plane, are such families: between any two
points, a disk has at most one Maslov index. -/
theorem hasMaslovIndex_grid_unique {x y : Fin 2 → ℂ} {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    {μ μ' : ℤ} (h : HasMaslovIndex vieta horizontalLines verticalLines x y U μ)
    (h' : HasMaslovIndex vieta horizontalLines verticalLines x y U μ') : μ = μ' := by
  have ha : Pairwise (Function.onFun Disjoint horizontalLines) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun w (h0 : w.im = 0) (h1 : w.im = 1) =>
        zero_ne_one (h0.symm.trans h1)
    · exact Set.disjoint_left.2 fun w (h1 : w.im = 1) (h0 : w.im = 0) =>
        zero_ne_one (h0.symm.trans h1)
    · exact absurd rfl hij
  have hb : Pairwise (Function.onFun Disjoint verticalLines) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.2 fun w (h0 : w.re = 0) (h1 : w.re = 1) =>
        zero_ne_one (h0.symm.trans h1)
    · exact Set.disjoint_left.2 fun w (h1 : w.re = 1) (h0 : w.re = 0) =>
        zero_ne_one (h0.symm.trans h1)
    · exact absurd rfl hij
  refine hasMaslovIndex_unique_of_transverse SymmetricProductSanity.isSymmetricProduct_vieta
    ha hb ?_ ?_ ?_ h h'
  · intro k p τ τ' h1 h2 h0
    obtain ⟨r, rfl⟩ := isTangentVector_horizontalLines h1
    obtain ⟨r', rfl⟩ := isTangentVector_horizontalLines h2
    have hr : (r : ℂ) ≠ 0 := fun hr => h0 (by rw [hr, zero_mul])
    exact ⟨r' / r, by push_cast; field_simp⟩
  · intro p τ τ' h1 h2 h0
    obtain ⟨r, rfl⟩ := isTangentVector_iUnion_verticalLines h1
    obtain ⟨r', rfl⟩ := isTangentVector_iUnion_verticalLines h2
    have hr : (r : ℂ) ≠ 0 := fun hr => h0 (by rw [hr, zero_mul])
    exact ⟨r' / r, by push_cast; field_simp⟩
  · intro k p τ τ' h1 h2 h0 h0'
    obtain ⟨r, rfl⟩ := isTangentVector_horizontalLines h1
    obtain ⟨s, rfl⟩ := isTangentVector_iUnion_verticalLines h2
    have hr : r ≠ 0 := fun hr => h0 (by rw [hr]; simp)
    have hs : s ≠ 0 := fun hs => h0' (by rw [hs]; simp)
    have e : (s : ℂ) * I / (r * 1) = ((s / r : ℝ) : ℂ) * I := by
      push_cast
      field_simp
    rw [e, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    exact div_ne_zero hs hr

end Unique

/-! ### A class of disks has at most one multiplicity

The multiplicity of a class of disks at a point is the intersection number, with the divisor of
the point, of a representative that crosses the divisor transversally.  In a symmetric product
of the plane, the product of the differences of the entries of a tuple and the point is a
function on the symmetric product that vanishes exactly on the divisor, with a transverse zero
of the sign of the crossing at every transverse crossing of a disk.  The intersection number is
then the number of turns of this function along the boundary of the disk, which does not change
along a homotopy of Whitney disks when the point lies off the curves.
-/

section Multiplicity

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-- Property.  In a symmetric product of the plane, a class of Whitney disks between the tori
of two families of curves has at most one multiplicity at a point off the curves: the
intersection number with the divisor of the point does not depend on the transverse
representative of the class. -/
theorem hasClassMultiplicity_unique_of_plane {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → ℂ) → X} (hq : IsSymmetricProduct q)
    {a b : Fin d → Set ℂ} {p : ℂ} (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) {x y : X}
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y} {n n' : ℤ}
    (h : HasClassMultiplicity q a b p φ n) (h' : HasClassMultiplicity q a b p φ n') :
    n = n' := by
  obtain ⟨u, hu, rfl, hn⟩ := h
  obtain ⟨v, hv, hφ, hn'⟩ := h'
  exact MultiplicityUnique.hasMultiplicity_unique_of_homotopicWith hq.2.2.2.2.1 hq.2.2.2.2.2
    hpa hpb ((WhitneyClass.mk_eq_mk_iff ⟨u, hu⟩ ⟨v, hv⟩).1 hφ.symm) hn hn'

/-- Example.  For the horizontal lines `Im w = 0`, `Im w = 1` and the vertical lines
`Re w = 0`, `Re w = 1` of a grid, in the symmetric square of the plane, a class of disks has at
most one multiplicity at a point off the four lines. -/
theorem hasClassMultiplicity_grid_unique {p : ℂ} (h0 : p.im ≠ 0) (h1 : p.im ≠ 1)
    (h0' : p.re ≠ 0) (h1' : p.re ≠ 1) {x y : Fin 2 → ℂ}
    {φ : WhitneyClass (torus.model vieta horizontalLines) (torus.model vieta verticalLines) x y}
    {n n' : ℤ} (h : HasClassMultiplicity vieta horizontalLines verticalLines p φ n)
    (h' : HasClassMultiplicity vieta horizontalLines verticalLines p φ n') : n = n' := by
  refine hasClassMultiplicity_unique_of_plane
    SymmetricProductSanity.isSymmetricProduct_vieta (fun k => ?_) (fun k => ?_) h h'
  · fin_cases k
    · exact h0
    · exact h1
  · fin_cases k
    · exact h0'
    · exact h1'

/-- Property.  In a symmetric product of the plane with the basepoints off the curves, the
condition under which `∂⁻` counts a class for the monomial `U^k` says no more than
`n_{w_i}(φ) = k_i` for every `i`: the class has multiplicity `k_i` at `w_i`. -/
theorem forall_hasClassMultiplicity_iff_of_plane {d l : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {q : (Fin d → ℂ) → X} (hq : IsSymmetricProduct q)
    {a b : Fin d → Set ℂ} {w : Fin l → ℂ} (hwa : ∀ i k, w i ∉ a k) (hwb : ∀ i k, w i ∉ b k)
    {x y : X} {φ : WhitneyClass (torus.model q a) (torus.model q b) x y} (k : Fin l →₀ ℕ) :
    (∀ i (n : ℤ), HasClassMultiplicity q a b (w i) φ n ↔ n = k i) ↔
      ∀ i, HasClassMultiplicity q a b (w i) φ (k i) :=
  ⟨fun h i => (h i _).2 rfl, fun h i _ => ⟨fun hn =>
    hasClassMultiplicity_unique_of_plane hq (hwa i) (hwb i) hn (h i), fun hn => hn ▸ h i⟩⟩

/-- Property (the differential of the sources).  In a symmetric product of the plane with the
basepoints off the curves, when a class of Maslov index one has no other Maslov index, the
coefficient of `U^k · y` in `∂⁻ x` is the number modulo two of the holomorphic disks from `x` to
`y` in the classes of Maslov index one with multiplicity `k_i` at `w_i` for every `i`. -/
theorem coeff_minusDifferential_single_of_plane {d l : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → ℂ) → X}
    (hq : IsSymmetricProduct q)
    {a b : Fin d → Set ℂ} {w : Fin l → ℂ} (hwa : ∀ i k, w i ∉ a k) (hwb : ∀ i k, w i ∉ b k)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b), (Function.support fun k : Fin l →₀ ℕ =>
      diskCount q a b J (x : X) (y : X) fun φ =>
        (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i).Finite)
    (hμ : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      HasClassMaslovIndex q a b φ 1 → ∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1)
    (x y : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (minusDifferential.model q a b w J (Finsupp.single x 1) y) =
      diskCount q a b J (x : X) (y : X) fun φ =>
        ∀ i, HasClassMultiplicity q a b (w i) φ (k i) := by
  rw [coeff_minusDifferential_single q a b w J hfin]
  exact diskCount_congr q a b J fun φ h1 => ⟨fun h i => (h.2 i _).2 rfl, fun h =>
    ⟨hμ x y φ h1, (forall_hasClassMultiplicity_iff_of_plane hq hwa hwb k).2 h⟩⟩

end Multiplicity

/-! ### One-point models, and the zero-fold symmetric product -/

section OnePoint

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {l : ℕ}
  {X : Type*} [TopologicalSpace X] [Subsingleton X] [ChartedSpace (Fin 0 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ X]
  (q : (Fin 0 → S) → X) (a b : Fin 0 → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : X,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)
  (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
  (A : ↥(torus.model q a ∩ torus.model q b) → Fin l → ℚ)

/-- In a one-point model no class of Whitney disks has Maslov index one, so no disk is
counted: the differential of `CF⁻` vanishes. -/
theorem minusDifferential_of_subsingleton : minusDifferential.model q a b w J = 0 :=
  VanishingDifferential.minusDifferential_eq_zero J
    (fun _ _ φ hφ => one_ne_zero ((PointModel.hasClassMaslovIndex_iff q a b φ 1).mp hφ)) w

/-- In a one-point model the differential of the hat complex vanishes. -/
theorem hatFloerDifferential_of_subsingleton : hatFloerDifferential q a b w z J = 0 :=
  VanishingDifferential.linearCombination_diskCount_eq_zero J
    (fun _ _ φ hφ => one_ne_zero ((PointModel.hasClassMaslovIndex_iff q a b φ 1).mp hφ))
    fun _ _ φ => (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧ ∀ i,
      (∀ n, HasClassMultiplicity q a b (w i) φ n ↔ n = 0) ∧
        ∀ n, HasClassMultiplicity q a b (z i) φ n ↔ n = 0

/-- The hat homology of a one-point model is finite dimensional in every bidegree. -/
theorem finite_hatHomology_of_subsingleton (e : ℤ) (s : Fin l → ℚ) :
    Module.Finite (ZMod 2) (bigradedHomology (hatFloerDifferential q a b w z J) M A e s) := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_generator q a b
  unfold bigradedHomology
  infer_instance

/-- The hat homology of a one-point model with the gradings zero has dimension one in the
bidegree `(0, 0)` and is zero in all other bidegrees. -/
theorem finrank_hatHomology_of_subsingleton (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology (hatFloerDifferential q a b w z J) 0 0 e s) =
      if e = 0 ∧ s = 0 then 1 else 0 := by
  obtain ⟨hU⟩ := PointModel.nonempty_unique_generator q a b
  rw [hatFloerDifferential_of_subsingleton]
  split_ifs with h
  · exact finrank_bigradedHomology_zero_of_unique 0 0 e s default fun x => by
      simp [h.1, h.2, Unique.eq_default x]
  · have := subsingleton_bigradedHomology
      (0 : (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2) →ₗ[ZMod 2]
        (↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2)) 0 0 e s
      fun x hx => h ⟨hx.1.symm, hx.2.symm⟩
    exact Module.finrank_zero_of_subsingleton

end OnePoint

/-! ### The symmetric product itself: diagrams of genus zero -/

section GenusZeroDiagram

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {l : ℕ} (a b : Fin 0 → Set S) (w z : Fin l → S)
  (J : ℝ → ∀ x : SymmetricProductSpace S 0,
    TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- On a Riemann surface with no curves, as in the diagram of genus zero of the three-sphere,
the two tori in the zero-fold symmetric product have exactly one common point. -/
theorem generators_genus_zero_unique : Nonempty (Unique ↥(torus a ∩ torus b)) :=
  PointModel.nonempty_unique_torus_inter a b

end GenusZeroDiagram

/-! ### The symmetric product itself: disks in the plane and in its symmetric square

The plane is its own first symmetric product, and `ℂ²` is the symmetric square of the plane by
the sum and the product of a pair: the quotient map `SymmetricProductSpace.mk` of the symmetric
product `Sym^d(ℂ)` is the quotient map of the model followed by a diffeomorphism of complex
manifolds.  Such a diffeomorphism carries Whitney disks to Whitney disks and classes to
classes, and it keeps the Maslov index.  So the Maslov indices found above in the two models
are the Maslov indices of the classes of disks in the symmetric products themselves.
-/

section PlaneItself

open Complex Metric PlaneModel VietaModel

open VietaModel (vieta)

/-! #### The first symmetric product of the plane -/

/-- In the first symmetric product of the plane, every class of Whitney disks between common
points of the tori of the real and the imaginary axis has Maslov index zero, and no other
Maslov index. -/
theorem isMaslovIndex_axes_iff {x y : SymmetricProductSpace ℂ 1}
    (hx : x ∈ torus realAxis ∩ torus imagAxis) (hy : y ∈ torus realAxis ∩ torus imagAxis)
    (φ : WhitneyClass (torus realAxis) (torus imagAxis) x y) (μ : ℤ) :
    IsMaslovIndex realAxis imagAxis φ μ ↔ μ = 0 :=
  MaslovTransport.forall_mem_hasClassMaslovIndex_iff (CoefficientDiffeomorph.plane 1) (q := q₁)
    (CoefficientDiffeomorph.plane_apply 1) realAxis imagAxis
    (fun _ _ hx hy => hasClassMaslovIndex_axes_iff hx hy) hx hy φ μ

/-! #### The bigon complex in the first symmetric product of the plane

A holomorphic diffeomorphism over the quotient maps also carries the holomorphic disks for the
complex structure of the one model to those of the other, orbit by orbit.  So the complexes of
the real axis and the punctured circle in the first symmetric product of the plane itself, for
its complex structure, are those of the plane.
-/

/-- The complex structure of the first symmetric product of the plane, multiplication by `i` on
every tangent space, as a constant path of almost complex structures. -/
noncomputable abbrev symStructure : ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The bijection from the common points of the two tori in the plane to the common points of
the two tori in the first symmetric product of the plane: a point goes to itself, as an
unordered `1`-tuple. -/
noncomputable abbrev planeGen :
    ↥(torus.model q₁ realAxis ∩ torus.model q₁ puncturedCircle) ≃
      ↥(torus realAxis ∩ torus puncturedCircle) :=
  ComplexTransport.generatorEquiv (CoefficientDiffeomorph.plane ω).toEquiv
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle

/-- The generator `{-1}` of the complex in the first symmetric product of the plane. -/
noncomputable abbrev symMinus : ↥(torus realAxis ∩ torus puncturedCircle) :=
  ⟨SymmetricProductSpace.mk fun _ => -1, by
    have h := (planeGen genMinus).2
    rwa [show ((planeGen genMinus : ↥(torus realAxis ∩ torus puncturedCircle)) :
      SymmetricProductSpace ℂ 1) = SymmetricProductSpace.mk fun _ => -1 from
        CoefficientDiffeomorph.plane_apply ω _] at h⟩

/-- The generator `{1}` of the complex in the first symmetric product of the plane. -/
noncomputable abbrev symPlus : ↥(torus realAxis ∩ torus puncturedCircle) :=
  ⟨SymmetricProductSpace.mk fun _ => 1, by
    have h := (planeGen genPlus).2
    rwa [show ((planeGen genPlus : ↥(torus realAxis ∩ torus puncturedCircle)) :
      SymmetricProductSpace ℂ 1) = SymmetricProductSpace.mk fun _ => 1 from
        CoefficientDiffeomorph.plane_apply ω _] at h⟩

/-- The bijection of the generators sends the point `-1` of the plane to the generator
`{-1}`. -/
theorem planeGen_genMinus : planeGen genMinus = symMinus :=
  Subtype.ext (CoefficientDiffeomorph.plane_apply ω _)

/-- The bijection of the generators sends the point `1` of the plane to the generator `{1}`. -/
theorem planeGen_genPlus : planeGen genPlus = symPlus :=
  Subtype.ext (CoefficientDiffeomorph.plane_apply ω _)

/-- In the first symmetric product of the plane the differential of `CF⁻` vanishes on the
generator `{1}`. -/
theorem minusDifferential_sym_genPlus {l : ℕ} (w : Fin l → ℂ) :
    minusDifferential realAxis puncturedCircle w symStructure (Finsupp.single symPlus 1) = 0 := by
  have h := ComplexTransport.minusDifferential_model_domLCongr (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
    (ModuliTransport.intertwines_smul_I _) w (Finsupp.single genPlus 1)
  rw [minusDifferential_genPlus, Finsupp.domLCongr_single, map_zero] at h
  rw [← planeGen_genPlus]
  exact h

end PlaneItself

/-! ### The Riemann sphere: two great circles and two pairs of basepoints

A diagram of the three-sphere on the closed surface of genus zero: the real line with `∞` and
the unit circle cut the sphere into four bigons, numbered `0, 1, 2, 3` for the upper and the
lower half of the disc and of its outside.  The four bigons are the holomorphic disks of Maslov
index one, two from `-1` to `1` and two from `1` to `-1`, so every entry of a differential is a
sum over two classes. -/

section SphereCircles

open SphereMaslov

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  SphereMaslov.powerCharted SphereMaslov.power_isManifold SphereMaslov.power_isManifold_real

/-- The point `p` is off the two circles and lies in the bigon number `j`. -/
abbrev InBigon (j : Fin 4) (p : ℂ) : Prop :=
  p.im ≠ 0 ∧ ‖p‖ ≠ 1 ∧ SameRegion (regionPoint j) p

/-- A family of points of the plane as a family of points of the sphere. -/
abbrev onSphere {l : ℕ} (p : Fin l → ℂ) : Fin l → OnePoint ℂ := fun i => (p i : OnePoint ℂ)

/-- The crossings of the two circles are `-1` and `1`. -/
theorem mem_torus_realCircle_unitCircle_iff {x : Fin 1 → OnePoint ℂ} :
    x ∈ torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle ↔ x = pt (-1) ∨ x = pt 1 := by
  rw [Set.mem_inter_iff, FirstPower.mem_torus_model_iff, FirstPower.mem_torus_model_iff,
    mem_both_iff, or_comm]
  refine or_congr ?_ ?_ <;>
    exact ⟨fun h => funext fun k => by rw [Subsingleton.elim k 0, h], fun h => congrFun h 0⟩

/-- The generator `-1` of the two circles. -/
abbrev sphMinus : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) :=
  ⟨pt (-1), mem_torus_realCircle_unitCircle_iff.2 (Or.inl rfl)⟩

/-- The generator `1` of the two circles. -/
abbrev sphPlus : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) :=
  ⟨pt 1, mem_torus_realCircle_unitCircle_iff.2 (Or.inr rfl)⟩

/-- The two generators of the two circles differ. -/
theorem sphMinus_ne_sphPlus : sphMinus ≠ sphPlus := fun h => by
  have h' := OnePoint.coe_eq_coe.1 (congrFun (congrArg Subtype.val h) 0)
  norm_num at h'

/-- There are no other generators. -/
theorem eq_sphMinus_or_eq_sphPlus (x : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle)) :
    x = sphMinus ∨ x = sphPlus :=
  (mem_torus_realCircle_unitCircle_iff.1 x.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h

/-- An element of a free module on the two generators is the sum of its two terms. -/
theorem eq_sphMinus_add_sphPlus {R : Type*} [Semiring R]
    (c : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) →₀ R) :
    c = Finsupp.single sphMinus (c sphMinus) + Finsupp.single sphPlus (c sphPlus) := by
  refine Finsupp.ext fun y => ?_
  rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl
  · rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne sphMinus_ne_sphPlus, add_zero]
  · rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne sphMinus_ne_sphPlus.symm, zero_add]

/-- The first bigon goes from `-1` to `1`. -/
theorem isWhitneyDisk_bigon_zero :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) (pt (-1)) (pt 1)
      (bigon 0) := by
  simpa [corner] using isWhitneyDisk_bigon 0

/-- The second bigon goes from `1` to `-1`. -/
theorem isWhitneyDisk_bigon_one :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) (pt 1) (pt (-1))
      (bigon 1) := by
  simpa [corner] using isWhitneyDisk_bigon 1

/-- The third bigon goes from `1` to `-1`. -/
theorem isWhitneyDisk_bigon_two :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) (pt 1) (pt (-1))
      (bigon 2) := by
  simpa [corner] using isWhitneyDisk_bigon 2

/-- The fourth bigon goes from `-1` to `1`. -/
theorem isWhitneyDisk_bigon_three :
    IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) (pt (-1)) (pt 1)
      (bigon 3) := by
  simpa [corner] using isWhitneyDisk_bigon 3

variable {w z : Fin 2 → ℂ}

/-- With `w_1`, `w_2` in the bigons `0` and `3`, the class of a bigon counts for the monomial
`U^k` exactly when `k` lists the two multiplicities. -/
theorem minusPredicate_bigonClass_iff (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    {x y : Fin 1 → OnePoint ℂ} {i : Fin 4}
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) x y (bigon i))
    (k : Fin 2 →₀ ℕ) :
    ((∀ μ, HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle (SphereMaslov.bigonClass i h) μ → μ = 1) ∧
        ∀ j n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w j) (SphereMaslov.bigonClass i h) n ↔
          n = k j) ↔
      k 0 = (if i = 0 then 1 else 0) ∧ k 1 = (if i = 3 then 1 else 0) := by
  rw [and_iff_right fun μ hμ => (SphereMaslov.hasClassMaslovIndex_bigonClass_iff h μ).1 hμ, Fin.forall_fin_two]
  refine and_congr ?_ ?_
  · refine ⟨fun hk => ?_, fun hk n => ?_⟩
    · have := (SphereMaslov.hasClassMultiplicity_bigonClass_iff h hw₀.1 hw₀.2.1 hw₀.2.2 _).1 ((hk _).2 rfl)
      by_cases hi : i = 0 <;> simp [hi, eq_comm (a := (0 : Fin 4))] at this ⊢ <;> omega
    · rw [SphereMaslov.hasClassMultiplicity_bigonClass_iff h hw₀.1 hw₀.2.1 hw₀.2.2, hk]
      by_cases hi : i = 0 <;> simp [hi, eq_comm (a := (0 : Fin 4))]
  · refine ⟨fun hk => ?_, fun hk n => ?_⟩
    · have := (SphereMaslov.hasClassMultiplicity_bigonClass_iff h hw₁.1 hw₁.2.1 hw₁.2.2 _).1 ((hk _).2 rfl)
      by_cases hi : i = 3 <;> simp [hi, eq_comm (a := (3 : Fin 4))] at this ⊢ <;> omega
    · rw [SphereMaslov.hasClassMultiplicity_bigonClass_iff h hw₁.1 hw₁.2.1 hw₁.2.2, hk]
      by_cases hi : i = 3 <;> simp [hi, eq_comm (a := (3 : Fin 4))]

/-- Value (two classes are summed).  With `w_1`, `w_2` in the two bigons from `-1` to `1`, the
differential of `CF⁻` of the two great circles sends `-1` to `(U_1 + U_2)` times `1`: two
classes of Maslov index one, each with one holomorphic disk. -/
theorem minusDifferential_sphMinus (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1)) :
    minusDifferential.model qS realCircle SphereMaslov.unitCircle (onSphere w) sphereJ
        (Finsupp.single sphMinus 1) =
      Finsupp.single sphPlus (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  classical
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ sphPlus]
  · congr 1
    have hne : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have hiff : ∀ (a : Fin 2) (k : Fin 2 →₀ ℕ), Finsupp.single a 1 = k ↔
        k 0 = (if a = 0 then 1 else 0) ∧ k 1 = (if a = 1 then 1 else 0) := fun a k => by
      simp [Finsupp.ext_iff, Fin.forall_fin_two, eq_comm, Finsupp.single_apply]
    have hcount : ∀ k : Fin 2 →₀ ℕ, (diskCount qS realCircle SphereMaslov.unitCircle sphereJ
        (sphMinus : Fin 1 → OnePoint ℂ) (sphPlus : Fin 1 → OnePoint ℂ) fun φ =>
          (∀ μ, HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle φ μ → μ = 1) ∧
            ∀ j n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w j) φ n ↔ n = k j) =
        (if Finsupp.single 0 1 = k then 1 else 0) + (if Finsupp.single 1 1 = k then 1 else 0) := by
      intro k
      rw [diskCount_eq_add (i := 0) (j := 3) (by decide) isWhitneyDisk_bigon_zero
        isWhitneyDisk_bigon_three (fun i hi => eq_or_eq_of_pt_corner hi.symm)]
      simp only [minusPredicate_bigonClass_iff hw₀ hw₁, hiff]
      congr 1
    rw [finsum_eq_sum_of_support_subset _ (s := {Finsupp.single 0 1, Finsupp.single 1 1}),
      Finset.sum_pair hne, hcount, hcount]
    · simp [hne, hne.symm, MvPolynomial.X]
    · intro k hk
      rw [Function.mem_support] at hk
      by_contra hcon
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hcon
      exact hk (by rw [hcount, if_neg (Ne.symm hcon.1), if_neg (Ne.symm hcon.2), add_zero, map_zero])
  · intro y hy
    rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl
    · simp [diskCount_self]
    · exact (hy rfl).elim

/-- Zero is the one multiplicity of the class of a bigon at a point exactly when the point lies in
another bigon. -/
theorem hatFloerPredicate_bigonClass_iff {x y : Fin 1 → OnePoint ℂ} {i : Fin 4}
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle) x y (bigon i))
    {j : Fin 4} {p : ℂ} (hp : InBigon j p) :
    (∀ n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (p : OnePoint ℂ) (SphereMaslov.bigonClass i h) n ↔
      n = 0) ↔ j ≠ i := by
  refine ⟨fun hn hji => ?_, fun hji n => ?_⟩
  · have := (hn 1).1 ((SphereMaslov.hasClassMultiplicity_bigonClass_iff h hp.1 hp.2.1 hp.2.2 1).2
      (by rw [if_pos hji]))
    exact one_ne_zero this
  · rw [SphereMaslov.hasClassMultiplicity_bigonClass_iff h hp.1 hp.2.1 hp.2.2, if_neg hji]

/-- Value (the hat differential).  With `w_1`, `w_2` in the bigons `0` and `3` and `z_1`, `z_2` in
the bigons `2` and `1`, or again in `0` and `3`, the differential of the hat complex is zero: in
the first case every bigon meets a basepoint, and in the second the two bigons from `1` to `-1`
meet none and cancel. -/
theorem hatFloerDifferential_sphere (hw₀ : InBigon 0 (w 0)) (hw₁ : InBigon 3 (w 1))
    (hz : InBigon 2 (z 0) ∧ InBigon 1 (z 1) ∨ InBigon 0 (z 0) ∧ InBigon 3 (z 1)) :
    hatFloerDifferential qS realCircle SphereMaslov.unitCircle (onSphere w) (onSphere z) sphereJ = 0 := by
  classical
  have key : ∀ x y : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle),
      (diskCount qS realCircle SphereMaslov.unitCircle sphereJ (x : Fin 1 → OnePoint ℂ)
        (y : Fin 1 → OnePoint ℂ) fun φ =>
          (∀ μ, HasClassMaslovIndex qS realCircle SphereMaslov.unitCircle φ μ → μ = 1) ∧ ∀ i,
            (∀ n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere w i) φ n ↔ n = 0) ∧
              ∀ n, HasClassMultiplicity qS realCircle SphereMaslov.unitCircle (onSphere z i) φ n ↔ n = 0) =
        0 := by
    intro x y
    rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl <;>
      rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl
    · exact diskCount_self _
    · rw [diskCount_eq_add (i := 0) (j := 3) (by decide) isWhitneyDisk_bigon_zero
        isWhitneyDisk_bigon_three (fun i hi => eq_or_eq_of_pt_corner hi.symm), if_neg, if_neg,
        add_zero]
      · exact fun h => (hatFloerPredicate_bigonClass_iff _ hw₁).1 (h.2 1).1 rfl
      · exact fun h => (hatFloerPredicate_bigonClass_iff _ hw₀).1 (h.2 0).1 rfl
    · rw [diskCount_eq_add (i := 1) (j := 2) (by decide) isWhitneyDisk_bigon_one
        isWhitneyDisk_bigon_two (fun i hi => eq_or_eq_of_pt_corner_one hi.symm)]
      rcases hz with ⟨hz₀, hz₁⟩ | ⟨hz₀, hz₁⟩
      · rw [if_neg, if_neg, add_zero]
        · exact fun h => (hatFloerPredicate_bigonClass_iff _ hz₀).1 (h.2 0).2 rfl
        · exact fun h => (hatFloerPredicate_bigonClass_iff _ hz₁).1 (h.2 1).2 rfl
      · rw [if_pos, if_pos, CharTwo.add_self_eq_zero] <;>
          refine ⟨fun μ hμ => (SphereMaslov.hasClassMaslovIndex_bigonClass_iff _ μ).1 hμ,
            Fin.forall_fin_two.2 ⟨⟨(hatFloerPredicate_bigonClass_iff _ hw₀).2 (by decide),
              (hatFloerPredicate_bigonClass_iff _ hz₀).2 (by decide)⟩,
              (hatFloerPredicate_bigonClass_iff _ hw₁).2 (by decide),
              (hatFloerPredicate_bigonClass_iff _ hz₁).2 (by decide)⟩⟩
    · exact diskCount_self _
  unfold hatFloerDifferential
  refine Finsupp.lhom_ext fun x α => ?_
  rw [Finsupp.linearCombination_single]
  simp only [key, Finsupp.single_zero, finsum_zero, smul_zero, LinearMap.zero_apply]

/-- With two generators in different Maslov gradings and no differential, a bidegree has one
class for each generator in it. -/
theorem finrank_bigradedHomology_sphere {r : ℕ}
    {M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ}
    (A : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → Fin r → ℚ)
    (hM : M sphMinus ≠ M sphPlus) (e : ℤ) (s : Fin r → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology (0 : (↥(torus.model qS realCircle ∩
        torus.model qS SphereMaslov.unitCircle) →₀ ZMod 2) →ₗ[ZMod 2] _) M A e s) =
      (if M sphPlus = e ∧ A sphPlus = s then 1 else 0) +
        (if M sphMinus = e ∧ A sphMinus = s then 1 else 0) := by
  classical
  by_cases h1 : M sphPlus = e ∧ A sphPlus = s
  · rw [if_pos h1, if_neg fun h2 => hM (h2.1.trans h1.1.symm), add_zero]
    refine finrank_bigradedHomology_zero_of_unique M A e s sphPlus fun x => ?_
    rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
    · exact ⟨fun hx => (hM (hx.1.trans h1.1.symm)).elim, fun hx => (sphMinus_ne_sphPlus hx).elim⟩
    · exact iff_of_true h1 rfl
  · rw [if_neg h1, zero_add]
    by_cases h2 : M sphMinus = e ∧ A sphMinus = s
    · rw [if_pos h2]
      refine finrank_bigradedHomology_zero_of_unique M A e s sphMinus fun x => ?_
      rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
      · exact iff_of_true h2 rfl
      · exact iff_of_false h1 sphMinus_ne_sphPlus.symm
    · rw [if_neg h2]
      have := subsingleton_bigradedHomology
        (0 : (↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) →₀ ZMod 2) →ₗ[ZMod 2] _)
        M A e s fun x hx => by
          rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl
          exacts [h2 hx, h1 hx]
      exact Module.finrank_zero_of_subsingleton

/-- The total over the Maslov gradings of these dimensions. -/
theorem finsum_finrank_bigradedHomology_sphere {r : ℕ}
    {M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ}
    (A : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → Fin r → ℚ)
    (hM : M sphMinus ≠ M sphPlus) (s : Fin r → ℚ) :
    ∑ᶠ e : ℤ, Module.finrank (ZMod 2) (bigradedHomology (0 : (↥(torus.model qS realCircle ∩
        torus.model qS SphereMaslov.unitCircle) →₀ ZMod 2) →ₗ[ZMod 2] _) M A e s) =
      (if A sphPlus = s then 1 else 0) + (if A sphMinus = s then 1 else 0) := by
  classical
  simp only [finrank_bigradedHomology_sphere A hM]
  rw [finsum_add_distrib, finsum_eq_single _ (M sphPlus), finsum_eq_single _ (M sphMinus)]
  · simp
  · intro e he
    simp [he.symm]
  · intro e he
    simp [he.symm]
  · refine (Set.finite_singleton (M sphPlus)).subset fun e he => ?_
    by_contra hne
    exact he (if_neg fun h => hne h.1.symm)
  · refine (Set.finite_singleton (M sphMinus)).subset fun e he => ?_
    by_contra hne
    exact he (if_neg fun h => hne h.1.symm)

/-- With the gradings `0` of `1` and `-1` of `-1`, the difference of the gradings of the ends of
a disk is the difference of the turns of the two pairs of bigons. -/
theorem turns_relation_sphere
    (x y : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle))
    {u : C(Metric.closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS SphereMaslov.unitCircle)
      (x : Fin 1 → OnePoint ℂ) (y : Fin 1 → OnePoint ℂ) u)
    {n : Fin 4 → ℤ} (hn : ∀ i, Turns (regionPoint i) u (n i))
    (M : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) → ℤ)
    (hp : M sphPlus = 0) (hm : M sphMinus = -1) :
    M x - M y = n 1 + n 2 - n 0 - n 3 := by
  have key : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      (x : Fin 1 → OnePoint ℂ) = pt a → (y : Fin 1 → OnePoint ℂ) = pt b →
      b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) :=
    fun a b ha hb hxa hyb => sub_eq_two_mul_turns hu ha hb hxa hyb hn
  rcases eq_sphMinus_or_eq_sphPlus x with rfl | rfl <;>
    rcases eq_sphMinus_or_eq_sphPlus y with rfl | rfl <;> rw [hp, hm] at *
  · have h : ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      have := key (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by simp) (by simp)
      push_cast at this ⊢
      linarith
    have := (Int.cast_inj.1 h)
    omega
  · have h : ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      have := key (-1) 1 (Or.inr rfl) (Or.inl rfl) (by simp) (by simp)
      push_cast at this ⊢
      linarith
    have := (Int.cast_inj.1 h)
    omega
  · have h : ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
      have := key 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simp) (by simp)
      push_cast at this ⊢
      linarith
    have := (Int.cast_inj.1 h)
    omega
  · have h : ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      have := key 1 1 (Or.inl rfl) (Or.inl rfl) (by simp) (by simp)
      push_cast at this ⊢
      linarith
    have := (Int.cast_inj.1 h)
    omega

/-- A family indexed by one component is its one value. -/
theorem eq_iff_apply_zero (f g : Fin 1 → ℚ) : f = g ↔ f 0 = g 0 :=
  ⟨fun h => by rw [h], fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩

/-! #### The two circles in the symmetric product itself -/

/-- The biholomorphism of the sphere to the power one onto its first symmetric product carries
the crossings to the generators. -/
noncomputable abbrev sphGen : ↥(torus.model qS realCircle ∩ torus.model qS SphereMaslov.unitCircle) ≃
    ↥(torus realCircle ∩ torus SphereMaslov.unitCircle) :=
  ComplexTransport.generatorEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle

/-- The complex structure of the first symmetric product of the sphere. -/
noncomputable abbrev symSphereJ : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

end SphereCircles

/-! ### The torus: the diagram of genus one of the unknot

A meridian and a longitude of the torus of two angles cross once: the diagram of genus one of
the three-sphere, which with one pair of basepoints is a diagram of the unknot. -/

section TorusDiagram

open TorusModel

variable {x₀ y₀ : ℝ}

/-- The point is off the meridian of second angle `y₀` and the longitude of first angle `x₀`. -/
abbrev OffAxes (x₀ y₀ : ℝ) (p : AngleTorus) : Prop :=
  p.2 ≠ Circle.exp y₀ ∧ p.1 ≠ Circle.exp x₀

/-- The diagram of genus one has one generator. -/
theorem generators_angleTorus_unique :
    Nonempty (Unique ↥(torus.model SymmetricProductSpace.mk (meridian (Circle.exp y₀)) ∩
      torus.model SymmetricProductSpace.mk (longitude (Circle.exp x₀)))) := by
  change Nonempty (Unique ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))))
  rw [torus_inter_torus]
  exact ⟨Set.uniqueSingleton _⟩

/-- Every class of disks of the diagram of genus one has multiplicity zero, and no other, at the
points off the two circles. -/
theorem eq_zero_of_hasClassMultiplicity_angleTorus {p : AngleTorus} (hp : OffAxes x₀ y₀ p)
    {x y : SymmetricProductSpace AngleTorus 1}
    {φ : WhitneyClass (torus (meridian (Circle.exp y₀))) (torus (longitude (Circle.exp x₀))) x y}
    {n : ℤ} (h : HasClassMultiplicity SymmetricProductSpace.mk (meridian (Circle.exp y₀))
      (longitude (Circle.exp x₀)) p φ n) : n = 0 := by
  obtain ⟨v, hv, -, hn⟩ := h
  set e := symmDiffeomorph.toHomeomorph
  have hq : ∀ P, e P = SymmetricProductSpace.mk P := fun _ => rfl
  have hcomp : (e : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
      ((e.symm : C(SymmetricProductSpace AngleTorus 1, Fin 1 → AngleTorus)).comp v) = v :=
    ContinuousMap.ext fun z => e.apply_symm_apply (v z)
  rw [← hcomp] at hn hv
  rw [← e.apply_symm_apply x, ← e.apply_symm_apply y] at hv
  exact TorusModel.eq_zero_of_hasMultiplicity
    ((ComplexTransport.isWhitneyDisk_comp_iff e hq _ _ _).1 hv) hp.1 hp.2
    ((ComplexTransport.hasMultiplicity_comp_iff e.injective hq p _ n).1 hn)

variable (w z : Fin 1 → AngleTorus)
  (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)

/-- Value (a closed diagram of genus one).  The differential `∂⁻` vanishes, whatever the path:
every class of disks has Maslov index zero. -/
theorem minusDifferential_angleTorus :
    minusDifferential (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w J = 0 :=
  VanishingDifferential.minusDifferential_eq_zero J
    (fun x y φ hφ => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 hφ)) w

/-- The differential of the hat complex of the diagram of genus one vanishes. -/
theorem hatFloerDifferential_angleTorus :
    hatFloerDifferential SymmetricProductSpace.mk (meridian (Circle.exp y₀))
      (longitude (Circle.exp x₀)) w z J = 0 :=
  VanishingDifferential.linearCombination_diskCount_eq_zero J
    (fun x y φ hφ => one_ne_zero ((isMaslovIndex_iff x.2 y.2 φ 1).1 hφ))
    fun _ _ φ => (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (meridian (Circle.exp y₀))
        (longitude (Circle.exp x₀)) φ μ → μ = 1) ∧ ∀ i,
      (∀ n, HasClassMultiplicity SymmetricProductSpace.mk (meridian (Circle.exp y₀))
        (longitude (Circle.exp x₀)) (w i) φ n ↔ n = 0) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (meridian (Circle.exp y₀))
          (longitude (Circle.exp x₀)) (z i) φ n ↔ n = 0

end TorusDiagram

end LinkComplexSanity

end HeegaardFloer
