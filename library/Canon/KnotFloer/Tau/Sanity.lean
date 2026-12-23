/-
Tests for the τ-invariant of a knot.
-/
import Canon.KnotFloer.Tau
import Canon.Grid.HatTau
import Canon.Grid.Link.Sanity
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface.Sanity
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.HeegaardFloer.Holomorphic.LinkComplex.Sanity
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.FurtherTheory.KnotFloerTau.Isotopy
import Canon.Lemmas.FloerAnalysis.Grid.OneGeneratorTau
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.KnotFloer.CliffordTriple
import Canon.Lemmas.Manifold3.CliffordKnotDiagram
import Canon.Models.FurtherTheory.TrefoilDiagram.Tau

/-!
# Tests for the τ-invariant

* The least level on any free filtered complex over `F₂[U]`: it is read on the complex with
  `U = 0`, spanned over `F₂` by the generators; it is unique; it is the Alexander grading of some
  generator, rounded up; it is `1` for the complex of the right-handed trefoil, `-1` for that of
  the left-handed one and `0` for that of the figure eight knot, and there is none when the hat
  complex is acyclic.
* The counting of disks: on the bigon in the first symmetric product of the plane the basepoint
  of the variable `U` is `w`, and `z` enters through the grading only.
* The unknot: on the standard diagram of genus one the value is `0`, and no other, for a generic
  path; so the unknot has `τ = 0`, as the grid diagram of grid number two says.
* Isotopic knots have the same values: the standard unknot has the value `0`.
* The trefoil: two waves on the torus and two basepoints are a diagram of genus one of a knot
  isotopic to the torus knot of type `(3, 2)`, on which, whatever the marked set, open set
  and metric, a generic path has the value `1` and no other.  So the torus knot of type `(3, 2)`,
  the right-handed trefoil, has `τ = 1`.
-/

namespace KnotFloer

open HeegaardFloer

open scoped Manifold ContDiff

/-! ### The complex with `U = 0` -/

section Complex

variable {G : Type*}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {A : G → Fin 1 → ℚ}

/-- An element of the free module with `U` set to zero: its constant coefficients. -/
noncomputable abbrev modU (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) : G →₀ ZMod 2 :=
  Finsupp.mapRange MvPolynomial.constantCoeff (map_zero _) c

/-- Setting `U` to zero is additive. -/
theorem modU_add (c c' : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    modU (c + c') = modU c + modU c' := by
  ext x
  simp [modU]

/-- Setting `U` to zero respects differences. -/
theorem modU_sub (c c' : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    modU (c - c') = modU c - modU c' := by
  ext x
  simp [modU]

/-- Setting `U` to zero turns a polynomial scalar into its constant coefficient. -/
theorem modU_smul (p : MvPolynomial (Fin 1) (ZMod 2)) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    modU (p • c) = MvPolynomial.constantCoeff p • modU c := by
  ext x
  simp [modU]

/-- Property. The multiples of `U` are the elements that vanish at `U = 0`. -/
theorem IsTau.mem_uMultiples_iff (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c ∈ IsTau.uMultiples G ↔ modU c = 0 := by
  classical
  constructor
  · rintro ⟨e, rfl⟩
    rw [LinearMap.lsmul_apply, modU_smul, MvPolynomial.constantCoeff_X, zero_smul]
  · intro h
    rw [LinkComplexSanity.eq_sum_monomials c]
    refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun m hm => ?_
    have hm0 : m 0 ≠ 0 := by
      intro h0
      have hm' : m = 0 := Finsupp.ext fun i => by
        rw [Subsingleton.elim i 0, h0, Finsupp.zero_apply]
      rw [MvPolynomial.mem_support_iff, hm', ← MvPolynomial.constantCoeff_eq] at hm
      exact hm (by simpa [modU] using DFunLike.congr_fun h x)
    refine ⟨Finsupp.single x (MvPolynomial.monomial (m - Finsupp.single 0 1) 1), ?_⟩
    rw [LinearMap.lsmul_apply, Finsupp.smul_single, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]
    omega

/-- To compare an endomorphism with one of the complex with `U = 0` it is enough to do so on the
generators. -/
theorem modU_map_of_single
    (h : ∀ x, modU (δ (Finsupp.single x 1)) = D (Finsupp.single x 1))
    (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) : modU (δ c) = D (modU c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [modU]
  | add c c' hc hc' => rw [map_add, modU_add, modU_add, hc, hc', map_add]
  | single x p =>
    have hp : (Finsupp.single x p : G →₀ MvPolynomial (Fin 1) (ZMod 2)) =
        p • Finsupp.single x 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hp, map_smul, modU_smul, modU_smul, map_smul, h x]
    simp [modU]

/-- **The filtered hat complex.**  The level `k` is non-zero on the homology of the quotient by
`U` exactly when the complex spanned over `F₂` by the generators, with the differential at
`U = 0`, has a cycle that is not a boundary on generators of grading at most `k`. -/
theorem IsTau.inducedFiltration_ne_bot_iff_hat (hD : ∀ c, modU (δ c) = D (modU c)) (k : ℤ) :
    FilteredComplex.inducedFiltration (IsTau.hatMap δ) (IsTau.level A) k ≠ ⊥ ↔
      ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
        D c = 0 ∧ c ∉ LinearMap.range D := by
  classical
  refine (FilteredComplex.inducedFiltration_mapQ_ne_bot_iff (IsTau.uMultiples G) δ _
    (fun m : ℤ => alexanderLevel id A fun _ => (m : ℚ)) k).trans ?_
  constructor
  · rintro ⟨c, hc, hdc, hce⟩
    refine ⟨modU c, (Finsupp.mem_supported' _ _).2 fun x hx => ?_, ?_, ?_⟩
    · by_contra h0
      refine hx ?_
      have hm : (0 : Fin 1 →₀ ℕ) ∈ (c x).support := by
        rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq]
        simpa [modU] using h0
      simpa using (LinkComplexSanity.mem_alexanderLevel_iff id A _ c).1 hc x 0 hm 0
    · rw [← hD]
      exact (IsTau.mem_uMultiples_iff _).1 hdc
    · rintro ⟨e, he⟩
      refine hce (Finsupp.mapRange MvPolynomial.C (map_zero _) e) ?_
      have hlift : modU (Finsupp.mapRange MvPolynomial.C (map_zero _) e) = e := by
        ext x
        simp [modU]
      rw [IsTau.mem_uMultiples_iff, modU_sub, hD, hlift, he, sub_self]
  · rintro ⟨c, hc, hdc, hce⟩
    have hlift : modU (Finsupp.mapRange MvPolynomial.C (map_zero _) c) = c := by
      ext x
      simp [modU]
    refine ⟨Finsupp.mapRange MvPolynomial.C (map_zero _) c, ?_, ?_, fun e he => hce ⟨modU e, ?_⟩⟩
    · refine (LinkComplexSanity.mem_alexanderLevel_iff id A _ _).2 fun x m hm j => ?_
      rw [Finsupp.mapRange_apply, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
      obtain rfl : m = 0 := by
        by_contra h0
        exact hm (if_neg (Ne.symm h0))
      rw [Subsingleton.elim j 0]
      have hx : A x 0 ≤ k := by
        by_contra hx
        exact hm (by rw [if_pos rfl, (Finsupp.mem_supported' _ _).1 hc x hx])
      simpa using hx
    · rw [IsTau.mem_uMultiples_iff, hD, hlift, hdc]
    · rw [IsTau.mem_uMultiples_iff, modU_sub, hD, hlift, sub_eq_zero] at he
      exact he.symm

/-- The least level, read on the complex spanned over `F₂` by the generators. -/
theorem IsTau.isLeastLevel_iff_hat (hD : ∀ c, modU (δ c) = D (modU c)) (n : ℤ) :
    IsTau.IsLeastLevel δ A n ↔
      IsLeast {k : ℤ | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
        D c = 0 ∧ c ∉ LinearMap.range D} n := by
  unfold IsTau.IsLeastLevel
  simp only [IsTau.inducedFiltration_ne_bot_iff_hat hD]

/-- The least level is unique. -/
theorem IsTau.IsLeastLevel.unique {n n' : ℤ} (h : IsTau.IsLeastLevel δ A n)
    (h' : IsTau.IsLeastLevel δ A n') : n = n' :=
  IsLeast.unique h h'

/-- A level with a cycle that is not a boundary, below which every cycle is a boundary, is the
least level, and the only one. -/
theorem IsTau.isLeastLevel_iff_eq (hD : ∀ c, modU (δ c) = D (modU c)) {n : ℤ}
    (c : G →₀ ZMod 2) (hsupp : ∀ x, (n : ℚ) < A x 0 → c x = 0) (hc : D c = 0)
    (hc' : c ∉ LinearMap.range D)
    (hlow : ∀ c, (∀ x, ((n - 1 : ℤ) : ℚ) < A x 0 → c x = 0) → D c = 0 → c ∈ LinearMap.range D)
    (m : ℤ) : IsTau.IsLeastLevel δ A m ↔ m = n := by
  have hn : IsTau.IsLeastLevel δ A n := by
    rw [IsTau.isLeastLevel_iff_hat hD]
    refine ⟨⟨c, (Finsupp.mem_supported' _ _).2 fun x hx => hsupp x (not_le.1 hx), hc, hc'⟩, ?_⟩
    rintro k ⟨e, he, hde, hre⟩
    by_contra hlt
    refine hre (hlow e (fun x hx => (Finsupp.mem_supported' _ _).1 he x fun hle => ?_) hde)
    exact not_le.2 (lt_of_le_of_lt (Int.cast_le.2 (show k ≤ n - 1 by omega)) hx) hle
  exact ⟨fun h => h.unique hn, fun h => h ▸ hn⟩

/-- Property. The least level is the Alexander grading of a generator, rounded up to an
integer; for integral gradings it is the grading of a generator. -/
theorem IsTau.IsLeastLevel.exists_generator {n : ℤ} (hD : ∀ c, modU (δ c) = D (modU c))
    (h : IsTau.IsLeastLevel δ A n) : ∃ x, ⌈A x 0⌉ = n := by
  rw [IsTau.isLeastLevel_iff_hat hD] at h
  obtain ⟨c, hc, hdc, hrc⟩ := h.1
  by_contra hne
  push Not at hne
  have hmem : n - 1 ∈ {k : ℤ | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
      D c = 0 ∧ c ∉ LinearMap.range D} := by
    refine ⟨c, (Finsupp.mem_supported' _ _).2 fun x hx => ?_, hdc, hrc⟩
    by_contra h0
    have h1 : A x 0 ≤ n := by
      by_contra h1
      exact h0 ((Finsupp.mem_supported' _ _).1 hc x h1)
    refine hne x (le_antisymm (Int.ceil_le.2 h1) ?_)
    by_contra hlt
    exact hx ((Int.le_ceil (A x 0)).trans (Int.cast_le.2 (by omega)))
  have := h.2 hmem
  omega

/-- Non-example. When every cycle at `U = 0` is a boundary there is no least level. -/
theorem IsTau.not_isLeastLevel_of_acyclic (hD : ∀ c, modU (δ c) = D (modU c))
    (h : ∀ c, D c = 0 → c ∈ LinearMap.range D) (n : ℤ) : ¬ IsTau.IsLeastLevel δ A n := by
  rw [IsTau.isLeastLevel_iff_hat hD]
  rintro ⟨⟨c, -, hdc, hrc⟩, -⟩
  exact hrc (h c hdc)

/-- The differential of the quotient by `U` squares to zero when that of the complex does. -/
theorem IsTau.hatMap_comp_self (h : δ ∘ₗ δ = 0) : IsTau.hatMap δ ∘ₗ IsTau.hatMap δ = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  simp only [LinearMap.comp_apply, IsTau.hatMap, Submodule.mkQ_apply, Submodule.mapQ_apply,
    LinearMap.zero_comp, LinearMap.zero_apply]
  rw [show δ (δ c) = 0 from LinearMap.congr_fun h c, Submodule.Quotient.mk_zero]

/-- The levels increase. -/
theorem IsTau.level_mono {k k' : ℤ} (h : k ≤ k') : IsTau.level A k ≤ IsTau.level A k' :=
  Submodule.map_mono (LinkComplexSanity.alexanderLevel_mono id A fun _ => Int.cast_le.2 h)

/-- Link. The levels are the images at `U = 0` of those of the knot filtration of `CF⁻`, in
which `U^i · x` lies in the level `s` when `A(x) - i ≤ s`. -/
theorem IsTau.coe_level_eq_image_level (A : G → ℤ) (m : ℤ) :
    (IsTau.level (fun x _ => (A x : ℚ)) m : Set _) =
      (IsTau.uMultiples G).mkQ '' (IsKnotFilteredComplex.level A m : Set _) := by
  rw [IsTau.level, Submodule.map_coe]
  congr 1
  ext c
  rw [SetLike.mem_coe, SetLike.mem_coe, LinkComplexSanity.mem_alexanderLevel_iff,
    show c ∈ IsKnotFilteredComplex.level A m ↔
      ∀ x, ∀ e ∈ (c x).support, A x - (e 0 : ℤ) ≤ m from
      MonomialSpan.mem_span_iff (fun x i => A x - (i : ℤ) ≤ m) c]
  refine forall₃_congr fun x e _ => ?_
  rw [Fin.forall_fin_one]
  simp only [id_eq, Finset.filter_true_of_mem (fun i _ => Subsingleton.elim i (0 : Fin 1)),
    Finset.sum_singleton, Finset.univ_unique, Fin.default_eq_zero]
  exact_mod_cast Iff.rfl

end Complex

/-! ### The complexes of the trefoils and of the figure eight knot -/

section Values

/-- Value. The complex of the right-handed trefoil, with generators `a`, `b`, `c` of Alexander
gradings `1`, `0`, `-1` and `∂b = U a + c`, has the least level `1`. -/
theorem IsTau.isLeastLevel_rightTrefoil_iff (n : ℤ) :
    IsTau.IsLeastLevel
      (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
        (![0, Finsupp.single 0 (MvPolynomial.X 0) + Finsupp.single 2 1, 0] :
          Fin 3 → (Fin 3 →₀ MvPolynomial (Fin 1) (ZMod 2))))
      (fun x _ => ![1, 0, -1] x) n ↔ n = 1 := by
  refine IsTau.isLeastLevel_iff_eq (D := Finsupp.linearCombination (ZMod 2)
    (![0, Finsupp.single 2 1, 0] : Fin 3 → (Fin 3 →₀ ZMod 2)))
    (modU_map_of_single fun x => ?_) (Finsupp.single 0 1) (fun x hx => ?_) ?_ ?_ ?_ n
  · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    fin_cases x <;> simp [modU, Finsupp.mapRange_add]
  · fin_cases x <;> simp_all
  · simp
  · rintro ⟨e, he⟩
    have := DFunLike.congr_fun he 0
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three] at this
  · intro c hc hdc
    have h0 : c 0 = 0 := hc 0 (by norm_num)
    have h1 : c 1 = 0 := by
      have := DFunLike.congr_fun hdc 2
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    refine ⟨Finsupp.single 1 (c 2), Finsupp.ext fun x => ?_⟩
    fin_cases x <;> simp [h0, h1]

/-- Value. The complex of the left-handed trefoil, with generators `a`, `b`, `c` of Alexander
gradings `-1`, `0`, `1`, `∂a = U b` and `∂c = b`, has the least level `-1`. -/
theorem IsTau.isLeastLevel_leftTrefoil_iff (n : ℤ) :
    IsTau.IsLeastLevel
      (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
        (![Finsupp.single 1 (MvPolynomial.X 0), 0, Finsupp.single 1 1] :
          Fin 3 → (Fin 3 →₀ MvPolynomial (Fin 1) (ZMod 2))))
      (fun x _ => ![-1, 0, 1] x) n ↔ n = -1 := by
  refine IsTau.isLeastLevel_iff_eq (D := Finsupp.linearCombination (ZMod 2)
    (![0, 0, Finsupp.single 1 1] : Fin 3 → (Fin 3 →₀ ZMod 2)))
    (modU_map_of_single fun x => ?_) (Finsupp.single 0 1) (fun x hx => ?_) ?_ ?_ ?_ n
  · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    fin_cases x <;> simp [modU]
  · fin_cases x <;> simp_all
  · simp
  · rintro ⟨e, he⟩
    have := DFunLike.congr_fun he 0
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_three] at this
  · intro c hc _
    have h : c = 0 := Finsupp.ext fun x => hc x (by fin_cases x <;> norm_num)
    rw [h]
    exact Submodule.zero_mem _

/-- Value. The complex of the figure eight knot, one generator of Alexander grading `0` and a
square `∂p = U q + r`, `∂q = s`, `∂r = U s` with gradings `0`, `1`, `-1`, `0`, has the least
level `0`: neither the largest nor the least grading. -/
theorem IsTau.isLeastLevel_figureEight_iff (n : ℤ) :
    IsTau.IsLeastLevel
      (Finsupp.linearCombination (MvPolynomial (Fin 1) (ZMod 2))
        (![0, Finsupp.single 2 (MvPolynomial.X 0) + Finsupp.single 3 1, Finsupp.single 4 1,
          Finsupp.single 4 (MvPolynomial.X 0), 0] :
          Fin 5 → (Fin 5 →₀ MvPolynomial (Fin 1) (ZMod 2))))
      (fun x _ => ![0, 0, 1, -1, 0] x) n ↔ n = 0 := by
  refine IsTau.isLeastLevel_iff_eq (D := Finsupp.linearCombination (ZMod 2)
    (![0, Finsupp.single 3 1, Finsupp.single 4 1, 0, 0] : Fin 5 → (Fin 5 →₀ ZMod 2)))
    (modU_map_of_single fun x => ?_) (Finsupp.single 0 1) (fun x hx => ?_) ?_ ?_ ?_ n
  · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    fin_cases x <;> simp [modU, Finsupp.mapRange_add]
  · fin_cases x <;> simp_all
  · simp
  · rintro ⟨e, he⟩
    have := DFunLike.congr_fun he 0
    simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_five] at this
  · intro c hc _
    refine ⟨Finsupp.single 1 (c 3), Finsupp.ext fun x => ?_⟩
    fin_cases x <;> simp
    all_goals exact (hc _ (by simp)).symm

end Values

/-! ### The counts of disks -/

section Disks

/-- Link to the hat complex of the disks.  With finitely many generators and finitely many
exponents between any two, the value on a diagram and a path is the least level of the complex
spanned over `F₂` by the generators whose differential counts the disks that miss `w`. -/
theorem IsTau.ofPath_iff_hatFloerDifferential {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus a ∩ torus b)]
    (hfin : ∀ x y : ↥(torus a ∩ torus b), (Function.support fun k : Fin 1 →₀ ℕ =>
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ (_i : Fin 1) n,
            HasClassMultiplicity SymmetricProductSpace.mk a b w φ n ↔ n = k _i).Finite)
    (n : ℤ) :
    IsTau.OfPath a b w z J n ↔
      ∃ (M : ↥(torus a ∩ torus b) → ℤ) (A : ↥(torus a ∩ torus b) → Fin 1 → ℚ),
        IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A ∧
          IsLeast {k : ℤ | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | A x 0 ≤ k},
            hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => w)
                (fun _ : Fin 1 => w) J c = 0 ∧
              c ∉ LinearMap.range (hatFloerDifferential SymmetricProductSpace.mk a b
                (fun _ : Fin 1 => w) (fun _ : Fin 1 => w) J)} n := by
  refine exists_congr fun M => exists_congr fun A => and_congr_right fun _ => ?_
  refine IsTau.isLeastLevel_iff_hat (modU_map_of_single fun x => Finsupp.ext fun y => ?_) n
  rw [Finsupp.mapRange_apply]
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹Finite ↥(torus a ∩ torus b)›
  exact LinkComplexSanity.constantCoeff_minusDifferential_single SymmetricProductSpace.mk a b
    (fun _ : Fin 1 => w) J hfin x y

open LinkComplexSanity in
/-- Value. For the line and the punctured circle in the first symmetric product of the plane,
with `w` in the bigon and `z` off it, the bigon is not counted at `U = 0` and the generators
have gradings `-1/2` and `1/2`: the value is `0`. -/
theorem IsTau.ofPath_bigon_iff {w z : ℂ} (hw : ‖w‖ < 1) (hwi : 0 < w.im)
    (hz : ‖z‖ < 1 ∧ z.im < 0 ∨ 1 < ‖z‖ ∧ z.im ≠ 0) (n : ℤ) :
    IsTau.OfPath realAxis puncturedCircle w z symStructure n ↔ n = 0 := by
  have hcases : ∀ x : ↥(torus realAxis ∩ torus puncturedCircle), x = symMinus ∨ x = symPlus := by
    intro x
    obtain ⟨y, rfl⟩ := planeGen.surjective x
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · exact Or.inl planeGen_genMinus
    · exact Or.inr planeGen_genPlus
  have hD : ∀ c, modU (minusDifferential realAxis puncturedCircle (fun _ : Fin 1 => w)
      symStructure c) = (0 : _ →ₗ[ZMod 2] _) (modU c) := modU_map_of_single fun x => by
    rcases hcases x with rfl | rfl
    · rw [minusDifferential_sym_genMinus_inside (w := fun _ => w) hw hwi]
      simp [modU]
    · rw [minusDifferential_sym_genPlus]
      simp [modU]
  have hkey : ∀ A : ↥(torus realAxis ∩ torus puncturedCircle) → Fin 1 → ℚ,
      A symPlus 0 = 1 / 2 → A symMinus 0 = -(1 / 2) →
      (IsTau.IsLeastLevel (minusDifferential realAxis puncturedCircle (fun _ : Fin 1 => w)
        symStructure) A n ↔ n = 0) := by
    intro A hp hm
    refine IsTau.isLeastLevel_iff_eq hD (Finsupp.single symMinus 1) (fun x hx => ?_) rfl ?_ ?_ n
    · rcases hcases x with rfl | rfl
      · rw [hm] at hx
        norm_num at hx
      · refine Finsupp.single_eq_of_ne fun h => ?_
        have := congrArg (fun y => A y 0) h
        simp only [hp, hm] at this
        norm_num at this
    · rw [LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero
    · intro c hc _
      have h0 : c = 0 := Finsupp.ext fun x => hc x (by
        rcases hcases x with rfl | rfl
        · rw [hm]; norm_num
        · rw [hp]; norm_num)
      rw [h0]
      exact Submodule.zero_mem _
  constructor
  · rintro ⟨M, A, hMA, hn⟩
    obtain ⟨-, -, hp, hm⟩ :=
      (isGrading_sym_bigon_iff (w := fun _ => w) (z := fun _ => z) hw hwi hz M A).1 hMA
    exact (hkey A hp hm).1 hn
  · intro hn
    classical
    have hne : symMinus ≠ symPlus := fun h => genMinus_ne_genPlus (planeGen.injective
      (planeGen_genMinus.trans (h.trans planeGen_genPlus.symm)))
    exact ⟨fun x => if x = symPlus then 0 else -1,
      fun x _ => if x = symPlus then 1 / 2 else -(1 / 2),
      (isGrading_sym_bigon_iff (w := fun _ => w) (z := fun _ => z) hw hwi hz _ _).2
        ⟨if_pos rfl, if_neg hne, if_pos rfl, if_neg hne⟩,
      (hkey _ (if_pos rfl) (if_neg hne)).2 hn⟩

open LinkComplexSanity in
/-- Non-example. With `z` in the bigon and `w` off it the bigon is counted at `U = 0`, the hat
complex is acyclic and no integer is the value: the variable `U` belongs to `w`, not to `z`. -/
theorem IsTau.not_ofPath_bigon {w z : ℂ} (hw : ‖w‖ < 1 ∧ w.im < 0 ∨ 1 < ‖w‖ ∧ w.im ≠ 0)
    (n : ℤ) : ¬ IsTau.OfPath realAxis puncturedCircle w z symStructure n := by
  rintro ⟨M, A, -, hn⟩
  have hcases : ∀ x : ↥(torus realAxis ∩ torus puncturedCircle), x = symMinus ∨ x = symPlus := by
    intro x
    obtain ⟨y, rfl⟩ := planeGen.surjective x
    rcases eq_genMinus_or_eq_genPlus y with rfl | rfl
    · exact Or.inl planeGen_genMinus
    · exact Or.inr planeGen_genPlus
  have hne : symMinus ≠ symPlus := fun h => genMinus_ne_genPlus (planeGen.injective
    (planeGen_genMinus.trans (h.trans planeGen_genPlus.symm)))
  have hsym : minusDifferential realAxis puncturedCircle (fun _ : Fin 1 => w) symStructure
      (Finsupp.single symMinus 1) = Finsupp.single symPlus 1 := by
    have h := ComplexTransport.minusDifferential_model_domLCongr (CoefficientDiffeomorph.plane ω)
      (CoefficientDiffeomorph.plane_apply ω) realAxis puncturedCircle
      (ModuliTransport.intertwines_smul_I _) (fun _ : Fin 1 => w) (Finsupp.single genMinus 1)
    rw [minusDifferential_genMinus (fun _ : Fin 1 => w) 0 (fun i m => by
        simpa using hasClassMultiplicity_bigonClass_iff_of_off hw m),
      Finsupp.domLCongr_single, Finsupp.domLCongr_single, MvPolynomial.monomial_zero',
      MvPolynomial.C_1] at h
    rw [← planeGen_genMinus, ← planeGen_genPlus]
    exact h
  set D := Finsupp.linearCombination (ZMod 2) (fun x : ↥(torus realAxis ∩ torus puncturedCircle) =>
    modU (minusDifferential realAxis puncturedCircle (fun _ : Fin 1 => w) symStructure
      (Finsupp.single x 1))) with hDdef
  have hm : D (Finsupp.single symMinus 1) = Finsupp.single symPlus 1 := by
    rw [hDdef, Finsupp.linearCombination_single, one_smul, hsym]
    simp [modU]
  have hp : D (Finsupp.single symPlus 1) = 0 := by
    rw [hDdef, Finsupp.linearCombination_single, one_smul, minusDifferential_sym_genPlus]
    simp [modU]
  refine IsTau.not_isLeastLevel_of_acyclic (D := D) (modU_map_of_single fun x => ?_)
    (fun c hc => ?_) n hn
  · rw [hDdef, Finsupp.linearCombination_single, one_smul]
  have hsplit : c = c symMinus • Finsupp.single symMinus 1 + c symPlus • Finsupp.single symPlus 1 :=
    Finsupp.ext fun x => by
      rcases hcases x with rfl | rfl <;> simp [hne, hne.symm]
  rw [hsplit, map_add, map_smul, map_smul, hm, hp, smul_zero, add_zero] at hc
  have h0 : c symMinus = 0 := by simpa using DFunLike.congr_fun hc symPlus
  refine ⟨c symPlus • Finsupp.single symMinus 1, ?_⟩
  rw [map_smul, hm]
  conv_rhs => rw [hsplit, h0, zero_smul, zero_add]

end Disks

/-! ### Diagrams with at most one generator -/

section OneGenerator

/-- Property. On a diagram with at most one generator, whatever its curves, basepoints and path,
no integer but `0` is a value. -/
theorem IsTau.OfPath.eq_zero_of_subsingleton {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Subsingleton ↥(torus a ∩ torus b)] {n : ℤ} (h : IsTau.OfPath a b w z J n) : n = 0 :=
  FloerAnalysis.Grid.ofPath_eq_zero_of_subsingleton h

/-- Value. Every diagram of genus zero gives `0`, as the diagrams of genus one of the unknot
do. -/
theorem IsTau.OfPath.eq_zero_of_genus_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {a b : Fin 0 → Set S} {w z : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x}
    {n : ℤ} (h : IsTau.OfPath a b w z J n) : n = 0 :=
  have := FloerAnalysis.Grid.subsingleton_torus_inter_zero a b
  FloerAnalysis.Grid.ofPath_eq_zero_of_subsingleton h

end OneGenerator

/-! ### The unknot -/

section Unknot

open HeegaardFloer.TorusModel Metric Real

/-- On the diagram of genus one with one crossing the value is `0`, for every path and all
basepoints off the two circles. -/
theorem IsTau.ofPath_angleTorus_iff {x₀ y₀ : ℝ} {w z : AngleTorus}
    (hw : LinkComplexSanity.OffAxes x₀ y₀ w) (hz : LinkComplexSanity.OffAxes x₀ y₀ z)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) (n : ℤ) :
    IsTau.OfPath (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J n ↔ n = 0 := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  let x : ↥(torus (meridian (Circle.exp y₀)) ∩ torus (longitude (Circle.exp x₀))) := hU.default
  have hkey : IsTau.IsLeastLevel (minusDifferential (meridian (Circle.exp y₀))
      (longitude (Circle.exp x₀)) (fun _ : Fin 1 => w) J) 0 n ↔ n = 0 := by
    rw [LinkComplexSanity.minusDifferential_angleTorus]
    refine IsTau.isLeastLevel_iff_eq (D := 0) (modU_map_of_single fun _ => by simp [modU])
      (Finsupp.single x 1) (fun y hy => by norm_num at hy) rfl ?_ (fun c hc _ => ?_) n
    · rw [LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero
    · have h0 : c = 0 := Finsupp.ext fun y => hc y (by norm_num)
      rw [h0]
      exact Submodule.zero_mem _
  constructor
  · rintro ⟨M, A, hMA, hn⟩
    obtain ⟨-, rfl⟩ := (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz M A).1 hMA
    exact hkey.1 hn
  · intro hn
    exact ⟨0, 0, (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz 0 0).2 ⟨rfl, rfl⟩,
      hkey.2 hn⟩

/-- The points of the torus over the two basepoints of the standard diagram are off the two
circles. -/
theorem offAxes_cliffordBasepoints :
    LinkComplexSanity.OffAxes π π (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) ∧
      LinkComplexSanity.OffAxes π π (AngleTorus.mk (Circle.exp (π / 2)) 1) :=
  KnotFilteredSanity.offAxes_clifford

/-- **The unknot.**  On the standard diagram of genus one and its triple, with the basepoints
`(1, -i)` and `(i, 1)`, a generic path has the value `0` and no other. -/
theorem IsTau.holdsForGenericPath_clifford_iff
    (hT : ∃ J₀, IsNearlySymmetric (meridian (Circle.exp π)) (longitude (Circle.exp π))
      CliffordTriple.markedPoint CliffordTriple.nearSet AngleTorus.flatMetric J₀) (n : ℤ) :
    HoldsForGenericPath hT (fun J => IsTau.OfPath (meridian (Circle.exp π))
      (longitude (Circle.exp π)) (AngleTorus.mk 1 (Circle.exp (-(π / 2))))
      (AngleTorus.mk (Circle.exp (π / 2)) 1) J n) ↔ n = 0 := by
  have h := fun J m => IsTau.ofPath_angleTorus_iff offAxes_cliffordBasepoints.1
    offAxes_cliffordBasepoints.2 J m
  constructor
  · intro hP
    obtain ⟨J, -, -, hJ⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) hP
    exact (h J n).1 hJ
  · rintro rfl
    exact GenericPathSanity.holdsForGenericPath_of_forall fun J _ => (h J 0).2 rfl

/-- **The choices of analytic data are harmless on the diagram of genus one.**  For all
basepoints off the two circles, all marked sets, open sets and metrics, a generic path of the
triple has the value `0` and no other. -/
theorem IsTau.holdsForGenericPath_angleTorus_iff {x₀ y₀ : ℝ} {w z : AngleTorus}
    (hw : LinkComplexSanity.OffAxes x₀ y₀ w) (hz : LinkComplexSanity.OffAxes x₀ y₀ z)
    {B : Set AngleTorus} {V : Set (SymmetricProductSpace AngleTorus 1)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (hT : ∃ J₀, IsNearlySymmetric (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) B V η J₀)
    (n : ℤ) :
    HoldsForGenericPath hT (fun J =>
      IsTau.OfPath (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J n) ↔ n = 0 := by
  constructor
  · intro hP
    obtain ⟨J, -, -, hJ⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) hP
    exact (IsTau.ofPath_angleTorus_iff hw hz J n).1 hJ
  · rintro rfl
    exact GenericPathSanity.holdsForGenericPath_of_forall fun J _ =>
      (IsTau.ofPath_angleTorus_iff hw hz J 0).2 rfl

/-- **Example: `τ` of the unknot is `0`.**  The round unknot through the Clifford torus, which is
isotopic to the standard unknot, has the value `0` on its diagram of genus one. -/
theorem exists_isTau_unknot :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.unknot.toSphere.IsotopicB K ∧ IsTau K 0 := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := HeegaardFloer.exists_clifford_data
  set w' : AngleTorus := AngleTorus.mk 1 (Circle.exp (-(π / 2))) with hw'
  set z' : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) 1 with hz'
  have hw : (ι w' : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] := by
    rw [hw', hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hz : (ι z' : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0] := by
    rw [hz', hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcd := HeegaardFloer.isComplexHeegaardDiagram_clifford hι hα hβ hw
  have hinj : Function.Injective ι := hcd.complexStructure.isEmbedding.injective
  refine ⟨Knot.cliffordUnknot, Knot.isotopic_unknot_toSphere_cliffordUnknot, AngleTorus,
    inferInstance, inferInstance, inferInstance, inferInstance, 1,
    meridian (Circle.exp π), longitude (Circle.exp π), w', z', CliffordTriple.markedPoint,
    CliffordTriple.nearSet, AngleTorus.flatMetric, ?_, CliffordTriple.meetsEveryRegion,
    CliffordTriple.disjoint_closure, ⟨_, CliffordTriple.isNearlySymmetric⟩,
    (IsTau.holdsForGenericPath_clifford_iff _ 0).2 rfl⟩
  refine ⟨_, _, α, β, ι, Manifold3.isKnotDiagram_cliffordUnknot hα hβ hw hz, hcd,
    fun k => ?_, fun k => ?_⟩
  · ext q
    refine ⟨fun hq => ⟨q.1, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.1).1]
      exact congrArg ι (Prod.ext rfl (show q.2 = _ from hq).symm)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).1] at hu
      exact (congrArg Prod.snd (hinj hu)).symm
  · ext q
    refine ⟨fun hq => ⟨q.2, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.2).2]
      exact congrArg ι (Prod.ext (show q.1 = _ from hq).symm rfl)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).2] at hu
      exact (congrArg Prod.fst (hinj hu)).symm

/-- Property. Isotopic knots have the same values. -/
theorem IsTau.of_isotopicB {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℤ} (h : K.IsotopicB K') (hn : IsTau K n) : IsTau K' n :=
  FurtherTheory.isTau_of_isotopicB h hn

/-- **Value: the standard unknot has `τ = 0`.** -/
theorem isTau_unknot : IsTau Knot.unknot.toSphere 0 := by
  obtain ⟨K, hiso, hτ⟩ := exists_isTau_unknot
  exact hτ.of_isotopicB hiso.symm

/-- **The unknot, on both sides of the comparison.**  An unknot which the grid diagram of grid
number two presents has `τ = 0`, and the grid `τ`-invariant of this diagram is `0` as well. -/
theorem exists_presents_isTau_isHatTau_unknotTwo :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2).Presents K ∧ IsTau K 0 ∧
        (⟨1, Equiv.swap 0 1, by decide⟩ : Grid.Diagram 2).IsHatTau 0 := by
  obtain ⟨K, hiso, hτ⟩ := exists_isTau_unknot
  have hN : ∀ c, c ∈ Grid.Diagram.IsHatTau.varMultiples 2 0 ↔
      ∃ e, (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) • e = c := fun c => by
    unfold Grid.Diagram.IsHatTau.varMultiples
    rw [LinearMap.mem_range]
    simp only [LinearMap.lsmul_apply]
  exact ⟨K, Grid.LinkSanity.presents_unknot_iff.2 hiso.symm, hτ, Nat.succ_pos 1,
    (Grid.Diagram.unknotTwo.isLeast_inducedFiltration_mapQ_iff_eq hN _
      (Grid.Diagram.hasHatCycle_unknotTwo_iff 0) 0).2 rfl⟩

/-- Property. A value of a knot is read on some path of nearly symmetric structures, smooth
almost complex structures, on a diagram of it with distinct basepoints on a compact surface. -/
theorem IsTau.exists_path {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {n : ℤ} (h : IsTau K n) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a b : Fin d → Set S) (w z : S)
      (J : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      CompactSpace S ∧ w ≠ z ∧ IsKnotFilteredComplex.IsDiagramOf a b w z K ∧
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧ IsTau.OfPath a b w z J n := by
  obtain ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, B, V, η, hD, -, -, hT, hP⟩ := h
  obtain ⟨J, hJ, -, hJn⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) hP
  refine ⟨S, i₁, i₂, i₃, i₄, d, a, b, w, z, J, ?_, ?_, hD, hJ.1, hJn⟩
  · obtain ⟨H₁, H₂, α, β, ι, -, hc, -⟩ := hD
    exact hc.complexStructure.compactSpace
  · rintro rfl
    exact KnotFilteredSanity.not_isDiagramOf_self hD

end Unknot

/-! ### The trefoil -/

section Trefoil

open FurtherTheory.TrefoilDiagram

/-- Example. The two waves on the torus, with their two basepoints, are a diagram of genus one of
a knot isotopic to the torus knot of type `(3, 2)`, the right-handed trefoil. -/
theorem IsTau.isDiagramOf_rightTrefoil :
    IsKnotFilteredComplex.IsDiagramOf (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve)
        wPoint zPoint Manifold3.TrefoilDiagram.knot ∧
      (Knot.torusKnot 3 2 (by decide)).IsotopicB Manifold3.TrefoilDiagram.knot :=
  ⟨FurtherTheory.TrefoilDiagram.isDiagramOf, Manifold3.TrefoilDiagram.isotopic_torusKnot_knot⟩

/-- **The trefoil.**  For every marked set in the regions, every open set off the two tori and
every metric, a generic path on the diagram of the right-handed trefoil has the value `1` and no
other: neither `0` nor the `-1` of the mirror image, and neither the choice of the data nor that
of the gradings matters. -/
theorem IsTau.holdsForGenericPath_trefoil_iff {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : MeetsEveryRegion (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) B)
    (hV : Disjoint (closure V)
      (torus (Set.range ∘ lowerCurve) ∪ torus (Set.range ∘ upperCurve)))
    (hT : ∃ J, IsNearlySymmetric (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) B V η J)
    (n : ℤ) :
    HoldsForGenericPath hT (fun J => IsTau.OfPath (Set.range ∘ lowerCurve)
      (Set.range ∘ upperCurve) wPoint zPoint J n) ↔ n = 1 :=
  holdsForGenericPath_ofPath_iff hB hV hT n

/-- **Value: the right-handed trefoil has `τ = 1`.**  The torus knot of type `(3, 2)` is isotopic
to the knot of the diagram. -/
theorem isTau_rightTrefoil : IsTau (Knot.torusKnot 3 2 (by decide)) 1 :=
  isTau_knot.of_isotopicB Manifold3.TrefoilDiagram.isotopic_torusKnot_knot.symm

end Trefoil

end KnotFloer
