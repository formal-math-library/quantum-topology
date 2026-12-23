/-
The homology of a complex that is a shift of a complex tensored with a power of `V`.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.FloerAnalysis.TensorV
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.ALG.GradedPieceEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.TensorV

/-!
# Homology of complexes with extra pairs of basepoints

The homology of a filtered complex in a degree and that of its associated graded complex in a
bidegree are invariants of filtered homotopy equivalence and move with the shifts.  For a complex
equivalent to a shift of `C ⊗ V^{⊗ n}` this gives the two homological consequences of the
comparison of diagrams with several pairs of basepoints.

## Main results

* `FloerAnalysis.nonempty_degreeHomology_equiv_of_equivalent`,
  `FloerAnalysis.nonempty_degreeHomology_shift_equiv`, and their associated graded versions.
* `FloerAnalysis.nonempty_gradedTensor_finsupp_equiv`: a graded tensor product with a free
  graded module.
* `FloerAnalysis.nonempty_associatedGradedHomology_of_equivalent_tensor`: the associated graded
  homology of `C ⊗ V^{⊗ n}`.
* `FloerAnalysis.nonempty_degreeHomology_of_equivalent_tensor`: the homology by degree, when that
  of `C` is `F₂` in degree zero.
-/

open GridConcordance GridConcordance.FilteredComplex

open scoped TensorProduct DirectSum

namespace FloerAnalysis

/-- Subquotients of equal submodules are isomorphic. -/
theorem nonempty_subquotient_equiv_of_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P P' Q Q' : Submodule R M} (hP : P = P') (hQ : Q = Q') :
    Nonempty (Submodule.subquotient P Q ≃ₗ[R] Submodule.subquotient P' Q') := by
  subst hP hQ
  exact ⟨LinearEquiv.refl _ _⟩

/-- Equivalent complexes have the same homology in every degree. -/
theorem nonempty_degreeHomology_equiv_of_equivalent {C D : FilteredComplex} (h : C.Equivalent D)
    (e : ℤ) : Nonempty (degreeHomology C e ≃ₗ[ZMod 2] degreeHomology D e) := by
  classical
  -- the one-step filtration, for which the homology of the piece is that of the complex
  let F : ∀ E : FilteredComplex, ℤ → Submodule (ZMod 2) (E.Generator →₀ ZMod 2) :=
    fun _ a => if 0 ≤ a then ⊤ else ⊥
  have hF : ∀ {E E' : FilteredComplex}
      (f : (E.Generator →₀ ZMod 2) →ₗ[ZMod 2] (E'.Generator →₀ ZMod 2)) (a : ℤ),
      ∀ v ∈ F E a, f v ∈ F E' a := fun {E E'} f a v hv => by
    by_cases ha : 0 ≤ a <;> simp only [F, ha, if_true, if_false] at hv ⊢
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
  have hc : ∀ E : FilteredComplex,
      GridConcordance.FilteredHomotopyEquivalent.IsComplex E.grading (F E) E.d := fun E =>
    ⟨E.isComplex.grade_isInternal, fun a b hab => by
        by_cases ha : 0 ≤ a
        · simp [F, ha, ha.trans hab]
        · simp [F, ha],
      ⟨0, fun a ha => if_pos ha⟩, fun a => by
        by_cases ha : 0 ≤ a
        · simp [F, ha, E.isComplex.grade_isInternal.submodule_iSup_eq_top]
        · simp [F, ha],
      hF E.d, E.isComplex.d_mem_grade, E.isComplex.d_comp_d⟩
  obtain ⟨-, -, f, g, k, k', h1, h2, h3, h4, -, -, -, -, h9, h10, h11, h12⟩ := h
  obtain ⟨φ⟩ := Grid.nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent
    (Grid.d_mem_grading C) (Grid.d_mem_grading D)
    (⟨hc C, hc D, f, g, k, k', h1, h2, h3, h4, hF f, hF g, hF k, hF k', h9, h10, h11,
        h12⟩ :
      FilteredHomotopyEquivalent C.grading (F C) C.d D.grading (F D) D.d) e 0
  have hE : ∀ E : FilteredComplex, Nonempty (degreeHomology E e ≃ₗ[ZMod 2]
      GradedPieceHomology E.grading (F E) E.d e 0) := fun E => by
    refine nonempty_subquotient_equiv_of_eq ?_ ?_
    · simp [gradedPieceCycles, F]
    · simp [gradedPieceBoundaries, F]
  exact ⟨((hE C).some.trans φ).trans (hE D).some.symm⟩

/-- Equivalent complexes have the same associated graded homology. -/
theorem nonempty_associatedGradedHomology_equiv_of_equivalent {C D : FilteredComplex}
    (h : C.Equivalent D) (e s : ℤ) :
    Nonempty (associatedGradedHomology C e s ≃ₗ[ZMod 2] associatedGradedHomology D e s) :=
  Grid.nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent (Grid.d_mem_grading C)
    (Grid.d_mem_grading D) h e s

/-- The homology of a shifted complex. -/
theorem nonempty_degreeHomology_shift_equiv (C : FilteredComplex) (m a e : ℤ) :
    Nonempty (degreeHomology (shift C m a) (e + m) ≃ₗ[ZMod 2] degreeHomology C e) := by
  have hG : ∀ j, (shiftComplex C m a).grading j = C.grading (j - m) := fun j =>
    Submodule.ext fun v => mem_grading_shift_iff C m a j v
  refine nonempty_subquotient_equiv_of_eq (M := C.Generator →₀ ZMod 2) ?_ ?_
  · exact congrArg (· ⊓ LinearMap.ker C.d) ((hG _).trans
      (congrArg C.grading (add_sub_cancel_right e m)))
  · exact congrArg (·.map C.d) ((hG (e + m + 1)).trans
      (congrArg C.grading (show e + m + 1 - m = e + 1 by ring)))

/-- The associated graded homology of a shifted complex. -/
theorem nonempty_associatedGradedHomology_shift_equiv (C : FilteredComplex) (m a e s : ℤ) :
    Nonempty (associatedGradedHomology (shift C m a) (e + m) (s + a) ≃ₗ[ZMod 2]
      associatedGradedHomology C e s) := by
  have hG : ∀ j, (shiftComplex C m a).grading j = C.grading (j - m) := fun j =>
    Submodule.ext fun v => mem_grading_shift_iff C m a j v
  have hF : ∀ j, (shiftComplex C m a).filtration j = C.filtration (j - a) := fun j =>
    Submodule.ext fun v => mem_filtration_shift_iff C m a j v
  change Nonempty (GradedPieceHomology (shiftComplex C m a).grading
    (shiftComplex C m a).filtration C.d (e + m) (s + a) ≃ₗ[ZMod 2]
      GradedPieceHomology C.grading C.filtration C.d e s)
  refine nonempty_subquotient_equiv_of_eq (M := C.Generator →₀ ZMod 2) ?_ ?_ <;>
    simp only [gradedPieceCycles, gradedPieceBoundaries, hG, hF, add_sub_cancel_right,
      show e + m + 1 - m = e + 1 by ring, show s + a - 1 - a = s - 1 by ring] <;> rfl

/-- The tensor product of a graded module with the free module on graded generators `t` is, in
degree `n`, the product of the pieces of degree `n - deg t`. -/
theorem nonempty_gradedTensor_finsupp_equiv {R ι I : Type*} [CommRing R] [AddCommGroup ι]
    [Fintype I] (deg : I → ι) {P : ι → I → Prop} (hP : ∀ p t, P p t ↔ deg t = p)
    (A : ι → Type*) [∀ p, AddCommGroup (A p)] [∀ p, Module R (A p)] (n : ι) :
    Nonempty (GradedModule.GradedTensor R A (fun p => {t // P p t} →₀ R) n ≃ₗ[R]
      ((t : I) → A (n - deg t))) := by
  classical
  let idx : I → {p : ι × ι // p.1 + p.2 = n} :=
    fun t => ⟨(n - deg t, deg t), sub_add_cancel _ _⟩
  let φ : ((t : I) → A (n - deg t)) →ₗ[R]
      GradedModule.GradedTensor R A (fun p => {t // P p t} →₀ R) n :=
    ∑ t, DirectSum.lof R {p : ι × ι // p.1 + p.2 = n}
        (fun p => A p.1.1 ⊗[R] ({t // P p.1.2 t} →₀ R)) (idx t) ∘ₗ
      (TensorProduct.mk R (A (n - deg t)) ({t' // P (deg t) t'} →₀ R)).flip
        (Finsupp.single ⟨t, (hP _ t).2 rfl⟩ 1) ∘ₗ LinearMap.proj t
  have hφ : ∀ x, φ x = ∑ t, DirectSum.lof R {p : ι × ι // p.1 + p.2 = n}
      (fun p => A p.1.1 ⊗[R] ({t // P p.1.2 t} →₀ R)) (idx t)
      (x t ⊗ₜ Finsupp.single ⟨t, (hP _ t).2 rfl⟩ 1) := fun x => by
    simp [φ, LinearMap.sum_apply]
  refine ⟨(LinearEquiv.ofBijective φ ⟨?_, ?_⟩).symm⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    funext t₀
    let L := (TensorProduct.rid R (A (n - deg t₀))).toLinearMap ∘ₗ
      LinearMap.lTensor (A (n - deg t₀))
        (Finsupp.lapply (R := R) (M := R) (⟨t₀, (hP _ t₀).2 rfl⟩ : {t // P (deg t₀) t})) ∘ₗ
      DirectSum.component R {p : ι × ι // p.1 + p.2 = n}
        (fun p => A p.1.1 ⊗[R] ({t // P p.1.2 t} →₀ R)) (idx t₀)
    have hzero : ∀ (i : {p : ι × ι // p.1 + p.2 = n}) (a : A i.1.1) (s : {t // P i.1.2 t}),
        s.1 ≠ t₀ → L (DirectSum.lof R {p : ι × ι // p.1 + p.2 = n}
          (fun p => A p.1.1 ⊗[R] ({t // P p.1.2 t} →₀ R)) i (a ⊗ₜ Finsupp.single s 1)) = 0 := by
      intro i a s hs
      by_cases hi : i = idx t₀
      · subst hi
        simp only [L, LinearMap.comp_apply, DirectSum.component.lof_self]
        rw [LinearMap.lTensor_tmul, Finsupp.lapply_apply,
          Finsupp.single_eq_of_ne (fun h => hs (congrArg Subtype.val h).symm),
          TensorProduct.tmul_zero, map_zero]
      · simp only [L, LinearMap.comp_apply, DirectSum.component.of, dif_neg hi, map_zero]
    have h := congrArg L (hx.symm.trans (hφ x))
    rw [map_zero, map_sum, Finset.sum_eq_single t₀ (fun t _ ht => hzero _ _ _ ht)
      (fun h => absurd (Finset.mem_univ _) h)] at h
    simpa [L] using h.symm
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add u v hu hv =>
      obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      exact ⟨u' + v', map_add φ u' v'⟩
    | of i z =>
      obtain ⟨⟨p, q⟩, hpq⟩ := i
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add u v hu hv =>
        obtain ⟨u', hu⟩ := hu
        obtain ⟨v', hv⟩ := hv
        exact ⟨u' + v', by rw [map_add, map_add, hu, hv]⟩
      | tmul a f =>
        induction f using Finsupp.induction_linear with
        | zero => exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero, map_zero]⟩
        | add u v hu hv =>
          obtain ⟨u', hu⟩ := hu
          obtain ⟨v', hv⟩ := hv
          exact ⟨u' + v', by rw [map_add, hu, hv, TensorProduct.tmul_add, map_add]⟩
        | single t c =>
          obtain ⟨t, ht⟩ := t
          obtain rfl := (hP _ t).1 ht
          obtain rfl : p = n - deg t := eq_sub_of_add_eq hpq
          refine ⟨Pi.single t (c • a), ?_⟩
          rw [hφ, Finset.sum_eq_single t (fun t' _ ht' => by
            rw [Pi.single_eq_of_ne ht', TensorProduct.zero_tmul, map_zero])
            (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, TensorProduct.smul_tmul,
            Finsupp.smul_single_one, DirectSum.lof_eq_of]

/-- A generator of the `n`-th power of `V` as the set of factors with the lower generator. -/
def lowerFactors (n : ℕ) : (Fin n → Bool) ≃ Finset (Σ _ : Fin 1, Fin n) where
  toFun b := Finset.univ.filter fun x => b x.2 = true
  invFun T j := decide (⟨0, j⟩ ∈ T)
  left_inv b := funext fun j => by simp
  right_inv T := Finset.ext fun x => by
    obtain ⟨i, j⟩ := x
    obtain rfl := Fin.fin_one_eq_zero i
    simp

/-- The lower factors of a generator are as many as their count. -/
theorem card_lowerFactors {n : ℕ} (b : Fin n → Bool) :
    (lowerFactors n b).card = lowCount b :=
  Finset.card_bij' (fun x _ => x.2) (fun j _ => ⟨0, j⟩)
    (fun x hx => by simpa [lowerFactors] using hx)
    (fun j hj => by simpa [lowerFactors] using hj)
    (fun x _ => Sigma.ext (Fin.fin_one_eq_zero x.1).symm HEq.rfl) (fun _ _ => rfl)

/-- **The associated graded homology with extra pairs of basepoints.**  For `C` equivalent to the
shift by `(m, a)` of `C' ⊗ V^{⊗ n}` it is the bigraded tensor product of that of `C'` with the
`n`-th power of `V`, shifted by `(m, a)`. -/
theorem nonempty_associatedGradedHomology_of_equivalent_tensor {C C' : FilteredComplex} {n : ℕ}
    {m a : ℤ} (h : C.Equivalent (shift (C'.tensor (vPower n)) m a)) (e s : ℤ) :
    Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
      GradedModule.GradedTensor (ZMod 2)
        (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
        (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => n) p.1 fun _ => (p.2 : ℚ))
        (e, s)) := by
  classical
  obtain ⟨φ₁⟩ := nonempty_associatedGradedHomology_equiv_of_equivalent h (e + m) (s + a)
  obtain ⟨φ₂⟩ := nonempty_associatedGradedHomology_shift_equiv (C'.tensor (vPower n)) m a e s
  obtain ⟨φ₃⟩ := nonempty_gradedPieceHomology_tensor_equiv (C := C') (V := wPower n) rfl e s
  have hdeg : ∀ (p : ℤ × ℤ) (T : Finset (Σ _ : Fin 1, Fin n)),
      (-(T.card : ℤ) = p.1 ∧ -(∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = fun _ => (p.2 : ℚ)) ↔
        ((-(T.card : ℤ), -(T.card : ℤ)) : ℤ × ℤ) = p := by
    intro p T
    have hsum : (∑ x ∈ T, Pi.single x.1 (1 : ℚ)) = fun _ => (T.card : ℚ) := funext fun i => by
      rw [Finset.sum_apply, Finset.sum_congr rfl fun x _ => by
        rw [Fin.fin_one_eq_zero x.1, Fin.fin_one_eq_zero i, Pi.single_eq_same],
        Finset.sum_const, nsmul_one]
    rw [hsum, Prod.ext_iff, funext_iff]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h i => ?_⟩
    · have h0 := h 0
      change -(T.card : ℚ) = (p.2 : ℚ) at h0
      exact_mod_cast h0
    · change -(T.card : ℚ) = (p.2 : ℚ)
      exact_mod_cast h
  obtain ⟨φ₄⟩ := nonempty_gradedTensor_finsupp_equiv (R := ZMod 2)
    (fun T : Finset (Σ _ : Fin 1, Fin n) => ((-(T.card : ℤ), -(T.card : ℤ)) : ℤ × ℤ)) hdeg
    (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2) (e, s)
  have hb : ∀ b : Fin n → Bool, Nonempty
      (GradedPieceHomology C'.grading C'.filtration C'.d (e - (wPower n).maslov b)
          (s - (wPower n).level b) ≃ₗ[ZMod 2]
        associatedGradedHomology C'
          ((e, s) - (-((lowerFactors n b).card : ℤ), -((lowerFactors n b).card : ℤ))).1
          ((e, s) - (-((lowerFactors n b).card : ℤ), -((lowerFactors n b).card : ℤ))).2) :=
    fun b => by
      rw [card_lowerFactors]
      exact ⟨LinearEquiv.refl _ _⟩
  let φ₅ := (LinearEquiv.piCongrRight fun b => (hb b).some).trans
    (LinearEquiv.piCongrLeft (ZMod 2) (fun T : Finset (Σ _ : Fin 1, Fin n) =>
      associatedGradedHomology C' ((e, s) - (-(T.card : ℤ), -(T.card : ℤ))).1
        ((e, s) - (-(T.card : ℤ), -(T.card : ℤ))).2) (lowerFactors n))
  exact ⟨((φ₁.trans φ₂).trans φ₃).trans (φ₅.trans φ₄.symm)⟩

/-- **The homology with extra pairs of basepoints.**  For `C` equivalent to the shift by `(m, a)`
of `C' ⊗ V^{⊗ n}`, with the homology of `C'` equal to `F₂` in degree zero, it is the `n`-th power
of `V`, its top in degree `m`. -/
theorem nonempty_degreeHomology_of_equivalent_tensor {C C' : FilteredComplex} {n : ℕ}
    {m a : ℤ} (h : C.Equivalent (shift (C'.tensor (vPower n)) m a))
    (h0 : Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2))
    (hne : ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) (e : ℤ) :
    Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2] degreeHomology (vPower n) e) := by
  classical
  obtain ⟨φ₁⟩ := nonempty_degreeHomology_equiv_of_equivalent h (e + m)
  obtain ⟨φ₂⟩ := nonempty_degreeHomology_shift_equiv (C'.tensor (vPower n)) m a e
  obtain ⟨φ₃⟩ := nonempty_degreeHomology_tensor_equiv (C := C') (V := wPower n) rfl e
  have hrank : ∀ j, Module.finrank (ZMod 2) (degreeHomology C' j) = if j = 0 then 1 else 0 := by
    intro j
    split_ifs with hj
    · subst hj
      rw [h0.some.finrank_eq, Module.finrank_self]
    · have := hne j hj
      exact Module.finrank_zero_of_subsingleton
  let ψ : degreeHomology (vPower n) e ≃ₗ[ZMod 2]
      ({b : Fin n → Bool | -(lowCount b : ℤ) = e} →₀ ZMod 2) :=
    (Submodule.quotEquivOfEqBot _ (by
        rw [show (vPower n).d = 0 from rfl, Submodule.map_zero, Submodule.comap_bot,
          Submodule.ker_subtype])).trans <|
      (LinearEquiv.ofEq _ (Finsupp.supported (ZMod 2) (ZMod 2)
          {b : Fin n → Bool | -(lowCount b : ℤ) = e})
        (inf_eq_left.2 fun v _ => LinearMap.mem_ker.2 rfl)).trans
        (Finsupp.supportedEquivFinsupp _)
  have : Fintype (wPower n).Generator := inferInstanceAs (Fintype (Fin n → Bool))
  refine ⟨((φ₁.trans φ₂).trans φ₃).trans ((LinearEquiv.ofFinrankEq _ _ ?_).trans ψ.symm)⟩
  rw [Module.finrank_pi_fintype]
  refine (Finset.sum_congr rfl fun b _ => hrank (e - (wPower n).maslov b)).trans ?_
  rw [Finset.sum_boole, Module.finrank_finsupp_self, Fintype.card_subtype, Nat.cast_id]
  refine Finset.card_bij (fun b _ => b) (fun b hb => ?_) (fun _ _ _ _ h => h)
    fun b hb => ⟨b, ?_, rfl⟩
  · have hb' : e - -(lowCount b : ℤ) = 0 := (Finset.mem_filter.1 hb).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change -(lowCount b : ℤ) = e
    omega
  · have hb' : -(lowCount b : ℤ) = e := (Finset.mem_filter.1 hb).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change e - -(lowCount b : ℤ) = 0
    omega

end FloerAnalysis
