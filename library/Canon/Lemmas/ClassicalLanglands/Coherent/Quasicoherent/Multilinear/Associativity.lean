import Canon.DerivedGeometry.QuasiCoherentComplexes

/-!
# Composition of multilinear maps is unital and associative

A composite of multilinear maps of complexes in blocks of blocks of variables does not depend on
the order of composition: the Koszul signs of the two ways of sorting the variables agree.

## Main results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.comp_ofUnique`, `.ofUnique_comp`.
* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.comp_comp`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.ComplexMultilinearMap

open GradedSection KFlatTuple

variable {V X Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : V ⟶ Z}
  {ι κ μ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [LinearOrder μ] {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}

/-- Composing with identities in the variables changes nothing. -/
theorem comp_ofUnique (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (comp (f := 𝟙 X) (σ := fun _ : ι => Fin 1) (Equiv.sigmaUnique ι fun _ => Fin 1)
      (fun _ => Subsingleton.strictMono _) (fun i => ofUnique fun _ => K i) φ).app U x n =
        φ.app U x n := by
  change (koszulExponent (fun i => i) fun i => (x i).1).negOnePow •
    φ.app U (fun i => (ofUnique fun _ : Fin 1 => K i).out U fun _ => x i) n = _
  rw [koszulExponent_eq_zero _ _ fun p q h h' => lt_asymm h h', Int.negOnePow_zero, one_smul]
  refine congrArg (fun t => φ.app U t n) (funext fun i => ?_)
  exact (out_eq _ U _ (Fin.sum_univ_one _)).trans
    (Sigma.ext rfl (heq_of_eq (component_self (x i))))

/-- Composing with the identity of the target changes nothing. -/
theorem ofUnique_comp (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (comp (g := 𝟙 Y) (σ := fun _ : Unit => ι)
      ((Equiv.sigmaEquivProd Unit ι).trans (Equiv.punitProd ι)) (fun _ _ _ h => h) (fun _ => φ)
      (ofUnique fun _ : Unit => L)).app U x n = φ.app U x n := by
  change (koszulExponent (fun _ => ()) fun i => (x i).1).negOnePow •
    (φ.out U x).component n = _
  rw [koszulExponent_eq_zero _ _ fun p q _ h' => lt_irrefl _ h', Int.negOnePow_zero, one_smul]
  by_cases hn : ∑ i, (x i).1 = n
  · rw [out_eq φ U x hn]
    exact component_self _
  · exact (component_of_ne _ hn).trans (φ.app_eq_zero U x n hn).symm

section Assoc

variable {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)] {τ : μ → Type}
  [∀ k, Fintype (τ k)] [∀ k, LinearOrder (τ k)] {M : κ → CochainComplex Y.Modules ℤ}
  {N : μ → CochainComplex Z.Modules ℤ} {P : CochainComplex V.Modules ℤ}
  (e : (Σ j, σ j) ≃ ι) (e' : (Σ k, τ k) ≃ κ)

/-- The variables in a block of blocks, sorted by the smaller blocks. -/
def blockEquiv (k : μ) :
    (Σ b : τ k, σ (e' ⟨k, b⟩)) ≃ {i : ι // (e'.symm (e.symm i).1).1 = k} :=
  Equiv.ofBijective (fun p => ⟨e ⟨e' ⟨k, p.1⟩, p.2⟩, by simp⟩) <| by
    refine ⟨fun p q hpq => ?_, fun i => ?_⟩
    · have h₁ := e.injective (congrArg Subtype.val hpq)
      have h₂ : p.1 = q.1 := by
        have := e'.injective (congrArg Sigma.fst h₁)
        simpa using this
      obtain ⟨b, a⟩ := p
      obtain ⟨b', a'⟩ := q
      obtain rfl : b = b' := h₂
      simpa using h₁
    · obtain ⟨i, rfl⟩ := i
      have key : ∀ j (hj : (e.symm i).1 = j), e ⟨j, hj ▸ (e.symm i).2⟩ = i := by
        rintro _ rfl
        exact e.apply_symm_apply i
      exact ⟨⟨(e'.symm (e.symm i).1).2, (e'.apply_symm_apply _).symm ▸ (e.symm i).2⟩,
        Subtype.ext (key _ (e'.apply_symm_apply _).symm)⟩

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype μ] [LinearOrder μ]
  [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)] [∀ k, Fintype (τ k)] [∀ k, LinearOrder (τ k)] in
/-- The small block of a variable in a block of blocks. -/
theorem blockEquiv_symm_fst {k : μ} (i : {i : ι // (e'.symm (e.symm i).1).1 = k}) :
    e' ⟨k, ((blockEquiv e e' k).symm i).1⟩ = (e.symm i.1).1 := by
  have h : e ⟨e' ⟨k, ((blockEquiv e e' k).symm i).1⟩, ((blockEquiv e e' k).symm i).2⟩ = i.1 :=
    congrArg Subtype.val ((blockEquiv e e' k).apply_symm_apply i)
  rw [← h, Equiv.symm_apply_apply]

/-- Composition of multilinear maps is associative: the Koszul signs agree. -/
theorem comp_comp (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (he' : ∀ k, StrictMono fun b => e' ⟨k, b⟩)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ∀ k, ComplexMultilinearMap g (fun b : τ k => M (e' ⟨k, b⟩)) (N k))
    (χ : ComplexMultilinearMap h N P) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (comp (Equiv.sigmaFiberEquiv fun i => (e'.symm (e.symm i).1).1) (fun _ _ _ h => h)
      (fun k => comp (K := fun i : {i : ι // (e'.symm (e.symm i).1).1 = k} => K i.1)
        (blockEquiv e e' k) (fun b _ _ h => he (e' ⟨k, b⟩) h) (fun b => φ (e' ⟨k, b⟩)) (ψ k))
      χ).app U x n = (comp e he φ (comp e' he' ψ χ)).app U x n := by
  let π (i : ι) := (e.symm i).1
  let ρ (j : κ) := (e'.symm j).1
  let d (i : ι) := (x i).1
  let z (j : κ) := (φ j).out U fun a => x (e ⟨j, a⟩)
  let y (k : μ) := (ψ k).out (f ⁻¹ᵁ U) fun b => z (e' ⟨k, b⟩)
  let w (k : μ) : ℤ := koszulExponent
    (fun i : {i : ι // ρ (π i) = k} => ((blockEquiv e e' k).symm i).1) fun i => d i.1
  let E := Equiv.sigmaFiberEquiv fun i => ρ (π i)
  let c := χ.app (g ⁻¹ᵁ (f ⁻¹ᵁ U)) y n
  have hz : ∀ j, (z j).1 = ∑ p, if π p = j then d p else 0 := fun j => sum_fiber e d j
  have hL : (comp E (fun _ _ _ h => h)
      (fun k => comp (K := fun i : {i : ι // ρ (π i) = k} => K i.1)
        (blockEquiv e e' k) (fun b _ _ h => he (e' ⟨k, b⟩) h) (fun b => φ (e' ⟨k, b⟩)) (ψ k))
      χ).app U x n =
        (koszulExponent (fun i => ρ (π i)) d).negOnePow • ((∑ k, w k).negOnePow • c) := by
    refine congrArg _ (Eq.trans ?_ (app_negOnePow_smul χ _ y w n))
    refine congrArg (fun t => χ.app (g ⁻¹ᵁ (f ⁻¹ᵁ U)) t n) (funext fun k => ?_)
    have hk : ∑ b, (z (e' ⟨k, b⟩)).1 = ∑ i : {i : ι // ρ (π i) = k}, d i.1 := by
      rw [← Equiv.sum_comp (blockEquiv e e' k), Fintype.sum_sigma]
      rfl
    refine Eq.trans ?_ (congrArg
      (fun q : GradedSection (N k) (g ⁻¹ᵁ (f ⁻¹ᵁ U)) =>
        (⟨q.1, (w k).negOnePow • q.2⟩ : GradedSection (N k) (g ⁻¹ᵁ (f ⁻¹ᵁ U))))
      (out_eq (ψ k) _ (fun b => z (e' ⟨k, b⟩)) hk)).symm
    rfl
  have hR : (comp e he φ (comp e' he' ψ χ)).app U x n =
      (koszulExponent π d).negOnePow • ((∑ a, ∑ b, if b < a ∧ ρ a < ρ b then
        (∑ p, if π p = a then d p else 0) * (∑ q, if π q = b then d q else 0)
          else 0).negOnePow • c) := by
    simp only [← hz]
    rfl
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [smul_smul, smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  refine congrArg (fun t : ℤˣ => t • c) ?_
  refine Eq.trans ?_ (koszulExponent_comp π ρ d).symm
  refine congrArg (fun t : ℤ => (koszulExponent (fun i => ρ (π i)) d + t).negOnePow) ?_
  rw [← Equiv.sum_comp E, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp E, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k (fun k' _ hk => Finset.sum_eq_zero fun q _ =>
    if_neg fun h => hk (q.2.symm.trans (h.symm.trans p.2))) (by simp)]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Eq.trans (if_congr (and_congr Iff.rfl ?_) rfl rfl) (if_pos (p.2.trans q.2.symm)).symm
  rw [← (he' k).lt_iff_lt]
  exact iff_of_eq (congrArg₂ (· < ·) (blockEquiv_symm_fst e e' p) (blockEquiv_symm_fst e e' q))

end Assoc

end AlgebraicGeometry.Scheme.ComplexMultilinearMap

end
