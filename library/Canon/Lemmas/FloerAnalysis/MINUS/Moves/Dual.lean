/-
Interchanging the two families of circles of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Dual.Basic

/-!
# Interchanging the two families and the minus complex

The diagram `(Σ, β, α, w, z)` has the generators of `(Σ, α, β, w, z)`, the opposite relative
gradings and, for the reversed path, the transposed minus differential.  The transpose of an
equivalence of minus complexes is an equivalence of the transposed complexes for the opposite
gradings.  So statements about moves of the upper circles give those about moves of the lower
circles.

## Main definitions

* `FloerAnalysis.MinusDual.transposeMap`: the transpose of a map of free modules, relabelled.
* `FloerAnalysis.DoublyPointed.dual`: the interchanged doubly pointed diagram.

## Main results

* `FloerAnalysis.MinusDual.filteredHomotopyEquivalent_transpose`: the transposed equivalence.
* `FloerAnalysis.DoublyPointed.isRelativeGrading_dual_iff`: the opposite gradings.
* `FloerAnalysis.DoublyPointed.differential_dual_apply`: the transposed differential.
* `FloerAnalysis.DoublyPointed.AreRelativelyEquivalent.of_dual`: equivalences transfer.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace MinusDual

section Transpose

variable {R : Type*} [CommRing R] {G H K G' H' K' : Type*}

/-- The transpose of a linear map of free modules, with relabelled generators. -/
def transposeMap [Finite H] (σ : G → G') (τ : H → H') (f : (H' →₀ R) →ₗ[R] (G' →₀ R)) :
    (G →₀ R) →ₗ[R] (H →₀ R) :=
  Finsupp.linearCombination R fun x =>
    Finsupp.equivFunOnFinite.symm fun y => f (Finsupp.single (τ y) 1) (σ x)

/-- The entries of the transpose are those of the map, exchanged. -/
theorem transposeMap_single_apply [Finite H] (σ : G → G') (τ : H → H')
    (f : (H' →₀ R) →ₗ[R] (G' →₀ R)) (x : G) (y : H) :
    transposeMap σ τ f (Finsupp.single x 1) y = f (Finsupp.single (τ y) 1) (σ x) := by
  rw [transposeMap, Finsupp.linearCombination_single, one_smul,
    Finsupp.equivFunOnFinite_symm_apply_apply]

/-- A linear map of free modules is determined by its entries. -/
theorem ext_entries {f g : (G →₀ R) →ₗ[R] (H →₀ R)}
    (h : ∀ x y, f (Finsupp.single x 1) y = g (Finsupp.single x 1) y) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => h x y)

/-- The image of an element, entry by entry. -/
theorem apply_eq_sum [Fintype G] (f : (G →₀ R) →ₗ[R] (H →₀ R)) (v : G →₀ R) (y : H) :
    f v y = ∑ x, v x * f (Finsupp.single x 1) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The transpose of a composite. -/
theorem transposeMap_comp [Finite H] [Finite K] (σ : G → G') (τ : H ≃ H') (κ : K → K')
    (f : (H' →₀ R) →ₗ[R] (G' →₀ R)) (g : (K' →₀ R) →ₗ[R] (H' →₀ R)) :
    transposeMap σ κ (f ∘ₗ g) = transposeMap τ κ g ∘ₗ transposeMap σ τ f := by
  have := Fintype.ofFinite H
  have : Fintype H' := Fintype.ofEquiv H τ
  refine ext_entries fun x y => ?_
  rw [transposeMap_single_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    apply_eq_sum f, apply_eq_sum (transposeMap τ κ g)]
  refine (Fintype.sum_equiv τ _ _ fun b => ?_).symm
  rw [transposeMap_single_apply, transposeMap_single_apply, mul_comm]

/-- The transpose of a sum. -/
theorem transposeMap_add [Finite H] (σ : G → G') (τ : H → H')
    (f g : (H' →₀ R) →ₗ[R] (G' →₀ R)) :
    transposeMap σ τ (f + g) = transposeMap σ τ f + transposeMap σ τ g :=
  ext_entries fun x y => by simp [transposeMap_single_apply]

/-- The transpose of a difference. -/
theorem transposeMap_sub [Finite H] (σ : G → G') (τ : H → H')
    (f g : (H' →₀ R) →ₗ[R] (G' →₀ R)) :
    transposeMap σ τ (f - g) = transposeMap σ τ f - transposeMap σ τ g :=
  ext_entries fun x y => by simp [transposeMap_single_apply]

/-- The transpose of zero. -/
theorem transposeMap_zero [Finite H] (σ : G → G') (τ : H → H') :
    transposeMap σ τ (0 : (H' →₀ R) →ₗ[R] (G' →₀ R)) = 0 :=
  ext_entries fun x y => by simp [transposeMap_single_apply]

/-- The transpose of the identity. -/
theorem transposeMap_id [Finite G] {σ : G → G'} (hσ : Function.Injective σ) :
    transposeMap σ σ (LinearMap.id : (G' →₀ R) →ₗ[R] (G' →₀ R)) = LinearMap.id := by
  classical
  refine ext_entries fun x y => ?_
  rw [transposeMap_single_apply, LinearMap.id_apply, LinearMap.id_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  exact if_congr (hσ.eq_iff.trans eq_comm) rfl rfl

end Transpose

section Gradings

variable {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G H G' H' : Type*}
  {M : G' → ℤ} {A : G' → ι → ℚ} {N : H' → ℤ} {B : H' → ι → ℚ}
  {M₀ : G → ℤ} {A₀ : G → ι → ℚ} {N₀ : H → ℤ} {B₀ : H → ι → ℚ} {σ : G → G'} {τ : H → H'}
  {f : (H' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin l) (ZMod 2))}

/-- The transpose of a map of degree `a` has degree `a` for the opposite gradings. -/
theorem transposeMap_mem_maslovPiece [Finite H] {a : ℤ}
    (hf : ∀ e, ∀ c ∈ maslovPiece N e, f c ∈ maslovPiece M (e + a))
    (hM : ∀ x, M₀ x = -M (σ x)) (hN : ∀ y, N₀ y = -N (τ y)) :
    ∀ e, ∀ c ∈ maslovPiece M₀ e, transposeMap σ τ f c ∈ maslovPiece N₀ (e + a) := by
  intro e c hc
  refine MinusLaws.mem_maslovPiece_iff.2 fun y m hm => ?_
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map _ hm
  rw [transposeMap_single_apply] at h₂
  have e₁ := MinusLaws.mem_maslovPiece_iff.1 hc x m₁ h₁
  have e₂ := MinusLaws.mem_maslovPiece_iff.1 (hf _ _ (single_mem_maslovPiece (τ y))) (σ x) m₂ h₂
  rw [hM x] at e₁
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, hN y]
  omega

/-- The transpose of a filtered map is filtered for the opposite levels. -/
theorem transposeMap_mem_alexanderLevel [Finite H]
    (hf : ∀ s, ∀ c ∈ alexanderLevel comp B s, f c ∈ alexanderLevel comp A s)
    (hA : ∀ x, A₀ x = -A (σ x)) (hB : ∀ y, B₀ y = -B (τ y)) :
    ∀ s, ∀ c ∈ alexanderLevel comp A₀ s, transposeMap σ τ f c ∈ alexanderLevel comp B₀ s := by
  intro s c hc
  refine MinusLaws.mem_alexanderLevel_iff.2 fun y m hm j => ?_
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map _ hm
  rw [transposeMap_single_apply] at h₂
  have e₁ := MinusLaws.mem_alexanderLevel_iff.1 hc x m₁ h₁ j
  have e₂ := MinusLaws.mem_alexanderLevel_iff.1
    (hf _ _ (single_mem_alexanderLevel (τ y))) (σ x) m₂ h₂ j
  simp only [hA x, Pi.neg_apply] at e₁
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, hB y, Pi.neg_apply]
  linarith

/-- The transpose of a filtered complex is one for the opposite gradings. -/
theorem isFilteredComplex_transpose [Finite G] (σ : G ≃ G')
    {δ : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ) (hM : ∀ x, M₀ x = -M (σ x)) (hA : ∀ x, A₀ x = -A (σ x)) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M₀)
      (alexanderLevel comp A₀) (transposeMap σ σ δ) := by
  have := Fintype.ofFinite G
  refine MinusLaws.isFilteredComplex M₀ comp A₀ _ (fun x y m hm => ?_) (fun x y m hm j => ?_) ?_
  · exact MinusLaws.mem_maslovPiece_iff.1 (transposeMap_mem_maslovPiece
      (fun e c hc => by simpa only [sub_eq_add_neg] using h.d_mem_grade e c hc) hM hM _ _
      (single_mem_maslovPiece x)) y m hm
  · exact MinusLaws.mem_alexanderLevel_iff.1 (transposeMap_mem_alexanderLevel
      h.d_mem_level hA hA _ _ (single_mem_alexanderLevel x)) y m hm j
  · rw [← transposeMap_comp, h.d_comp_d, transposeMap_zero]

/-- **The transposed equivalence.**  The transposes of two equivalent filtered complexes are
equivalent for the opposite gradings. -/
theorem filteredHomotopyEquivalent_transpose [Finite G] [Finite H] (σ : G ≃ G') (τ : H ≃ H')
    {δ : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    {ε : (H' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (H' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (e : FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece N) (alexanderLevel comp B) ε)
    (hM : ∀ x, M₀ x = -M (σ x)) (hA : ∀ x, A₀ x = -A (σ x))
    (hN : ∀ y, N₀ y = -N (τ y)) (hB : ∀ y, B₀ y = -B (τ y)) :
    FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M₀)
      (alexanderLevel comp A₀) (transposeMap σ σ δ) (maslovPiece N₀) (alexanderLevel comp B₀)
      (transposeMap τ τ ε) := by
  obtain ⟨h, h', φ, ψ, K, K', f1, g1, u1, v1, f2, g2, u2, v2, fd, gd, r, r'⟩ := e
  refine ⟨isFilteredComplex_transpose σ h hM hA, isFilteredComplex_transpose τ h' hN hB,
    transposeMap σ τ ψ, transposeMap τ σ φ, transposeMap σ σ K, transposeMap τ τ K', ?_, ?_,
    transposeMap_mem_maslovPiece u1 hM hM, transposeMap_mem_maslovPiece v1 hN hN,
    transposeMap_mem_alexanderLevel g2 hA hB, transposeMap_mem_alexanderLevel f2 hB hA,
    transposeMap_mem_alexanderLevel u2 hA hA, transposeMap_mem_alexanderLevel v2 hB hB,
    ?_, ?_, ?_, ?_⟩
  · intro e c hc
    simpa using transposeMap_mem_maslovPiece (a := 0) (by simpa using g1) hM hN e c hc
  · intro e c hc
    simpa using transposeMap_mem_maslovPiece (a := 0) (by simpa using f1) hN hM e c hc
  · rw [← transposeMap_comp, ← transposeMap_comp, gd]
  · rw [← transposeMap_comp, ← transposeMap_comp, fd]
  · rw [← transposeMap_comp, ← transposeMap_comp, ← transposeMap_comp, ← transposeMap_add,
      add_comm, r, transposeMap_sub, transposeMap_id σ.injective]
  · rw [← transposeMap_comp, ← transposeMap_comp, ← transposeMap_comp, ← transposeMap_add,
      add_comm, r', transposeMap_sub, transposeMap_id τ.injective]

end Gradings

end MinusDual

namespace DoublyPointed

/-- The doubly pointed diagram with the two families of circles interchanged. -/
abbrev dual (P : DoublyPointed) : DoublyPointed :=
  ⟨Duality.dual P.D, P.m, P.k_eq_one, P.z⟩

/-- The relative gradings of the interchanged diagram are the opposite ones. -/
theorem isRelativeGrading_dual_iff (P : DoublyPointed) (M : P.D.Generator → ℤ)
    (A : P.D.Generator → Fin 1 → ℚ) :
    P.dual.IsRelativeGrading (fun x => -M (Duality.dualGenerator P.D x))
        (fun x => -A (Duality.dualGenerator P.D x)) ↔ P.IsRelativeGrading M A := by
  have hμ := fun (x y : P.D.Generator) φ μ => Duality.hasClassMaslovIndex_classEquiv_iff
    (x := (x : SymmetricProductSpace P.D.Surface P.D.d))
    (y := (y : SymmetricProductSpace P.D.Surface P.D.d))
    (q := SymmetricProductSpace.mk (S := P.D.Surface) (d := P.D.d))
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ μ
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hi hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · have := h₁ ((Duality.dualGenerator P.D).symm y) ((Duality.dualGenerator P.D).symm x)
        (Duality.classEquiv φ) μ nw ((hμ x y φ μ).2 hi)
        fun i => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hn i)
      simp only [Equiv.apply_symm_apply, neg_sub_neg] at this
      exact this
    · have := h₂ ((Duality.dualGenerator P.D).symm y) ((Duality.dualGenerator P.D).symm x)
        (Duality.classEquiv φ) j nw nz
        (fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hw i hi))
        fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff φ _).2 (hz i hi)
      simp only [Equiv.apply_symm_apply, Pi.neg_apply, neg_sub_neg] at this
      exact this
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x y φ μ nw hi hn => ?_, fun x y φ j nw nz hw hz => ?_⟩
    · obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
      have := h₁ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ μ nw
        ((hμ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ μ).1 hi)
        fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hn i)
      beta_reduce
      rw [neg_sub_neg]
      exact this
    · obtain ⟨ψ, rfl⟩ := Duality.classEquiv.surjective φ
      have := h₂ (Duality.dualGenerator P.D y) (Duality.dualGenerator P.D x) ψ j nw nz
        (fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hw i hi))
        fun i hi => (Duality.hasClassMultiplicity_classEquiv_iff ψ _).1 (hz i hi)
      simp only [Pi.neg_apply, neg_sub_neg]
      exact this

/-- For the reversed path the minus differential of the interchanged diagram is the transpose. -/
theorem differential_dual_apply (P : DoublyPointed) (J : P.Path) (x y : P.dual.D.Generator) :
    P.dual.differential (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) (Finsupp.single x 1) y =
      P.differential J (Finsupp.single (Duality.dualGenerator P.D y) 1)
        (Duality.dualGenerator P.D x) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.upper) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.lower)) := P.dual.D.finite_generator
  refine (MinusDifferential.single_apply _ _).trans
    (Eq.trans (finsum_congr fun k => congrArg (MvPolynomial.monomial k) ?_)
      (MinusDifferential.single_apply _ _).symm)
  refine Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses fun φ => ?_
  refine and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') P.D.isCurveFamily_lower
    P.D.isCurveFamily_upper P.D.crosses φ μ) Iff.rfl) ?_
  exact forall_congr' fun i => forall_congr' fun n =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

/-- **Interchanging the families**: if the interchanged diagrams have minus complexes equivalent
up to shifts for the reversed paths, so have the diagrams. -/
theorem AreRelativelyEquivalent.of_dual {P Q : DoublyPointed} {J : P.Path} {J' : Q.Path}
    (h : P.dual.AreRelativelyEquivalent (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) Q.dual
      (Duality.reversePath 𝓘(ℝ, Fin Q.D.d → ℂ) J')) :
    P.AreRelativelyEquivalent J Q J' := fun M A hP M' A' hQ => by
  have := P.D.finite_generator
  have := Q.D.finite_generator
  obtain ⟨a, b, e⟩ := h _ _ ((P.isRelativeGrading_dual_iff M A).2 hP) _ _
    ((Q.isRelativeGrading_dual_iff M' A').2 hQ)
  refine ⟨-a, -b, ?_⟩
  have key : ∀ (R : DoublyPointed) (K : R.Path),
      haveI := R.D.finite_generator
      MinusDual.transposeMap (Duality.dualGenerator R.D).symm (Duality.dualGenerator R.D).symm
        (R.dual.differential (Duality.reversePath 𝓘(ℝ, Fin R.D.d → ℂ) K)) = R.differential K :=
    fun R K => MinusDual.ext_entries fun x y => by
      have := R.D.finite_generator
      rw [MinusDual.transposeMap_single_apply, R.differential_dual_apply]
      simp
  rw [← key P J, ← key Q J']
  refine MinusDual.filteredHomotopyEquivalent_transpose (comp := (id : Fin 1 → Fin 1))
    (Duality.dualGenerator P.D).symm (Duality.dualGenerator Q.D).symm e ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro y
    simp only [Equiv.apply_symm_apply]
    ring
  · intro y
    simp only [Equiv.apply_symm_apply]
    abel

end DoublyPointed

end FloerAnalysis
