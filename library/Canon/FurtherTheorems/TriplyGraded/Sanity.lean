import Canon.Lemmas.FurtherTheorems.TriplyGraded.Basepoint
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Conjugation
import Canon.Lemmas.FurtherTheorems.TriplyGraded.DifferenceReduction
import Canon.Lemmas.FurtherTheorems.TriplyGraded.OneCrossing
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Reduced
import Canon.Lemmas.FurtherTheorems.TriplyGraded.TrivialVariable
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Unknot
import Canon.Lemmas.FurtherTheorems.TriplyGraded.WideEdge
import Canon.Lemmas.Soergel.Cartan.BraidRelation
import Canon.Lemmas.Soergel.Cartan.Words
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values
import Canon.Lemmas.Braid.Mirror
import Canon.Lemmas.Braid.WordProduct
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.FurtherTheorems.TriplyGraded

/-!
# Tests for the two triply graded homologies of a closed braid

* The Rouquier complex: the ring of the differences and its reflections; the complexes of the empty
  word, of a generator and of its inverse, with all degrees and differentials; concatenation of
  words is the tensor product, and words of the same braid have homotopy equivalent complexes; it is
  the complex of Elias and Hogancamp (`Soergel.rouquierEH`) over all the variables, of the inverted
  letters, divided by the sum of the variables.
* The cube of resolutions: both differentials square to zero and commute, and they are homogeneous;
  the two maps of a crossing have the composite `x₄ - x₂`.
* The reduced homology: its values for the unknot and for the closures of the generator on two
  strands and of its inverse; words of the same braid and conjugate words have isomorphic homology;
  the homology over the whole polynomial ring is larger by one variable.
* It is the reduced homology at any base point, `Soergel.reducedPiece`, in other degrees; this gives
  the values for a trefoil.
-/

namespace FurtherTheorems.TriplyGraded

open MvPolynomial TensorProduct Soergel QuantumGroup
open KhovanovRozansky.Rasmussen (leftPos rightPos writhe)

noncomputable section

/-! ### The Rouquier complex -/

variable {m : ℕ}

/-- The reflection of the ring of the differences at the strands `i` and `i + 1`. -/
abbrev reflection (i : Fin (m - 1)) :
    MvPolynomial (Fin (m - 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (m - 1)) ℚ :=
  rootReflection ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i

/-- The variable of index `j` is the difference of the variables of the strands `j` and `j + 1`. -/
abbrev toDifference : MvPolynomial (Fin (m - 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  aeval fun j => X (leftPos j) - X (rightPos j)

/-- The reflection exchanges the variables of the strands `i` and `i + 1`. -/
theorem toDifference_reflection (i : Fin (m - 1)) (f : MvPolynomial (Fin (m - 1)) ℚ) :
    toDifference (reflection i f) =
      rename (Equiv.swap (leftPos i) (rightPos i)) (toDifference f) := by
  refine AlgHom.congr_fun (φ₁ := toDifference.comp (reflection i))
    (φ₂ := (rename (Equiv.swap (leftPos i) (rightPos i))).comp toDifference)
    (algHom_ext fun j => ?_) f
  have hne {s t : Fin m} (h : (s : ℕ) ≠ t) : s ≠ t := fun h' => h (congrArg _ h')
  have hc : ((CartanDatum.typeA (m - 1)).cartan i j : ℚ) =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
    change ((CartanMatrix.A (m - 1) i j : ℤ) : ℚ) = _
    simp only [CartanMatrix.A, Matrix.of_apply]
    split_ifs <;> simp
  rw [AlgHom.comp_apply, AlgHom.comp_apply, reflection, rootReflection_X, map_sub, map_smul,
    aeval_X, aeval_X, map_sub, rename_X, rename_X, hc]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, Equiv.swap_apply_left, Equiv.swap_apply_right, two_smul]
    ring
  have h0 : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
  rw [if_neg h]
  by_cases h1 : (i : ℕ) + 1 = j
  · have h2 : leftPos j = rightPos i := Fin.ext h1.symm
    rw [if_pos (Or.inl h1), h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne
      (hne (by change (j : ℕ) + 1 ≠ i; omega)) (hne (by change (j : ℕ) + 1 ≠ i + 1; omega)),
      neg_one_smul]
    ring
  by_cases h2 : (j : ℕ) + 1 = i
  · have h3 : rightPos j = leftPos i := Fin.ext h2
    rw [if_pos (Or.inr h2), h3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
      (hne (by change (j : ℕ) ≠ i; omega)) (hne (by change (j : ℕ) ≠ i + 1; omega)),
      neg_one_smul]
    ring
  · rw [if_neg (not_or.2 ⟨h1, h2⟩), Equiv.swap_apply_of_ne_of_ne
      (hne (by change (j : ℕ) ≠ i; omega)) (hne (by change (j : ℕ) ≠ i + 1; omega)),
      Equiv.swap_apply_of_ne_of_ne
      (hne (by change (j : ℕ) + 1 ≠ i; omega)) (hne (by change (j : ℕ) + 1 ≠ i + 1; omega)),
      zero_smul, sub_zero]

/-- The complex of the empty word is `R` in cohomological degree `0`. -/
theorem rouquierComplex_nil : rouquierComplex m [] = (regular ℚ (m - 1)).shift 0 0 := rfl

/-- The bimodule `B_i`: the tensor square of `R` over the polynomials fixed by the reflection. -/
abbrev StrandBimodule (i : Fin (m - 1)) : Type :=
  MvPolynomial (Fin (m - 1)) ℚ ⊗[fixedPoly (reflection i)] MvPolynomial (Fin (m - 1)) ℚ

open BimoduleComplex in
/-- An isomorphism of the complex of a word with one letter with the complex `K` of the letter,
moved by `c`. -/
theorem exists_equiv_shift_tensor_regular (K : BimoduleComplex ℚ (m - 1)) (c : ℤ) :
    ∃ e : K.carrier ≃ₗ[ℚ] ((K.tensor (regular ℚ (m - 1))).shift c 0).carrier,
      (∀ j u, e (K.xl j u) = ((K.tensor (regular ℚ (m - 1))).shift c 0).xl j (e u)) ∧
      (∀ j u, e (K.xr j u) = ((K.tensor (regular ℚ (m - 1))).shift c 0).xr j (e u)) ∧
      (∀ u, ((K.tensor (regular ℚ (m - 1))).shift c 0).d (e u) = e (K.d u)) ∧
      ∀ a b u, e u ∈ ((K.tensor (regular ℚ (m - 1))).shift c 0).piece a b ↔
        u ∈ K.piece (a - c) b := by
  have h := rightUnitEquiv_isBimodHom K
  refine ⟨(rightUnitEquiv K).trans (unshift _ c 0).symm, h.xl, h.xr, fun u => ?_, fun a b u => ?_⟩
  · refine Eq.trans ?_ (rightUnitEquiv_d K u).symm
    change ((Int.negOnePow 0 : ℤ) : ℚ) • (K.tensor (regular ℚ (m - 1))).d (rightUnitEquiv K u) = _
    simp
  · change rightUnitEquiv K u ∈ (K.tensor (regular ℚ (m - 1))).piece (a - c) (b - 0) ↔ _
    rw [sub_zero]
    constructor
    · intro hu
      have h1 := (IsBimodHom.symm _ h).mem _ _ _ hu
      rwa [add_zero, add_zero, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h1
    · intro hu
      simpa using h.mem _ _ _ hu

/-- The element `α ⊗ 1 + 1 ⊗ α` of `B_i`, for the difference `α` of the two strands. -/
abbrev unitElement (i : Fin (m - 1)) : StrandBimodule i := X i ⊗ₜ 1 + 1 ⊗ₜ X i

/-- The Rouquier complex of the generator of the strands `i` and `i + 1`. -/
abbrev generatorComplex (i : Fin (m - 1)) : BimoduleComplex ℚ (m - 1) :=
  rouquierComplex m [(i, true)]

/-- The complex of a generator is `R{2} → B_i`, `1 ↦ α ⊗ 1 + 1 ⊗ α` for the difference `α` of the
two strands, with `B_i` in cohomological degree `0` and `1 ⊗ 1` in degree `0`. -/
theorem exists_equiv_rouquierComplex_generator (i : Fin (m - 1)) :
    ∃ e : (MvPolynomial (Fin (m - 1)) ℚ × StrandBimodule i) ≃ₗ[ℚ] (generatorComplex i).carrier,
      (∀ j f t, e (X j * f, X j ⊗ₜ 1 * t) = (generatorComplex i).xl j (e (f, t))) ∧
      (∀ j f t, e (X j * f, 1 ⊗ₜ X j * t) = (generatorComplex i).xr j (e (f, t))) ∧
      (∀ f t, (generatorComplex i).d (e (f, t)) = e (0, f ⊗ₜ 1 * unitElement i)) ∧
      ∀ a b f t, e (f, t) ∈ (generatorComplex i).piece a b ↔
        f ∈ (if b = -1 then polyPiece ℚ (m - 1) (a - 2) else ⊥) ∧
          t ∈ (if b = 0 then fixedTensorPiece (reflection i) a else ⊥) := by
  have h : generatorComplex i =
      ((cartanNegative ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i).tensor
        (regular ℚ (m - 1))).shift 1 0 := rfl
  rw [h]
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_equiv_shift_tensor_regular
    (cartanNegative ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i) 1
  refine ⟨e, fun j f t => h1 j (f, t), fun j f t => h2 j (f, t), fun f t => ?_, fun a b f t => ?_⟩
  · refine (h3 (f, t)).trans (congrArg e (Prod.ext ?_ ?_))
    · change (((-1 : ℤ).negOnePow : ℤ) : ℚ) • (0 : MvPolynomial (Fin (m - 1)) ℚ) = 0
      rw [smul_zero]
    · change f ⊗ₜ 1 * rootUnitElement ℚ _ i + (0 : StrandBimodule i) = _
      rw [add_zero, rootUnitElement_rootRealization]
  · refine (h4 a b (f, t)).trans ?_
    change f ∈ (if b - -1 = 0 then polyPiece ℚ (m - 1) (a - 1 - 1) else ⊥) ∧
      t ∈ (if b = 0 then fixedTensorPiece (reflection i) (a - 1 + 1) else ⊥) ↔ _
    rw [sub_sub, one_add_one_eq_two, sub_add_cancel]
    simp only [sub_eq_zero]

/-- The complex of the inverse of a generator is `B_i{-2} → R{-2}`, the multiplication, with
`B_i{-2}` in cohomological degree `0`. -/
theorem exists_equiv_rouquierComplex_inverse (i : Fin (m - 1)) :
    ∃ e : (StrandBimodule i × MvPolynomial (Fin (m - 1)) ℚ) ≃ₗ[ℚ]
        (rouquierComplex m [(i, false)]).carrier,
      (∀ j t f, e (X j ⊗ₜ 1 * t, X j * f) = (rouquierComplex m [(i, false)]).xl j (e (t, f))) ∧
      (∀ j t f, e (1 ⊗ₜ X j * t, X j * f) = (rouquierComplex m [(i, false)]).xr j (e (t, f))) ∧
      (∀ g h f, (rouquierComplex m [(i, false)]).d (e (g ⊗ₜ h, f)) = e (0, g * h)) ∧
      ∀ a b t f, e (t, f) ∈ (rouquierComplex m [(i, false)]).piece a b ↔
        t ∈ (if b = 0 then fixedTensorPiece (reflection i) (a + 2) else ⊥) ∧
          f ∈ (if b = 1 then polyPiece ℚ (m - 1) (a + 2) else ⊥) := by
  have h : rouquierComplex m [(i, false)] =
      ((cartanPositive ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i).tensor
        (regular ℚ (m - 1))).shift (-1) 0 := rfl
  rw [h]
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_equiv_shift_tensor_regular
    (cartanPositive ℚ ((CartanDatum.typeA (m - 1)).rootRealization ℚ) i) (-1)
  refine ⟨e, fun j t f => h1 j (t, f), fun j t f => h2 j (t, f), fun g h f => ?_, fun a b t f => ?_⟩
  · refine (h3 (g ⊗ₜ h, f)).trans (congrArg e (Prod.ext rfl ?_))
    change reflectionMul ℚ _ i (g ⊗ₜ h) +
      (((1 : ℤ).negOnePow : ℤ) : ℚ) • (0 : MvPolynomial (Fin (m - 1)) ℚ) = _
    rw [smul_zero, add_zero]
    exact Algebra.TensorProduct.lmul'_apply_tmul (R := fixedPoly (reflection i)) g h
  · refine (h4 a b (t, f)).trans ?_
    change t ∈ (if b = 0 then fixedTensorPiece (reflection i) (a - -1 + 1) else ⊥) ∧
      f ∈ (if b - 1 = 0 then polyPiece ℚ (m - 1) (a - -1 - -1) else ⊥) ↔ _
    rw [sub_neg_eq_add, sub_neg_eq_add, add_assoc, one_add_one_eq_two]
    simp only [sub_eq_zero]

/-- The complex of a concatenation of words is the tensor product over `R` of their complexes. -/
theorem homotopyEquivalent_rouquierComplex_append (σ τ : List (Fin (m - 1) × Bool)) :
    (rouquierComplex m (σ ++ τ)).HomotopyEquivalent
      ((rouquierComplex m σ).tensor (rouquierComplex m τ)) := by
  rw [rouquierComplex, List.map_append]
  exact (((htpyEquiv_rouquierCartan_append ℚ (CartanDatum.typeA (m - 1)) _ _).shift _ _).trans
    (BimoduleComplex.HtpyEquiv.shift_tensor_shift _ _ _ _ _ _
      (by rw [KhovanovRozansky.Rasmussen.writhe_append, add_comm]) (add_zero 0)).symm)
    |>.homotopyEquivalent

/-- The comparison with the Rouquier complex of Elias and Hogancamp over the ring `ℚ[x₁, …, xₘ]`: up
to homotopy equivalence, the quotient of their complex of the word with all letters inverted by the
sum `x₁ + … + xₘ` is `F(σ)` with another internal degree. In the quotient the difference of the
variables of the strands `i` and `i + 1` acts, on both sides, as the variable of `R` of index `i`. -/
theorem exists_quotient_rouquierEH (σ : List (Fin (m - 1) × Bool)) :
    ∃ (M : BimoduleComplex ℚ m) (N : BimoduleComplex ℚ (m - 1)) (π : M.carrier →ₗ[ℚ] N.carrier),
      M.HomotopyEquivalent (rouquierEH ℚ m (σ.map fun l => (l.1, !l.2))) ∧
      N.HomotopyEquivalent ((rouquierComplex m σ).shift (-writhe σ) 0) ∧
      Function.Surjective π ∧ (∀ u, π u = 0 ↔ ∃ v, u = ∑ p, M.xl p v) ∧
      (∀ i u, π (M.xl (lo m i) u) - π (M.xl (hi m i) u) = N.xl i (π u)) ∧
      (∀ i u, π (M.xr (lo m i) u) - π (M.xr (hi m i) u) = N.xr i (π u)) ∧
      (∀ u, π (M.d u) = N.d (π u)) ∧ ∀ a b u, u ∈ M.piece a b → π u ∈ N.piece a b := by
  let τ := σ.map fun l => (l.1, !l.2)
  obtain ⟨π, h⟩ := exists_isReduction_rouquierModel ℚ τ
  refine ⟨rouquierModel ℚ m τ, diffModel ℚ m τ, π,
    (rouquierEH_htpyEquiv_rouquierModel τ).symm.homotopyEquivalent, ?_, h.surjective,
    fun u => ⟨h.ker u, ?_⟩, h.xl_sub, h.xr_sub, h.d, h.mem⟩
  · refine BimoduleComplex.HtpyEquiv.homotopyEquivalent ?_
    refine (htpyEquiv_rouquierCartan_diffModel ℚ τ).symm.trans ?_
    exact ((BimoduleComplex.HtpyEquiv.shift_shift _ _ _ _ _ (add_neg_cancel _) (add_zero 0)).trans
      (BimoduleComplex.HtpyEquiv.shift_zero _)).symm
  · rintro ⟨v, rfl⟩
    exact h.sum_xl v

open BimoduleComplex in
/-- Words of the same braid have homotopy equivalent complexes. -/
theorem homotopyEquivalent_rouquierComplex_of_mk_eq {σ τ : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk σ) = Braid.BraidGroup.mk m (FreeGroup.mk τ)) :
    (rouquierComplex m σ).HomotopyEquivalent (rouquierComplex m τ) := by
  have h1 := congrArg (Braid.BraidGroup.mirror m) h
  rw [Braid.BraidGroup.mirror_mk_mk, Braid.BraidGroup.mirror_mk_mk] at h1
  let C := CartanDatum.typeA (m - 1)
  let F := cartanPositive ℚ (C.rootRealization ℚ)
  let R := regular ℚ (m - 1)
  have hA (i j : Fin (m - 1)) (hij : i ≠ j) : C.cartan i j * C.cartan j i =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := by
    change CartanMatrix.A (m - 1) i j * CartanMatrix.A (m - 1) j i = _
    simp only [CartanMatrix.A, Matrix.of_apply, if_neg hij, if_neg hij.symm,
      or_comm (a := (j : ℕ) + 1 = i)]
    split_ifs <;> rfl
  have hcomm (i j : Fin (m - 1)) (hij : i.val + 2 ≤ j.val) :
      HtpyEquiv ((F i).tensor ((F j).tensor R)) ((F j).tensor ((F i).tensor R)) := by
    have hne : i ≠ j := fun h => by subst h; omega
    have h0 : C.cartan i j * C.cartan j i = 0 := (hA i j hne).trans (if_neg (by omega))
    have hM : C.coxeterMatrix i j = 2 := (if_neg hne).trans (if_pos h0)
    have hb := htpyEquiv_rouquierCartan_braid ℚ C i j hne
    rw [hM] at hb
    simpa only [CoxeterMatrix.alternatingWordFrom, List.map_cons, List.map_nil, rouquierCartan,
      List.foldr_cons, List.foldr_nil, if_true] using hb
  have hbraid (i j : Fin (m - 1)) (hij : i.val + 1 = j.val) :
      HtpyEquiv ((F i).tensor ((F j).tensor ((F i).tensor R)))
        ((F j).tensor ((F i).tensor ((F j).tensor R))) := by
    have hne : i ≠ j := fun h => by subst h; omega
    have h0 : C.cartan i j * C.cartan j i = 1 := (hA i j hne).trans (if_pos (Or.inl hij))
    have hM : C.coxeterMatrix i j = 3 :=
      (if_neg hne).trans ((if_neg (by rw [h0]; exact one_ne_zero)).trans (if_pos h0))
    have hb := htpyEquiv_rouquierCartan_braid ℚ C i j hne
    rw [hM] at hb
    simpa only [CoxeterMatrix.alternatingWordFrom, List.map_cons, List.map_nil, rouquierCartan,
      List.foldr_cons, List.foldr_nil, if_true] using hb
  have h2 (M N : BimoduleComplex ℚ (m - 1)) : HtpyEquiv (M.tensor (N.tensor R)) (M.tensor N) :=
    (HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _)
  have h3 : HtpyEquiv (rouquierCartan ℚ (C.rootRealization ℚ) (σ.map fun l => (l.1, !l.2)))
      (rouquierCartan ℚ (C.rootRealization ℚ) (τ.map fun l => (l.1, !l.2))) :=
    Braid.BraidGroup.foldr_rel_of_mk_eq (r := HtpyEquiv) (mul := BimoduleComplex.tensor)
      (one := R) ⟨HtpyEquiv.refl, HtpyEquiv.symm, HtpyEquiv.trans⟩
      (fun _ _ _ _ h1 h2 => h1.tensor h2) HtpyEquiv.assoc HtpyEquiv.leftUnit HtpyEquiv.rightUnit
      F (cartanNegative ℚ (C.rootRealization ℚ)) (cartanPositive_tensor_cartanNegative ℚ C)
      (cartanNegative_tensor_cartanPositive ℚ C)
      (fun i j hij => ((h2 _ _).symm.trans (hcomm i j hij)).trans (h2 _ _))
      (fun i j hij =>
        (((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor (h2 _ _).symm)).trans
          (hbraid i j hij)).trans
          ((HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor (h2 _ _).symm)).symm) h1
  rw [rouquierComplex, rouquierComplex, KhovanovRozansky.Rasmussen.writhe_eq_toAdd_exponentSum,
    KhovanovRozansky.Rasmussen.writhe_eq_toAdd_exponentSum, h]
  exact (h3.shift _ _).homotopyEquivalent

/-! ### The cube of resolutions -/

section Cube

variable {L : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool)

section Ring

variable {A : Type*} [CommRing A] (a : A) (x : Mark L m → A) (u : Cube L m A)

/-- The potential of the factorization of a closed braid is zero. -/
theorem factorizationDiff_factorizationDiff :
    factorizationDiff p a x (factorizationDiff p a x u) = 0 :=
  LinearMap.congr_fun (factorizationDiff_comp_self p a x) u

open KhovanovRozansky.Rasmussen in
/-- The factorizations are isomorphic to those in which a wide edge has the pairs
`(a; x₁ + x₂ - x₃ - x₄)` and `(0; x₁ x₂ - x₃ x₄)`. -/
theorem exists_equiv_factorizationDiff_productEntry :
    ∃ T : Cube L m A ≃ₗ[A] Cube L m A, ∀ u, factorizationDiff p a x (T u) = T fun ε =>
      wedge (fun r => (koszulPair p a x ε r).1) (u ε) + contract (productEntry p a x ε) (u ε) := by
  choose T hT using exists_equiv_productEntry p a x
  exact ⟨LinearEquiv.piCongrRight T, fun u => funext fun ε => hT ε (u ε)⟩

/-- The differential between the resolutions squares to zero. -/
theorem cubeDiff_cubeDiff : cubeDiff p b x (cubeDiff p b x u) = 0 :=
  LinearMap.congr_fun (cubeDiff_comp_self p b x) u

/-- The maps between the resolutions are homomorphisms of factorizations. -/
theorem cubeDiff_factorizationDiff :
    cubeDiff p b x (factorizationDiff p a x u) = factorizationDiff p a x (cubeDiff p b x u) :=
  LinearMap.congr_fun (cubeDiff_comp_factorizationDiff p b a x) u

end Ring

/-- The differential of the factorizations has tridegree `(1, 1, 0)`. -/
theorem map_dFactorization_piece_le (i j k : ℤ) :
    (piece p b (differenceRing L m) i j k).map (dFactorization p) ≤
      piece p b (differenceRing L m) (i + 1) (j + 1) k :=
  Submodule.map_le_iff_le_comap.2 fun _ => dFactorization_mem_piece p b le_rfl

/-- The differential between the resolutions has tridegree `(0, 0, 1)`. -/
theorem map_dCube_piece_le (i j k : ℤ) :
    (piece p b (differenceRing L m) i j k).map (dCube p b) ≤
      piece p b (differenceRing L m) i j (k + 1) :=
  Submodule.map_le_iff_le_comap.2 fun _ => dCube_mem_piece p b le_rfl

/-- Boundaries are cycles. -/
theorem boundaries_le (i j k : ℤ) :
    boundaries p b (differenceRing L m) i j k ≤ cycles p b (differenceRing L m) i j k :=
  boundaries_le_cycles p b le_rfl i j k

end Cube

/-- The map of a generator from two arcs to a wide edge, followed by the map of its inverse back to
two arcs, is the multiplication by `x₄ - x₂`. -/
theorem dCube_inverse_dCube_generator (i : Fin (m - 1)) (u : Cube 1 m (MarkRing 1 m))
    (I : Finset (Mark 1 m)) :
    dCube (fun _ => i) (fun _ => false) (dCube (fun _ => i) (fun _ => true) u) (fun _ => false) I =
      (markVar (toLex (0, leftPos i)) - markVar (toLex (1, rightPos i))) *
        u (fun _ => false) I := by
  have h (ε : Fin 1 → Bool) (b : Bool) : Function.update ε 0 b = fun _ => b :=
    funext fun j => by rw [Subsingleton.elim j 0, Function.update_self]
  change cubeDiff _ _ markVar (cubeDiff _ _ markVar u) _ I = _
  rw [cubeDiff_apply, Fin.sum_univ_one, if_pos rfl, cubeDiff_apply, Fin.sum_univ_one, h, h]
  by_cases hI : toLex ((1 : Fin 2), rightPos i) ∈ I <;> simp [hI]

/-- The homology over the whole ring is the reduced homology tensored with the polynomials in one
variable of degree `(0, 2, 0)`. -/
theorem nonempty_homology_top_equiv {L : ℕ} [NeZero m] (p : Fin L → Fin (m - 1)) (b : Fin L → Bool)
    (i j k : ℤ) : Nonempty (homology p b ⊤ i j k ≃ₗ[ℚ]
      DirectSum ℕ fun n : ℕ => homology p b (differenceRing L m) i (j - 2 * n) k) :=
  ⟨(sumPowEquiv (toLex (0, 0)) p b i j k).symm⟩

/-- The triply graded homology of the trivial braid on one strand, over the ring of the differences,
is a line in tridegree `(0, 0, 0)`. -/
theorem tripleHomology_rouquierComplex_unknot :
    Nonempty (tripleHomology (rouquierComplex 1 []) 0 0 0 ≃ₗ[ℚ] ℚ) ∧
      ∀ i q b, ¬ (i = 0 ∧ q = 0 ∧ b = 0) →
        Subsingleton (tripleHomology (rouquierComplex 1 []) i q b) := by
  have e := nonempty_tripleHomology_linearEquiv_reducedHomology (le_refl 1) []
  refine ⟨⟨(e 0 0 0).some.trans nonempty_reducedHomology_unknot.some⟩, fun i q b h => ?_⟩
  have := subsingleton_reducedHomology_unknot (i := -1 - i) (j := q + i + 1) (k := b) (by omega)
  exact (e i q b).some.toEquiv.subsingleton

/-- The reduced homology of the unknot is a line in tridegree `(-1, 1, 0)`. -/
theorem reducedHomology_unknot : Nonempty (reducedHomology 1 [] (-1) 1 0 ≃ₗ[ℚ] ℚ) ∧
    ∀ i j k, ¬ (i = -1 ∧ j = 1 ∧ k = 0) → Subsingleton (reducedHomology 1 [] i j k) :=
  ⟨nonempty_reducedHomology_unknot, fun _ _ _ => subsingleton_reducedHomology_unknot⟩

/-- The closure of the generator on two strands is an unknot, and its reduced homology is a line in
tridegree `(-1, 1, 0)`. -/
theorem reducedHomology_generator : Nonempty (reducedHomology 2 [(0, true)] (-1) 1 0 ≃ₗ[ℚ] ℚ) ∧
    ∀ i j k, ¬ (i = -1 ∧ j = 1 ∧ k = 0) → Subsingleton (reducedHomology 2 [(0, true)] i j k) := by
  have e (i j k : ℤ) : Nonempty (reducedHomology 2 [(0, true)] i j k ≃ₗ[ℚ]
      tripleHomology (rouquierComplex 2 [(0, true)]) (-1 - i) (i + j) k) := by
    have h := nonempty_tripleHomology_linearEquiv_reducedHomology one_le_two [((0 : Fin 1), true)]
      (-1 - i) (i + j) k
    rw [sub_sub_cancel, show i + j + (-1 - i) + 1 = j by ring] at h
    exact h.map LinearEquiv.symm
  refine ⟨⟨(e (-1) 1 0).some.trans nonempty_tripleHomology_generator.some⟩, fun i j k hd => ?_⟩
  have := subsingleton_tripleHomology_generator (i := -1 - i) (q := i + j) (b := k) (by omega)
  exact (e i j k).some.toEquiv.subsingleton

/-- The closure of the inverse of the generator on two strands is an unknot too. Its reduced
homology is a line in tridegree `(-2, 0, 1)`. -/
theorem reducedHomology_inverse : Nonempty (reducedHomology 2 [(0, false)] (-2) 0 1 ≃ₗ[ℚ] ℚ) ∧
    ∀ i j k, ¬ (i = -2 ∧ j = 0 ∧ k = 1) → Subsingleton (reducedHomology 2 [(0, false)] i j k) := by
  have e (i j k : ℤ) : Nonempty (reducedHomology 2 [(0, false)] i j k ≃ₗ[ℚ]
      tripleHomology (rouquierComplex 2 [(0, false)]) (-1 - i) (i + j) k) := by
    have h := nonempty_tripleHomology_linearEquiv_reducedHomology one_le_two [((0 : Fin 1), false)]
      (-1 - i) (i + j) k
    rw [sub_sub_cancel, show i + j + (-1 - i) + 1 = j by ring] at h
    exact h.map LinearEquiv.symm
  refine ⟨⟨(e (-2) 0 1).some.trans nonempty_tripleHomology_inverse.some⟩, fun i j k hd => ?_⟩
  have := subsingleton_tripleHomology_inverse (i := -1 - i) (q := i + j) (b := k) (by omega)
  exact (e i j k).some.toEquiv.subsingleton

/-- Words of the same braid have isomorphic reduced homology. -/
theorem nonempty_reducedHomology_equiv_of_mk_eq (hm : 1 ≤ m) {σ τ : List (Fin (m - 1) × Bool)}
    (h : Braid.BraidGroup.mk m (FreeGroup.mk σ) = Braid.BraidGroup.mk m (FreeGroup.mk τ))
    (i j k : ℤ) : Nonempty (reducedHomology m σ i j k ≃ₗ[ℚ] reducedHomology m τ i j k) := by
  have e := (nonempty_tripleHomology_linearEquiv_reducedHomology hm σ (-1 - i) (i + j) k).some
  have e' := (nonempty_tripleHomology_linearEquiv_reducedHomology hm τ (-1 - i) (i + j) k).some
  rw [sub_sub_cancel, show i + j + (-1 - i) + 1 = j by ring] at e e'
  exact ⟨(e.symm.trans (BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent
    (homotopyEquivalent_rouquierComplex_of_mk_eq h) _ _ _).some).trans e'⟩

/-- The reduced homology of a product of two words does not depend on their order. -/
theorem nonempty_reducedHomology_append_comm (hm : 1 ≤ m) (σ τ : List (Fin (m - 1) × Bool))
    (i j k : ℤ) :
    Nonempty (reducedHomology m (σ ++ τ) i j k ≃ₗ[ℚ] reducedHomology m (τ ++ σ) i j k) := by
  have e (σ : List (Fin (m - 1) × Bool)) :=
    nonempty_tripleHomology_linearEquiv_reducedHomology hm σ (-1 - i) (i + j) k
  rw [sub_sub_cancel, show i + j + (-1 - i) + 1 = j by ring] at e
  exact ⟨((e _).some.symm.trans (nonempty_tripleHomology_append_comm σ τ _ _ _).some).trans
    (e _).some⟩

/-- The reduced homology is the one at any base point `r`, which is made of Hochschild cohomology by
dividing out the variable of `r`. There the letters of a word stand for the inverse crossings. -/
theorem nonempty_reducedHomology_equiv_reducedPiece (σ : List (Fin (m - 1) × Bool)) (r : Fin m)
    (i j k : ℤ) : Nonempty (reducedHomology m σ i j k ≃ₗ[ℚ]
      reducedPiece ℚ m (σ.map fun l => (l.1, !l.2)) r (m + 2 * i + 1 - writhe σ)
        (i + j + m - 1 - writhe σ) (m + i - k - writhe σ)) :=
  nonempty_reducedHomology_linearEquiv_reducedPiece σ r i j k

/-- The closure of the cube of the inverse of the generator on two strands is a trefoil. Its reduced
homology has dimension three. -/
theorem finrank_reducedHomology_trefoil (i j k : ℤ) :
    Module.finrank ℚ (reducedHomology 2 (List.replicate 3 (0, false)) i j k) =
      if (i, j, k) = (-2, 0, 1) ∨ (i, j, k) = (-1, -3, 1) ∨ (i, j, k) = (-2, -4, 3) then 1
      else 0 := by
  have hw : writhe (List.replicate 3 ((0 : Fin (2 - 1)), false)) = -3 := rfl
  have h := (nonempty_reducedHomology_equiv_reducedPiece (m := 2) (List.replicate 3 (0, false)) 0
    i j k).some.finrank_eq
  rw [hw, List.map_replicate, Bool.not_false, finrank_reducedPiece_trefoil] at h
  rw [h]
  simp only [Prod.mk.injEq]
  split_ifs <;> omega

end

end FurtherTheorems.TriplyGraded
