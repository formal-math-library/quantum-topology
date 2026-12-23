import Canon.KLR.LowestWeightProjective
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.StendhalDividedIdempotent
import Canon.Lemmas.RootSystem.IntegralExamples
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic

/-!
# Tests for `KLR.lowestWeightProjective` and `KLR.lowestWeightSimple`

* General properties: the generator `e` is an idempotent, the module consists of the `x` with
  `e x = x` and it is projective; its simple quotient is simple, and is the only one, as soon as
  there is exactly one maximal submodule.
* The root datum of `GL₂` at `λ = (1, 0)`: the red strands both have the weight `1`, the one
  black strand stands between them, `e` is the idempotent of that Stendhal triple, the module
  has exactly one maximal submodule, so `L_λ` is simple and the only simple quotient, and it is
  not the projective module itself.
* At `λ = 0` there is no black strand and the module is the whole algebra.
* The root datum of `GL₃`: the word `(1, 2, 1)` is a reduced word of the longest element, the
  sequence has the powers `a, a + b, b`, the red weights are `(a, b)` and `(b, a)`, and there
  are `2ρ∨(λ)` black strands.
* Non-examples: the empty word and the words `(1, 2)` and `(1, 1, 1)` are not reduced words of
  the longest element.
-/

namespace KLR.LowestWeightProjectiveSanity

open lowestWeightProjective RootPairing RootPairingExamples

universe u v

section General

variable {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} (b : P.Base) {k : Type v}

/-- Property. The generator of the module is an idempotent. -/
theorem generator_mul_self [CommRing k] (Q : b.support → b.support → MvPolynomial (Fin 2) k)
    (lam : X) (w : List b.support) :
    TensorProductAlgebra.mk Q (redWeights b lam w) (StendhalAlgebra.dividedIdem Q
        (redWeights b lam w) (blackSequence b lam w) (placement b lam w)) *
      TensorProductAlgebra.mk Q (redWeights b lam w) (StendhalAlgebra.dividedIdem Q
        (redWeights b lam w) (blackSequence b lam w) (placement b lam w)) =
      TensorProductAlgebra.mk Q (redWeights b lam w) (StendhalAlgebra.dividedIdem Q
        (redWeights b lam w) (blackSequence b lam w) (placement b lam w)) := by
  rw [← map_mul]
  exact congrArg _ (StendhalAlgebra.ofTensorKLR_tprod_mul_self Q _ _ _
    fun _ => KLRAlgebra.dividedSeqIdem_mul_self Q _)

/-- For an idempotent `e` of a ring, the right ideal of `e` consists of the `x` with
`e x = x`. -/
theorem mem_span_iff_of_idem {R : Type*} [Ring R] {e : R} (he : e * e = e) (x : R) :
    x ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) ↔ e * x = x := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, he]
  · intro h
    exact ⟨MulOpposite.op x, by rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, h]⟩

/-- The right ideal of an idempotent is a projective module. -/
theorem projective_of_idem {R : Type*} [Ring R] {e : R} (he : e * e = e) :
    Module.Projective Rᵐᵒᵖ ↥(Submodule.span Rᵐᵒᵖ ({e} : Set R)) := by
  let f : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] ↥(Submodule.span Rᵐᵒᵖ ({e} : Set R)) :=
    LinearMap.toSpanSingleton Rᵐᵒᵖ _ ⟨e, Submodule.mem_span_singleton_self e⟩
  let g : ↥(Submodule.span Rᵐᵒᵖ ({e} : Set R)) →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (x : R)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        simp [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul] }
  refine Module.Projective.of_split g f (LinearMap.ext fun x => Subtype.ext ?_)
  show (MulOpposite.op (x : R)) • e = (x : R)
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  exact (mem_span_iff_of_idem he _).1 x.2

/-- Property. The module `P^(0, 2ρ∨(λ))_{i_λ}` is the part of `T^(λ, λ*)` fixed by left
multiplication with the idempotent. -/
theorem mem_iff [CommRing k] (Q : b.support → b.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w)
    (x : TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w)) :
    x ∈ lowestWeightProjective b Q hQ lam hlam w hw ↔
      TensorProductAlgebra.mk Q (redWeights b lam w) (StendhalAlgebra.dividedIdem Q
        (redWeights b lam w) (blackSequence b lam w) (placement b lam w)) * x = x :=
  mem_span_iff_of_idem (generator_mul_self b Q lam w) x

/-- Property. The black strands carry the labels of the sequence `i_λ`. -/
theorem blackLabels_eq (lam : X) (w : List b.support) :
    blackLabels b lam w = KLRAlgebra.divContent (blackSequence b lam w) := by
  have h := congrArg KLRAlgebra.divContent (List.flatten_ofFn_of_cut (blackSequence b lam w)
    (placement b lam w) (StendhalAlgebra.dividedIdem.block _ (placement b lam w)) fun _ => rfl)
  rw [KLRAlgebra.divContent_flatten, List.map_ofFn, List.sum_ofFn] at h
  exact h

/-- Property. The module is projective. -/
theorem projective [CommRing k] (Q : b.support → b.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w) :
    Module.Projective (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      ↥(lowestWeightProjective b Q hQ lam hlam w hw) :=
  projective_of_idem (generator_mul_self b Q lam w)

/-- Property. The projective module surjects onto `L_λ`, and the kernel of the map is the
intersection of its maximal submodules. -/
theorem mk_surjective_and_ker [Field k]
    (Q : b.support → b.support → MvPolynomial (Fin 2) k) (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w) :
    Function.Surjective (lowestWeightSimple.mk b Q hQ lam hlam w hw) ∧
      ∀ x, lowestWeightSimple.mk b Q hQ lam hlam w hw x = 0 ↔
        ∀ K : Submodule (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
          ↥(lowestWeightProjective b Q hQ lam hlam w hw), IsCoatom K → x ∈ K := by
  refine ⟨Submodule.mkQ_surjective _, fun x => ?_⟩
  show Submodule.Quotient.mk (p := Module.jacobson _ _) x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Module.jacobson, Submodule.mem_sInf]
  rfl

/-- If a module has exactly one maximal submodule, the quotient by the intersection of the
maximal submodules is simple, and every simple quotient of the module is isomorphic to it. -/
theorem isSimple_and_unique_of_isCoatom {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) (hN : ∀ K : Submodule R M, IsCoatom K ↔ K = N) :
    IsSimpleModule R (M ⧸ Module.jacobson R M) ∧
      ∀ {S : Type v} [AddCommGroup S] [Module R S] (f : M →ₗ[R] S), IsSimpleModule R S →
        Function.Surjective f → Nonempty ((M ⧸ Module.jacobson R M) ≃ₗ[R] S) := by
  have hJ : Module.jacobson R M = N := by
    rw [Module.jacobson, show {m : Submodule R M | IsCoatom m} = {N} from
      Set.ext fun K => (hN K).trans Set.mem_singleton_iff.symm]
    exact sInf_singleton
  refine ⟨isSimpleModule_iff_isCoatom.2 (hJ ▸ (hN N).2 rfl), fun f hS hf => ?_⟩
  have hk : LinearMap.ker f = N := (hN _).1 (isSimpleModule_iff_isCoatom.1
    (IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective f hf)))
  exact ⟨(Submodule.quotEquivOfEq _ _ (hJ.trans hk.symm)).trans
    (LinearMap.quotKerEquivOfSurjective f hf)⟩

/-- Property. When the module has exactly one maximal submodule, `L_λ` is simple. -/
theorem lowestWeightSimple_of_isCoatom [Field k]
    (Q : b.support → b.support → MvPolynomial (Fin 2) k) (hQ : IsParameterMatrix b Q) (lam : X)
    (hlam : ∀ i : b.support, 0 ≤ P.toLinearMap lam (P.coroot i)) (w : List b.support)
    (hw : IsLongestWord b w)
    (N : Submodule (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      ↥(lowestWeightProjective b Q hQ lam hlam w hw))
    (hN : ∀ K, IsCoatom K ↔ K = N) :
    IsSimpleModule (TensorProductAlgebra Q (redWeights b lam w) (blackLabels b lam w))ᵐᵒᵖ
      (lowestWeightSimple b Q hQ lam hlam w hw) :=
  (isSimple_and_unique_of_isCoatom.{v, _, _} N hN).1

end General

/-! ### `GL₂` -/

/-- The roots `±(1, -1)` of `GL₂`. -/
def gl2Root : Fin 2 ↪ ℤ × ℤ :=
  ⟨![(1, -1), (-1, 1)], by decide⟩

/-- The root datum of `GL₂`. -/
noncomputable def gl2 : RootPairing (Fin 2) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot2
  root := gl2Root
  coroot := gl2Root
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := fun _ => Equiv.swap 0 1
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

/-- The base `{(1, -1)}` of `GL₂`. -/
noncomputable def gl2Base : gl2.Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    decide
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    decide
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)

/-- The simple root of `GL₂`. -/
noncomputable def a₀ : gl2Base.support := ⟨0, by simp [gl2Base]⟩

/-- The simple root is the only one. -/
theorem eq_a₀ (i : gl2Base.support) : i = a₀ := by
  obtain ⟨i, hi⟩ := i
  have : i = 0 := by simpa [gl2Base] using hi
  subst this
  rfl

/-- The heights of the roots of `GL₂`. -/
theorem gl2_height (i : Fin 2) : gl2Base.height i = ![1, -1] i := by
  fin_cases i
  · exact (RootPairing.Base.height_eq_sum (f := fun _ => 1) (by simp [gl2Base])).trans (by
      simp [gl2Base])
  · exact (RootPairing.Base.height_eq_sum (f := fun _ => -1)
      (by simp [gl2Base, gl2, gl2Root])).trans (by simp [gl2Base])

/-- The word with the simple reflection once is a reduced word of the longest element. -/
theorem gl2_isLongestWord : IsLongestWord gl2Base [a₀] := by
  constructor
  · intro i
    rw [eq_a₀ i, RootPairing.Base.isPos_iff, gl2_height]
    decide
  · classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin 2 => gl2Base.IsPos i) = {0} from ?_]
    · rfl
    · ext i
      fin_cases i <;> simp [RootPairing.Base.isPos_iff, gl2_height]

/-- Non-example. The empty word is not a reduced word of the longest element of `GL₂`. -/
theorem gl2_not_isLongestWord_nil : ¬ IsLongestWord gl2Base [] := fun h =>
  h.1 a₀ (by simp [RootPairing.Base.isPos_iff, gl2_height, a₀])

/-- The weight `(1, 0)` is dominant. -/
theorem gl2_dominant (i : gl2Base.support) :
    0 ≤ gl2.toLinearMap ((1, 0) : ℤ × ℤ) (gl2.coroot i) := by
  rw [eq_a₀ i]
  simp [a₀, gl2, gl2Root]

/-- Value. At `λ = (1, 0)` both red strands have the weight `1`. -/
theorem gl2_redWeights (m : Fin 2) (i : gl2Base.support) :
    redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀] m i = 1 := by
  rw [eq_a₀ i]
  fin_cases m <;>
    simp [redWeights, coefficients, a₀, gl2, gl2Root, RootPairing.reflection_apply,
      RootPairing.coroot']

/-- Value. At `λ = (1, 0)` the sequence is the simple root once. -/
theorem gl2_blackSequence : blackSequence gl2Base ((1, 0) : ℤ × ℤ) [a₀] = [(a₀, 1)] := by
  simp [blackSequence, Base.extremalSequence, a₀, gl2, gl2Root]

/-- Value. The black strand stands on the right of `λ` and on the left of `λ*`. -/
theorem gl2_placement :
    ((placement gl2Base ((1, 0) : ℤ × ℤ) [a₀]) 0 : ℕ) = 0 ∧
      ((placement gl2Base ((1, 0) : ℤ × ℤ) [a₀]) 1 : ℕ) = 1 := by
  simp [placement, gl2_blackSequence]

/-- Value. There is one black strand. -/
theorem gl2_blackLabels :
    blackLabels gl2Base ((1, 0) : ℤ × ℤ) [a₀] = ({a₀} : Multiset gl2Base.support) := by
  rw [blackLabels_eq, gl2_blackSequence]
  simp [KLRAlgebra.divContent]

/-! ### One black strand between two red strands of weight one -/

section OneStrand

open TensorProductAlgebra
open StendhalTriple (onePos)

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin 2 → I → ℕ) (i : I)

/-- For two red strands of weight `1` the numbers `Λ_1` and `Λ_2` are `1` and `2`. -/
theorem lamSum_one_two (h : ∀ m, lam m i = 1) : lamSum lam i 1 = 1 ∧ lamSum lam i 2 = 2 := by
  rw [lamSum, lamSum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [h]

/-- The path from the middle position to the right and back is zero. -/
theorem oneBasis_mul_oneBasis (h : ∀ m, lam m i = 1)
    (a : Fin (min (lamSum lam i 2) (lamSum lam i 1)))
    (c : Fin (min (lamSum lam i 1) (lamSum lam i 2))) :
    oneBasis Q lam i 2 1 a * oneBasis Q lam i 1 2 c = 0 := by
  have h1 := (lamSum_one_two lam i h).1
  have h2 := (lamSum_one_two lam i h).2
  have ha : (a : ℕ) = 0 := by have := a.2; omega
  have hc : (c : ℕ) = 0 := by have := c.2; omega
  rw [oneBasis, oneBasis, ← map_mul, StendhalAlgebra.word, StendhalAlgebra.word, ha, hc,
    pow_zero, pow_zero, one_mul, one_mul,
    StendhalAlgebra.path_eq_pathLeft Q lam i (show 1 ≤ 2 by omega),
    StendhalAlgebra.path_eq_pathRight Q lam i (show 1 ≤ 2 by omega)]
  have key : StendhalAlgebra.upAt Q lam i 1 * StendhalAlgebra.downAt Q lam i 1 =
      StendhalAlgebra.dotAt Q lam i 1 ^ lamSum lam i 1 * StendhalAlgebra.idemAt Q lam i 1 := by
    rw [StendhalAlgebra.upAt_mul_downAt Q lam i (show 1 < 2 by omega), h, h1]
  show mk Q lam (StendhalAlgebra.upAt Q lam i 1 * StendhalAlgebra.idemAt Q lam i 2 *
    (StendhalAlgebra.downAt Q lam i 1 * StendhalAlgebra.idemAt Q lam i 1)) = 0
  rw [StendhalAlgebra.upAt_mul_idemAt, ← mul_assoc, key, mul_assoc,
    StendhalAlgebra.idemAt_mul_idemAt, mk_dotAt_pow_mul_idemAt Q lam i (show 1 ≤ 2 by omega)]

/-- An element from the middle position to the right, followed by one back, is zero. -/
theorem idem_one_two_one (h : ∀ m, lam m i = 1) (x y : TensorProductAlgebra Q lam {i}) :
    idem Q lam (onePos lam i 1) * x * idem Q lam (onePos lam i 2) *
      (idem Q lam (onePos lam i 2) * y * idem Q lam (onePos lam i 1)) = 0 := by
  have h12 : (1 : ℕ) ≤ 2 := by omega
  have hx := (idem_mul_mul_idem_eq_iff Q lam i (p := 2) (q := 1) le_rfl h12
    (idem Q lam (onePos lam i 1) * x * idem Q lam (onePos lam i 2))).1 (by
      simp only [mul_assoc, idem_mul_idem]
      rw [← mul_assoc, idem_mul_idem])
  have hy := (idem_mul_mul_idem_eq_iff Q lam i (p := 1) (q := 2) h12 le_rfl
    (idem Q lam (onePos lam i 2) * y * idem Q lam (onePos lam i 1))).1 (by
      simp only [mul_assoc, idem_mul_idem]
      rw [← mul_assoc, idem_mul_idem])
  generalize idem Q lam (onePos lam i 1) * x * idem Q lam (onePos lam i 2) = u at hx ⊢
  generalize idem Q lam (onePos lam i 2) * y * idem Q lam (onePos lam i 1) = v at hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      exact oneBasis_mul_oneBasis Q lam i h a c
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Algebra.mul_smul_comm, hx, smul_zero]
  | zero => exact zero_mul _
  | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
  | smul c x _ hx => rw [Algebra.smul_mul_assoc, hx, smul_zero]

/-- The projective module of the black strand between the red strands: it has exactly one
maximal submodule, and that is not zero. -/
theorem exists_unique_coatom (h : ∀ m, lam m i = 1) :
    ∃ N : Submodule (TensorProductAlgebra Q lam {i})ᵐᵒᵖ
        ↥(Submodule.span (TensorProductAlgebra Q lam {i})ᵐᵒᵖ {idem Q lam (onePos lam i 1)}),
      (∀ K, IsCoatom K ↔ K = N) ∧ N ≠ ⊥ := by
  set e := idem Q lam (onePos lam i 1) with he
  have hee : e * e = e := idem_mul_idem Q lam _
  have h0 : idem Q lam (onePos lam i 0) = 0 :=
    idem_eq_zero_of_isViolated Q lam ((StendhalTriple.onePos_isViolated_iff (by omega)).2 rfl)
  have hsum : e + idem Q lam (onePos lam i 2) = 1 := by
    rw [← sum_idem_onePos Q lam i, Fin.sum_univ_three]
    show _ = idem Q lam (onePos lam i 0) + _ + _
    rw [h0, zero_add]
    rfl
  let N : Submodule (TensorProductAlgebra Q lam {i})ᵐᵒᵖ
      ↥(Submodule.span (TensorProductAlgebra Q lam {i})ᵐᵒᵖ {e}) :=
    { carrier := {x | (x : TensorProductAlgebra Q lam {i}) * e = 0}
      add_mem' := fun {x y} hx hy => by
        show ((x : TensorProductAlgebra Q lam {i}) + y) * e = 0
        rw [add_mul, hx, hy, add_zero]
      zero_mem' := zero_mul e
      smul_mem' := fun c x hx => by
        obtain ⟨x, hx'⟩ := x
        have hxe : e * x = x := (mem_span_iff_of_idem hee x).1 hx'
        change x * e = 0 at hx
        show (c • x) * e = 0
        rw [MulOpposite.smul_eq_mul_unop]
        calc x * c.unop * e = x * (e + idem Q lam (onePos lam i 2)) * c.unop * e := by
              rw [hsum, mul_one]
          _ = e * x * idem Q lam (onePos lam i 2) * c.unop * e := by
              rw [mul_add, add_mul, add_mul, hx, zero_mul, zero_mul, zero_add, hxe]
          _ = e * x * idem Q lam (onePos lam i 2) *
                (idem Q lam (onePos lam i 2) * c.unop * e) := by
              simp only [mul_assoc]
              rw [← mul_assoc (idem Q lam (onePos lam i 2)) (idem Q lam (onePos lam i 2)),
                idem_mul_idem]
          _ = 0 := idem_one_two_one Q lam i h x c.unop }
  have hli : ∀ {p q : ℕ}, p ≤ 2 → q ≤ 2 → 1 ≤ p → 1 ≤ q →
      ∃ z : TensorProductAlgebra Q lam {i},
        idem Q lam (onePos lam i q) * z * idem Q lam (onePos lam i p) = z ∧ z ≠ 0 := by
    intro p q hp hq hp1 hq1
    have hpos : 0 < min (lamSum lam i p) (lamSum lam i q) := by
      have := lamSum_mono lam i hp1
      have := lamSum_mono lam i hq1
      have := (lamSum_one_two lam i h).1
      omega
    exact ⟨oneBasis Q lam i p q ⟨0, hpos⟩,
      (idem_mul_mul_idem_eq_iff Q lam i hp hq _).2 (Submodule.subset_span ⟨_, rfl⟩),
      (linearIndependent_oneBasis Q lam i hp hq).ne_zero _⟩
  have hscal : ∀ z : TensorProductAlgebra Q lam {i}, e * z * e = z → ∃ c : k, c • e = z := by
    intro z hz
    have h1 := (lamSum_one_two lam i h).1
    have hz' := (idem_mul_mul_idem_eq_iff Q lam i (p := 1) (q := 1) (by omega) (by omega) z).1 hz
    rw [← Submodule.mem_span_singleton]
    refine Submodule.span_mono ?_ hz'
    rintro _ ⟨a, rfl⟩
    have ha : (a : ℕ) = 0 := by have := a.2; omega
    rw [Set.mem_singleton_iff, oneBasis, ha, StendhalAlgebra.word_zero_self]
    rfl
  have he0 : e ≠ 0 := by
    obtain ⟨z, hz, hz0⟩ := hli (p := 1) (q := 1) (by omega) (by omega) le_rfl le_rfl
    intro h'
    rw [← he, h', mul_zero] at hz
    exact hz0 hz.symm
  let g : ↥(Submodule.span (TensorProductAlgebra Q lam {i})ᵐᵒᵖ {e}) :=
    ⟨e, Submodule.mem_span_singleton_self e⟩
  have hNtop : N ≠ ⊤ := fun hN => he0 (by
    have h' : g ∈ N := hN ▸ Submodule.mem_top
    change e * e = 0 at h'
    rwa [hee] at h')
  have hle : ∀ K, K ≠ ⊤ → K ≤ N := by
    intro K hK x hx
    by_contra hxN
    apply hK
    obtain ⟨c, hc⟩ := hscal ((x : TensorProductAlgebra Q lam {i}) * e) (by
      rw [← mul_assoc, (mem_span_iff_of_idem hee _).1 x.2, mul_assoc, hee])
    have hc0 : c ≠ 0 := fun h' => hxN (by
      show (x : TensorProductAlgebra Q lam {i}) * e = 0
      rw [← hc, h', zero_smul])
    have hg : g ∈ K := by
      have h' := K.smul_mem (MulOpposite.op (c⁻¹ • e)) hx
      convert h' using 1
      refine Subtype.ext ?_
      show e = MulOpposite.op (c⁻¹ • e) • (x : TensorProductAlgebra Q lam {i})
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Algebra.mul_smul_comm, ← hc,
        smul_smul, inv_mul_cancel₀ hc0, one_smul]
    refine eq_top_iff.2 fun y _ => ?_
    have h' := K.smul_mem (MulOpposite.op (y : TensorProductAlgebra Q lam {i})) hg
    convert h' using 1
    refine Subtype.ext ?_
    show (y : TensorProductAlgebra Q lam {i}) = MulOpposite.op _ • e
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      (mem_span_iff_of_idem hee _).1 y.2]
  have hN : IsCoatom N := ⟨hNtop, fun K hK => by
    by_contra h'
    exact absurd (hle K h') (not_le_of_gt hK)⟩
  refine ⟨N, fun K => ⟨fun hK => ?_, fun hK => hK ▸ hN⟩, fun hN0 => ?_⟩
  · rcases hK.le_iff.1 (hle K hK.1) with h' | h'
    · exact absurd h' hNtop
    · exact h'.symm
  · obtain ⟨z, hz, hz0⟩ := hli (p := 2) (q := 1) le_rfl (by omega) (by omega) le_rfl
    have hzmem : z ∈ Submodule.span (TensorProductAlgebra Q lam {i})ᵐᵒᵖ {e} := by
      rw [mem_span_iff_of_idem hee, ← hz, ← mul_assoc, ← mul_assoc, hee]
    have hzN : (⟨z, hzmem⟩ : ↥(Submodule.span (TensorProductAlgebra Q lam {i})ᵐᵒᵖ {e})) ∈ N := by
      show z * e = 0
      rw [← hz, mul_assoc, idem_mul_idem_of_ne Q lam (fun h' =>
        absurd (StendhalTriple.onePos_injective (by omega) (by omega) h') (by omega)), mul_zero]
    rw [hN0, Submodule.mem_bot] at hzN
    exact hz0 (congrArg Subtype.val hzN)

/-- The idempotent of the middle position is not the unit: the position on the right of both
red strands has an idempotent too, and it is not zero. -/
theorem idem_onePos_one_ne_one (h : ∀ m, lam m i = 1) {ν : Multiset I} (hν : ν = {i})
    (s : StendhalTriple lam ν) (h0 : (s.kappa 0 : ℕ) = 0) (h1 : (s.kappa 1 : ℕ) = 1) :
    idem Q lam s ≠ 1 := by
  subst hν
  have hp : s.pos = 1 := by
    have e0 := (s.kappa_eq_zero_iff 0).1 h0
    have e1 : ¬ ((1 : Fin 2) : ℕ) < s.pos := fun h' => by
      have := (s.kappa_eq_zero_iff 1).2 h'
      omega
    simp at e0 e1
    omega
  rw [s.eq_onePos, hp]
  intro he
  have hpos : 0 < min (lamSum lam i 2) (lamSum lam i 2) := by
    have := (lamSum_one_two lam i h).2
    omega
  refine (linearIndependent_oneBasis Q lam i (p := 2) (q := 2) le_rfl le_rfl).ne_zero ⟨0, hpos⟩ ?_
  rw [← (idem_mul_mul_idem_eq_iff Q lam i (p := 2) (q := 2) le_rfl le_rfl _).2
    (Submodule.subset_span ⟨⟨0, hpos⟩, rfl⟩), ← mul_one (idem Q lam (onePos lam i 2)), ← he,
    idem_mul_idem_of_ne Q lam (fun h' =>
      absurd (StendhalTriple.onePos_injective (by omega) (by omega) h') (by omega)),
    zero_mul, zero_mul]

/-- The same for any name of the label multiset and of the Stendhal triple. -/
theorem exists_unique_coatom_of_eq (h : ∀ m, lam m i = 1) {ν : Multiset I}
    (hν : ν = {i}) (s : StendhalTriple lam ν) (h0 : (s.kappa 0 : ℕ) = 0)
    (h1 : (s.kappa 1 : ℕ) = 1) (x : TensorProductAlgebra Q lam ν) (hx : x = idem Q lam s) :
    ∃ N : Submodule (TensorProductAlgebra Q lam ν)ᵐᵒᵖ
        ↥(Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {x}),
      (∀ K, IsCoatom K ↔ K = N) ∧ N ≠ ⊥ := by
  subst hν hx
  have hp : s.pos = 1 := by
    have e0 := (s.kappa_eq_zero_iff 0).1 h0
    have e1 : ¬ ((1 : Fin 2) : ℕ) < s.pos := fun h' => by
      have := (s.kappa_eq_zero_iff 1).2 h'
      omega
    simp at e0 e1
    omega
  rw [s.eq_onePos, hp]
  exact exists_unique_coatom Q lam i h

end OneStrand

/-- Example. For `GL₂` the zero matrix is a choice of parameter polynomials. -/
theorem gl2_isParameterMatrix_zero (k : Type v) [CommRing k] :
    IsParameterMatrix gl2Base
      (0 : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k) := by
  refine ⟨⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j h => ?_, fun _ => Nat.one_pos,
    fun _ _ => rfl⟩, fun i j => ?_, ⟨fun _ => rfl, fun i j h => ?_, fun i j h => ?_,
    fun _ _ => (map_zero _).symm⟩⟩
  · exact absurd ((eq_a₀ i).trans (eq_a₀ j).symm) h
  · rw [eq_a₀ i, eq_a₀ j, RootPairing.pairing_same]
  · exact absurd ((eq_a₀ i).trans (eq_a₀ j).symm) h
  · exact absurd ((eq_a₀ i).trans (eq_a₀ j).symm) h

/-- Non-example. The constant matrix `1` is no choice of parameter polynomials: `Q_ii ≠ 0`. -/
theorem gl2_not_isParameterMatrix_one (k : Type v) [CommRing k] [Nontrivial k] :
    ¬ IsParameterMatrix gl2Base
      (fun _ _ => (1 : MvPolynomial (Fin 2) k)) :=
  fun ⟨_, _, h⟩ => one_ne_zero (h.diag a₀)

/-- Value and example. In `GL₂` at `λ = (1, 0)` the generator is the idempotent of the Stendhal
triple with the black strand between the red strands, and the module has exactly one maximal
submodule, which is not zero. -/
theorem gl2_exists_unique_coatom {k : Type v} [Field k]
    (Q : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix gl2Base Q) :
    ∃ N : Submodule (TensorProductAlgebra Q (redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀])
        (blackLabels gl2Base ((1, 0) : ℤ × ℤ) [a₀]))ᵐᵒᵖ
      ↥(lowestWeightProjective gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀]
        gl2_isLongestWord),
      (∀ K, IsCoatom K ↔ K = N) ∧ N ≠ ⊥ := by
  have hseq := gl2_blackSequence
  obtain ⟨s, hs, -, he⟩ :=
    StendhalAlgebra.exists_ofTensorKLR_tprod_dividedSeqIdem_eq_idem Q
      (redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀]) (blackSequence gl2Base ((1, 0) : ℤ × ℤ) [a₀])
      (placement gl2Base ((1, 0) : ℤ × ℤ) [a₀]) (by rw [hseq]; simp)
      (StendhalAlgebra.dividedIdem.block _ _) (fun _ => rfl)
  exact exists_unique_coatom_of_eq Q _ a₀ (fun m => gl2_redWeights m a₀) gl2_blackLabels s
    (by rw [hs]; exact gl2_placement.1) (by rw [hs]; exact gl2_placement.2) _
    (congrArg (TensorProductAlgebra.mk Q _) he)

/-- Example. In `GL₂` at `λ = (1, 0)` the module `L_λ` is simple, every simple quotient of the
projective module is isomorphic to it, and the projective module is not isomorphic to it. -/
theorem gl2_lowestWeightSimple {k : Type v} [Field k]
    (Q : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix gl2Base Q) :
    let T := (TensorProductAlgebra Q (redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀])
      (blackLabels gl2Base ((1, 0) : ℤ × ℤ) [a₀]))ᵐᵒᵖ
    let M := lowestWeightProjective gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀] gl2_isLongestWord
    let L := lowestWeightSimple gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀] gl2_isLongestWord
    IsSimpleModule T L ∧
      (∀ {S : Type v} [AddCommGroup S] [Module T S] (f : ↥M →ₗ[T] S), IsSimpleModule T S →
        Function.Surjective f → Nonempty (L ≃ₗ[T] S)) ∧
      IsEmpty (↥M ≃ₗ[T] L) := by
  intro T M L
  obtain ⟨N, hN, hN0⟩ := gl2_exists_unique_coatom Q hQ
  have h := isSimple_and_unique_of_isCoatom.{v, _, _} N hN
  refine ⟨h.1, h.2, ⟨fun e => ?_⟩⟩
  have : IsSimpleModule T L := h.1
  have hM : IsSimpleModule T ↥M := IsSimpleModule.congr e
  rcases eq_bot_or_eq_top N with h' | h'
  · exact hN0 h'
  · exact ((hN N).2 rfl).1 h'

/-- Non-example. In `GL₂` at `λ = (1, 0)` the projective module is not all of the algebra. -/
theorem gl2_ne_top {k : Type v} [Field k]
    (Q : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix gl2Base Q) :
    lowestWeightProjective gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀] gl2_isLongestWord ≠
      ⊤ := by
  intro h
  have hseq := gl2_blackSequence
  obtain ⟨s, hs, -, he⟩ :=
    StendhalAlgebra.exists_ofTensorKLR_tprod_dividedSeqIdem_eq_idem Q
      (redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀]) (blackSequence gl2Base ((1, 0) : ℤ × ℤ) [a₀])
      (placement gl2Base ((1, 0) : ℤ × ℤ) [a₀]) (by rw [hseq]; simp)
      (StendhalAlgebra.dividedIdem.block _ _) (fun _ => rfl)
  refine idem_onePos_one_ne_one Q _ a₀ (fun m => gl2_redWeights m a₀) gl2_blackLabels s
    (by rw [hs]; exact gl2_placement.1) (by rw [hs]; exact gl2_placement.2) ?_
  have h1 := (mem_iff gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀] gl2_isLongestWord 1).1
    (h ▸ Submodule.mem_top)
  rw [mul_one] at h1
  exact (congrArg (TensorProductAlgebra.mk Q _) he).symm.trans h1

/-- Non-example. In `GL₂` at `λ = (1, 0)` the module `L_λ` is not the projective module. -/
theorem gl2_not_equiv {k : Type v} [Field k]
    (Q : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix gl2Base Q) :
    IsEmpty (↥(lowestWeightProjective gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀]
        gl2_isLongestWord) ≃ₗ[(TensorProductAlgebra Q (redWeights gl2Base ((1, 0) : ℤ × ℤ) [a₀])
          (blackLabels gl2Base ((1, 0) : ℤ × ℤ) [a₀]))ᵐᵒᵖ]
      lowestWeightSimple gl2Base Q hQ ((1, 0) : ℤ × ℤ) gl2_dominant [a₀] gl2_isLongestWord) :=
  (gl2_lowestWeightSimple Q hQ).2.2

/-- Value. At `λ = 0` there are no black strands: the module is the whole algebra. -/
theorem gl2_zero_eq_top {k : Type v} [Field k]
    (Q : gl2Base.support → gl2Base.support → MvPolynomial (Fin 2) k)
    (hQ : IsParameterMatrix gl2Base Q)
    (h0 : ∀ i : gl2Base.support, 0 ≤ gl2.toLinearMap (0 : ℤ × ℤ) (gl2.coroot i)) :
    lowestWeightProjective gl2Base Q hQ (0 : ℤ × ℤ) h0 [a₀] gl2_isLongestWord = ⊤ := by
  have hseq : blackSequence gl2Base (0 : ℤ × ℤ) [a₀] = [(a₀, 0)] := by
    simp [blackSequence, Base.extremalSequence]
  have key : ∀ (w : List (gl2Base.support × ℕ)), w = [(a₀, 0)] →
      ∀ κ : Fin 2 →o Fin (w.length + 1),
        StendhalAlgebra.dividedIdem Q (redWeights gl2Base (0 : ℤ × ℤ) [a₀]) w κ = 1 := by
    rintro w rfl κ
    have hb : ∀ j, StendhalAlgebra.dividedIdem.block [(a₀, 0)] κ j = [] ∨
        StendhalAlgebra.dividedIdem.block [(a₀, 0)] κ j = [(a₀, 0)] := fun j =>
      List.sublist_singleton.1 ((List.drop_sublist _ _).trans (List.take_sublist _ _))
    have h1 : ∀ j, KLRAlgebra.dividedSeqIdem Q
        (StendhalAlgebra.dividedIdem.block [(a₀, 0)] κ j) = 1 := fun j => by
      rcases hb j with h | h <;> rw [h]
      · rfl
      · exact KLRAlgebra.dividedSeqIdem_single_zero Q a₀
    have h2 : ∀ j, KLRAlgebra.divContent
        (StendhalAlgebra.dividedIdem.block [(a₀, 0)] κ j) = 0 := fun j => by
      rcases hb j with h | h <;> rw [h]
      · rfl
      · exact (add_zero _).trans (zero_nsmul _)
    change StendhalAlgebra.ofTensorKLR Q _ _ (PiTensorProduct.tprod k fun j =>
      KLRAlgebra.dividedSeqIdem Q (StendhalAlgebra.dividedIdem.block [(a₀, 0)] κ j)) = 1
    rw [funext h1]
    exact StendhalAlgebra.ofTensorKLR_one_of_forall_eq_zero Q _ _ h2
  refine eq_top_iff.2 fun x _ => ?_
  rw [mem_iff, key _ hseq, map_one, one_mul]

/-! ### `GL₃` -/

/-- The word `(1, 2, 1)` is a reduced word of the longest element of `GL₃`. -/
theorem gl3_isLongestWord (i j : gl3Base.support) (hi : (i : Fin 6) = 0) (hj : (j : Fin 6) = 1) :
    IsLongestWord gl3Base [i, j, i] := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  subst hi hj
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a = 0 ∨ a = 1 := by simpa [gl3Base] using ha
    rcases ha' with rfl | rfl <;> rw [RootPairing.Base.isPos_iff, gl3_height]
    · show ¬ 0 < (![1, 1, 2, -1, -1, -2] : Fin 6 → ℤ)
        (gl3.reflectionPerm 0 (gl3.reflectionPerm 1 (gl3.reflectionPerm 0 0)))
      decide
    · show ¬ 0 < (![1, 1, 2, -1, -1, -2] : Fin 6 → ℤ)
        (gl3.reflectionPerm 0 (gl3.reflectionPerm 1 (gl3.reflectionPerm 0 1)))
      decide
  · classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin 6 => gl3Base.IsPos i) = {0, 1, 2} from ?_]
    · rfl
    · ext a
      fin_cases a <;> simp [RootPairing.Base.isPos_iff, gl3_height]

/-- Non-example. The word `(1, 1, 1)` has three letters but is not a reduced word of the longest
element of `GL₃`. -/
theorem gl3_not_isLongestWord_self (i : gl3Base.support) (hi : (i : Fin 6) = 0) :
    ¬ IsLongestWord gl3Base [i, i, i] := by
  obtain ⟨i, hi'⟩ := i
  subst hi
  intro h
  refine h.1 ⟨1, by simp [gl3Base]⟩ ?_
  rw [RootPairing.Base.isPos_iff, gl3_height]
  show 0 < (![1, 1, 2, -1, -1, -2] : Fin 6 → ℤ)
    (gl3.reflectionPerm 0 (gl3.reflectionPerm 0 (gl3.reflectionPerm 0 1)))
  decide

/-- Non-example. The word `(1, 2)` is too short. -/
theorem gl3_not_isLongestWord_short (i j : gl3Base.support) : ¬ IsLongestWord gl3Base [i, j] := by
  classical
  intro h
  have h2 := h.2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun i : Fin 6 => gl3Base.IsPos i) = {0, 1, 2} from ?_] at h2
  · simp at h2
  · ext a
    fin_cases a <;> simp [RootPairing.Base.isPos_iff, gl3_height]

/-- Value. In `GL₃` at a dominant weight `(x, y, z)` with `a = x - y` and `b = y - z` the
sequence has the powers `a, a + b, b`; so there are `2 a + 2 b` black strands, the pairing of
the weight with the sum `(2, 0, -2)` of the positive coroots. -/
theorem gl3_blackSequence (i j : gl3Base.support) (hi : (i : Fin 6) = 0) (hj : (j : Fin 6) = 1)
    (x y z : ℤ) (hxy : y ≤ x) (hyz : z ≤ y) :
    blackSequence gl3Base (x, y, z) [i, j, i] =
        [(i, (x - y).toNat), (j, (x - z).toNat), (i, (y - z).toNat)] ∧
      (((blackSequence gl3Base (x, y, z) [i, j, i]).map Prod.snd).sum : ℤ) = 2 * x - 2 * z := by
  have h : blackSequence gl3Base (x, y, z) [i, j, i] =
      [(i, (x - y).toNat), (j, (x - z).toNat), (i, (y - z).toNat)] := by
    obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    subst hi hj
    simp [blackSequence, Base.extremalSequence, RootPairing.reflection_apply,
      RootPairing.coroot', gl3, gl3Root]
    refine ⟨?_, ?_, ?_⟩ <;> congr 1
  refine ⟨h, ?_⟩
  rw [h]
  simp
  omega

/-- Value. In `GL₃` the red weights are `(a, b)` and `(b, a)`: the second one is `λ* = -w₀ λ`. -/
theorem gl3_redWeights (i j : gl3Base.support) (hi : (i : Fin 6) = 0) (hj : (j : Fin 6) = 1)
    (x y z : ℤ) :
    redWeights gl3Base (x, y, z) [i, j, i] 0 i = (x - y).toNat ∧
      redWeights gl3Base (x, y, z) [i, j, i] 0 j = (y - z).toNat ∧
      redWeights gl3Base (x, y, z) [i, j, i] 1 i = (y - z).toNat ∧
      redWeights gl3Base (x, y, z) [i, j, i] 1 j = (x - y).toNat := by
  obtain ⟨i, hi'⟩ := i
  obtain ⟨j, hj'⟩ := j
  subst hi hj
  simp [redWeights, coefficients, RootPairing.reflection_apply, RootPairing.coroot', gl3,
    gl3Root]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring

end KLR.LowestWeightProjectiveSanity
