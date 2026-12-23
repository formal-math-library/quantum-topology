import Canon.FoamCategories.Webster.Proofs.CrossingClasses.WeightSplit
import Canon.Lemmas.FloerLinks.Webster.CupCapValues
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.CompletionBasis

/-!
# Weights at a cap

The two ends of an arc carry the weights `λ` and `-w₀ λ`, and the black strands of the cap take
their sum away. So a triple above a cap and one below it have the same weight exactly if the
black strands below are those above with those of the cap. A pairing with a triple kills all
other weights.

## Main results

* `FloerLinks.Webster.tripleWeight_add_capContent`
* `FloerLinks.Webster.IsGramFunctional.apply_eq_zero_of_mem_weight`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I}

/-- The roots of black strands are those of their multiplicities. -/
theorem sum_map_neg_cartan (μ : Multiset I) :
    (μ.map fun i a => -C.cartan a i).sum = -C.toWeight fun i => (μ.count i : ℤ) := by
  induction μ using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.sum_zero,
      show (fun i => (((0 : Multiset I).count i : ℕ) : ℤ)) = 0 from funext fun i => by simp,
      CartanDatum.toWeight_zero, neg_zero]
  | cons i μ ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih,
      show (fun j => (((i ::ₘ μ).count j : ℕ) : ℤ)) =
        Pi.single i 1 + fun j => ((μ.count j : ℕ) : ℤ) from funext fun j => by
          rw [Pi.add_apply, Pi.single_apply, Multiset.count_cons]
          push_cast
          ring,
      CartanDatum.toWeight_add, CartanDatum.toWeight_single, neg_add]
    rfl

/-- The roots of the black strands of an arc are the sum of the weights of its ends. -/
theorem toWeight_count_content (hw : C.IsLongestWord w) (lam : I → ℕ) :
    C.toWeight (fun i => ((content C w lam).count i : ℤ)) =
      fun i => (lam i : ℤ) + (dualWeight C w lam i : ℤ) := by
  rw [content_eq_divContent, toWeight_count_divContent]
  refine (sum_extremalSequence C (CartanDatum.IsLongestWord.isFiniteType C hw) lam [] w hw.1).trans
    (funext fun i => ?_)
  rw [natCast_dualWeight C hw lam i, List.nil_append, ← sub_eq_add_neg]
  rfl

variable {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))

/-- **The weight below a cap is the weight above it.** -/
theorem tripleWeight_add_capContent (hw : C.IsLongestWord w)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (ν : Multiset I) :
    tripleWeight C w r (ν + capContent C w (labels C w r) j) =
      tripleWeight C w (r ∘ gapSkip j) ν := by
  have hsum : ∑ a, endWeight (r a) (C := C) (w := w) =
      endWeight (r j.castSucc) (C := C) (w := w) + endWeight (r j.succ) (C := C) (w := w) +
        ∑ a, endWeight ((r ∘ gapSkip j) a) (C := C) (w := w) := by
    rw [Fin.sum_univ_succAbove _ j.castSucc, Fin.sum_univ_succAbove _ j,
      Fin.succAbove_of_le_castSucc j.castSucc j le_rfl, add_assoc]
    rfl
  have hpair : endWeight (r j.castSucc) (C := C) (w := w) + endWeight (r j.succ) (C := C) (w := w) =
      C.toWeight fun i => ((capContent C w (labels C w r) j).count i : ℤ) := by
    rw [capContent, toWeight_count_content hw, ← labels_arc hw h]
    rfl
  rw [tripleWeight, tripleWeight, hsum, hpair, Multiset.map_add, Multiset.sum_add,
    sum_map_neg_cartan (capContent C w (labels C w r) j)]
  abel

variable {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- Linear functionals that agree on the vectors of all triples are equal. -/
theorem completion_functional_ext {m : ℕ} {r : Fin m → (I → ℕ) × Bool}
    {Φ Ψ : Completion col r →ₗ[QSeries] QSeries}
    (h : ∀ (μ : Multiset I) (t : StendhalTriple (labels C w r) μ),
      Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
        Ψ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)) : Φ = Ψ :=
  LinearMap.ext_on_range (span_projectiveVector_eq_top col r) fun p => h p.1 p.2

omit [Fact (IsParameterPolynomials C Q)] in
/-- **A pairing with a triple kills the other weights.** -/
theorem IsGramFunctional.apply_eq_zero_of_mem_weight
    (hvec : ∀ a, col.signedVec a ∈ (endObj col a).obj.weight (endWeight a (C := C) (w := w)))
    {m : ℕ} {r : Fin m → (I → ℕ) × Bool} {ν : Multiset I}
    {s : StendhalTriple (labels C w r) ν} {Φ : Completion col r →ₗ[QSeries] QSeries}
    (hΦ : IsGramFunctional Q D col r s Φ) {χ : I → ℤ} (hχ : χ ≠ tripleWeight C w r ν)
    {y : (RibbonDiagramB.obj (rowObj col.obj r)).obj.V}
    (hy : y ∈ (RibbonDiagramB.obj (rowObj col.obj r)).obj.weight χ) :
    Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r) = 0 := by
  classical
  let X := (RibbonDiagramB.obj (rowObj col.obj r)).obj
  have hc : IsCompl (X.weight χ) (⨆ z ≠ χ, X.weight z) := by
    refine ⟨X.iSupIndep_weight χ, codisjoint_iff.2 ?_⟩
    rw [← iSup_split_single (fun z => X.weight z) χ]
    exact X.iSup_weight
  let π : X.V →ₗ[ℤ[T;T⁻¹]] X.V := (X.weight χ).subtype ∘ₗ Submodule.projectionOnto _ _ hc
  let Ψ : Completion col r →ₗ[QSeries] QSeries :=
    Φ ∘ₗ (show Completion col r →ₗ[QSeries] Completion col r from π.baseChange QSeries)
  have hΨ : Ψ = 0 := completion_functional_ext fun μ t => by
    show Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] π (projectiveVector col r t) : Completion col r) = 0
    have hm := projectiveVector_mem_weight hvec r t
    by_cases e : tripleWeight C w r μ = χ
    · rw [show π (projectiveVector col r t) = projectiveVector col r t from
        congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hc (e ▸ hm))]
      exact hΦ.other μ (fun hμ => hχ (hμ ▸ e.symm)) t
    · rw [show π (projectiveVector col r t) = 0 from ZeroMemClass.coe_eq_zero.2
        ((Submodule.projectionOnto_apply_eq_zero_iff hc).2
          (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem e hm))), TensorProduct.tmul_zero]
      exact map_zero Φ
  have hfix : π y = y :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hc hy)
  refine Eq.trans ?_ (LinearMap.congr_fun hΨ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] y : Completion col r))
  show _ = Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] π y : Completion col r)
  rw [hfix]

end FloerLinks.Webster
