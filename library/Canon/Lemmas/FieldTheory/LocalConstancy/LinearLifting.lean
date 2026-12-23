/-
Linear functionals on nested balls lift with bounds.
-/
import Canon.Lemmas.Analysis.JetDual
import Canon.Lemmas.FieldTheory.BV.Euclidean.Bounded
import Canon.Lemmas.FieldTheory.LocalConstancy.LinearAction

/-!
# Liftings with bounds on nested balls

The linear functionals are constant on balls when one on a ball whose differential lives on a
smaller ball is, up to a differential, one on the smaller ball.  An action of translations with null
homotopic generators makes them so.  By Baire's theorem the primitive can be chosen of bounded
order, support and norm.

## Main definitions

* `BVTheory.IsConstantOnBalls`: the complexes of linear functionals are constant on balls.

## Main results

* `BVTheory.IsTrivialisedAction.isConstantOnBalls`: they are for a trivialised action.
* `BVTheory.IsConstantOnBalls.exists_bounded_lift_ball`: primitives with bounds.
-/

open scoped Manifold ContDiff Topology
open Set Function JetBoundedForm

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {A : FieldOp E}

/-- The smooth arrays as smooth maps on the power of Euclidean space. -/
abbrev smoothArrays {n : ℕ} (E : FieldBundle n (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Submodule ℝ (Kernel E k) :=
  smoothMaps (Fin k → EuclideanSpace ℝ (Fin n)) ((Fin k → Fin E.size) → ℝ)

/-- A smooth map on the power is a smooth array. -/
theorem isSmoothKernel_smoothArrays (g : smoothArrays E k) : IsSmoothKernel g.1 :=
  isSmoothKernel_iff_contDiff.2 g.2

open scoped Classical in
/-- A form on smooth arrays as a functional, zero on the other arrays. -/
def formFunctional (H : smoothArrays E k →ₗ[ℝ] ℝ) : Functional E k :=
  fun s => if h : IsSmoothKernel s then H ⟨s, isSmoothKernel_iff_contDiff.1 h⟩ else 0

/-- The value on a smooth array. -/
theorem formFunctional_apply (H : smoothArrays E k →ₗ[ℝ] ℝ) (g : smoothArrays E k) :
    formFunctional H g.1 = H g := by
  rw [formFunctional, dif_pos (isSmoothKernel_smoothArrays g)]

/-- A bounded form that sees only the projection is a functional. -/
theorem isDistribution_formFunctional {H : smoothArrays E k →ₗ[ℝ] ℝ}
    {L : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hL : IsCompact L) {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ g c, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g.1 x‖ ≤ c) → |H g| ≤ K * c)
    (hproj : ∀ g : smoothArrays E k, formFunctional H (E.projectKernel g.1) = H g) :
    IsDistribution (formFunctional H) ∧ distSupport (formFunctional H) ⊆ L := by
  refine isDistribution_of_bounded (N := N) hL hK (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => dif_neg hs) (fun s hs c hc hb => ?_) (fun s hs => ?_)
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    let gt : smoothArrays E k := ⟨t, isSmoothKernel_iff_contDiff.1 ht⟩
    rw [show s + t = (gs + gt).1 from rfl, show s = gs.1 from rfl, show t = gt.1 from rfl,
      formFunctional_apply, formFunctional_apply, formFunctional_apply, map_add]
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    rw [show c • s = (c • gs).1 from rfl, show s = gs.1 from rfl,
      formFunctional_apply, formFunctional_apply, map_smul, smul_eq_mul]
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    rw [show s = gs.1 from rfl, formFunctional_apply]
    exact hbd gs c hc hb
  · let gs : smoothArrays E k := ⟨s, isSmoothKernel_iff_contDiff.1 hs⟩
    rw [show s = gs.1 from rfl, formFunctional_apply]
    exact hproj gs

/-- A functional with compact support as a form on smooth arrays. -/
def functionalForm {F : Functional E k} (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    smoothArrays E k →ₗ[ℝ] ℝ where
  toFun g := F g.1
  map_add' g g' := hF.map_add _ _ ((isAdmissible_iff hFc).2 (isSmoothKernel_smoothArrays g))
    ((isAdmissible_iff hFc).2 (isSmoothKernel_smoothArrays g'))
  map_smul' c g := hF.map_smul c _ ((isAdmissible_iff hFc).2 (isSmoothKernel_smoothArrays g))

/-- The operator with the sign of the degree, as the differential of linear functionals uses it,
on smooth arrays in one variable. -/
def linearOperator (hA : IsFieldOperator 1 A) (g : smoothArrays E 1) : smoothArrays E 1 :=
  ⟨applyAt 1 A (0 : Fin 1) (parity g.1),
    isSmoothKernel_iff_contDiff.1
      (hA.isSmoothKernel_applyAt 1 0 (isSmoothKernel_smoothArrays g).parity)⟩

/-- The differential of a linear functional on a smooth array. -/
theorem opDerivationSmooth_one_apply (hA : IsFieldOperator 1 A) (F : Functional E 1)
    (g : smoothArrays E 1) : opDerivationSmooth A F g.1 = F (linearOperator hA g).1 := by
  rw [opDerivationSmooth_apply A F (isSmoothKernel_smoothArrays g)]
  simp [opDerivation, linearOperator]

/-- **The linear functionals are constant on balls**: one on the larger of two balls whose
differential lives on the smaller is, up to a differential, one on the smaller ball. -/
def IsConstantOnBalls (A : FieldOp E) : Prop :=
  ∀ ⦃c c' : EuclideanSpace ℝ (Fin n)⦄ ⦃r r' : ℝ⦄, 0 < r → 0 < r' →
    Metric.ball c r ⊆ Metric.ball c' r' → ∀ ⦃p q : ℤ⦄, p + 1 = q → ∀ ⦃F : Functional E 1⦄,
      F ∈ observableTerms E 1 (Metric.ball c' r') q →
        opDerivationSmooth A F ∈ observableTerms E 1 (Metric.ball c r) (q + 1) →
          ∃ H ∈ observableTerms E 1 (Metric.ball c' r') p,
            F - opDerivationSmooth A H ∈ observableTerms E 1 (Metric.ball c r) q

/-- An action of translations with null homotopic generators makes the linear functionals constant
on balls. -/
theorem IsTrivialisedAction.isConstantOnBalls {hA : IsFieldOperator 1 A}
    {T : EuclideanSpace ℝ (Fin n) → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E p}
    {η : Fin n → (p : ℤ) → linearTerms E p →ₗ[ℝ] linearTerms E (p - 1)}
    (h : IsTrivialisedAction hA T η)
    (hA2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → A (A u) = 0) :
    IsConstantOnBalls A := by
  intro c c' r r' hr hr' hsub p q hpq F hF hdF
  obtain ⟨G, hG, hGd⟩ := h.exists_boundary_ball hA2 hr hr' hsub rfl hdF hF rfl
  obtain ⟨G', hG', -, H, hH, hHe⟩ := h.exists_homologous_ball hA2 hr hr' hsub hpq
    (sub_mem hF (observableTerms_mono hsub hG)) (by rw [map_sub, hGd, sub_self])
  refine ⟨H, hH, ?_⟩
  rw [show F - opDerivationSmooth A H = G + G' by rw [← hHe]; abel]
  exact add_mem hG hG'

/-- **Primitives with bounds.**  For compact sets in the balls and an order, one order, one pair
of compact sets and one constant serve all the forms of that order and degree whose differential
lives on the compact set in the smaller ball. -/
theorem IsConstantOnBalls.exists_bounded_lift_ball (h : IsConstantOnBalls A)
    (hA : IsFieldOperator 1 A) {c c' : EuclideanSpace ℝ (Fin n)} {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hsub : Metric.ball c r ⊆ Metric.ball c' r')
    {L D : Set (EuclideanSpace ℝ (Fin n))} (hL : IsCompact L) (hLB : L ⊆ Metric.ball c' r')
    (hD : IsCompact D) (hDB : D ⊆ Metric.ball c r) (q : ℤ) (N : ℕ) :
    ∃ (L' D' : Set (EuclideanSpace ℝ (Fin n))) (M : ℕ) (C : ℝ), IsCompact L' ∧
      L' ⊆ Metric.ball c' r' ∧ IsCompact D' ∧ D' ⊆ Metric.ball c r ∧ 0 ≤ C ∧
      ∀ (F : smoothArrays E 1 →ₗ[ℝ] ℝ) (K : ℝ), 0 ≤ K →
        (∀ g a, 0 ≤ a → (∀ i ≤ N, ∀ x ∈ univ.pi (fun _ : Fin 1 => L),
          ‖iteratedFDeriv ℝ i g.1 x‖ ≤ a) → |F g| ≤ K * a) →
        (∀ g : smoothArrays E 1, E.projectKernel g.1 = 0 → F g = 0) →
        (∀ g : smoothArrays E 1, (∀ x α, E.wordDegree α + q = 0 → g.1 x α = 0) → F g = 0) →
        (∀ g : smoothArrays E 1, (∀ x, x 0 ∈ D → g.1 =ᶠ[𝓝 x] 0) → F (linearOperator hA g) = 0) →
        ∃ H : smoothArrays E 1 →ₗ[ℝ] ℝ,
          (∀ g a, 0 ≤ a → (∀ i ≤ M, ∀ x ∈ univ.pi (fun _ : Fin 1 => L'),
            ‖iteratedFDeriv ℝ i g.1 x‖ ≤ a) → |H g| ≤ C * K * a) ∧
          ∀ g : smoothArrays E 1, (∀ x, x 0 ∈ D' → g.1 =ᶠ[𝓝 x] 0) →
            F g = H (linearOperator hA g) := by
  let rad : ℝ → ℕ → ℝ := fun R j => R * (1 - 1 / (j + 2))
  have hrad : ∀ R j, 0 < R → rad R j < R := fun R j hR => by
    have : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    simp only [rad]; nlinarith
  have hexh : ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R → ∀ C, IsCompact C →
      C ⊆ Metric.ball z R → ∃ j₀, ∀ j ≥ j₀, C ⊆ Metric.closedBall z (rad R j) := by
    intro z R hR C hC hCR
    obtain ⟨t, ht, hCt⟩ := exists_lt_subset_ball hC.isClosed hCR
    obtain ⟨j₀, hj₀⟩ := exists_nat_gt (R / (R - t))
    refine ⟨j₀, fun j hj => hCt.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall ?_))⟩
    have hj' : R / (R - t) < (j : ℝ) + 2 := hj₀.trans_le (by
      have : (j₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hj
      linarith)
    rw [div_lt_iff₀ (sub_pos.2 ht)] at hj'
    have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hle : R * (1 / ((j : ℝ) + 2)) ≤ R - t := by
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    simp only [rad]; linarith [mul_sub R 1 (1 / ((j : ℝ) + 2))]
  let S : Set (smoothArrays E 1) := {g | E.projectKernel g.1 = 0} ∪
    {g | ∀ x α, E.wordDegree α + q = 0 → g.1 x α = 0} ∪
      linearOperator hA '' {g | ∀ x, x 0 ∈ D → g.1 =ᶠ[𝓝 x] 0}
  have hLc : IsCompact (univ.pi fun _ : Fin 1 => L) := isCompact_univ_pi fun _ => hL
  obtain ⟨j, C, hC, hlift⟩ := exists_bounded_lift (N := N) (κ := ℕ) hLc
    (L' := fun j => univ.pi fun _ : Fin 1 => Metric.closedBall c' (rad r' j))
    (fun j => isCompact_univ_pi fun _ => isCompact_closedBall _ _) (M := id)
    (linearOperator hA) S (fun _ => ∅)
    (fun j => {g | ∀ x, x 0 ∈ Metric.closedBall c (rad r j) → g.1 =ᶠ[𝓝 x] 0})
    fun F K hK hb hS => by
      have hproj : ∀ g : smoothArrays E 1, formFunctional F (E.projectKernel g.1) = F g := by
        intro g
        let g' : smoothArrays E 1 := ⟨E.projectKernel g.1,
          isSmoothKernel_iff_contDiff.1 (isSmoothKernel_smoothArrays g).projectKernel⟩
        rw [show E.projectKernel g.1 = g'.1 from rfl, formFunctional_apply]
        refine sub_eq_zero.1 (Eq.trans (map_sub F g' g).symm (hS _ (.inl (.inl ?_))))
        show E.projectKernel (E.projectKernel g.1 - g.1) = 0
        have he : E.projectKernel (E.projectKernel g.1 - g.1) =
            E.projectKernel (E.projectKernel g.1) - E.projectKernel g.1 := by
          funext x α
          simp [FieldBundle.projectKernel, mul_sub, Finset.sum_sub_distrib]
        rw [he, projectKernel_projectKernel, sub_self]
      obtain ⟨hd, hs⟩ := isDistribution_formFunctional hLc hK hb hproj
      have hmem : formFunctional F ∈ observableTerms E 1 (Metric.ball c' r') q := by
        refine ⟨hd, ⟨L, hLB, hL, hs⟩, fun π t _ => ?_, fun t ht h0 => ?_⟩
        · rw [Subsingleton.elim π 1, reindex_one]
        · rw [show formFunctional F t = F ⟨t, isSmoothKernel_iff_contDiff.1 ht.1⟩ from
            formFunctional_apply F ⟨t, isSmoothKernel_iff_contDiff.1 ht.1⟩]
          exact hS _ (.inl (.inr h0))
      have hdmem : opDerivationSmooth A (formFunctional F) ∈
          observableTerms E 1 (Metric.ball c r) (q + 1) := by
        obtain ⟨h1, -, h3, h4⟩ := opDerivationSmooth_mem hA hmem rfl
        refine ⟨h1, ⟨D, hDB, hD, fun x hx => ?_⟩, h3, h4⟩
        by_contra hxD
        refine notMem_distSupport (W := {y : Fin 1 → EuclideanSpace ℝ (Fin n) | y 0 ∈ Dᶜ})
          (hD.isClosed.isOpen_compl.preimage (continuous_apply 0))
          (fun hx0 => hxD fun i _ => by rw [Fin.fin_one_eq_zero i]; exact hx0)
          (fun t ht hts => ?_) hx
        let g : smoothArrays E 1 := ⟨t, isSmoothKernel_iff_contDiff.1 ht.1⟩
        rw [show t = g.1 from rfl, opDerivationSmooth_one_apply hA, formFunctional_apply]
        exact hS _ (.inr ⟨g, fun y hy => notMem_tsupport_iff_eventuallyEq.1 fun h => hts h hy, rfl⟩)
      obtain ⟨H, hH, hsubm⟩ :=
        h hr hr' hsub (sub_add_cancel q 1) hmem hdmem
      obtain ⟨C₁, hC₁B, hC₁, hHs⟩ := hH.2.1
      obtain ⟨C₂, hC₂B, hC₂, hGs⟩ := hsubm.2.1
      obtain ⟨Lb, hLb, hLbW, M, K', hK', hHb⟩ := hH.1.exists_bound hH.2.1.isCompact_distSupport
        (isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball)
        (hHs.trans (pi_mono fun _ _ => hC₁B))
      obtain ⟨j₁, hj₁⟩ := hexh c' r' hr' _ (hLb.image (continuous_apply (0 : Fin 1)))
        (by rintro _ ⟨x, hx, rfl⟩; exact hLbW hx 0 trivial)
      obtain ⟨j₂, hj₂⟩ := hexh c r hr C₂ hC₂ hC₂B
      refine ⟨max M (max j₁ j₂), functionalForm hH.1 hH.2.1.isCompact_distSupport, K', hK',
        fun g a ha hgb => hHb g.1 (isSmoothKernel_smoothArrays g) a ha fun i hi x hx =>
          hgb i (hi.trans (le_max_left _ _)) x fun l _ => ?_, fun g hg => hg.elim, fun g hg => ?_⟩
      · rw [Fin.fin_one_eq_zero l]
        exact hj₁ _ ((le_max_left _ _).trans (le_max_right _ _)) ⟨x, hx, rfl⟩
      · have h0 : (formFunctional F - opDerivationSmooth A H) g.1 = 0 := by
          rw [hsubm.1.apply_congr hsubm.2.1.isCompact_distSupport
            (isSmoothKernel_smoothArrays g) isSmoothKernel_zero fun x hx => hg x
              (hj₂ _ ((le_max_right _ _).trans (le_max_right _ _)) (hGs hx 0 trivial)),
            hsubm.1.map_zero]
        rw [Pi.sub_apply, formFunctional_apply, opDerivationSmooth_one_apply hA, sub_eq_zero] at h0
        exact h0
  refine ⟨Metric.closedBall c' (rad r' j), Metric.closedBall c (rad r j), j, C,
    isCompact_closedBall _ _, Metric.closedBall_subset_ball (hrad r' j hr'),
    isCompact_closedBall _ _, Metric.closedBall_subset_ball (hrad r j hr), hC,
    fun F K hK hb h1 h2 h3 => ?_⟩
  obtain ⟨H, hHb, -, hHe⟩ := hlift F K hK hb (by
    rintro g ((hg | hg) | ⟨f, hf, rfl⟩)
    · exact h1 g hg
    · exact h2 g hg
    · exact h3 f hf)
  exact ⟨H, hHb, hHe⟩

end BVTheory
