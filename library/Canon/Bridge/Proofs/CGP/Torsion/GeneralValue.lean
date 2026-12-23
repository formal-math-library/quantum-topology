/-
At r = 2 the invariant with reduced Kirby colours is the general invariant.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Existence
import Canon.Bridge.Proofs.CGP.Torsion.Value
import Canon.Lemmas.CGP.DeltaTwo
import Canon.Lemmas.Checks.CGPState.SurgeryFormula

/-!
# The invariant at `r = 2` with reduced Kirby colours and the general invariant

At `r = 2` each of the two modules of a Kirby colour `Ω_a`, `a` not an integer, is twice a reduced
Kirby colour of a number of the class of `a` modulo `2`.  So if all values of the invariant with
reduced Kirby colours agree, each of the `2 ^ n` terms of the surgery formula of a link with `n`
components is `2 ^ n` times this value, and the value is `η λ ^ b₁` times the value of the surgery
formula, with `η = 1 / 2` and `λ = 1 / 4`.

## Main results

* `CGP.isSurgeryValue_two_iff`
* `CGP.isSurgeryValue_two_iff_of_support_eq_empty`
-/

open AlgebraicTopology Metric Module QuantumGroup Set UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP

universe u

section Colours

/-- At `r = 2` a module of the Kirby colour of `a` is that of the reduced Kirby colour of a number
of the class of `a` modulo `2`, with the double coefficient. -/
theorem exists_add_one_of_mem_support_kirbyColor {a : ℂ} {U : WeightModuleB 2}
    (hU : U ∈ (kirbyColor 2 a).support) :
    ∃ b : ℂ, ((b : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (a : ℂ) ∧
      U = typicalModule 2 (b + 1) ∧ kirbyColor 2 a U = modifiedDim 2 (b + 1) := by
  obtain ⟨k, hk, rfl⟩ := exists_of_mem_support_kirbyColor hU
  refine ⟨a + k - 1, ?_, by rw [sub_add_cancel], by
    rw [kirbyColor_apply_typicalModule_add a hk, sub_add_cancel]⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨(j : ℤ) - 1, ?_⟩)
  push_cast [zsmul_eq_mul]
  ring

/-- At `r = 2` the Kirby colour of a number that is no integer has two modules. -/
theorem card_support_kirbyColor_two {a : ℂ} (ha : ∀ k : ℤ, a ≠ k) :
    (kirbyColor 2 a).support.card = 2 := by
  classical
  have h : (kirbyColor 2 a).support =
      (weightSet 2).image fun k : ℤ => typicalModule 2 (a + k) := by
    ext U
    refine ⟨fun hU => ?_, fun hU => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := exists_of_mem_support_kirbyColor hU
      exact Finset.mem_image_of_mem _ hk
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hU
      rw [Finsupp.mem_support_iff, kirbyColor_apply_typicalModule_add a hk]
      exact ModifiedDim.ne_zero two_ne_zero (Or.inl fun m e => ha (m - k) (by
        push_cast
        rw [← e, add_sub_cancel_right]))
  rw [h, Finset.card_image_of_injective]
  · rfl
  · intro k k' e
    exact_mod_cast add_left_cancel (typicalModule_injective two_ne_zero e)

/-- The value with reduced Kirby colours is that of the recoloured graph times the coefficients. -/
theorem isColouredValue_reducedKirbyColor {n : ℕ} {Λ Λ' : ClosedDiagram 2}
    {κ : Fin n → Fin Λ.graph.ribbons} {b : Fin n → ℂ} {y : ℂ}
    (hΛ : Λ.IsRecolouring κ (fun i => typicalModule 2 (b i + 1)) Λ')
    (hy : IsRenormalizedValue 2 Λ' y) :
    IsColouredValue 2 Λ κ (fun i => reducedKirbyColor (b i))
      ((∏ i, modifiedDim 2 (b i + 1) / 2) * y) := by
  classical
  have hV : ∀ V ∈ Fintype.piFinset fun i => (reducedKirbyColor (b i)).support,
      V = fun i => typicalModule 2 (b i + 1) := fun V hV => funext fun i =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))
  refine ⟨le_rfl, fun _ => y, fun V h => ⟨Λ', hV V h ▸ hΛ, hy⟩, ?_⟩
  refine ((Finset.sum_eq_single (fun i => typicalModule 2 (b i + 1))
    (fun V h hne => (hne (hV V h)).elim) fun h => ?_).trans ?_).symm
  · obtain ⟨i, hi⟩ := not_forall.1 fun h' => h (Fintype.mem_piFinset.2 h')
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ i) (by exact Finsupp.notMem_support_iff.1 hi)) _
  · simp only [reducedKirbyColor, Finsupp.single_eq_same]

end Colours

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The first Betti number of the result of a surgery** is the nullity of the linking matrix. -/
theorem _root_.Manifold3.IsSurgeryMap.toNat_bettiNumber_add_inertia {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B = (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
      (Int.cast : ℤ → ℝ)) :
    (bettiNumber 1 M).toNat + (B.posInertia + B.negInertia) = n := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube Tb) : PathConnectedSpace L.complement)
  have := hφ.1
  have : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e⟩ := hφ.nonempty_linearEquiv_ker x
  have hs : B.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    rw [hB, Matrix.map_apply, Matrix.map_apply, star_trivial]
    exact congrArg _ ((L.linkingMatrix_isSymm _).apply i j)
  have h := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun, hB, ← e.finrank_eq, finrank_characters, ← hB] at h
  rw [hs.posInertia_add_negInertia, add_comm]
  exact h

variable {T : RibbonGraphB.InManifold (WeightModuleB 2) o}

/-- If the values of the invariant at `r = 2` with reduced Kirby colours agree, they are `η λ ^ b₁`
times each value of the surgery formula. -/
theorem IsSurgeryValue.eq_mul_of_isReducedValue
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (hz : ∀ x, IsReducedValue T w x → x = z) {x : ℂ} (hx : IsSurgeryValue 2 T w x) :
    z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 M).toNat * x := by
  obtain ⟨h4, hc, n, L, Tb, φ, Λ, κ, g, α, v, ⟨hcol, hcase⟩, hα, ⟨-, y, hy, hv⟩, rfl⟩ := hx
  have h := hcol.1
  have hg : ∀ i (k : ℤ), g (κ i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
    hcase.elim (·.2) fun ⟨hn, _⟩ => by
      subst hn
      exact fun i => i.elim0
  set A := L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1 with hA
  have key : ∀ V ∈ Fintype.piFinset fun i => (kirbyColor 2 (α i)).support,
      IsReducedValue.normalization A * ((∏ i, kirbyColor 2 (α i) (V i)) * y V) = 2 ^ n * z := by
    intro V hV
    obtain ⟨Λ', hΛ, hval⟩ := hy V hV
    choose b hb hbV hbc using fun i =>
      exists_add_one_of_mem_support_kirbyColor (Fintype.mem_piFinset.1 hV i)
    rw [funext hbV] at hΛ
    have h1 := hz _ ⟨hc, n, L, Tb, φ, Λ, κ, g, b, _, hcol,
      hcase.imp_left fun hn => ⟨hn.1, fun i h0 => hg i 0 (by
        rw [h0, Int.cast_zero, QuotientAddGroup.mk_zero])⟩,
      fun i => (hb i).trans (hα i), isColouredValue_reducedKirbyColor hΛ hval, rfl⟩
    rw [← h1, ← hA, Finset.prod_congr rfl fun i _ => hbc i, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  have hsum : IsReducedValue.normalization A * v = 4 ^ n * z := by
    rw [hv, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_const, Fintype.card_piFinset,
      Finset.prod_congr rfl fun i _ => card_support_kirbyColor_two fun k e =>
        hg i k (by rw [← hα i, e]), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow]
    norm_num
  have hl : lambda 2 = 1 / 4 := by
    rw [lambda, if_pos even_two]
    norm_num
  have he := Checks.CGPState.lambda_pow_div_surgeryNormalization h4 (A := A) rfl
    (h.1.toNat_bettiNumber_add_inertia rfl)
  rw [lambda_mul_deltaPlus_two_eq_I, hl] at he
  rw [mul_assoc, mul_div_assoc', mul_div_right_comm, he]
  have hN : IsReducedValue.normalization A =
    1 / 2 * Complex.I ^ (-(A.map (Int.cast : ℤ → ℝ)).signature) := rfl
  have h4n : (1 / 4 : ℂ) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hN] at hsum
  linear_combination -(z * h4n) - (1 / 4 : ℂ) ^ n * hsum

/-- **At `r = 2` the invariant with reduced Kirby colours is the general invariant** `η λ ^ b₁ N`
of every ribbon graph for which it has exactly one value, when the class is not integral on some
closed curve. -/
theorem isSurgeryValue_two_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {z : ℂ}
    (hz : ∀ x, IsReducedValue T w x ↔ x = z)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (x : ℂ) :
    IsSurgeryValue 2 T w x ↔ z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 M).toNat * x := by
  refine ⟨fun hx => hx.eq_mul_of_isReducedValue fun _ => (hz _).1, fun hx => ?_⟩
  obtain ⟨x', hx'⟩ := exists_isSurgeryValue_of_notIntegral (by norm_num) ((hz z).2 rfl).1 hw
  have h := hx'.eq_mul_of_isReducedValue fun _ => (hz _).1
  rwa [mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    (hx.symm.trans h)]

/-- **At `r = 2` the invariant of the empty graph with reduced Kirby colours is the general
invariant** `η λ ^ b₁ N`, when the class is not integral on some closed curve. -/
theorem isSurgeryValue_two_iff_of_support_eq_empty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {T : RibbonGraphB.InManifold (WeightModuleB 2) o} (hT : T.support = ∅) {z : ℂ}
    (hz : ∀ x : ℂ, IsReducedValue T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔ x = z)
    (hw : ∃ γ : C(Circle, M), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (x : ℂ) :
    IsSurgeryValue 2 T
        (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
          ⟨Subtype.val, continuous_subtype_val⟩ w) x ↔
      z = 1 / 2 * (1 / 4) ^ (bettiNumber 1 M).toNat * x := by
  obtain ⟨γ, hγ⟩ := hw
  let γ' : C(Circle, ↥(T.support)ᶜ) := ⟨fun u => ⟨γ u, hT ▸ notMem_empty _⟩,
    γ.continuous.subtype_mk _⟩
  exact isSurgeryValue_two_iff hz ⟨γ', fun k => by
    rw [singularCohomologyB.evalLoop_map]
    exact hγ k⟩ x

end CGP

end
