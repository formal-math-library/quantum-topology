/-
The space of a surface with coloured banded points, made of 3-manifolds with coloured graphs.
-/
import Canon.Lemmas.Checks.WRT.Proofs.DiagramMaps
import Canon.Lemmas.Checks.WRT.Proofs.InsertedPictures

/-!
# The space of a surface with coloured points, from coloured graphs

A 3-manifold with a graph that ends in coloured banded points is a combination of 3-manifolds with
tangles, in which the Jones–Wenzl idempotents are put in at the points.  Such combinations have the
vectors of the 3-manifolds without idempotents and are orthogonal to the turnbacks.  So the space of
the surface is the quotient of these combinations by the left radical of the form `θ_p (M ∪ -M')`.

## Main results

* `Checks.ColouredGraphs.mkLinear_eq_mk`, `Checks.ColouredGraphs.mem_lifts`: the combinations.
* `Checks.ColouredGraphs.exists_linearEquiv_colouredStateSpace`: the space as a quotient.
-/

noncomputable section

open BordismB CategoryTheory Function Set GilmerMasbaum FurtherNotions.PointAction TemperleyLiebB WRT
open FurtherTheorems.GraphLikeBasis
open FurtherTheorems.IntegralForm (conj_pairWith exists_descent isGluedValue_testValue lifts pairWith
  pairWith_single reversedTest sum_smul_mk testValue_reversedTest)
open WRT.PointFilling (testEval testValue testValue_eq)
open WRT.PointStateSpace (mk mkLinear mkLinear_single mkLinear_surjective)

namespace Checks.ColouredGraphs

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The coefficients of the Jones–Wenzl idempotent at the planar matchings. -/
def idempotentWeight (A : ℂˣ) (c : ℕ) (D : Canon.PlanarMatching c c) : ℂ :=
  (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) c).repr (jonesWenzl ℂ _ c)
    (Diagram.toMatching.symm D)

/-- The straight strands have the coefficient one. -/
theorem idempotentWeight_id (A : ℂˣ) (c : ℕ) :
    idempotentWeight A c (Canon.PlanarMatching.id c) = 1 :=
  (congrArg _ (Diagram.toMatching.symm_apply_eq.2 Diagram.toMatching_id.symm)).trans
    (eps_jonesWenzl _ c)

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hodd : Odd p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hodd hA

/-- The values of the coloured loops are not zero. -/
theorem eval_chebyshevS_ne_zero {j : ℕ} (hj : j + 1 < p) :
    (Polynomial.Chebyshev.S ℂ j).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ≠ 0 := by
  obtain ⟨l, rfl⟩ := hodd
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · simp
  · exact (Canon.BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero (by omega) hA
      (neg_add' _ _).symm).2.2.1 j h0 (by omega)

/-- The value of a loop is not zero. -/
theorem loopValue_ne_zero : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
  simpa using eval_chebyshevS_ne_zero hp hodd hA (j := 1) (by omega)

/-- A cap with its cup kills the Jones–Wenzl idempotent. -/
theorem sum_idempotentWeight_capCup_comp {c : ℕ} (hc : c + 2 ≤ p) (r : Fin (c - 1)) :
    ∑ D, idempotentWeight A c D • Canon.TL.diagram (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
      (Canon.PlanarMatching.capCup r) ≫ Canon.TL.diagram _ D = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := ⟨_, rfl⟩
  have hu : ∀ j < c, IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := fun j hj =>
    (hδ ▸ eval_chebyshevS_ne_zero hp hodd hA (by omega)).isUnit
  obtain ⟨J, hJ⟩ : ∃ J : TLCat.obj ℂ δ c ⟶ TLCat.obj ℂ δ c, J = jonesWenzl ℂ δ c := ⟨_, rfl⟩
  have h0 : turnback ℂ δ r ≫ J = 0 := by
    subst hJ
    exact jonesWenzl_mul_gen hu r (by omega)
  have h1 := congrArg (reading δ c c) h0
  rw [reading_comp, reading_turnback, map_zero, reading_eq_sum hJ] at h1
  rw [← hδ]
  simp only [← Linear.comp_smul, ← Preadditive.comp_sum]
  refine Eq.trans (congrArg _ ?_) h1
  refine (Fintype.sum_equiv Diagram.toMatching _ _ fun D => ?_).symm
  rw [idempotentWeight, Equiv.symm_apply_apply, ← hδ]

/-- The class of a 3-manifold with diagrams put in at the points. -/
theorem rawMk_eq_diagramMap {F G : PointFilling P} {D : ∀ i, Diagram (P.colour i) (P.colour i)}
    (h : F.IsInsertion D G) : rawMk p A G = diagramMap (B := P) (c := P.colour) hp hA
      (fun i => Diagram.toMatching (D i)) (rawMk p A F) := by
  obtain ⟨T, V, X, j₁, j₂, hX, hj, hT, hV, rfl⟩ := exists_isDrawnTangle_of_isInsertion h
  rw [← drawnMap_eq_diagramMap hp hA rfl (loopValue_ne_zero hp hodd hA) hV hT]
  exact (throughMap_rawMk hp hA hV.isThrough hX hj rfl).symm

section Expansion

variable {F : PointFilling P} {x : PointFilling P →₀ ℂ} (hx : F.IsExpansion A x)
include hx

/-- The class of a 3-manifold with idempotents put in at the points. -/
theorem toRaw_eq : toRaw p A P x = weightedMap (B := P) (c := P.colour) hp hA
    (fun i => idempotentWeight A (P.colour i)) (rawMk p A F) := by
  obtain ⟨G, hG, rfl⟩ := hx
  simp only [map_sum, toRaw_single, rawMk_eq_diagramMap hp hodd hA (hG _), weightedMap,
    LinearMap.sum_apply, LinearMap.smul_apply]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => Diagram.toMatching) _ _ fun D => ?_
  simp only [idempotentWeight, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

/-- **The idempotents do not change the vector** of a 3-manifold. -/
theorem mkLinear_eq_mk : mkLinear p A P x = mk p A F :=
  (congrArg (toState p A P) (toRaw_eq hp hodd hA hx)).trans
    (LinearMap.congr_fun (toState_comp_weightedMap (B := P) (c := P.colour) hp hA rfl
      (loopValue_ne_zero hp hodd hA) hodd (w := fun i => idempotentWeight A (P.colour i))
        fun _ => idempotentWeight_id A _) (rawMk p A F))

/-- **With the idempotents a 3-manifold is orthogonal to the turnbacks.** -/
theorem mem_lifts (hP : ∀ i, P.colour i + 2 ≤ p) : x ∈ lifts p A P :=
  fun T ⟨i, k, k', ε, hk, hT⟩ => by
    have h1 := testEval_eq_zero_of_turnsBackAt (B := P) (c := P.colour) hp hA rfl
      (loopValue_ne_zero hp hodd hA) hodd
      (fun i r => sum_idempotentWeight_capCup_comp hp hodd hA (hP i) r) hk ⟨ε, hT⟩
      (toRaw_eq hp hodd hA hx)
    rw [← conj_pairWith (testValue_reversedTest hodd hp hA), pairWith,
      Finsupp.sum_single_index (by simp), map_one, one_smul]
    exact (congrArg _ h1).trans (map_zero _)

end Expansion

/-- A combination orthogonal to the turnbacks is determined, up to what `θ_p` cannot tell from zero,
by its pairing with combinations which have all vectors. -/
theorem mkLinear_eq_zero_of_pairWith {K : Submodule ℂ (PointFilling P →₀ ℂ)}
    (hK : ∀ F : PointFilling P, ∃ y ∈ K, mkLinear p A P y = mk p A F) {x : PointFilling P →₀ ℂ}
    (hx : x ∈ lifts p A P) (h : ∀ y ∈ K, pairWith p A y x = 0) : mkLinear p A P x = 0 := by
  obtain ⟨Y, hY⟩ := exists_descent hx
  have hconj := conj_pairWith (p := p) (A := A) (P := P) (testValue_reversedTest hodd hp hA)
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left
    ((Submodule.Quotient.mk_eq_zero _).1 ((toRaw_eq_zero_iff hp hA).2 fun t => ?_)))
  obtain ⟨R, rfl⟩ := exists_reversedTest_eq t
  obtain ⟨y, hy, hyR⟩ := hK R
  have h1 : pairWith p A (Finsupp.single R 1) x = 0 := by
    rw [← hconj, ← hY, mkLinear_single, one_smul, ← hyR, hY, hconj, h y hy]
  rw [pairWith, Finsupp.sum_single_index (by simp)] at h1
  simpa using h1

omit hodd in
/-- The left radical by the pairing of combinations. -/
theorem mem_colouredRadical_iff {x : colouredSpan A P} :
    x ∈ colouredRadical p A P ↔ ∀ y ∈ colouredSpan A P, pairWith p A y x.1 = 0 := by
  have key : ∀ v : PointFilling P → PointFilling P → ℂ,
      (∀ F G : PointFilling P, F.IsGluedValue p A G.2.1.reverse G.2.2.1 (v F G)) →
        ∀ y : PointFilling P →₀ ℂ, (x.1.sum fun F c => y.sum fun G d =>
          c * (starRingEnd ℂ d * v F G)) = pairWith p A y x.1 := fun v hv y => by
    conv_rhs => rw [← Finsupp.sum_single x.1]
    rw [map_finsuppSum]
    refine Finset.sum_congr rfl fun F _ => ?_
    beta_reduce
    rw [pairWith_single, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun G _ => ?_
    beta_reduce
    rw [testValue_eq hp hA (t := reversedTest G) (hv F G)]
  exact ⟨fun h y hy => (key _ (isGluedValue_testValue hp hA) y) ▸
    h _ (isGluedValue_testValue hp hA) y hy, fun h v hv y hy => (key v hv y).trans (h y hy)⟩

/-- **The space of a surface with coloured points as a quotient of coloured graphs.** -/
theorem exists_linearEquiv_colouredStateSpace (hP : ∀ i, P.colour i + 2 ≤ p) :
    (∃ e : ColouredStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P,
      ∀ x : colouredSpan A P, e (Submodule.Quotient.mk x) = x.1.sum fun G c => c • mk p A G) ∧
    ∀ (F : PointFilling P) x, F.IsExpansion A x → (x.sum fun G c => c • mk p A G) = mk p A F := by
  have hK : ∀ F : PointFilling P, ∃ y ∈ colouredSpan A P, mkLinear p A P y = mk p A F := fun F => by
    obtain ⟨x, h⟩ := exists_isExpansion A F
    exact ⟨x, Submodule.subset_span ⟨F, h⟩, mkLinear_eq_mk hp hodd hA h⟩
  have hle : colouredSpan A P ≤ lifts p A P :=
    Submodule.span_le.2 fun x ⟨F, h⟩ => mem_lifts hp hodd hA h hP
  let L : colouredSpan A P →ₗ[ℂ] PointStateSpace p A P := mkLinear p A P ∘ₗ Submodule.subtype _
  have hker : colouredRadical p A P = LinearMap.ker L := Submodule.ext fun x => by
    rw [mem_colouredRadical_iff hp hA, LinearMap.mem_ker]
    refine ⟨mkLinear_eq_zero_of_pairWith hp hodd hA hK (hle x.2), fun h y hy => ?_⟩
    obtain ⟨Y, hY⟩ := exists_descent (hle hy)
    rw [← hY, show mkLinear p A P x.1 = 0 from h, map_zero]
  have hL : Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro v -
    obtain ⟨a, rfl⟩ := mkLinear_surjective v
    rw [← sum_smul_mk]
    refine Submodule.sum_mem _ fun F _ => Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy, h⟩ := hK F
    exact ⟨⟨y, hy⟩, h⟩
  refine ⟨⟨(Submodule.quotEquivOfEq _ _ hker).trans (L.quotKerEquivOfSurjective hL), fun x => ?_⟩,
    fun F x h => (sum_smul_mk x).trans (mkLinear_eq_mk hp hodd hA h)⟩
  rw [sum_smul_mk]
  rfl

end Checks.ColouredGraphs
