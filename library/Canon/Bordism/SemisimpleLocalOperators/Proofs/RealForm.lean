/-
Real normal forms of the intersection forms of closed four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyForms
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignaturePointValue
import Canon.Lemmas.SingularCohomology.RealFinite
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Real normal forms of intersection forms

The intersection form of a closed four-manifold with free second homology is read over `ℝ` in
coordinates in which it is a sum of squares with weights.  The numbers of positive and negative
weights add in sums with manifolds of diagonal form, and their difference is the signature.

## Main definitions

* `HandleCalculus.Wall.HasRealForm`: the form has `a` positive and `b` negative weights.

## Main results

* `HandleCalculus.Wall.exists_hasRealForm`: existence.
* `HandleCalculus.Wall.HasRealForm.sum`: additivity.
* `HandleCalculus.Wall.HasRealForm.isSignature`: the signature is `a - b`.
-/

open Set Function Manifold AlgebraicTopology SingularHomology Module
open QuadraticMap (weightedSumSquares)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Wall

variable {W S V : ClosedFour} {a b p q : ℕ}

/-- Second homology is free and, in coordinates spanning `ℝⁿ`, the intersection form is a sum of
products with weights, `a` of them positive and `b` negative. -/
def HasRealForm (W : ClosedFour) (a b : ℕ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (Q : LinearMap.BilinForm ℤ (H₂ W.carrier))
    (ι : H₂ W.carrier →+ (Fin n → ℝ)),
    IsHomologyIntersectionForm W.orientation Q ∧ (∀ i, w i ≠ 0) ∧
      Submodule.span ℝ (range ι) = ⊤ ∧ Nonempty (H₂ W.carrier ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      (∀ x y, (Q x y : ℝ) = ∑ i, w i * ι x i * ι y i) ∧
      a = (∑ i, if 0 < w i then 1 else 0) ∧ b = ∑ i, if w i < 0 then 1 else 0

/-- The numbers of positive and negative weights add up to the rank. -/
theorem HasRealForm.rank_eq (h : HasRealForm W a b) :
    Nonempty (H₂ W.carrier ≃ₗ[ℤ] (Fin (a + b) → ℤ)) := by
  obtain ⟨n, w, Q, ι, -, hw, -, ⟨e⟩, -, rfl, rfl⟩ := h
  refine ⟨e.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr ?_))⟩
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_gt_of_ne (hw i) with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

/-- **A nondegenerate form on free second homology has a real form.** -/
theorem exists_hasRealForm {m : ℕ} (c : H₂ W.carrier ≃ₗ[ℤ] (Fin m → ℤ))
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q) (hi : Injective Q) :
    ∃ a b, HasRealForm W a b := by
  let bZ : Basis (Fin m) ℤ (H₂ W.carrier) := Basis.ofEquivFun c
  let M : Matrix (Fin m) (Fin m) ℤ := LinearMap.BilinForm.toMatrix bZ Q
  have hdet : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bZ).1
    ⟨fun x hx => hi ((LinearMap.ext hx).trans (map_zero Q).symm), fun y hy => by
      refine hi ((LinearMap.ext fun x => ?_).trans (map_zero Q).symm)
      rw [form_symm hQ]
      exact hy x⟩
  let B : LinearMap.BilinForm ℝ (Fin m → ℝ) := Matrix.toBilin' (M.map (Int.cast : ℤ → ℝ))
  have hB : ∀ x y, B x y = B y x := fun x y => by
    simp only [B, Matrix.toBilin'_apply, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show M j i = M i j by simp [M, LinearMap.BilinForm.toMatrix_apply, form_symm hQ]]
    ring
  have hsep : (QuadraticMap.associated (R := ℝ) B.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse ℝ hB]
    have h : (M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [show M.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact Int.cast_ne_zero.2 hdet
    exact (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 h).1
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate'
    B.toQuadraticMap hsep
  have he : ∀ x y, ∑ i, (w i : ℝ) * e x i * e y i = B x y := fun x y => by
    have h1 : ∀ u, ∑ i, (w i : ℝ) * (e u i * e u i) = B u u := fun u => by
      exact (QuadraticMap.weightedSumSquares_apply _ _).symm.trans (e.map_app u)
    have hxy := h1 (x + y)
    have hex : ∀ i, e (x + y) i = e x i + e y i := fun i =>
      congrFun (e.toLinearEquiv.map_add x y) i
    simp only [hex, map_add, LinearMap.add_apply, hB y x] at hxy
    have h2 := h1 x
    have h3 := h1 y
    have : ∀ i, (w i : ℝ) * ((e x i + e y i) * (e x i + e y i)) = (w i : ℝ) * (e x i * e x i) +
        2 * ((w i : ℝ) * e x i * e y i) + (w i : ℝ) * (e y i * e y i) := fun i => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h3] at hxy
    linarith
  let cast' : H₂ W.carrier →+ (Fin m → ℝ) :=
    (AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin m)).comp c.toAddEquiv.toAddMonoidHom
  let ι : H₂ W.carrier →+ (Fin (finrank ℝ (Fin m → ℝ)) → ℝ) :=
    e.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp cast'
  refine ⟨_, _, _, fun i => (w i : ℝ), Q, ι, hQ, fun i => (w i).ne_zero, ?_,
    ⟨c.trans (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (Module.finrank_fin_fun ℝ)))⟩,
    fun x y => ?_, rfl, rfl⟩
  · have hr : range ι = e.toLinearEquiv '' range cast' := by
      rw [← range_comp]
      rfl
    rw [hr, show (e.toLinearEquiv '' range cast') =
      e.toLinearEquiv.toLinearMap '' range cast' from rfl, ← Submodule.map_span]
    have htop : Submodule.span ℝ (range cast') = ⊤ := by
      refine top_le_iff.1 ((Pi.basisFun ℝ (Fin m)).span_eq.symm.le.trans (Submodule.span_mono ?_))
      rintro _ ⟨i, rfl⟩
      exact ⟨c.symm (Pi.single i 1), funext fun j => by
        simp [cast', Pi.single_apply]⟩
    rw [htop, Submodule.map_top, LinearEquiv.range]
  · refine Eq.trans ?_ (he (cast' x) (cast' y)).symm
    simp only [B, Matrix.toBilin'_apply, Matrix.map_apply]
    conv_lhs => rw [← bZ.sum_repr x, ← bZ.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [M, cast', bZ, LinearMap.BilinForm.toMatrix_apply]
    ring

/-- **The weights add in a sum with a manifold of diagonal form.** -/
theorem HasRealForm.sum (hV : BordismB.IsInteriorSum S W V) (hW : HasRealForm W a b)
    (hWi : ∀ Q : LinearMap.BilinForm ℤ (H₂ W.carrier),
      IsHomologyIntersectionForm W.orientation Q → Injective Q)
    (hS : HasDiagForm S p q) : HasRealForm V (a + p) (b + q) := by
  obtain ⟨n, w, Q, ι, hQ, hw, hspan, ⟨c⟩, hι, rfl, rfl⟩ := hW
  obtain ⟨P, χ, hP, hχ⟩ := hS
  obtain ⟨R, hR, -⟩ := existsUnique_form V.orientation
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hV hQ hP hR (hWi Q hQ) (HasDiagForm.injective hχ)
  let C : H₂ S.carrier →+ (Fin (p + q) → ℝ) :=
    { toFun := fun s i => Fin.append (fun j => ((χ s).1 j : ℝ)) (fun j => ((χ s).2 j : ℝ)) i
      map_zero' := funext fun i => by induction i using Fin.addCases <;> simp
      map_add' := fun s t => funext fun i => by induction i using Fin.addCases <;> simp }
  let wS : Fin (p + q) → ℝ := Fin.append (fun _ => 1) fun _ => -1
  let j : H₂ V.carrier →+ (Fin (n + (p + q)) → ℝ) :=
    { toFun := fun z i => Fin.append (ι (Φ z).1) (C (Φ z).2) i
      map_zero' := funext fun i => by induction i using Fin.addCases <;> simp
      map_add' := fun z t => funext fun i => by induction i using Fin.addCases <;> simp }
  have hne : ∀ {k l : ℕ} (i : Fin k) (i' : Fin l), Fin.natAdd k i' ≠ Fin.castAdd l i :=
    fun i i' h => by simp [Fin.ext_iff] at h; omega
  let ap : ∀ k l : ℕ, ((Fin k → ℤ) × (Fin l → ℤ)) ≃+ (Fin (k + l) → ℤ) := fun k l =>
    { Fin.appendEquiv k l with
      map_add' := fun u u' => funext fun i => by
        induction i using Fin.addCases <;> simp [Fin.appendEquiv] }
  refine ⟨n + (p + q), Fin.append w wS, R, j, hR, fun i => ?_, ?_, ⟨?_⟩, fun x y => ?_, ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hw i
    | right i => induction i using Fin.addCases <;> simp [wS]
  · refine top_le_iff.1 fun v _ => ?_
    let L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + (p + q)) → ℝ) :=
      { toFun := fun u => Fin.append u 0
        map_add' := fun u u' => funext fun i => by induction i using Fin.addCases <;> simp
        map_smul' := fun r u => funext fun i => by induction i using Fin.addCases <;> simp }
    have hv : v = L₁ (fun i => v (Fin.castAdd (p + q) i)) +
        ∑ i, v (Fin.natAdd n i) • (Pi.single (Fin.natAdd n i) (1 : ℝ)) := by
      funext k
      induction k using Fin.addCases <;>
        simp [L₁, Pi.single_apply, Fin.natAdd_inj, Finset.sum_apply,
          (hne _ _).symm]
    rw [hv]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Φ.symm (0, χ.symm (Fin.addCases (fun j => (Pi.single j 1, 0))
        (fun j => (0, Pi.single j 1)) i)), funext fun k => ?_⟩))
    · have h1 : L₁ (fun i => v (Fin.castAdd (p + q) i)) ∈
          Submodule.map L₁ (Submodule.span ℝ (range ι)) :=
        Submodule.mem_map_of_mem (hspan ▸ Submodule.mem_top)
      refine (Submodule.map_span_le _ _ _).2 (fun u hu => ?_) h1
      obtain ⟨x, rfl⟩ := hu
      exact Submodule.subset_span ⟨Φ.symm (x, 0), funext fun k => by
        induction k using Fin.addCases with
        | left k => simp [j, L₁]
        | right k => induction k using Fin.addCases <;> simp [j, L₁, C]⟩
    · induction k using Fin.addCases with
      | left k => simp [j, (hne _ _).symm]
      | right k =>
        induction i using Fin.addCases <;> induction k using Fin.addCases <;>
          simp [j, C, Pi.single_apply, Fin.natAdd_inj, Fin.castAdd_inj, hne, (hne _ _).symm]
  · exact Φ.trans ((c.toAddEquiv.prodCongr (χ.toAddEquiv.trans (ap p q))).trans
      (ap n (p + q))).toIntLinearEquiv
  · rw [hΦ, Int.cast_add, hι, hχ,
      Fin.sum_univ_add (f := fun i => Fin.append w wS i * j x i * j y i),
      Fin.sum_univ_add (f := fun i => Fin.append w wS (Fin.natAdd n i) * j x (Fin.natAdd n i) *
        j y (Fin.natAdd n i))]
    simp [j, C, wS, dotProduct, Finset.sum_neg_distrib]
    ring
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [wS]
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp [wS]

/-- An integral cocycle of a closed four-manifold, read with real values. -/
theorem mem_relativeCocycles_intCast {α : singularCochain W.carrier ℤ 2}
    (hα : α ∈ singularCocyclesB ℤ W.carrier ℤ 2) :
    (fun s => (α s : ℝ)) ∈
      relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) (2 * 1) := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, ?_⟩
  · have h := hs (stdSimplex.vertex 0)
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact h.elim
  · refine mem_singularCocycles_iff.2 (funext fun s => ?_)
    have h := congrFun (mem_singularCocycles_iff.1 hα) s
    simp only [singularCoboundary_apply_eq_sum] at h ⊢
    simpa using congrArg (Int.cast : ℤ → ℝ) h

/-- A real cocycle vanishing on a basis of second homology is zero in cohomology, so real
cohomology is finite-dimensional, of at most the dimension of the rank. -/
theorem finiteDimensional_and_finrank_relativeCohomology_le {n : ℕ}
    (c : H₂ W.carrier ≃ₗ[ℤ] (Fin n → ℤ)) :
    FiniteDimensional ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) ∧
      finrank ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) ≤ n := by
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
  let bZ : Basis (Fin n) ℤ (H₂ W.carrier) := Basis.ofEquivFun c
  choose z hz using fun i => HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier)) 2 (bZ i)
  let Ψ : relativeCocycles ℝ W.carrier ℝ (∅ : Set W.carrier) 2 →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun φ i => singularChainEval ℤ 2 φ.1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier)).iCycles 2).hom (z i))
      map_add' := fun φ ψ => by
        funext i
        simp
      map_smul' := fun r φ => by
        funext i
        simp [singularChainEval_int_smul] }
  have hker : LinearMap.ker Ψ ≤
      (relativeCoboundaries ℝ W.carrier ℝ (∅ : Set W.carrier) 2).submoduleOf
        (relativeCocycles ℝ W.carrier ℝ (∅ : Set W.carrier) 2) := by
    intro φ hφ
    have hδ : ∀ (k : ℕ) (θ : singularCochain W.carrier ℝ k),
        singularCoboundary ℤ W.carrier ℝ k θ = singularCoboundary ℝ W.carrier ℝ k θ :=
      fun k θ => by
        funext σ
        simp only [singularCoboundary_apply_eq_sum]
    have hco : φ.1 ∈ singularCocyclesB ℤ W.carrier ℝ 2 :=
      mem_singularCocycles_iff.2 ((hδ _ _).trans φ.2.2)
    have hval : singularCohomologyB.kronecker ℤ W.carrier ℝ 2
        (Submodule.Quotient.mk ⟨_, hco⟩) = 0 := by
      refine bZ.ext fun i => ?_
      rw [← hz i, singularCohomologyB.kronecker_mk_homologyπ]
      exact congrFun (LinearMap.mem_ker.1 hφ) i
    obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_forall_iCycles (R := ℤ)
      (Module.Baer.of_divisible ℝ) (φ := φ.1) fun w => by
      have h := LinearMap.congr_fun hval
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W.carrier)).homologyπ 2).hom w)
      rwa [singularCohomologyB.kronecker_mk_homologyπ] at h
    refine Submodule.mem_map.2 ⟨ψ, ?_, (hδ _ _).symm.trans hψ⟩
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 1 ψ)
  have := Ψ.quotKerEquivRange.symm.finiteDimensional
  have hfin := Module.Finite.of_surjective (Submodule.factor hker)
    (Submodule.factor_surjective hker)
  refine ⟨hfin, ?_⟩
  calc _ ≤ finrank ℝ (relativeCocycles ℝ W.carrier ℝ (∅ : Set W.carrier) 2 ⧸ LinearMap.ker Ψ) :=
        (Submodule.factor hker).finrank_le_finrank_of_surjective (Submodule.factor_surjective hker)
    _ = finrank ℝ (LinearMap.range Ψ) := Ψ.quotKerEquivRange.finrank_eq
    _ ≤ finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
    _ = n := Module.finrank_fin_fun ℝ

/-- Real cohomology has at most the dimension of the rank of second homology. -/
theorem finrank_relativeCohomology_le {n : ℕ} (c : H₂ W.carrier ≃ₗ[ℤ] (Fin n → ℤ)) :
    finrank ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) ≤ n :=
  (finiteDimensional_and_finrank_relativeCohomology_le c).2

/-- **The signature is the difference of the numbers of weights.** -/
theorem HasRealForm.isSignature (h : HasRealForm W a b) :
    IsSignature 1 W.orientation ((a : ℤ) - b) := by
  obtain ⟨n, w, Q, ι, hQ, hw, hspan, ⟨c⟩, hι, rfl, rfl⟩ := h
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle W.orientation
  obtain ⟨Qr, hQr⟩ := IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2 * 1) hμ.2.1
  let S' := (𝓡∂ 4).boundary W.carrier
  choose α hα using exists_isCapClass hμ
  let F : (H₂ W.carrier →₀ ℝ) →ₗ[ℝ] (Fin n → ℝ) := Finsupp.linearCombination ℝ ι
  let G : (H₂ W.carrier →₀ ℝ) →ₗ[ℝ] relativeCocycles ℝ W.carrier ℝ S' (2 * 1) :=
    Finsupp.linearCombination ℝ fun x => ⟨_, mem_relativeCocycles_intCast (α x).2.2⟩
  let std : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
    LinearMap.mk₂ ℝ (fun u v => ∑ i, w i * u i * v i)
      (fun u u' v => by simp [mul_add, add_mul, Finset.sum_add_distrib])
      (fun r u v => by simp [Finset.mul_sum]; congr! 1; ring)
      (fun u v v' => by simp [mul_add, Finset.sum_add_distrib])
      (fun r u v => by simp [Finset.mul_sum]; congr! 1; ring)
  have hbil : (IntersectionForm.cupPairing S' μ).compl₁₂ G G = std.compl₁₂ F F := by
    refine Finsupp.lhom_ext fun x r => Finsupp.lhom_ext fun y s => ?_
    simp only [LinearMap.compl₁₂_apply, G, F, Finsupp.linearCombination_single, map_smul,
      LinearMap.smul_apply, smul_eq_mul, IntersectionForm.cupPairing_apply]
    have key : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1)
        (fun σ => ((α x).1 σ : ℝ)) fun σ => ((α y).1 σ : ℝ)) μ = (Q x y : ℝ) := by
      rw [hQ.2 μ (α x) (α y) x y hμ (hα x) (hα y), Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [cochainCup, zsmul_eq_mul]
    rw [key, hι]
    rfl
  obtain ⟨θ, hθ⟩ := LinearMap.exists_rightInverse_of_surjective F (LinearMap.range_eq_top.2
    (by rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact hspan))
  let L : (Fin n → ℝ) →ₗ[ℝ] relativeCohomology ℝ W.carrier ℝ S' (2 * 1) :=
    (Submodule.mkQ _).comp (G.comp θ)
  have hL : ∀ u, Qr (L u) = QuadraticMap.weightedSumSquares ℝ w u := fun u => by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun hbil (θ u)) (θ u)
    have h2 : F (θ u) = u := LinearMap.congr_fun hθ u
    simp only [LinearMap.compl₁₂_apply, h2, IntersectionForm.cupPairing_apply] at h1
    refine (hQr _).trans (h1.trans ?_)
    simp [std, QuadraticMap.weightedSumSquares_apply, mul_assoc]
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    funext i
    have h0 := hL (u + Pi.single i 1)
    rw [map_add, hu, zero_add, hL] at h0
    have h1 := hL u
    rw [hu, map_zero] at h1
    simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Pi.add_apply] at h0 h1
    set v : Fin n → ℝ := Pi.single i 1 with hv
    have e : ∀ k, w k * ((u k + v k) * (u k + v k)) =
        w k * (u k * u k) + 2 * (w k * (u k * v k)) + w k * (v k * v k) := fun k => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, ← h1] at h0
    simp [hv, Pi.single_apply] at h0
    simpa [hw i] using h0
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ W.carrier ℝ S' (2 * 1)) :=
    (finiteDimensional_and_finrank_relativeCohomology_le c).1
  have hbij : Bijective L := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
      ((finrank_relativeCohomology_le c).trans (Module.finrank_fin_fun ℝ).ge))).1 hinj⟩
  have heq : Qr.Equivalent (weightedSumSquares ℝ w) :=
    QuadraticMap.Equivalent.symm ⟨⟨LinearEquiv.ofBijective L hbij, hL⟩⟩
  refine isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨μ, Qr, hμ, hQr, ?_⟩
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares heq,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares heq, Set.ncard_eq_toFinset_card',
    Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  simp

end HandleCalculus.Wall

end
