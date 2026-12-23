/-
Finite generation of twisted homology.
-/
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.Twisted.CoverChains
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Finite generation of twisted homology

Let `X` be compact, Hausdorff and modelled on convex sets and `a` a cocycle with values in
`ℤ/m × ℤ`.  The cover of the first component of `a` is a compact space of the same kind and the
cover of the second component over it is infinite cyclic, so its homology is finitely generated
under the deck transformations.  Hence the twisted homology of `X` is finitely generated over the
Laurent polynomials.

## Main results

* `Knot.CassonGordon.exists_fg_twisted_cycles`: finite generation.
* `Knot.CassonGordon.twistedBoundary_twistedBoundary`: the square of the boundary is zero.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (monomial monomial_add)

/-- Finitely many cycles generate the cycles up to boundaries and deck transformations when the
homology is shift finitely generated. -/
theorem exists_finset_cycles_of_isShiftFG {E : Type} [TopologicalSpace E] (τ : E ≃ₜ E) (k : ℕ)
    (h : (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (τ : C(E, E)))).hom.toAddMonoidHom) :
    ∃ s : Finset (singularChain E k), (∀ z ∈ s, singularChainBoundary E k z = 0) ∧
      ∀ G : Submodule ℤ (singularChain E k), ↑s ⊆ (G : Set (singularChain E k)) →
        (∀ z ∈ G, singularChainPush k (τ : C(E, E)) z ∈ G) →
        (∀ z ∈ G, singularChainPush k (τ.symm : C(E, E)) z ∈ G) →
        LinearMap.range (singularChainBoundary E (k + 1)) ≤ G →
        LinearMap.ker (singularChainBoundary E k) ≤ G := by
  classical
  let ι : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))) ≅ (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ) :=
    (singularHomologyFunctor (ModuleCat.{0} ℤ) k).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  set K := singularChainComplexB ℤ E
  let cl : singularChain E k → ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E) := fun z => (ι.app (TopCat.of E)).hom.hom
    (cycleClass ℤ K k ((singularChainLinearEquivFinsupp ℤ E k).symm z))
  let L := (ι.app (TopCat.of E)).hom.hom
  have hcyc := fun (z : singularChain E k) (hz : singularChainBoundary E k z = 0) =>
    isCycle_singularChainLinearEquivFinsupp_symm z hz
  have hsurj : ∀ y, ∃ z, singularChainBoundary E k z = 0 ∧ cl z = y := by
    intro y
    obtain ⟨x, hx, hxy⟩ := exists_cycleClass ℤ (K := K) k ((ι.app (TopCat.of E)).inv.hom y)
    refine ⟨singularChainLinearEquivFinsupp ℤ E k x, ?_, ?_⟩
    · cases k with
      | zero => rfl
      | succ m =>
        have h1 := LinearMap.congr_fun
          (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := E) m) x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
        refine h1.trans ?_
        rw [(isCycle_succ_iff ℤ m x).1 hx, map_zero]
    · simp only [cl, LinearEquiv.symm_apply_apply, hxy]
      exact congrArg (fun f => f.hom y) (ι.app (TopCat.of E)).inv_hom_id
  have hnat : ∀ (g : C(E, E)) (z : singularChain E k), singularChainBoundary E k z = 0 →
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom g)).hom (cl z) = cl (singularChainPush k g z) := fun g z hz => by
    have h1 := congrArg (fun f => f.hom
      (cycleClass ℤ K k ((singularChainLinearEquivFinsupp ℤ E k).symm z)))
      (ι.hom.naturality (TopCat.ofHom g))
    have h2 := homologyMap_cycleClass_symm g z hz
    exact h1.symm.trans (congrArg (ι.app (TopCat.of E)).hom.hom h2)
  have hpush : ∀ (g : C(E, E)) (z : singularChain E k), singularChainBoundary E k z = 0 →
      singularChainBoundary E k (singularChainPush k g z) = 0 := fun g z hz => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  obtain ⟨s, hs⟩ := h
  choose g hg hgs using hsurj
  refine ⟨s.image g, fun z hz => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
    exact hg y, fun G hsG hτ hτ' hbd c hc => ?_⟩
  have hG : ∀ z z', singularChainBoundary E k z = 0 → singularChainBoundary E k z' = 0 →
      cl z = cl z' → (z ∈ G ↔ z' ∈ G) := fun z z' hz hz' he => by
    obtain ⟨w, hw⟩ := (cycleClass_symm_eq_iff z z' hz hz').1
      ((ι.app (TopCat.of E)).toLinearEquiv.injective he)
    have hwG : z - z' ∈ G := hw ▸ hbd ⟨w, rfl⟩
    exact ⟨fun h => by simpa using G.sub_mem h hwG, fun h => by simpa using G.add_mem hwG h⟩
  let A : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :=
    { carrier := g ⁻¹' G
      add_mem' := fun {y y'} hy hy' => by
        have hadd : cl (g y + g y') = cl (g y) + cl (g y') := by
          simp only [cl, map_add]
          exact (congrArg L (cycleClass_add ℤ k _ _ (hcyc _ (hg y)) (hcyc _ (hg y')))).trans
            (L.map_add _ _)
        exact (hG _ _ (by rw [map_add, hg, hg, add_zero]) (hg _)
          (by rw [hadd, hgs, hgs, hgs])).1 (G.add_mem hy hy')
      zero_mem' := (hG 0 _ (map_zero _) (hg _) (by
        rw [hgs]; simp only [cl, map_zero, cycleClass_zero]; exact L.map_zero)).1 G.zero_mem
      neg_mem' := fun {y} hy => by
        have hneg : cl (-g y) = -cl (g y) := by
          simp only [cl, map_neg]
          exact (congrArg L (cycleClass_neg ℤ k _ (hcyc _ (hg y)))).trans (L.map_neg _)
        exact (hG _ _ (by rw [map_neg, hg, neg_zero]) (hg _)
          (by rw [hneg, hgs, hgs])).1 (G.neg_mem hy) }
  have hA : A.IsShiftStable (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (τ : C(E, E)))).hom.toAddMonoidHom := fun y => by
    have e := hG (singularChainPush k (τ : C(E, E)) (g y))
      (g ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (τ : C(E, E)))).hom.toAddMonoidHom y)) (hpush _ _ (hg y)) (hg _) (by
      rw [← hnat _ _ (hg y), hgs, hgs]; rfl)
    refine ⟨fun hy => ?_, fun hy => e.1 (hτ _ hy)⟩
    have h1 := hτ' _ (e.2 hy)
    rwa [← singularChainPush_comp, show (τ.symm : C(E, E)).comp (τ : C(E, E)) =
      ContinuousMap.id E from ContinuousMap.ext τ.symm_apply_apply,
      show singularChainPush k (ContinuousMap.id E) (g y) = g y from
        Finsupp.mapDomain_id] at h1
  have hsA : ∀ y ∈ s, y ∈ A := fun y hy => hsG (Finset.mem_coe.2 (Finset.mem_image_of_mem g hy))
  exact (hG c _ hc (hg _) (hgs (cl c)).symm).2 (hs A hA hsA (AddSubgroup.mem_top (cl c)))

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
include hX ha

omit hX in
/-- The image of a cocycle under a homomorphism of coefficients is a cocycle. -/
theorem comp_mem_singularCocycles {G : Type} [AddCommGroup G] (π : ZMod m × ℤ →+ G) :
    (fun σ => π (a σ)) ∈ singularCocyclesB ℤ X G 1 := by
  refine mem_singularCocycles_iff.2 (funext fun τ => ?_)
  have h := congrArg π (congrFun (mem_singularCocycles_iff.1 ha) τ)
  rw [singularCoboundary_apply_eq_sum, map_sum] at h
  rw [singularCoboundary_apply_eq_sum, Pi.zero_apply, ← map_zero π]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_zsmul]

/-- A cocycle with values in `ℤ/m × ℤ` on a space modelled on convex sets has a cover. -/
theorem exists_cover : ∃ (E : Type) (_ : TopologicalSpace E) (p : C(E, X)) (b : E → ZMod m × ℤ),
    IsCocycleCover a p b := by
  have := locallyPathConnectedSpace_of_convexModel hX
  obtain ⟨E, tE, -, p, b, -, h, -⟩ := exists_isCocycleCover ha (exists_primitive_near hX ha)
  exact ⟨E, tE, p, b, h⟩

/-- The twisted boundary squares to zero. -/
theorem twistedBoundary_twistedBoundary (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ ℂ[T;T⁻¹]) :
    twistedBoundary (multiplier a) n (twistedBoundary (multiplier a) (n + 1) c) = 0 := by
  obtain ⟨E, tE, p, b, hp⟩ := exists_cover hX ha
  exact twistedBoundary_comp_twistedBoundary hp n c

/-- **The twisted homology of a compact space modelled on convex sets is finitely generated.** -/
theorem exists_fg_twisted_cycles [NeZero m] [T2Space X] [CompactSpace X] (n : ℕ) :
    ∃ G : Submodule ℂ[T;T⁻¹] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]), G.FG ∧
      G ≤ LinearMap.ker (twistedBoundary (multiplier a) n) ∧
      LinearMap.ker (twistedBoundary (multiplier a) n) ≤
        G ⊔ LinearMap.range (twistedBoundary (multiplier a) (n + 1)) := by
  classical
  have := locallyPathConnectedSpace_of_convexModel hX
  have hfst := comp_mem_singularCocycles ha (AddMonoidHom.fst (ZMod m) ℤ)
  obtain ⟨Y, tY, actY, pY, bY, hpY, hY, -⟩ :=
    exists_isCocycleCover hfst (exists_primitive_near hX hfst)
  have hcov : IsCoveringMap pY := hpY.toMultiplicative.isCoveringMap
  have : T2Space Y := hcov.t2Space
  have : CompactSpace Y := hpY.toMultiplicative.compactSpace_of_finite
  have hYm := convexModel_of_isLocalHomeomorph hX hcov.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hYm
  have hsnd : (fun σ => (a (singularSimplexMap 1 pY σ)).2) ∈ singularCocyclesB ℤ Y ℤ 1 :=
    (singularCocycleMap ℤ ℤ 1 pY
      ⟨_, comp_mem_singularCocycles ha (AddMonoidHom.snd (ZMod m) ℤ)⟩).2
  obtain ⟨E, tE, actE, q, c, hq, hE, hc⟩ :=
    exists_isCocycleCover hsnd (exists_primitive_near hYm hsnd)
  have hp := IsCocycleCover.prod hY hE
  let τ : E ≃ₜ E :=
    { toFun := fun y => (1 : ℤ) +ᵥ y
      invFun := fun y => (-1 : ℤ) +ᵥ y
      left_inv := fun y => neg_vadd_vadd 1 y
      right_inv := fun y => vadd_neg_vadd 1 y
      continuous_toFun := hq.continuous_const_vadd 1
      continuous_invFun := hq.continuous_const_vadd (-1) }
  obtain ⟨s, hs, hsgen⟩ := exists_finset_cycles_of_isShiftFG τ n
    (isShiftFG_top_of_convexModel hYm hq n)
  let P := coverMap (pY.comp q) (fun e => (bY (q e), c e)) n
  refine ⟨Submodule.span ℂ[T;T⁻¹] (P '' s), ⟨s.image P, by rw [Finset.coe_image]⟩,
    Submodule.span_le.2 ?_, fun d hd => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, twistedBoundary_coverMap hp, hs z hz, map_zero]
  · set M := Submodule.span ℂ[T;T⁻¹] (P '' s) ⊔
      LinearMap.range (twistedBoundary (multiplier a) (n + 1))
    have hshift : ∀ (k : ℤ) (g : C(E, E)), (∀ y, g y = k +ᵥ y) → ∀ z,
        P (singularChainPush n g z) = (LaurentPolynomial.T k : ℂ[T;T⁻¹]) • P z := by
      intro k g hg z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add f h hf hh => rw [map_add, map_add, hf, hh, map_add, smul_add]
      | single σ j =>
        rw [singularChainPush_single]
        simp only [P, coverMap, pushTwisted_single]
        rw [smul_comm (LaurentPolynomial.T k : ℂ[T;T⁻¹]) j,
          Finsupp.smul_single (LaurentPolynomial.T k : ℂ[T;T⁻¹]), smul_eq_mul]
        refine congrArg (j • ·) (congrArg₂ Finsupp.single ?_ ?_)
        · refine ext_toMap fun t => ?_
          rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_singularSimplexMap]
          simp only [ContinuousMap.comp_apply, hg, hq.map_vadd]
        · rw [toMap_singularSimplexMap]
          simp only [ContinuousMap.comp_apply, hg, hq.map_vadd, hc]
          rw [monomial_eq, monomial_eq, mul_smul_comm, ← LaurentPolynomial.T_add]
    let G : Submodule ℤ (singularChain E n) := (M.restrictScalars ℤ).comap P
    have hker : LinearMap.ker (singularChainBoundary E n) ≤ G := by
      refine hsgen G (fun z hz => Submodule.mem_sup_left (Submodule.subset_span ⟨z, hz, rfl⟩))
        (fun z hz => ?_) (fun z hz => ?_) ?_
      · change P (singularChainPush n (τ : C(E, E)) z) ∈ M
        rw [hshift 1 _ fun _ => rfl]
        exact M.smul_mem _ hz
      · change P (singularChainPush n (τ.symm : C(E, E)) z) ∈ M
        rw [hshift (-1) _ fun _ => rfl]
        exact M.smul_mem _ hz
      · rintro _ ⟨w, rfl⟩
        exact Submodule.mem_sup_right ⟨coverMap _ _ (n + 1) w, twistedBoundary_coverMap hp _ w⟩
    refine Submodule.span_le.2 ?_ (mem_span_image_cycles hp hd)
    rintro _ ⟨z, hz, rfl⟩
    exact hker (LinearMap.mem_ker.2 hz)

end Knot.CassonGordon
