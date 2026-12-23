import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.CyclicCoverBound.ModFiniteness
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite

/-!
# Torsion of twisted homology from finiteness modulo a prime

Let `X` be compact and modelled on convex sets and `a` a cocycle with values in `ℤ/m × ℤ`.  If
some cover of `a` has only finitely many integral cycles modulo a prime, up to boundaries, the
twisted cycles are killed by one nonzero Laurent polynomial: their images of integral cycles make
up a finitely generated module over the integral Laurent polynomials, finite modulo the prime,
hence killed by a polynomial that does not vanish modulo the prime.

## Main results

* `Knot.CassonGordon.coverMap_singularChainPush`: cover maps and maps of covers.
* `Knot.CassonGordon.exists_finset_cycles_of_decomposition`: representatives that are cycles.
* `Knot.CassonGordon.exists_smul_mem_range_of_finset_cycles`: torsion.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix (monomial monomial_add)

noncomputable section

namespace Knot.CassonGordon

variable {X E E' : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E'] {m : ℕ}

/-- A map of covers that keeps the values commutes with the maps to twisted chains. -/
theorem coverMap_singularChainPush {p : C(E, X)} {b : E → ZMod m × ℤ} {p' : C(E', X)}
    {b' : E' → ZMod m × ℤ} (h : C(E', E)) (hp : ∀ e, p (h e) = p' e) (hb : ∀ e, b (h e) = b' e)
    {n : ℕ} (z : singularChain E' n) :
    coverMap p b n (singularChainPush n h z) = coverMap p' b' n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single τ j =>
    rw [singularChainPush_single, coverMap, coverMap, pushTwisted_single, pushTwisted_single,
      toMap_singularSimplexMap]
    refine congrArg (j • ·) (congrArg₂ Finsupp.single (ext_toMap fun t => ?_) ?_)
    · simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, hp]
    · simp only [ContinuousMap.comp_apply, hb]

/-- When the cycles modulo `l` are finitely many up to boundaries and multiples of `l`, so are
the cycles, up to boundaries and multiples of cycles. -/
theorem exists_finset_cycles_of_decomposition {l : ℕ} (hl : l ≠ 0) (k : ℕ)
    (hs : ∃ s : Finset ((singularChainComplexB ℤ E).X (k + 1)),
      ∀ c b, chainD E k c = l • b →
        ∃ y ∈ s, ∃ e f, c = y + chainD E (k + 1) e + l • f) :
    ∃ s : Finset (singularChain E (k + 1)), ∀ z, singularChainBoundary E (k + 1) z = 0 →
      ∃ y ∈ s, ∃ v, singularChainBoundary E (k + 1) v = 0 ∧
        z - y - l • v ∈ LinearMap.range (singularChainBoundary E (k + 2)) := by
  classical
  obtain ⟨s, hs⟩ := hs
  let φ : ∀ j, (singularChainComplexB ℤ E).X j ≃ₗ[ℤ] singularChain E j :=
    fun j => singularChainLinearEquivFinsupp ℤ E j
  let R : Submodule ℤ (singularChain E (k + 1)) :=
    LinearMap.range (singularChainBoundary E (k + 2))
  have hφ : ∀ j x, singularChainBoundary E (j + 1) (φ (j + 1) x) = φ j (chainD E j x) :=
    fun j x => by
    apply (φ j).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    refine (singularChainLinearEquivFinsupp_symm_singularChainBoundary j _).trans ?_
    exact congrArg (chainD E j) ((φ (j + 1)).symm_apply_apply x)
  let P : (singularChainComplexB ℤ E).X (k + 1) → singularChain E (k + 1) → Prop := fun y z =>
    singularChainBoundary E (k + 1) z = 0 ∧ ∃ f, z - φ (k + 1) y - l • f ∈ R
  let rep := fun y => if h : ∃ z, P y z then h.choose else 0
  refine ⟨s.image rep, fun z hz => ?_⟩
  obtain ⟨y, hy, e, f, hf⟩ := hs ((φ (k + 1)).symm z) 0 (by
    apply (φ k).injective
    rw [smul_zero, map_zero, ← hφ k ((φ (k + 1)).symm z), LinearEquiv.apply_symm_apply, hz])
  have hzy : z - φ (k + 1) y - l • φ (k + 1) f ∈ R := by
    refine ⟨φ (k + 2) e, ?_⟩
    have h := congrArg (φ (k + 1)) hf
    rw [LinearEquiv.apply_symm_apply, map_add, map_add, map_nsmul] at h
    rw [hφ (k + 1) e, h]
    abel
  have hP : ∃ z, P y z := ⟨z, hz, φ (k + 1) f, hzy⟩
  have hrep : rep y = hP.choose := dif_pos hP
  obtain ⟨hz₀, f₀, hzy₀⟩ := hP.choose_spec
  rw [← hrep] at hz₀ hzy₀
  have hsub : z - rep y - l • (φ (k + 1) f - f₀) ∈ R := by
    have h := R.sub_mem hzy hzy₀
    rw [smul_sub]
    convert h using 1
    abel
  refine ⟨_, Finset.mem_image_of_mem _ hy, φ (k + 1) f - f₀, ?_, hsub⟩
  obtain ⟨w, hw⟩ := hsub
  have hdd : singularChainBoundary E (k + 1) (singularChainBoundary E (k + 2) w) = 0 :=
    singularChainBoundary_singularChainBoundary k w
  have h := congrArg (singularChainBoundary E (k + 1)) hw
  rw [hdd, map_sub, map_sub, map_nsmul, hz, hz₀, sub_zero, zero_sub, eq_comm, neg_eq_zero] at h
  exact (smul_eq_zero.1 h).resolve_left hl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
include hX ha

/-- **Finiteness modulo a prime makes twisted homology torsion.** -/
theorem exists_smul_mem_range_of_finset_cycles [NeZero m] [T2Space X] [CompactSpace X] (k : ℕ)
    {p' : C(E', X)} {b' : E' → ZMod m × ℤ} (hp' : IsCocycleCover a p' b')
    (hloc' : IsLocalHomeomorph p') [LocallyPathConnectedSpace E'] {l : ℕ} [Fact l.Prime]
    (hs : ∃ s : Finset (singularChain E' (k + 1)), ∀ z, singularChainBoundary E' (k + 1) z = 0 →
      ∃ y ∈ s, ∃ v, singularChainBoundary E' (k + 1) v = 0 ∧
        z - y - l • v ∈ LinearMap.range (singularChainBoundary E' (k + 2))) :
    ∃ r : ℂ[T;T⁻¹], r ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) (k + 1) c = 0 →
        r • c ∈ LinearMap.range (twistedBoundary (multiplier a) (k + 2)) := by
  classical
  -- the cover over the finite cover, whose homology is finitely generated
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
  have hqc : IsCoveringMap q := hq.isCoveringMap
  have := locallyPathConnectedSpace_of_convexModel
    (convexModel_of_isLocalHomeomorph hYm hqc.isLocalHomeomorph)
  have hp := IsCocycleCover.prod hY hE
  have hloc : IsLocalHomeomorph (pY.comp q) :=
    hcov.isLocalHomeomorph.comp hq.isCoveringMap.isLocalHomeomorph
  obtain ⟨h, hh, hhb⟩ := hp.exists_lift hloc p' b' hp'.edge
  obtain ⟨g, hg, hgb⟩ :=
    hp'.exists_lift hloc' (pY.comp q) (fun e => (bY (q e), c e)) hp.edge
  let τ : E ≃ₜ E :=
    { toFun := fun y => (1 : ℤ) +ᵥ y
      invFun := fun y => (-1 : ℤ) +ᵥ y
      left_inv := fun y => neg_vadd_vadd 1 y
      right_inv := fun y => vadd_neg_vadd 1 y
      continuous_toFun := hq.continuous_const_vadd 1
      continuous_invFun := hq.continuous_const_vadd (-1) }
  obtain ⟨s₀, hs₀, hgen⟩ := exists_finset_cycles_of_isShiftFG τ (k + 1)
    (isShiftFG_top_of_convexModel hYm hq (k + 1))
  -- the module of the twisted classes of integral cycles
  let ε : ℤ[T;T⁻¹] →+* ℂ[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℂ)
  let B := LinearMap.range (twistedBoundary (multiplier a) (k + 2))
  let _ : Module ℤ[T;T⁻¹] (((TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹]) ⧸ B) :=
    Module.compHom _ ε
  have hεT : ∀ j : ℤ, ε (LaurentPolynomial.T j) = LaurentPolynomial.T j := fun j =>
    LaurentPolynomial.mapRingHom_T _ _
  let P := fun z : singularChain E (k + 1) =>
    B.mkQ (coverMap (pY.comp q) (fun e => (bY (q e), c e)) (k + 1) z)
  let P' := fun z : singularChain E' (k + 1) => B.mkQ (coverMap p' b' (k + 1) z)
  have hPadd : ∀ y z, P (y + z) = P y + P z := fun y z => by simp only [P, map_add]
  have hPsmul : ∀ (i : ℤ) y, P (i • y) = i • P y := fun i y => by simp only [P, map_zsmul]
  let Q : Submodule ℤ[T;T⁻¹]
      (((TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹]) ⧸ B) :=
    Submodule.span _ (P '' s₀)
  have hPP : ∀ z : singularChain E' (k + 1), P (singularChainPush _ h z) = P' z := fun z =>
    congrArg B.mkQ (coverMap_singularChainPush h hh hhb z)
  have hPg : ∀ z : singularChain E (k + 1), P' (singularChainPush _ g z) = P z := fun z =>
    congrArg B.mkQ (coverMap_singularChainPush g hg hgb z)
  have hshift : ∀ (j : ℤ) (f : C(E, E)), (∀ y, f y = j +ᵥ y) → ∀ z,
      P (singularChainPush _ f z) = (LaurentPolynomial.T j : ℤ[T;T⁻¹]) • P z := by
    intro j f hf z
    change _ = ε (LaurentPolynomial.T j) • B.mkQ _
    rw [hεT, ← map_smul]
    refine congrArg B.mkQ ?_
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, smul_add]
    | single σ i =>
      rw [singularChainPush_single]
      simp only [coverMap, pushTwisted_single]
      rw [smul_comm (LaurentPolynomial.T j : ℂ[T;T⁻¹]) i,
        Finsupp.smul_single (LaurentPolynomial.T j : ℂ[T;T⁻¹]), smul_eq_mul]
      refine congrArg (i • ·) (congrArg₂ Finsupp.single ?_ ?_)
      · refine ext_toMap fun t => ?_
        rw [toMap_singularSimplexMap, toMap_singularSimplexMap, toMap_singularSimplexMap]
        simp only [ContinuousMap.comp_apply, hf, hq.map_vadd]
      · rw [toMap_singularSimplexMap]
        simp only [ContinuousMap.comp_apply, hf, hq.map_vadd, hc]
        rw [monomial_eq, monomial_eq, mul_smul_comm, ← LaurentPolynomial.T_add]
  have hbd : ∀ w, P ((singularChainBoundary E (k + 2) w)) = 0 := fun w =>
    (Submodule.Quotient.mk_eq_zero B).2 ⟨coverMap _ _ (k + 2) w, twistedBoundary_coverMap hp _ w⟩
  have hbd' : ∀ w, P' ((singularChainBoundary E' (k + 2) w)) = 0 := fun w =>
    (Submodule.Quotient.mk_eq_zero B).2 ⟨coverMap _ _ (k + 2) w, twistedBoundary_coverMap hp' _ w⟩
  let G : Submodule ℤ (singularChain E (k + 1)) :=
    { carrier := {z | P z ∈ Q}
      add_mem' := fun {y z} hy hz => by
        change P (y + z) ∈ Q
        rw [hPadd]
        exact Q.add_mem hy hz
      zero_mem' := by
        change P 0 ∈ Q
        simp [P]
      smul_mem' := fun i y hy => by
        change P (i • y) ∈ Q
        rw [hPsmul]
        exact Q.toAddSubgroup.zsmul_mem hy i }
  have hker : LinearMap.ker (singularChainBoundary E (k + 1)) ≤ G := by
    refine hgen G (fun z hz => Submodule.subset_span ⟨z, hz, rfl⟩) (fun z hz => ?_)
      (fun z hz => ?_) ?_
    · change P (singularChainPush _ (τ : C(E, E)) z) ∈ Q
      rw [hshift 1 _ fun _ => rfl]
      exact Q.smul_mem _ hz
    · change P (singularChainPush _ (τ.symm : C(E, E)) z) ∈ Q
      rw [hshift (-1) _ fun _ => rfl]
      exact Q.smul_mem _ hz
    · rintro _ ⟨w, rfl⟩
      change P ((singularChainBoundary E (k + 2) w)) ∈ Q
      rw [hbd]
      exact Q.zero_mem
  have hmem : ∀ z, singularChainBoundary E' (k + 1) z = 0 → P' z ∈ Q := fun z hz => by
    rw [← hPP]
    exact hker (LinearMap.mem_ker.2 (by rw [singularChainBoundary_singularChainPush, hz, map_zero]))
  -- it is finite modulo `l`
  have : Module.Finite ℤ[T;T⁻¹] Q :=
    Module.Finite.iff_fg.2 ⟨s₀.image P, by rw [Finset.coe_image]⟩
  obtain ⟨s, hs⟩ := hs
  let Z : Submodule ℤ[T;T⁻¹] Q := Ideal.span {(l : ℤ[T;T⁻¹])} • ⊤
  let t : Finset Q := (s.image P').subtype fun x => x ∈ Q
  have hQgen : ∀ x : Q, ∃ z : singularChain E' (k + 1),
      singularChainBoundary E' (k + 1) z = 0 ∧ P' z = (x : _) := by
    let A : Submodule ℤ[T;T⁻¹] (((TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹]) ⧸ B) :=
      { carrier := {x | ∃ z : singularChain E (k + 1),
          singularChainBoundary E (k + 1) z = 0 ∧ P z = x}
        add_mem' := by
          rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
          exact ⟨y + z, by rw [map_add, hy, hz, add_zero], hPadd y z⟩
        zero_mem' := ⟨0, map_zero _, by simp [P]⟩
        smul_mem' := by
          rintro f _ ⟨z, hz, rfl⟩
          induction f using LaurentPolynomial.induction_on' with
          | add f g hf hg =>
            obtain ⟨y, hy, hy'⟩ := hf
            obtain ⟨y', hy₂, hy₂'⟩ := hg
            exact ⟨y + y', by rw [map_add, hy, hy₂, add_zero], by rw [hPadd, hy', hy₂', add_smul]⟩
          | C_mul_T j i =>
            let f : C(E, E) := ⟨fun y => j +ᵥ y, hq.continuous_const_vadd j⟩
            refine ⟨i • singularChainPush _ f z, by
              rw [map_zsmul, singularChainBoundary_singularChainPush, hz, map_zero, smul_zero], ?_⟩
            rw [hPsmul, hshift j f fun _ => rfl, ← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹], smul_smul]
            simp }
    intro x
    have hQA : Q ≤ A := Submodule.span_le.2 (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hs₀ z hz, rfl⟩)
    obtain ⟨z, hz, hzx⟩ := hQA x.2
    exact ⟨singularChainPush _ g z,
      by rw [singularChainBoundary_singularChainPush, hz, map_zero], by rw [hPg, hzx]⟩
  obtain ⟨r, hr, h0⟩ := LaurentPolynomial.exists_smul_eq_zero_of_finite_quotient l (s := t)
    fun x => by
    obtain ⟨z, hz, hzx⟩ := hQgen x
    obtain ⟨y, hy, v, hv, w, hzy⟩ := hs z hz
    have h₁ : P' (z - y - l • v) = 0 := by
      rw [← hzy]
      exact hbd' w
    have hval : P' z = P' y + l • P' v := by
      simp only [P', map_sub, map_nsmul] at h₁ ⊢
      linear_combination (norm := abel) h₁
    have hyQ : P' y ∈ Q := by
      rw [show P' y = (x : _) - l • P' v by rw [← hzx, hval, add_sub_cancel_right]]
      exact Q.sub_mem x.2 (Q.toAddSubgroup.nsmul_mem (hmem v hv) l)
    exact ⟨⟨P' y, hyQ⟩, Finset.mem_subtype.2 (Finset.mem_image_of_mem P' hy),
      ⟨P' v, hmem v hv⟩, Subtype.ext (hzx.symm.trans hval)⟩
  refine ⟨ε r, fun h1 => hr ?_, fun d hd => ?_⟩
  · have hinj : Function.Injective ε :=
      AddMonoidAlgebra.map_injective (Int.castRingHom ℂ).toAddMonoidHom Int.cast_injective
    rw [hinj (h1.trans (map_zero ε).symm), map_zero]
  · refine (Submodule.span_le (p := B.comap (LinearMap.lsmul ℂ[T;T⁻¹] _ (ε r)))).2 ?_
      (mem_span_image_cycles hp' hd)
    rintro _ ⟨z, hz, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero B).1 (congrArg Subtype.val (h0 ⟨P' z, hmem z hz⟩))

end Knot.CassonGordon
