/-
The cup form of a surface homeomorphic to the torus.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.CircleClass
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThreeLines
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The cup form on a torus

A cycle which is not a boundary on a space homeomorphic to the torus gives a non-degenerate
alternating form on the plane of the two coordinate classes.  For two maps `q`, `a` to the circle
with independent classes, three isotropic subspaces containing the classes of `n • q + m • a`, `q`
and `a` are lines, and their Maslov index is the sign of `-(n m)` times the value on `(q, a)`.

## Main results

* `BordismPresentation.SignatureLayer.exists_torus_form`: the form is a non-zero multiple of the
  standard one.
* `BordismPresentation.SignatureLayer.maslovIndexB_torusLines`: the index of the three lines.
-/

open AlgebraicTopology Manifold CategoryTheory

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- Every cycle of degree two of the torus is homologous to a multiple of the unit square. -/
theorem exists_boundary_eq_sub_zsmul_flatTorus {c : singularChain (FlatTorus 2) 2}
    (hc : singularChainBoundary (FlatTorus 2) 2 c = 0) :
    ∃ (k : ℤ) (w : singularChain (FlatTorus 2) 3),
      singularChainBoundary (FlatTorus 2) 3 w = c - k • FlatTorus.fundamentalCycle :=
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  FlatTorus.isFundamentalCycle_fundamentalCycle.exists_boundary_eq_sub_zsmul (d := 1) hc

variable {X : Type} [TopologicalSpace X]

/-- **The cup form of a torus.**  A bilinear form given by cup products on a cycle which is not a
boundary is alternating, the two coordinate classes span and their value is not zero. -/
theorem exists_torus_form (h : X ≃ₜ TorusCup.Torus) {σ : singularChain X 2}
    (hc : singularChainBoundary X 2 σ = 0)
    (hnb : ∀ w : singularChain X 3, singularChainBoundary X 3 w ≠ σ)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) :
    B.IsAlt ∧
      (∀ v, ∃ s t : ℝ, v = s • circleClass (fstMap.comp (h : C(X, TorusCup.Torus))) +
        t • circleClass (sndMap.comp (h : C(X, TorusCup.Torus)))) ∧
      B (circleClass (fstMap.comp (h : C(X, TorusCup.Torus))))
        (circleClass (sndMap.comp (h : C(X, TorusCup.Torus)))) ≠ 0 := by
  let f : C(X, FlatTorus 2) := FlatTorus.ofProd.comp (h : C(X, TorusCup.Torus))
  let g : C(FlatTorus 2, X) := (h.symm : C(TorusCup.Torus, X)).comp FlatTorus.toProd
  have hgf : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => h.symm_apply_apply x
  have hone : FlatTorus.toProd.comp f = (h : C(X, TorusCup.Torus)) :=
    ContinuousMap.ext fun x => rfl
  have hfg : ∀ v, singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 g v) = v :=
    fun v => by
      have e := LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 g f) v
      rw [hgf, singularCohomologyB.map_id] at e
      exact e.symm
  have hcf : singularChainBoundary (FlatTorus 2) 2 (singularChainPush 2 f σ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨k, w, hw⟩ := exists_boundary_eq_sub_zsmul_flatTorus hcf
  have hk : k ≠ 0 := fun hk => by
    refine hnb (singularChainPush 3 g w) ?_
    rw [singularChainBoundary_singularChainPush, hw, hk, zero_smul, sub_zero,
      ← singularChainPush_comp, hgf]
    exact Finsupp.mapDomain_id
  have key : ∀ v v', B (singularCohomologyB.map ℝ ℝ 1 f v) (singularCohomologyB.map ℝ ℝ 1 f v') =
      (k : ℝ) * FlatTorus.periodForm ℝ v v' := by
    intro v v'
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hB, coe_singularCocycleMap,
      coe_singularCocycleMap, cochainCup_eq_cochainCupAux, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq, FlatTorus.periodForm_mk_mk,
      cochainCup_eq_cochainCupAux]
    have h0 := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
      (p := 1) (q := 1) (N := 3) rfl φ.1 ψ.1 w
    rw [show singularCoboundary ℝ (FlatTorus 2) ℝ 1 φ.1 = 0 from LinearMap.mem_ker.1 φ.2,
      show singularCoboundary ℝ (FlatTorus 2) ℝ 1 ψ.1 = 0 from LinearMap.mem_ker.1 ψ.2, hw] at h0
    simp only [map_zero, Finsupp.linearCombination_zero,
      LinearMap.zero_apply, mul_zero, add_zero, map_sub, map_zsmul, zsmul_eq_mul,
      sub_eq_zero] at h0
    exact h0
  have hB' : ∀ u u', B u u' = (k : ℝ) * FlatTorus.periodForm ℝ
      (singularCohomologyB.map ℝ ℝ 1 g u) (singularCohomologyB.map ℝ ℝ 1 g u') := fun u u' => by
    conv_lhs => rw [← hfg u, ← hfg u']
    exact key _ _
  have h₁ : circleClass (fstMap.comp (h : C(X, TorusCup.Torus))) =
      singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassOne ℝ) := by
    rw [circleClass_comp, circleClass_fst, ← hone, singularCohomologyB.map_comp]
    rfl
  have h₂ : circleClass (sndMap.comp (h : C(X, TorusCup.Torus))) =
      singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassTwo ℝ) := by
    rw [circleClass_comp, circleClass_snd, ← hone, singularCohomologyB.map_comp]
    rfl
  refine ⟨fun v => ?_, fun v => ?_, ?_⟩
  · rw [hB', FlatTorus.periodForm_self, mul_zero]
  · refine ⟨FlatTorus.periodForm ℝ (singularCohomologyB.map ℝ ℝ 1 g v)
        (FlatTorus.windingClassTwo ℝ),
      FlatTorus.periodForm ℝ (FlatTorus.windingClassOne ℝ) (singularCohomologyB.map ℝ ℝ 1 g v),
      ?_⟩
    rw [h₁, h₂, ← map_smul, ← map_smul, ← map_add,
      ← FlatTorus.eq_periodForm_smul_add_periodForm_smul ℝ
        (singularCohomologyB.map ℝ ℝ 1 g v), hfg]
  · rw [h₁, h₂, key, FlatTorus.periodForm_windingClassOne_windingClassTwo, mul_one]
    exact Int.cast_ne_zero.2 hk

/-- Two independent classes of a torus span, and their value is not zero. -/
theorem span_and_ne_zero_of_independent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt) {e f : V}
    (hspan : ∀ v, ∃ s t : ℝ, v = s • e + t • f) (hef : ω e f ≠ 0) {u v : V}
    (huv : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    (∀ w, ∃ s t : ℝ, w = s • u + t • v) ∧ ω u v ≠ 0 := by
  obtain ⟨x, y, hu⟩ := hspan u
  obtain ⟨x', y', hv⟩ := hspan v
  have hd : x * y' - y * x' ≠ 0 := fun hd => by
    have h1 := huv y' (-y) (by rw [hu, hv]; linear_combination (norm := module) hd • e)
    have h2 := huv x' (-x) (by rw [hu, hv]; linear_combination (norm := module) (-hd) • f)
    obtain ⟨hy', hy⟩ := h1
    obtain ⟨hx', hx⟩ := h2
    have h3 := huv 1 0 (by simp [hu, neg_eq_zero.1 hy, neg_eq_zero.1 hx])
    exact one_ne_zero h3.1
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨s, t, hw⟩ := hspan w
    refine ⟨(s * y' - t * x') / (x * y' - y * x'), (t * x - s * y) / (x * y' - y * x'), ?_⟩
    rw [hw, hu, hv, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      add_add_add_comm, ← add_smul, ← add_smul]
    congr 2 <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd] <;> ring
  · rw [show ω u v = (x * y' - y * x') * ω e f by
      simp only [hu, hv, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hω e, hω f, ← LinearMap.IsAlt.neg hω e f]
      ring]
    exact mul_ne_zero hd hef

/-- **The three lines of a bubble.**  If `q` and `a` have independent classes, three isotropic
subspaces containing the classes of `n • q + m • a`, of `q` and of `a`, where `n` is not zero,
have index the sign of `-(n m)` times the value on `(q, a)`, which is not zero. -/
theorem maslovIndexB_torusLines (h : X ≃ₜ TorusCup.Torus)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)} {σ : singularChain X 2}
    (hc : singularChainBoundary X 2 σ = 0)
    (hnb : ∀ w : singularChain X 3, singularChainBoundary X 3 w ≠ σ)
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    {q a : C(X, UnitAddCircle)}
    (hqa : ∀ s t : ℝ, s • circleClass q + t • circleClass a = 0 → s = 0 ∧ t = 0)
    {LW LY LF : Submodule ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hW : ∀ u ∈ LW, ∀ u' ∈ LW, B u u' = 0) (hY : ∀ u ∈ LY, ∀ u' ∈ LY, B u u' = 0)
    (hF : ∀ u ∈ LF, ∀ u' ∈ LF, B u u' = 0)
    {n m : ℤ} (hn : n ≠ 0) (hWq : circleClass (n • q + m • a) ∈ LW)
    (hYq : circleClass q ∈ LY) (hFa : circleClass a ∈ LF) :
    B (circleClass q) (circleClass a) ≠ 0 ∧
      B.maslovIndexB LW LY LF =
        -SignType.sign ((n : ℝ) * m * B (circleClass q) (circleClass a)) := by
  obtain ⟨halt, hspan₀, hne₀⟩ := exists_torus_form h hc hnb hB
  obtain ⟨hspan, hne⟩ := span_and_ne_zero_of_independent halt hspan₀ hne₀ hqa
  set Q := circleClass q
  set A := circleClass a
  refine ⟨hne, ?_⟩
  rw [circleClass_add] at hWq
  change (n : ℝ) • Q + (m : ℝ) • A ∈ LW at hWq
  set P := (n : ℝ) • Q + (m : ℝ) • A
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hQ0 : Q ≠ 0 := fun e => hne (by simp [e])
  have hA0 : A ≠ 0 := fun e => hne (by simp [e])
  have hP0 : P ≠ 0 := fun e => by
    have h' := congrArg (fun v => B v A) e
    simp [P, halt A, hn', hne] at h'
  rw [eq_span_of_isotropic halt hspan hne hW hWq hP0, eq_span_of_isotropic halt hspan hne hY hYq
    hQ0, eq_span_of_isotropic halt hspan hne hF hFa hA0]
  by_cases hm : m = 0
  · -- two of the lines coincide
    have hPQ : Submodule.span ℝ {P} = Submodule.span ℝ {Q} := by
      rw [show P = (n : ℝ) • Q by simp [P, hm], Submodule.span_singleton_smul_eq]
      exact isUnit_iff_ne_zero.2 hn'
    rw [hPQ, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem B ?_ fun x hx _ _ _ => hx]
    · simp [hm]
    · intro u hu u' hu'
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu'
      simp [halt Q]
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hPQ : B P Q ≠ 0 := by
      rw [show B P Q = -(m : ℝ) * B Q A by simp [P, halt Q, ← LinearMap.IsAlt.neg halt Q A]]
      exact mul_ne_zero (neg_ne_zero.2 hm') hne
    have e := maslovIndexB_threeLines halt hPQ (1 / m) (-n / m)
    rw [show (1 / m : ℝ) • P + (-n / m : ℝ) • Q = A by
      simp only [P, smul_add, smul_smul]
      rw [add_assoc, add_comm ((1 / m * m : ℝ) • A), ← add_assoc, ← add_smul]
      rw [show (1 / m * n + -n / m : ℝ) = 0 by ring, zero_smul, zero_add,
        show (1 / m * m : ℝ) = 1 by field_simp, one_smul]] at e
    rw [e, show (1 / m : ℝ) * (-n / m) * B Q P = -(n / m) * B Q A by
      simp only [P, map_add, map_smul, LinearMap.IsAlt.self_eq_zero halt, smul_eq_mul]
      field_simp
      ring]
    have hsq : SignType.sign (-((n : ℝ) / m) * B Q A) =
        -SignType.sign ((n : ℝ) * m * B Q A) := by
      rw [← Left.sign_neg, show -((n : ℝ) * m * B Q A) = ((m : ℝ) * m) * (-(n / m) * B Q A) by
        field_simp, sign_mul (x := (m : ℝ) * m), sign_pos (mul_self_pos.2 hm'), one_mul]
    rw [hsq]
    simp

end BordismPresentation.SignatureLayer
