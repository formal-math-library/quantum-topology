/-
The inertia of the relative cup form of a compact space embedded in a closed oriented manifold.
-/
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.LinearAlgebra.LagrangianSignature

/-!
# The relative cup form inside a closed manifold

Let `X` be compact, `S` closed in `X` with a neighbourhood deforming onto it, and `j : X → V` an
injective map into a closed oriented manifold of dimension `n = k + k` which carries the complement
of `S` onto an open set `U`.  If a chain `z` of `X` with boundary in `S` is carried by `j` to a
chain representing the orientation of `V` on `U`, the real form `φ ↦ ⟨φ ∪ φ, z⟩` on
`H^k(X, S; ℝ)` has the inertia of the rational intersection form of `V` on the classes with
compact support in `U`.

## Main results

* `AlgebraicTopology.Oriented.exists_ratSpan_classesIn`.
* `AlgebraicTopology.Oriented.sigPos_eq_sigPos_restrict_classesIn`.
-/

open Set Module CategoryTheory Simplicial Opposite QuadraticMap QuadraticForm

noncomputable section

namespace AlgebraicTopology

section RealCochain

variable {X : Type} [TopologicalSpace X] {p q : ℕ}

/-- The real cochain of a sum. -/
theorem realCochain_add (φ ψ : singularCochain X ℚ q) :
    realCochain (φ + ψ) = realCochain φ + realCochain ψ := by
  funext σ
  simp [realCochain]

/-- The real cochain of a rational multiple. -/
theorem realCochain_smul (r : ℚ) (φ : singularCochain X ℚ q) :
    realCochain (r • φ) = (r : ℝ) • realCochain φ := by
  funext σ
  simp [realCochain]

/-- The cup product of real cochains of rational cochains. -/
theorem cochainCup_realCochain (φ : singularCochain X ℚ p) (ψ : singularCochain X ℚ q) :
    cochainCup (LinearMap.mul ℝ ℝ) p q (realCochain φ) (realCochain ψ) =
      realCochain (cochainCup (LinearMap.mul ℚ ℚ) p q φ ψ) := by
  funext σ
  simp [realCochain, cochainCup_apply]

end RealCochain

section Restriction

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {S : Set X} {q : ℕ} (j : C(X, V))

/-- The pull-back of a cocycle with compact support off the image of `S` is, with real values, a
relative cocycle. -/
theorem realCochain_map_mem_relativeCocycles (hj : Function.Injective j)
    {Ψ : singularCochain V ℚ q} (hΨ : Ψ ∈ compactSupportCocycles (j '' Sᶜ) q) :
    realCochain (singularCochainMap ℚ ℚ q j Ψ) ∈ relativeCocycles ℝ X ℝ S q := by
  obtain ⟨⟨K, -, hKU, hv⟩, hd⟩ := hΨ
  refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, mem_singularCocycles_iff.2 ?_⟩
  · have h : Ψ (singularSimplexMap q j σ) = 0 := hv _ fun t ht => by
      obtain ⟨x, hx, hxt⟩ := hKU ht
      exact hx (hj hxt ▸ hσ t)
    show ((Ψ (singularSimplexMap q j σ) : ℚ) : ℝ) = 0
    rw [h, Rat.cast_zero]
  · rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
      ← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 hd, map_zero]
    funext τ
    simp

/-- The real relative class of a cocycle with compact support off the image of `S`. -/
def realRestriction (hj : Function.Injective j) :
    compactSupportCocycles (j '' Sᶜ) q →+ relativeCohomology ℝ X ℝ S q :=
  AddMonoidHom.mk' (fun Ψ =>
    Submodule.Quotient.mk ⟨_, realCochain_map_mem_relativeCocycles j hj Ψ.2⟩) fun Ψ Φ =>
      (congrArg _ (Subtype.ext (by simp only [Submodule.coe_add, map_add, realCochain_add]))).trans
        (Submodule.Quotient.mk_add _)

/-- The real class of a rational multiple. -/
theorem realRestriction_smul (hj : Function.Injective j) (r : ℚ)
    (Ψ : compactSupportCocycles (j '' Sᶜ) q) :
    realRestriction j hj (r • Ψ) = (r : ℝ) • realRestriction j hj Ψ :=
  (congrArg Submodule.Quotient.mk (Subtype.ext
    (show realCochain (singularCochainMap ℚ ℚ q j (r • Ψ.1)) =
        (r : ℝ) • realCochain (singularCochainMap ℚ ℚ q j Ψ.1) by
      rw [map_smul, realCochain_smul]))).trans (Submodule.Quotient.mk_smul _ _ _)

end Restriction

namespace Oriented

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] [T2Space V]
  [CompactSpace V] {S : Set X} {n q : ℕ} {O : singularChain V n → V → Prop}

/-- A relative cup product on `X` of pull-backs is the intersection form of `V`. -/
theorem linearCombination_cup_realCochain_map (hO : IsOrientation O) (hk : q + q = n)
    (j : C(X, V)) (hj : Function.Injective j) {z : singularChain X n}
    (hzS : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hzO : ∀ x ∈ j '' Sᶜ, O (singularChainPush n j z) x)
    {Ψ Φ : singularCochain V ℚ q} (hΨ : Ψ ∈ singularCocyclesB ℚ V ℚ q)
    (hΦ : Φ ∈ compactSupportCocycles (j '' Sᶜ) q) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q q n
        (realCochain (singularCochainMap ℚ ℚ q j Ψ))
        (realCochain (singularCochainMap ℚ ℚ q j Φ))) z =
      (selfPairing hO hk (cocycleClass hΨ)
        (cocycleClass (show Φ ∈ singularCocyclesB ℚ V ℚ q from hΦ.2)) : ℝ) := by
  subst hk
  obtain ⟨K, hK, hKU, hv⟩ := hΦ.1
  have hzK : IsOrientedFundamentalChain O K (singularChainPush (q + q) j z) := by
    refine ⟨?_, fun x hx => hzO x (hKU hx)⟩
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ j (S := S) (T := Kᶜ) (fun x hx hxK => ?_) hzS
    obtain ⟨y, hy, hyx⟩ := hKU hxK
    exact hy (hj hyx ▸ hx)
  rw [selfPairing_mk_eq hO rfl _ _ hK hv hzK, ← linearCombination_singularCochainMap_eq (R := ℚ),
    singularCochainMap_cochainCupAux, ← cochainCup_eq_cochainCupAux,
    ← cochainCup_eq_cochainCupAux, cochainCup_realCochain, realCochain,
    linearCombination_comp_addMonoidHom]
  rfl

/-- A class orthogonal to a spanning family of classes, with value zero, is in the radical. -/
theorem mem_radical_of_orthogonal {ι : Type*} {z : singularChain X n}
    {Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S q)}
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S q, Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q q n φ.1 φ.1) z)
    (a : relativeCocycles ℝ X ℝ S q) (ρ : ι → relativeCocycles ℝ X ℝ S q)
    (hspan : ∀ y : relativeCohomology ℝ X ℝ S q, ∃ r : relativeCocycles ℝ X ℝ S q,
      r ∈ Submodule.span ℝ (range ρ) ∧ Submodule.Quotient.mk r = y)
    (ha : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q q n a.1 a.1) z = 0)
    (hl : ∀ i, Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) q q n a.1 (ρ i).1) z = 0)
    (hr : ∀ i, Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℝ ℝ) q q n (ρ i).1 a.1) z = 0) :
    Submodule.Quotient.mk a ∈ Q.radical := by
  refine mem_radical_iff'.2 ⟨(hQ a).trans ha, fun y => ?_⟩
  obtain ⟨r, hr', rfl⟩ := hspan y
  have h : Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q q n a.1 r.1) z = 0 ∧
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) q q n r.1 a.1) z = 0 := by
    induction hr' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨hl i, hr i⟩
    | zero => simp
    | add b c _ _ hb hc =>
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, linearCombination_add_cochain,
        hb, hc, add_zero, and_self]
    | smul s b _ hb =>
      simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, linearCombination_smul_cochain,
        hb, smul_zero, and_self]
  rw [← Submodule.Quotient.mk_add, hQ, hQ, Submodule.coe_add, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, linearCombination_add_cochain,
    linearCombination_add_cochain, linearCombination_add_cochain, ha, h.1, h.2]
  ring

variable [CompactSpace X] {N : Set X} {m : ℕ} {G : Submodule ℤ (singularChain X (m + 1))}

/-- **Rational classes span the real relative classes.**  The real classes of restrictions of
representatives of the classes with compact support off the image of `S` span the real relative
cohomology up to the radical of the relative cup form. -/
theorem exists_ratSpan_classesIn (hO : IsOrientation O)
    (hk : m + 1 + (m + 1) = n)
    (hfg : G.FG)
    (hgen : relativeCycles X S (m + 1) ≤
      G ⊔ singularChainsIn X S (m + 1) ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)))
    (hS : IsClosed S) (hN : IsOpen N) (hSN : S ⊆ N) (H : C(unitInterval × N, N))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Function.Injective j)
    (hjo : IsOpen (j '' Sᶜ)) {z : singularChain X n}
    (hzS : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hzO : ∀ x ∈ j '' Sᶜ, O (singularChainPush n j z) x)
    (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S (m + 1)))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S (m + 1), Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) (m + 1) (m + 1) n φ.1 φ.1) z) :
    ∃ f : classesIn (j '' Sᶜ) (m + 1) →+ relativeCohomology ℝ X ℝ S (m + 1),
      (∀ (r : ℚ) x, f (r • x) = (r : ℝ) • f x) ∧
      (∀ x : classesIn (j '' Sᶜ) (m + 1), ∃ Ψ : compactSupportCocycles (j '' Sᶜ) (m + 1),
        cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2) =
          (x : singularCohomologyB ℚ V ℚ (m + 1)) ∧ f x = realRestriction j hj Ψ) ∧
      ∀ y, ∃ r ∈ Submodule.span ℝ (range f), y - r ∈ Q.radical := by
  let c : compactSupportCocycles (j '' Sᶜ) (m + 1) → relativeCocycles ℝ X ℝ S (m + 1) := fun Ψ =>
    ⟨_, realCochain_map_mem_relativeCocycles j hj Ψ.2⟩
  have hval := fun Ψ Φ : compactSupportCocycles (j '' Sᶜ) (m + 1) =>
    linearCombination_cup_realCochain_map hO hk j hj hzS hzO (Ψ := Ψ.1) Ψ.2.2 Φ.2
  -- real classes are combinations of restrictions
  have hspan : ∀ y : relativeCohomology ℝ X ℝ S (m + 1), ∃ r : relativeCocycles ℝ X ℝ S (m + 1),
      r ∈ Submodule.span ℝ (range c) ∧ Submodule.Quotient.mk r = y := by
    intro y
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨M, r, ψ, hψ, hφ⟩ := exists_sum_rat_sub_mem_relativeCoboundaries hfg hgen φ.2
    choose Ψ hΨ ζ hζS hζ using fun i =>
      exists_compactSupportCocycle_extending hN hS hSN H h0 h1 h1S j hj hjo (hψ i).1 (hψ i).2
    refine ⟨∑ i, r i • c ⟨Ψ i, hΨ i⟩, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩), (Submodule.Quotient.eq _).2 ?_⟩
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      Submodule.coe_sum]
    have hdiff : ∀ i, realCochain (singularCochainMap ℚ ℚ (m + 1) j (Ψ i)) - realCochain (ψ i) ∈
        relativeCoboundaries ℝ X ℝ S (m + 1) := fun i => by
      refine ⟨realCochain (ζ i), mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
      · simp [realCochain, hζS i σ hσ]
      · rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hζ i]
        funext σ
        simp [realCochain]
    have h := Submodule.sub_mem _
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (r i) (hdiff i)) hφ
    simp only [smul_sub, Finset.sum_sub_distrib, sub_sub, add_sub_cancel, SetLike.val_smul] at h ⊢
    exact h
  -- a linear choice of representatives of the classes
  let cl : compactSupportCocycles (j '' Sᶜ) (m + 1) →ₗ[ℚ] classesIn (j '' Sᶜ) (m + 1) :=
    (((singularCoboundariesB ℚ V ℚ (m + 1)).submoduleOf (singularCocyclesB ℚ V ℚ (m + 1))).mkQ.comp
      (Submodule.inclusion (show compactSupportCocycles (j '' Sᶜ) (m + 1) ≤
        singularCocyclesB ℚ V ℚ (m + 1) from fun _ h => h.2))).codRestrict _
          fun Ψ => mk_mem_classesIn Ψ.2
  obtain ⟨s, hs⟩ := cl.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => by
    obtain ⟨Ψ, hΨ, hx⟩ := exists_mk_eq_of_mem_classesIn x.2
    exact ⟨⟨Ψ, hΨ⟩, Subtype.ext hx.symm⟩)
  have hcl : ∀ Ψ, cocycleClass (show Ψ.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from Ψ.2.2) =
      (cl Ψ : singularCohomologyB ℚ V ℚ (m + 1)) := fun _ => rfl
  have hcls : ∀ x, cl (s x) = x := fun x => LinearMap.congr_fun hs x
  have hρ : ∀ Ψ, realRestriction j hj Ψ = Submodule.Quotient.mk (c Ψ) := fun _ => rfl
  refine ⟨(realRestriction j hj).comp s.toAddMonoidHom, fun r x => ?_,
    fun x => ⟨s x, by rw [hcl, hcls], rfl⟩, fun y => ?_⟩
  · show realRestriction j hj (s (r • x)) = (r : ℝ) • realRestriction j hj (s x)
    rw [map_smul, realRestriction_smul]
  · obtain ⟨r, hr, rfl⟩ := hspan y
    induction hr using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨Ψ, rfl⟩ := hx
      refine ⟨realRestriction j hj (s (cl Ψ)), Submodule.subset_span ⟨cl Ψ, rfl⟩, ?_⟩
      show realRestriction j hj Ψ - realRestriction j hj (s (cl Ψ)) ∈ Q.radical
      rw [← map_sub]
      set D := Ψ - s (cl Ψ)
      have hD : cocycleClass (show D.1 ∈ singularCocyclesB ℚ V ℚ (m + 1) from D.2.2) = 0 := by
        rw [hcl, map_sub, hcls, sub_self]
        rfl
      refine mem_radical_of_orthogonal hQ (c D) c hspan ?_ (fun Φ => ?_) fun Φ => ?_ <;>
        rw [hval, hD] <;> simp
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨u, hu, hu'⟩ := ha
      obtain ⟨v, hv, hv'⟩ := hb
      refine ⟨u + v, Submodule.add_mem _ hu hv, ?_⟩
      rw [Submodule.Quotient.mk_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu' hv'
    | smul t a _ ha =>
      obtain ⟨u, hu, hu'⟩ := ha
      refine ⟨t • u, Submodule.smul_mem _ _ hu, ?_⟩
      rw [Submodule.Quotient.mk_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hu'

/-- **The inertia of a relative cup form.** -/
theorem sigPos_eq_sigPos_restrict_classesIn (hO : IsOrientation O) (hn : n ≠ 0)
    (hk : m + 1 + (m + 1) = n)
    (hfg : G.FG) (hG : G ≤ relativeCycles X S (m + 1))
    (hgen : relativeCycles X S (m + 1) ≤
      G ⊔ singularChainsIn X S (m + 1) ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)))
    (hS : IsClosed S) (hN : IsOpen N) (hSN : S ⊆ N) (H : C(unitInterval × N, N))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Function.Injective j)
    (hjo : IsOpen (j '' Sᶜ)) {z : singularChain X n}
    (hzS : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1))
    (hzO : ∀ x ∈ j '' Sᶜ, O (singularChainPush n j z) x)
    (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S (m + 1)))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S (m + 1), Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) (m + 1) (m + 1) n φ.1 φ.1) z) :
    sigPos Q = sigPos ((selfPairing hO hk).toQuadraticMap.restrict (classesIn (j '' Sᶜ) (m + 1))) ∧
      sigNeg Q =
        sigNeg ((selfPairing hO hk).toQuadraticMap.restrict (classesIn (j '' Sᶜ) (m + 1))) := by
  have := finiteDimensional_middle hO hn hk
  have := finiteDimensional_relativeCohomology_real hfg hG hgen
  obtain ⟨f, hf, hfΨ, hspan⟩ :=
    exists_ratSpan_classesIn hO hk hfg hgen hS hN hSN H h0 h1 h1S j hj hjo hzS hzO Q hQ
  refine sigPos_eq_of_ratSpan _ f hf (fun x => ?_) hspan
  obtain ⟨Ψ, hx, hfx⟩ := hfΨ x
  rw [hfx, show realRestriction j hj Ψ = Submodule.Quotient.mk
      ⟨_, realCochain_map_mem_relativeCocycles j hj Ψ.2⟩ from rfl, hQ,
    linearCombination_cup_realCochain_map hO hk j hj hzS hzO (Ψ := Ψ.1) Ψ.2.2 Ψ.2, hx]
  rfl

end Oriented

end AlgebraicTopology
