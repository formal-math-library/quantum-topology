/-
Twisted classes that no value detects are torsion.
-/
import Canon.Lemmas.CassonGordon.Twisted.Components
import Canon.Lemmas.CassonGordon.Twisted.CycleFinite
import Canon.Lemmas.CassonGordon.Twisted.DualFinite
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Homology
import Canon.Lemmas.TwistedAlexander.Detection.PrincipalCocycle

/-!
# Twisted classes that no value detects

Let `X` be compact, Hausdorff and modelled on convex sets and `S` a subset of the same kind.  A
twisted relative cocycle that vanishes on all relative cycles has a nonzero multiple that is a
relative coboundary, and a twisted cycle on which all cocycles vanish is zero over the rational
functions.  The reason is that twisted homology is finitely generated.

## Main results

* `LinearMap.exists_comp_eq_smul_of_fg`: the statement on complexes of free modules.
* `Knot.CassonGordon.exists_smul_mem_twistedCoboundaries`: relative cocycles.
* `Knot.CassonGordon.one_tmul_eq_zero_of_forall_cocycle`: cycles.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial TensorProduct nonZeroDivisors

noncomputable section

/-- **Functionals that vanish on relative cycles.**  Over a principal ideal domain let
`C₂ → C₁ → C₀` be a complex with `C₀` free and `N` a part of `C₁` that goes to zero, with finitely
generated homology relative to `N` at `C₁`.  A functional on `C₂` that vanishes on the elements
going to `N` has a nonzero multiple that factors through `C₁`, by a functional zero on `N`. -/
theorem LinearMap.exists_comp_eq_smul_of_fg {R C₂ C₁ C₀ : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup C₀] [Module R C₀] [Module.Free R C₀] (d₂ : C₂ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₀)
    (hd : ∀ c, d₁ (d₂ c) = 0) {N G : Submodule R C₁} (hN : ∀ c ∈ N, d₁ c = 0) (hG : G.FG)
    (hle : LinearMap.ker d₁ ≤ G ⊔ (LinearMap.range d₂ ⊔ N)) (ψ : C₂ →ₗ[R] R)
    (hψ : ∀ c, d₂ c ∈ N → ψ c = 0) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∃ η : C₁ →ₗ[R] R, (∀ c ∈ N, η c = 0) ∧ ∀ c, η (d₂ c) = ρ * ψ c := by
  classical
  let K := FractionRing R
  let ι := Algebra.linearMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let d : C₂ × N →ₗ[R] C₁ := d₂.coprod N.subtype
  have hψ' : LinearMap.ker d ≤ LinearMap.ker (ψ ∘ₗ LinearMap.fst R C₂ N) := fun c hc => hψ c.1 (by
    rw [eq_neg_of_add_eq_zero_left (show d₂ c.1 + c.2 = 0 from hc)]
    exact neg_mem c.2.2)
  obtain ⟨e, he⟩ := (IsFractionRing.baer K).extension_property (LinearMap.range d).subtype
    Subtype.val_injective (ι ∘ₗ (LinearMap.ker d).liftQ _ hψ' ∘ₗ d.quotKerEquivRange.symm)
  have he' : ∀ x, e (d x) = ι (ψ x.1) := fun x =>
    (LinearMap.congr_fun he ⟨d x, x, rfl⟩).trans
      (congrArg (fun y => ι ((LinearMap.ker d).liftQ _ hψ' y))
        (d.quotKerEquivRange_symm_apply_image x _))
  obtain ⟨t, rfl⟩ := hG
  obtain ⟨ρ, hρ⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ (t.image e)
  have hint : ∀ c ∈ LinearMap.ker d₁, ((ρ : R) • e) c ∈ LinearMap.range ι := fun c hc => by
    obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle hc)
    obtain ⟨_, ⟨x, rfl⟩, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem ?_ ⟨ρ * ψ x, by
      rw [LinearMap.smul_apply, show d₂ x + n = d (x, ⟨n, hn⟩) from rfl, he', ← map_smul,
        smul_eq_mul]⟩
    refine (Submodule.span_le (p := (LinearMap.range ι).comap ((ρ : R) • e))).2 (fun y hy => ?_) hg
    obtain ⟨r, hr⟩ := hρ (e y) (Finset.mem_image_of_mem e hy)
    exact ⟨r, hr⟩
  obtain ⟨η, hη⟩ := LinearMap.exists_comp_subtype_eq_of_free d₁
    ((LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ
      (((ρ : R) • e) ∘ₗ (LinearMap.ker d₁).subtype).codRestrict _ fun c => hint c c.2)
  have hηd : ∀ x : C₂ × N, η (d x) = ρ * ψ x.1 := fun x => hι <| by
    have hx : d₁ (d x) = 0 :=
      (map_add d₁ (d₂ x.1) x.2).trans (by rw [hd, zero_add, hN _ x.2.2])
    refine (congrArg ι (LinearMap.congr_fun hη ⟨d x, hx⟩)).trans
      ((LinearEquiv.ofInjective_symm_apply ι (h := hι) _).trans ?_)
    change (ρ : R) • e (d x) = ι ((ρ : R) • ψ x.1)
    rw [he', map_smul]
  refine ⟨ρ, nonZeroDivisors.ne_zero ρ.2, η, fun c hc => ?_, fun c => ?_⟩
  · simpa [d] using hηd (0, ⟨c, hc⟩)
  · simpa [d] using hηd (c, 0)

/-- An element of a finitely generated module over a principal ideal domain on which all functionals
vanish is zero over the fraction field. -/
theorem TensorProduct.one_tmul_eq_zero_of_forall_dual {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : M}
    (h : ∀ f : Module.Dual R M, f x = 0) : (1 : K) ⊗ₜ[R] x = 0 := by
  have : Module.Free R (M ⧸ Submodule.torsion R M) := Module.free_of_finite_type_torsion_free'
  have hx : (Submodule.torsion R M).mkQ x = 0 :=
    (Module.forall_dual_apply_eq_zero_iff R _).1 fun f => h (f ∘ₗ (Submodule.torsion R M).mkQ)
  obtain ⟨⟨c, hc⟩, hcx⟩ := (Submodule.mem_torsion_iff _).1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  have hc0 : algebraMap R K c ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc
    (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  rw [← inv_mul_cancel₀ hc0, mul_comm, ← _root_.Algebra.smul_def, TensorProduct.smul_tmul,
    show c • x = 0 from hcx, TensorProduct.tmul_zero]

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix
open FarTopology.CG.Anchor (twistedChainsIn TwistedHomology exists_cocycle_eq)

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : ℕ} [NeZero m] {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) [T2Space X] [CompactSpace X]
include hX ha

omit hX ha [NeZero m] [T2Space X] [CompactSpace X] in
/-- The twisted chains in a subset are those of the subset. -/
theorem exists_mapDomain_eq_of_mem {S : Set X} {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]} (hc : c ∈ twistedChainsIn S n) :
    ∃ c₀, Finsupp.mapDomain (singularSimplexMap n (subsetInclusion S)) c₀ = c := by
  have hinj : Function.Injective (singularSimplexMap n (subsetInclusion S)) := fun τ τ' h =>
    ext_toMap fun t => Subtype.val_injective (congrArg (fun σ => toMap σ t) h)
  exact ⟨c.comapDomain _ hinj.injOn, Finsupp.mapDomain_comapDomain _ hinj c fun σ hσ =>
    have h := (Finsupp.mem_supported _ c).1 hc hσ
    ⟨restrictSimplex σ h, ext_toMap fun t => toMap_restrictSimplex σ h t⟩⟩

omit hX ha [NeZero m] [T2Space X] [CompactSpace X] in
/-- The twisted chains of a subset lie in it. -/
theorem mapDomain_mem_twistedChainsIn {S : Set X} {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :
    Finsupp.mapDomain (singularSimplexMap n (subsetInclusion S)) c ∈ twistedChainsIn S n := by
  classical
  intro σ hσ
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  exact fun t => (toMap τ t).2

/-- **The relative twisted homology of degree one is finitely generated.** -/
theorem exists_fg_relative_twisted_cycles {S : Set X} [CompactSpace S]
    (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source) :
    ∃ G : Submodule ℂ[T;T⁻¹] ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℂ[T;T⁻¹]), G.FG ∧
      (twistedChainsIn S 0).comap (twistedBoundary (multiplier a) 1) ≤
        G ⊔ (LinearMap.range (twistedBoundary (multiplier a) 2) ⊔ twistedChainsIn S 1) := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  have haS : (fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) ∈
      singularCocyclesB ℤ S (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (subsetInclusion S) ⟨a, ha⟩).2
  obtain ⟨G₁, hG₁, -, h₁⟩ := exists_fg_twisted_cycles hX ha 1
  obtain ⟨G₀, hG₀, -, h₀⟩ := exists_fg_twisted_cycles hS haS 0
  set D := (twistedChainsIn (X := X) S 1).map (twistedBoundary (multiplier a) 1)
  set P := (twistedChainsIn (X := X) S 0).comap (twistedBoundary (multiplier a) 1)
  -- up to boundaries in `S`, the chains of degree zero in `S` are finitely generated
  have hfg : (P.map (D.mkQ ∘ₗ twistedBoundary (multiplier a) 1)).FG := by
    let N := (G₀.map (Finsupp.lmapDomain ℂ[T;T⁻¹] ℂ[T;T⁻¹]
      (singularSimplexMap 0 (subsetInclusion S)))).map D.mkQ
    have : IsNoetherian ℂ[T;T⁻¹] N := isNoetherian_of_fg_of_noetherian _ ((hG₀.map _).map _)
    have hle : P.map (D.mkQ ∘ₗ twistedBoundary (multiplier a) 1) ≤ N := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := exists_mapDomain_eq_of_mem (Submodule.mem_comap.1 hx)
      obtain ⟨g, hg, _, ⟨s, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (h₀ (show y ∈ LinearMap.ker _ from rfl))
      refine ⟨_, ⟨g, hg, rfl⟩, (Submodule.Quotient.eq D).2 ?_⟩
      rw [← hy, Finsupp.mapDomain_add, Finsupp.lmapDomain_apply, sub_add_cancel_left]
      exact D.neg_mem ⟨_, mapDomain_mem_twistedChainsIn s, twistedBoundary_mapDomain _ _ _ _⟩
    have := isNoetherian_of_le hle
    exact Submodule.FG.of_finite
  obtain ⟨G, hG, -, hle⟩ := Submodule.exists_fg_le_sup_of_fg_map _ hfg
    (B := G₁ ⊔ (LinearMap.range (twistedBoundary (multiplier a) 2) ⊔ twistedChainsIn S 1))
    fun x _ hx => by
      obtain ⟨s, hs, hsx⟩ := (Submodule.Quotient.mk_eq_zero D).1 hx
      have h := h₁ (show x - s ∈ LinearMap.ker _ by rw [LinearMap.mem_ker, map_sub, hsx, sub_self])
      rw [← sub_add_cancel x s, ← sup_assoc]
      exact Submodule.add_mem_sup h hs
  exact ⟨G ⊔ G₁, hG.sup hG₁, by rwa [sup_assoc]⟩

omit [NeZero m] [T2Space X] [CompactSpace X] hX ha in
/-- The boundary of a twisted chain in a subset lies in it. -/
theorem twistedBoundary_mem_twistedChainsIn {S : Set X} {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]} (hc : c ∈ twistedChainsIn S n) :
    twistedBoundary (multiplier a) n c ∈ twistedChainsIn S (n - 1) := by
  obtain ⟨c, rfl⟩ := exists_mapDomain_eq_of_mem hc
  rw [twistedBoundary_mapDomain]
  exact mapDomain_mem_twistedChainsIn _

/-- **Relative cocycles that vanish on relative cycles are torsion**: a nonzero multiple is a
relative coboundary. -/
theorem exists_smul_mem_twistedCoboundaries {S : Set X} [CompactSpace S]
    (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source)
    {φ : singularCochain X ℂ[T;T⁻¹] 2}
    (hφ : ∀ c, twistedBoundary (multiplier a) 2 c ∈ twistedChainsIn S 1 →
      Finsupp.linearCombination ℂ[T;T⁻¹] φ c = 0) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ s • φ ∈ twistedCoboundaries S a := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨G, hG, hle⟩ := exists_fg_relative_twisted_cycles hX ha hS
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : ((TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℂ[T;T⁻¹]) →ₗ[ℂ[T;T⁻¹]]
      ({τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ | ¬ ∀ t, toMap τ t ∈ S} →₀ ℂ[T;T⁻¹]),
      ∀ c, d₁ c = 0 ↔ twistedBoundary (multiplier a) 1 c ∈ twistedChainsIn S 0 :=
    ⟨Finsupp.lsubtypeDomain _ ∘ₗ twistedBoundary (multiplier a) 1, fun c => by
      rw [LinearMap.comp_apply, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_eq_zero_iff',
        Finsupp.mem_supported']
      rfl⟩
  obtain ⟨s, hs, η, hηS, hη⟩ := LinearMap.exists_comp_eq_smul_of_fg
    (twistedBoundary (multiplier a) 2) d₁ (fun c => (hd₁ _).2 (by
      rw [FarTopology.CG.Anchor.twistedBoundary_one_two ha]
      exact zero_mem _))
    (fun c hc => (hd₁ _).2 (twistedBoundary_mem_twistedChainsIn hc)) hG
    (fun c hc => hle ((hd₁ c).1 hc)) (Finsupp.linearCombination ℂ[T;T⁻¹] φ) hφ
  have hη' : Finsupp.linearCombination ℂ[T;T⁻¹] (fun σ => η (Finsupp.single σ 1)) = η :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)
  refine ⟨s, hs, fun σ => η (Finsupp.single σ 1), mem_relativeCochains_iff_forall.2 fun σ hσ =>
    hηS _ (Finsupp.single_mem_supported _ 1 hσ), funext fun σ => ?_⟩
  have h := linearCombination_twistedDifferential (multiplier a) 1
    (fun σ => η (Finsupp.single σ 1)) (Finsupp.single σ 1)
  rw [hη', hη, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single,
    one_smul, twistedDifferential_monomial] at h
  exact h

/-- The twisted homology of degree two is finitely generated. -/
theorem finite_twistedHomology : Module.Finite ℂ[T;T⁻¹] (TwistedHomology a) := by
  obtain ⟨G, hG, hGk, hle⟩ := exists_fg_twisted_cycles hX ha 2
  have : Module.Finite ℂ[T;T⁻¹] G := Module.Finite.iff_fg.2 hG
  refine Module.Finite.of_surjective (Submodule.mkQ _ ∘ₗ Submodule.inclusion hGk) fun x => ?_
  obtain ⟨c, hc, rfl⟩ := x.exists_mk
  obtain ⟨g, hg, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hc)
  refine ⟨⟨g, hg⟩, (Submodule.Subquotient.mk_eq_mk_iff (hGk hg) hc).2 ?_⟩
  rw [sub_add_cancel_left]
  exact neg_mem hb

/-- **Cycles on which all cocycles vanish are zero over the rational functions.** -/
theorem one_tmul_eq_zero_of_forall_cocycle (K : Type*) [Field K] [Algebra ℂ[T;T⁻¹] K]
    [IsFractionRing ℂ[T;T⁻¹] K] {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹]}
    (hc : c ∈ LinearMap.ker (twistedBoundary (multiplier a) 2))
    (h : ∀ ψ : singularCochain X ℂ[T;T⁻¹] 2, twistedCoboundary a ψ = 0 →
      Finsupp.linearCombination ℂ[T;T⁻¹] ψ c = 0) :
    (1 : K) ⊗ₜ[ℂ[T;T⁻¹]] (Submodule.Subquotient.mk hc : TwistedHomology a) = 0 := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  have := finite_twistedHomology hX ha
  refine TensorProduct.one_tmul_eq_zero_of_forall_dual K fun f => ?_
  obtain ⟨ψ, hψ, hf⟩ := exists_cocycle_eq ha f
  rw [← hf c hc, h ψ hψ]

end Knot.CassonGordon

end
