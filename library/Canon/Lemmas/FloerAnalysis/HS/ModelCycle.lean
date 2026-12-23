/-
The diagrams of the handleslide model have zero differential.
-/
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HS.NiceModelDiagram
import Canon.Lemmas.FloerAnalysis.HS.NiceModelRank
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The top generator of a handleslide model is a cycle

The index formula and the existence of classes with given domains make the hat differential of a
realisation of the nice model its matrix as soon as the discs are counted as in a nice diagram.
An equivalence for generic paths then leaves no differential in a diagram with only `2 ^ (n + 2)`
generators, and passes zero differentials on between diagrams with equally many generators.  So
every generator of such a model, the top one among them, is a cycle.

## Main results

* `FloerAnalysis.NiceModel.Realisation.hatDifferential_of_counts`: the differential.
* `FloerAnalysis.NiceModel.Realisation.holdsForGenericPath_eq_zero`: zero differential next to a
  nice model.
* `FloerAnalysis.holdsForGenericPath_eq_zero_of_equivalent`: zero differentials pass on.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A property that holds for generic paths holds for some path. -/
theorem NearlySymmetricData.exists_of_generic {D : PointedDiagram} (A : NearlySymmetricData D)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : A.HoldsForGenericPath P) : ∃ J, P J := by
  obtain ⟨t, -, hd, hP⟩ := h
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  have : Nonempty (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F}) := ⟨⟨fun _ => K, hK.2, fun _ _ => hK⟩⟩
  obtain ⟨J, hJ⟩ := hd.nonempty
  exact ⟨_, hP J hJ⟩

/-- A complex equivalent to one with zero differential on as many generators has zero
differential. -/
theorem eq_zero_of_equivalent_zero {G G' : Type*} [Fintype G] [Fintype G']
    (hcard : Fintype.card G = Fintype.card G') {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {deg : G → G → ℤ → Prop} {deg' : G' → G' → ℤ → Prop} {A : G → ℤ} {A' : G' → ℤ}
    (h : AreFilteredHomotopyEquivalent d deg A 0 deg' A') : d = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, f, g, -, k, -, -, -, -, -, -, hfd, -, -, hk⟩ := h
  simp only [LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hfd hk
  have hfg : f ∘ₗ g = LinearMap.id := sub_eq_zero.1 hk.symm
  have hsurj : Function.Surjective f := fun v => ⟨g v, LinearMap.congr_fun hfg v⟩
  have hinj : Function.Injective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    rw [Module.finrank_finsupp_self, Module.finrank_finsupp_self, hcard]
  refine LinearMap.ext fun v => hinj ?_
  rw [LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hfd v

/-- A diagram equivalent for generic paths to one with zero differential and as many generators
has zero differential for generic paths. -/
theorem holdsForGenericPath_eq_zero_of_equivalent {D D' : PointedDiagram}
    {data : AnalyticData D} {data' : AnalyticData D'} {z : Finset D.Surface}
    {z' : Finset D'.Surface} (h : AreHatEquivalentForGenericPaths data z data' z')
    (hzero : data'.HoldsForGenericPath fun J => D'.hatDifferential J = 0)
    (hcard : Nat.card D.Generator = Nat.card D'.Generator) :
    data.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  have := D.finite_generator
  have := D'.finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite D'.Generator
  obtain ⟨P, P', hP, hP', heq⟩ := h
  obtain ⟨J', hJ'⟩ := data'.toNearlySymmetricData.exists_of_generic
    (data'.toNearlySymmetricData.holdsForGenericPath_forall
      (P := fun b : Bool => if b then P' else fun J => D'.hatDifferential J = 0) fun b => by
        cases b <;> assumption)
  obtain ⟨G, hG, hd, hGP⟩ := hP
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  have he := (heq _ J' (hGP J hJ) (hJ' true)).1
  rw [show D'.hatDifferential J' = 0 from hJ' false] at he
  exact eq_zero_of_equivalent_zero (by simpa [Nat.card_eq_fintype_card] using hcard) he

namespace NiceModel.Realisation

variable {N : PointedDiagram} {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Realisation N ι)

omit [DecidableEq ι] in
/-- A realisation has at least two circles in each family. -/
theorem two_le_d (R : Realisation N ι) : 2 ≤ N.d := by
  have := Fintype.card_congr R.idx
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-- **The differential of a realisation** at a path that counts as in a nice diagram. -/
theorem hatDifferential_of_counts
    (hpolygon : ∀ (x y : N.Generator)
      (φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1) f,
      IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f →
      IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w φ →
      IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ N.lower) (range ∘ N.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f)
    {J : ℝ → ∀ p : SymmetricProductSpace N.Surface N.d,
      TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) p}
    (hcounts : ∀ (x y : N.Generator)
        (φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1),
      IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w φ →
      IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) φ 1 →
        (∀ f, IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f →
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
              (torus (range ∘ N.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f ∧
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
            (torus (range ∘ N.upper)) x.1 y.1 φ = ∅))
    (x y : Gen × (ι → Bool)) :
    N.hatDifferential J (Finsupp.single (R.generator x) 1) (R.generator y) =
      if x.2 = y.2 then matrix x.1 y.1 else 0 :=
  R.hatDifferential_eq
    (fun x y φ => ⟨TR.existsUnique_isMaslovIndex φ,
      fun _ _ hμ hf => N.maslovIndex_eq_measures x y hμ hf⟩)
    (fun x y _ hf hK _ => N.exists_isDomain_of_hasCorners R.two_le_d x y
      (fun p hp q hq => hf p hp q hq) hK)
    hpolygon hcounts x y

/-- **Zero differential next to a nice model.**  A diagram with `2 ^ (n + 2)` generators that is
equivalent for generic paths to a realisation with `n` thin pairs has zero differential for
generic paths. -/
theorem holdsForGenericPath_eq_zero (R : Realisation N ι)
    (hpolygon : ∀ (x y : N.Generator)
      (φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1) f,
      IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f →
      IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w φ →
      IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ N.lower) (range ∘ N.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f)
    {dataN : AnalyticData N}
    (hcounts : dataN.HoldsForGenericPath fun J => ∀ (x y : N.Generator)
        (φ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1),
      IsWFree (range ∘ N.lower) (range ∘ N.upper) N.w φ →
      IsMaslovIndex (range ∘ N.lower) (range ∘ N.upper) φ 1 →
        (∀ f, IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f →
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ N.lower)) (torus (range ∘ N.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ N.lower) (range ∘ N.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
              (torus (range ∘ N.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ N.lower) (range ∘ N.upper) φ f ∧
            (IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ N.lower) (range ∘ N.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin N.d → ℂ) J (torus (range ∘ N.lower))
            (torus (range ∘ N.upper)) x.1 y.1 φ = ∅))
    {D : PointedDiagram} {data : AnalyticData D} {z : Finset D.Surface} {z' : Finset N.Surface}
    (heq : AreHatEquivalentForGenericPaths data z dataN z')
    (hcard : Nat.card D.Generator = 2 ^ (Fintype.card ι + 2)) :
    data.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨P, P', hP, hP', heq⟩ := heq
  obtain ⟨J', hJ'⟩ := dataN.toNearlySymmetricData.exists_of_generic
    (dataN.toNearlySymmetricData.holdsForGenericPath_forall
      (P := fun b : Bool => if b then P' else fun J => ∀ x y : Gen × (ι → Bool),
        N.hatDifferential J (Finsupp.single (R.generator x) 1) (R.generator y) =
          if x.2 = y.2 then matrix x.1 y.1 else 0) fun b => by
        cases b
        · obtain ⟨G, hG, hd, hGP⟩ := hcounts
          exact ⟨G, hG, hd, fun J hJ => R.hatDifferential_of_counts hpolygon (hGP J hJ)⟩
        · exact hP')
  obtain ⟨G, hG, hd, hGP⟩ := hP
  refine ⟨G, hG, hd, fun J hJ => ?_⟩
  -- the complex of the realisation on the generators of the model
  let σ : Gen × (ι → Bool) ≃ N.Generator := Equiv.ofBijective _ R.bijective_generator
  let e : (Gen × (ι → Bool) →₀ ZMod 2) ≃ₗ[ZMod 2] (N.Generator →₀ ZMod 2) := Finsupp.domLCongr σ
  set d₀ := e.symm.toLinearMap ∘ₗ N.hatDifferential J' ∘ₗ e.toLinearMap with hd₀
  obtain ⟨-, -, f, g, -, k', -, -, -, -, -, -, -, hgd, -, hk'⟩ :=
    (heq _ J' (hGP J hJ) (hJ' true)).1
  have hmatrix : ∀ x y, d₀ (Finsupp.single x 1) y =
      if x.2 = y.2 then matrix x.1 y.1 else 0 := fun x y => by
    rw [← (hJ' false : ∀ x y, _) x y]
    simp only [hd₀, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Finsupp.domLCongr_symm,
      Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    rfl
  refine eq_zero_of_homotopyInverse hmatrix (by rw [← Nat.card_eq_fintype_card, hcard])
    (g ∘ₗ e.toLinearMap) (e.symm.toLinearMap ∘ₗ f) (e.symm.toLinearMap ∘ₗ k' ∘ₗ e.toLinearMap)
    ?_ ?_
  · refine LinearMap.ext fun v => ?_
    simp only [hd₀, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun hgd _
  · refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun hk' (e v)
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at this
    simp only [hd₀, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, ← map_add, this,
      map_sub, LinearEquiv.symm_apply_apply]

end NiceModel.Realisation

end FloerAnalysis

end
