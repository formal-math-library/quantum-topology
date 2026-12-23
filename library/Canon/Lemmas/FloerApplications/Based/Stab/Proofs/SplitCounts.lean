/-
Lemmas only: signed counts of a split stabilisation.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Stab.SplitRegular
import Canon.Lemmas.FloerApplications.Signs.SquareZero

/-!
# Signed counts of a split stabilisation

For a regular path and its split path, gluing the crossing is a bijection of the orbits that the
hat differentials count.  When two systems give corresponding orbits one sign, the signed
complexes are therefore isomorphic (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 10.1).

## Main results

* `FarFloer.Based.IsSplitStabilisation.nonempty_hatGroup_addEquiv`: equal signed groups.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Based

/-- The orbits of the hat classes of a regular path are finitely many. -/
theorem finite_hatClassOrbits {D : BasedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hD : D.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsHatRegular p J) (x y : D.Generator) :
    Finite (Σ φ : {φ // IsHatClass D x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)) := by
  have := Signs.finite_hatOrbit A hp hp' hD hJ hr x y
  refine Finite.of_injective (fun t => (⟨⟨t.1.1, ⟨t.1.2.2, (t.1.2.1 1).2 rfl⟩⟩, t.2⟩ :
    Signs.HatOrbit J x y)) ?_
  rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ he
  cases he
  rfl

namespace IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)
  {A : AnalyticData B} {A' : AnalyticData (B'.recount (d_eq σ))} {χ : B'.Surface → ℝ}
  {K₁ : Set B'.Surface}
  {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
  (hVK : ∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) → x ∈ A.nearDiagonal)
  (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
  (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ K₁, χ e = 0) (hχ1 : ∀ᶠ e in 𝓝 c, χ e = 1)
  (hJ : A.IsPath J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hB : B.IsAdmissible)
  (hr : B.IsHatRegular p J) {o : Systems A} {o' : Systems A'}
  (hsign : ∀ (x y : B.Generator)
    (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y)
    (φ' : WhitneyClass (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1)
    (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)),
    IsHatClass B x y φ →
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y φ →
    (∀ u ∈ O, ∀ z, ∀ a ∈ points (u z), a ∈ f.source) →
    glueDisk f c '' O ∈ unparametrizedModuli 𝓘(ℝ, Fin (B.d + 1) → ℂ)
      (splitPath f h.isOpen h.disjoint χ J) (torus (range ∘ (B'.recount (d_eq σ)).lower))
      (torus (range ∘ (B'.recount (d_eq σ)).upper))
      (h.generatorEquiv x : SymmetricProductSpace B'.Surface (B.d + 1)) (h.generatorEquiv y).1 φ' →
    o'.diskSign (x := h.generatorEquiv x) (y := h.generatorEquiv y)
        (splitPath f h.isOpen h.disjoint χ J) φ' (glueDisk f c '' O) =
      o.diskSign (x := x) (y := y) J φ O)

include hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB hr hsign

/-- **The signed counts agree.** -/
theorem signedCount_generatorEquiv (x y : B.Generator) :
    o'.signedCount (splitPath f h.isOpen h.disjoint χ J) (h.generatorEquiv x) (h.generatorEquiv y)
        (IsHatClass (B'.recount (d_eq σ)) (h.generatorEquiv x) (h.generatorEquiv y)) =
      o.signedCount J x y (IsHatClass B x y) := by
  obtain ⟨p₀, hps, hpK, hpb, hpb'⟩ := h.exists_basePoint
  have hpb'' : f p₀ ∈ (B'.recount (d_eq σ)).baseRegion := by
    rw [B'.baseRegion_recount]; exact hpb'
  have hs := (h.isSplitPair hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hps hpK).isSplitAlong
  have hbij := hs.bijOn_image_glueDisk h.mem_new
    (fun u hu hu' hsrc μ => h.hasClassMaslovIndex_glueDisk_iff hsrc hu hu' μ) x.2.1 y.2.1
  set J' := splitPath f h.isOpen h.disjoint χ J
  set x' := h.generatorEquiv x
  set y' := h.generatorEquiv y
  let T := Σ φ : {φ // IsHatClass B x y φ},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y φ.1)
  let T' := Σ φ : {φ // IsHatClass (B'.recount (d_eq σ)) x' y' φ},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin (B.d + 1) → ℂ) J'
      (torus (range ∘ (B'.recount (d_eq σ)).lower)) (torus (range ∘ (B'.recount (d_eq σ)).upper))
      x'.1 y'.1 φ.1)
  have hex : ∀ t : T, ∃ t' : T', t'.2.1 = glueDisk f c '' t.2.1 := fun t => by
    obtain ⟨φ', hφ', hO⟩ :=
      hbij.mapsTo ⟨t.1.1, (B.isCounted_iff_isHatClass h.k_eq hpb).2 t.1.2, t.2.2⟩
    exact ⟨⟨⟨φ', ((B'.recount (d_eq σ)).isCounted_iff_isHatClass h.k_eq' hpb'').1 hφ'⟩, _, hO⟩,
      rfl⟩
  choose e he using hex
  have heq : ∀ t t' : T', t.2.1 = t'.2.1 → t = t' := by
    rintro ⟨⟨φ, _⟩, O, hO⟩ ⟨⟨φ', _⟩, O', hO'⟩ (rfl : O = O')
    obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
    rfl
  have hebij : Function.Bijective e := by
    refine ⟨fun t t' ht => ?_, fun t' => ?_⟩
    · have hO : t.2.1 = t'.2.1 := hbij.injOn
        ⟨t.1.1, (B.isCounted_iff_isHatClass h.k_eq hpb).2 t.1.2, t.2.2⟩
        ⟨t'.1.1, (B.isCounted_iff_isHatClass h.k_eq hpb).2 t'.1.2, t'.2.2⟩
        ((he t).symm.trans ((congrArg (fun s : T' => s.2.1) ht).trans (he t')))
      obtain ⟨⟨φ, _⟩, O, hO₁⟩ := t
      obtain ⟨⟨φ', _⟩, O', hO₂⟩ := t'
      obtain rfl : O = O' := hO
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO₁ hO₂
      rfl
    · obtain ⟨O, ⟨φ, hφ, hO⟩, hOO⟩ := hbij.surjOn
        ⟨t'.1.1, ((B'.recount (d_eq σ)).isCounted_iff_isHatClass h.k_eq' hpb'').2 t'.1.2, t'.2.2⟩
      exact ⟨⟨⟨φ, (B.isCounted_iff_isHatClass h.k_eq hpb).1 hφ⟩, O, hO⟩,
        heq _ _ ((he _).trans hOO)⟩
  have hfin : Finite T := finite_hatClassOrbits A hp hp' hB hJ hr x y
  rw [Signs.signedCount_eq_finsum o hfin,
    Signs.signedCount_eq_finsum o' (Finite.of_surjective e hebij.2)]
  refine (finsum_eq_of_bijective e hebij fun t => ?_).symm
  have hsrc : ∀ u ∈ t.2.1, ∀ z, ∀ a ∈ points (u z), a ∈ f.source := fun u hu => by
    obtain ⟨u₀, hu₀, hO⟩ := id t.2.2
    exact forall_mem_of_isTranslate
      (hs.forall_mem_source ((B.isCounted_iff_isHatClass h.k_eq hpb).2 t.1.2) hu₀) (hO.le hu)
  exact ((congrArg (o'.diskSign J' (e t).1.1) (he t)).trans
    (hsign x y t.1.1 (e t).1.1 t.2.1 t.1.2 t.2.2 hsrc (he t ▸ (e t).2.2))).symm

/-- **The signed groups agree.** -/
theorem nonempty_hatGroup_addEquiv :
    Nonempty (hatGroup o J ≃+ hatGroup o' (splitPath f h.isOpen h.disjoint χ J)) := by
  classical
  have := B.finite_generator
  have := (B'.recount (d_eq σ)).finite_generator
  have := Fintype.ofFinite ↥(univ : Set B.Generator)
  have := Fintype.ofFinite ↥(univ : Set (B'.recount (d_eq σ)).Generator)
  let E : ↥(univ : Set B.Generator) ≃ ↥(univ : Set (B'.recount (d_eq σ)).Generator) :=
    (Equiv.Set.univ _).trans (h.generatorEquiv.trans (Equiv.Set.univ _).symm)
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) E
  have hcomm : L.toLinearMap ∘ₗ hatSigned o J =
      hatSigned o' (splitPath f h.isOpen h.disjoint χ J) ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single]
    simp only [FarFloer.finsum_single_apply]
    obtain ⟨z, rfl⟩ := E.surjective z
    rw [E.symm_apply_apply]
    simp only [hatSigned, CoherentOrientation.signedDifferential]
    erw [Finsupp.linearCombination_single]
    simp only [Finsupp.smul_apply, FarFloer.finsum_single_apply]
    congr 1
    exact (h.signedCount_generatorEquiv hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB hr hsign
      x.1 z.1).symm
  obtain ⟨e⟩ := Signs.nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨e.toAddEquiv⟩

end IsSplitStabilisation

end FarFloer.Based

end
