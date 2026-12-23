/-
The complex over the integers of a balanced diagram as a weighted complex of the capped diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedContinuation
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.HeegaardFloer.RegularDiscCongr

/-!
# The weighted complex of the capping of a balanced diagram

Let the sign of each counted disc of a balanced diagram be a weight of the class of its image on
the capped diagram times the sign of the image.  The orbits of counted discs correspond to the
orbits of index one that avoid the basepoint, so the homology over the integers of the balanced
diagram is that of the weighted signed complex of the capped one.

## Main results

* `FarFloer.Signs.nonempty_homology_equiv_weighted`: the identification of the homologies.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

noncomputable section

namespace FarFloer.Signs

/-- Regularity for the hat complex depends on the path over `[0, 1]` only. -/
theorem isHatRegular_congr {B : BasedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J J' : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (h : EqOn J J' (Icc 0 1)) (hr : B.IsHatRegular p J) : B.IsHatRegular p J' :=
  fun x y φ hφ u hu hne => Conjugation.isRegularDisc_congr_path (fun _ hs => h hs)
    (hr x y φ hφ u ((moduliSpace_congr h _ _ _ _ _).symm ▸ hu) hne)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K) (hs : 0 < D.size) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) (SymmetricProductSpace C.Closed D.size))}
  (or : T.Orientations)
  (o' : CoherentOrientation 𝒥 (Based.TR.lowerTorus (cappedDiagram C hs))
    (Based.TR.upperTorus (cappedDiagram C hs)))
  (r : ∀ x y : (cappedDiagram C hs).Generator,
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (x : SymmetricProductSpace C.Closed D.size) (y : SymmetricProductSpace C.Closed D.size) → ℤˣ)

/-- The signs of the counted discs are weights times the signs of their images. -/
abbrev HasWeightedSigns : Prop :=
  ∀ (J : T.Path) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    D.IsCounted x y φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
    ∀ φ' : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1,
      Stab.pushDisk C.map (C.generatorEquiv x).1 u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ)
          (C.pushPath J.1) (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
          (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ' →
        or.diskSign J.1 φ {v | IsTranslate u v} =
          (r (C.generatorEquiv x) (C.generatorEquiv y) φ' : ℤ) *
            o'.diskSign (x := C.generatorEquiv x) (y := C.generatorEquiv y) (C.pushPath J.1) φ'
              {v | IsTranslate (Stab.pushDisk C.map (C.generatorEquiv x).1 u) v}

variable (hK : IsCompact K) (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)
  (hout : ∀ p ∉ K, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
    p ∈ D.outerRegions)
  (hw : HasWeightedSigns C hs or o' r) (J : T.Path)
  (hfin : ∀ x y, Finite (HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) x y))

include hK hVK hout hw hfin

/-- The signed count is the weighted count of the orbits on the capped diagram. -/
theorem signedCount_eq_orbitCount (x y : D.Generator) :
    or.signedCount J.1 x y (D.IsCounted x y) =
      orbitCount o' r (C.pushPath J.1) (C.generatorEquiv x) (C.generatorEquiv y) := by
  have hbij := C.bijOn_image_pushDisk hK hVK hout J x y
  set c := (C.generatorEquiv x).1
  have huniq : ∀ {φ μ ν}, IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper)
      (x := (C.generatorEquiv x).1) (y := (C.generatorEquiv y).1) φ μ →
      IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) φ ν → μ = ν :=
    fun h h' => Based.isMaslovIndex_unique (D := cappedDiagram C hs) h h'
  have hex : ∀ t : (Σ φ : {φ // D.IsCounted x y φ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ.1)),
      ∃ t' : HatOrbit (D := cappedDiagram C hs) (C.pushPath J.1) (C.generatorEquiv x)
        (C.generatorEquiv y), t'.2.1 = Stab.pushDisk C.map c '' t.2.1 := by
    intro t
    obtain ⟨φ', ⟨h1, -, h3⟩, hO⟩ :=
      hbij.mapsTo ⟨t.1.1, ⟨(t.1.2.1 1).2 rfl, t.1.2⟩, t.2.2⟩
    exact ⟨⟨⟨φ', h3, h1⟩, ⟨_, hO⟩⟩, rfl⟩
  choose e he using hex
  have hebij : Function.Bijective e := by
    refine ⟨fun t t' h => ?_, fun t' => ?_⟩
    · obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
      obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain rfl : O = O' := hbij.injOn ⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hO⟩
        ⟨φ', ⟨(hφ'.1 1).2 rfl, hφ'⟩, hO'⟩ (((he ⟨⟨φ, hφ⟩, O, hO⟩).symm.trans
          (congrArg (fun s => s.2.1) h)).trans (he ⟨⟨φ', hφ'⟩, O', hO'⟩))
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hO hO'
      rfl
    · obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
      obtain ⟨O, ⟨φ, ⟨-, hφ⟩, hO⟩, hOO⟩ := hbij.surjOn
        ⟨φ', ⟨hφ'.2, fun μ hμ => huniq hμ hφ'.2, hφ'.1⟩, hO'⟩
      refine ⟨⟨⟨φ, hφ⟩, O, hO⟩, ?_⟩
      have h := he ⟨⟨φ, hφ⟩, O, hO⟩
      generalize e ⟨⟨φ, hφ⟩, O, hO⟩ = s at h ⊢
      obtain ⟨⟨ψ, hψ⟩, P, hP⟩ := s
      obtain rfl : P = O' := h.trans hOO
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli hP hO'
      rfl
  have := hfin (C.generatorEquiv x) (C.generatorEquiv y)
  rw [Signs.signedCount_eq_finsum or (Finite.of_injective e hebij.1)]
  refine finsum_eq_of_bijective e hebij fun t => ?_
  obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := t
  have h := he ⟨⟨φ, hφ⟩, _, u, hu, rfl⟩
  obtain ⟨-, hW, hcls, hol⟩ := id hu
  have hus := C.forall_mem_source hVK hout J hW hol (hcls.symm ▸ hφ)
  rw [Stab.image_pushDisk_orbit hus] at h
  generalize e ⟨⟨φ, hφ⟩, _, u, hu, rfl⟩ = s at h ⊢
  obtain ⟨⟨ψ, hψ⟩, P, hP⟩ := s
  obtain rfl : P = _ := h
  exact hw J x y φ hφ u hu ψ (GLUB.eq_setOf_isTranslate hP (IsTranslate.refl _)).2

/-- **The homology of the balanced diagram is that of the weighted capped complex.** -/
theorem nonempty_homology_equiv_weighted :
    Nonempty (T.homology J or univ ≃+
      FarFloer.CyclesModBoundaries (weightedDifferential o' r (C.pushPath J.1))) := by
  classical
  have : Finite (cappedDiagram C hs).Generator := (cappedDiagram C hs).finite_generator
  have : Finite D.Generator := Finite.of_equiv _ C.generatorEquiv.symm
  let S : ↥(univ : Set D.Generator) ≃ (cappedDiagram C hs).Generator :=
    (Equiv.Set.univ _).trans C.generatorEquiv
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) S
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  have := Fintype.ofFinite (cappedDiagram C hs).Generator
  have hcomm : L.toLinearMap ∘ₗ or.signedDifferential J.1 D.IsCounted univ =
      weightedDifferential o' r (C.pushPath J.1) ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single, FarFloer.finsum_single_apply]
    rw [signedCount_eq_orbitCount C hs or o' r hK hVK hout hw J hfin]
    congr 1
    exact congrArg (orbitCount o' r _ _) (S.apply_symm_apply z)
  obtain ⟨e⟩ := nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨e.toAddEquiv⟩

end FarFloer.Signs
