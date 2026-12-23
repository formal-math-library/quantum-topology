/-
Classes of discs, indices, multiplicities and counts under a biholomorphism of surfaces.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SurfaceChange
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.GradingTransport
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# The Floer complexes under a biholomorphism of surfaces

A biholomorphism `σ : S → S'` gives a biholomorphism of the symmetric products.  It matches the
tori of families of curves that correspond under `σ` in any order, the classes of Whitney discs
with their Maslov indices, the multiplicities at corresponding points, and the moduli spaces of
paths of almost complex structures that it intertwines.  So it conjugates the differentials of
the hat complexes.  The two surfaces may lie in different universes.

## Main results

* `FloerAnalysis.Transport.symMap`: the biholomorphism of the symmetric products.
* `FloerAnalysis.Transport.classMap`: the bijection of the classes.
* `FloerAnalysis.Transport.isMaslovIndex_classMap_iff`,
  `FloerAnalysis.Transport.isClassMultiplicity_classMap_iff`: indices and multiplicities agree.
* `FloerAnalysis.Transport.hatFloerDifferential_conj`: the hat differentials are conjugate.
* `FloerAnalysis.Transport.nonempty_hatFloerHomology_equiv`: the hat homologies are isomorphic.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer Set Filter

namespace FloerAnalysis.Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ}

/-- A complex differentiable map of Riemann surfaces is analytic. -/
theorem contMDiff_omega {f : S → S'} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro p
  refine contMDiffAt_iff.2 ⟨hf.continuous.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  set O : Set ℂ := (chartAt ℂ p).target ∩
    (chartAt ℂ p).symm ⁻¹' (f ⁻¹' (chartAt ℂ (f p)).source) with hO
  have hOo : IsOpen O :=
    (chartAt ℂ p).isOpen_inter_preimage_symm (hf.continuous.isOpen_preimage _
      (chartAt ℂ (f p)).open_source)
  have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) O :=
    (mdifferentiableOn_atlas (chart_mem_atlas ℂ (f p))).comp
      (hf.comp_mdifferentiableOn
        ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ p)).mono inter_subset_left))
      fun z hz => hz.2
  have hmem : chartAt ℂ p p ∈ O := ⟨mem_chart_target ℂ p, by
    simp [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]⟩
  exact ((mdifferentiableOn_iff_differentiableOn.1 hd).analyticAt
    (hOo.mem_nhds hmem)).contDiffAt

variable [Nonempty S] [Nonempty S']

/-- The biholomorphism of the symmetric products given by a biholomorphism of surfaces. -/
noncomputable def symMap (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') :
    SymmetricProductSpace S d ≃ₘ^ω⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d where
  toFun := SymmetricProductSpace.map σ
  invFun := SymmetricProductSpace.map σ.symm
  left_inv s := by
    rw [SymmetricProductSpace.map_map]
    exact (SymmetricProductSpace.map_congr fun x _ => σ.symm_apply_apply x).trans
      (SymmetricProductSpace.map_id' s)
  right_inv s := by
    rw [SymmetricProductSpace.map_map]
    exact (SymmetricProductSpace.map_congr fun x _ => σ.apply_symm_apply x).trans
      (SymmetricProductSpace.map_id' s)
  contMDiff_toFun := by
    rw [← contMDiffOn_univ]
    exact (Stab.contMDiffOn_mapPoints (e := σ.toHomeomorph.toOpenPartialHomeomorph)
      (contMDiff_omega (σ.mdifferentiable (by simp))).contMDiffOn
      (contMDiff_omega (σ.symm.mdifferentiable (by simp))).contMDiffOn).mono
      fun s _ x _ => mem_univ x
  contMDiff_invFun := by
    rw [← contMDiffOn_univ]
    exact (Stab.contMDiffOn_mapPoints (e := σ.symm.toHomeomorph.toOpenPartialHomeomorph)
      (contMDiff_omega (σ.symm.mdifferentiable (by simp))).contMDiffOn
      (contMDiff_omega (σ.mdifferentiable (by simp))).contMDiffOn).mono
      fun s _ x _ => mem_univ x

variable (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')

/-- The map of the symmetric products is applied entrywise. -/
@[simp]
theorem symMap_mk (p : Fin d → S) :
    symMap σ (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk fun k => σ (p k) :=
  SymmetricProductSpace.map_mk σ p

/-- The inverse of the map of the symmetric products is the map of the inverse. -/
theorem symMap_symm_apply (x : SymmetricProductSpace S' d) :
    (symMap σ).symm x = symMap σ.symm x :=
  rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Reordering a tuple does not change its unordered tuple. -/
theorem mk_comp_perm (p : Fin d → S) (π : Equiv.Perm (Fin d)) :
    SymmetricProductSpace.mk (p ∘ π) = SymmetricProductSpace.mk p :=
  ((SymmetricProductSpace.mk_eq_mk_iff p (p ∘ π)).2 ⟨π, rfl⟩).symm

variable {σ} {a b : Fin d → Set S} {a' b' : Fin d → Set S'} {π ρ : Equiv.Perm (Fin d)}

omit [RiemannSurface S] [RiemannSurface S'] [Nonempty S] [Nonempty S'] in
/-- If `a'` is the image of `a` in some order, then `a` is the image of `a'` in some order. -/
theorem eq_symm_image (ha : ∀ k, a' k = σ '' a (π k)) (k : Fin d) :
    a k = σ.symm '' a' (π.symm k) := by
  rw [ha, π.apply_symm_apply, image_image]
  simp

/-- The torus goes into the torus. -/
theorem mapsTo_symMap (ha : ∀ k, a' k = σ '' a (π k)) :
    MapsTo (symMap σ) (torus a) (torus a') := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨fun k => σ (p (π k)), fun k => ha k ▸ mem_image_of_mem σ (hp (π k)),
    (mk_comp_perm (fun k => σ (p k)) π).trans (symMap_mk σ p).symm⟩

/-- The torus comes from the torus. -/
theorem mapsTo_symMap_symm (ha : ∀ k, a' k = σ '' a (π k)) :
    MapsTo (symMap σ).symm (torus a') (torus a) :=
  fun _ hx => mapsTo_symMap (σ := σ.symm) (eq_symm_image ha) hx

variable (σ) in
/-- The biholomorphism of the symmetric products, of class one. -/
noncomputable def symMapOne :
    SymmetricProductSpace S d ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d :=
  ⟨(symMap σ).toEquiv, (symMap σ).contMDiff.of_le le_top, (symMap σ).symm.contMDiff.of_le le_top⟩

/-- The image of a disc has the same Maslov index. -/
theorem hasMaslovIndex_symMap (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    {x y : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasMaslovIndex SymmetricProductSpace.mk a b x y u μ) :
    HasMaslovIndex SymmetricProductSpace.mk a' b' (symMap σ x) (symMap σ y)
      (((symMap (d := d) σ).toHomeomorph :
        C(SymmetricProductSpace S d, SymmetricProductSpace S' d)).comp u) μ := by
  refine hasMaslovIndex_of_surface σ (fun p π => mk_comp_perm p π)
    (fun p => (SymmetricProductSpace.contMDiff_mk p).mdifferentiableAt one_ne_zero) π ρ ha hb ?_
  have h1 := MaslovTransport.hasMaslovIndex_comp (symMapOne σ) h
  have e : (fun p : Fin d → S => SymmetricProductSpace.mk fun k => σ (p k)) =
      symMapOne σ ∘ (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) :=
    funext fun p => (symMap_mk σ p).symm
  rw [e]
  exact h1

/-- The image of a disc has the multiplicities of the disc. -/
theorem hasMultiplicity_symMap {p : S}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : ℤ}
    (h : HasMultiplicity SymmetricProductSpace.mk p u n) :
    HasMultiplicity SymmetricProductSpace.mk (σ p)
      (((symMap (d := d) σ).toHomeomorph :
        C(SymmetricProductSpace S d, SymmetricProductSpace S' d)).comp u) n :=
  hasMultiplicity_of_surface σ ((ComplexTransport.hasMultiplicity_comp_iff
    (symMap (d := d) σ).injective (fun q => symMap_mk σ q) p u n).2 h)

/-- A disc and its image have the same multiplicities. -/
theorem hasMultiplicity_symMap_iff (p : S)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (n : ℤ) :
    HasMultiplicity SymmetricProductSpace.mk (σ p)
        (((symMap (d := d) σ).toHomeomorph :
          C(SymmetricProductSpace S d, SymmetricProductSpace S' d)).comp u) n ↔
      HasMultiplicity SymmetricProductSpace.mk p u n := by
  refine ⟨fun h => ?_, hasMultiplicity_symMap⟩
  have h2 := hasMultiplicity_symMap (σ := σ.symm) h
  rw [σ.symm_apply_apply] at h2
  exact (congrArg (HasMultiplicity SymmetricProductSpace.mk p · n)
    (ContinuousMap.ext fun z => (symMap (d := d) σ).symm_apply_apply (u z))).mp h2

/-- The bijection of the classes of discs from `x` to `y` with those from their images. -/
noncomputable def classMap (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
    (x y : SymmetricProductSpace S d) :
    WhitneyClass (torus a) (torus b) x y ≃
      WhitneyClass (torus a') (torus b') (symMap σ x) (symMap σ y) :=
  PlaneModel.whitneyClassEquiv (symMap σ).toHomeomorph (mapsTo_symMap ha) (mapsTo_symMap hb)
    (mapsTo_symMap_symm ha) (mapsTo_symMap_symm hb) rfl rfl

variable (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))

/-- Corresponding classes have the same Maslov indices. -/
theorem isMaslovIndex_classMap_iff {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) :
    IsMaslovIndex a' b' (classMap ha hb x y φ) μ ↔ IsMaslovIndex a b φ μ := by
  constructor
  · rintro ⟨v, hv, hvu, hμ⟩
    have hμ' := hasMaslovIndex_symMap (σ := σ.symm) (eq_symm_image ha) (eq_symm_image hb) hμ
    rw [← symMap_symm_apply, ← symMap_symm_apply, Diffeomorph.symm_apply_apply,
      Diffeomorph.symm_apply_apply] at hμ'
    exact ⟨_, MaslovTransport.isWhitneyDisk_comp _ (mapsTo_symMap_symm ha)
      (mapsTo_symMap_symm hb) ((symMap σ).symm_apply_apply x) ((symMap σ).symm_apply_apply y) hv,
      (congrArg (classMap ha hb x y).symm hvu).trans ((classMap ha hb x y).symm_apply_apply φ),
      hμ'⟩
  · rintro ⟨u, hu, huφ, hμ⟩
    exact ⟨_, _, congrArg (classMap ha hb x y) huφ, hasMaslovIndex_symMap ha hb hμ⟩

/-- Corresponding classes have the same multiplicities at corresponding points. -/
theorem isClassMultiplicity_classMap_iff {x y : SymmetricProductSpace S d} (p : S)
    (φ : WhitneyClass (torus a) (torus b) x y) (n : ℤ) :
    IsClassMultiplicity a' b' (σ p) (classMap ha hb x y φ) n ↔
      IsClassMultiplicity a b p φ n :=
  PlaneModel.hasClassMultiplicity_whitneyClassEquiv_iff
    (ModuliTransport.realDiffeomorph (symMap σ)) (mapsTo_symMap ha) (mapsTo_symMap hb)
    (mapsTo_symMap_symm ha) (mapsTo_symMap_symm hb) rfl rfl
    (hasMultiplicity_symMap_iff p) φ n

/-- The bijection of the generators. -/
noncomputable def generatorMap :
    ↥(torus a ∩ torus b) ≃ ↥(torus a' ∩ torus b') :=
  (symMap σ).toEquiv.subtypeEquiv fun x =>
    ⟨fun h => ⟨mapsTo_symMap ha h.1, mapsTo_symMap hb h.2⟩, fun h =>
      ⟨(symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm ha h.1,
        (symMap σ).symm_apply_apply x ▸ mapsTo_symMap_symm hb h.2⟩⟩

/-- A generator goes to its image. -/
@[simp]
theorem coe_generatorMap (x : ↥(torus a ∩ torus b)) :
    (generatorMap ha hb x : SymmetricProductSpace S' d) = symMap σ x :=
  rfl

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- Corresponding classes have equally many unparametrised discs. -/
theorem matchesDisks_classMap
    (hJ : ModuliTransport.Intertwines (ModuliTransport.realDiffeomorph (symMap σ)) J J') :
    ComplexTransport.MatchesDisks (g := generatorMap ha hb)
      (fun x y => classMap ha hb x y) J J' :=
  fun _ _ φ => ⟨fun μ => isMaslovIndex_classMap_iff ha hb φ μ,
    PlaneModel.ncard_unparametrizedModuli_whitneyClassEquiv
      (ModuliTransport.realDiffeomorph (symMap σ)) (mapsTo_symMap ha) (mapsTo_symMap hb)
      (mapsTo_symMap_symm ha) (mapsTo_symMap_symm hb) hJ rfl rfl φ⟩

/-- **The hat differentials are conjugate.**  Only the set of all basepoints matters. -/
theorem hatFloerDifferential_conj
    (hJ : ModuliTransport.Intertwines (ModuliTransport.realDiffeomorph (symMap σ)) J J')
    {l l' : ℕ} {w z : Fin l → S} {w' z' : Fin l' → S'}
    (hwz : σ '' (range w ∪ range z) = range w' ∪ range z')
    (v : ↥(torus a ∩ torus b) →₀ ZMod 2) :
    hatFloerDifferential SymmetricProductSpace.mk a' b' w' z' J'
        (Finsupp.domLCongr (R := ZMod 2) (generatorMap ha hb) v) =
      Finsupp.domLCongr (R := ZMod 2) (generatorMap ha hb)
        (hatFloerDifferential SymmetricProductSpace.mk a b w z J v) := by
  unfold hatFloerDifferential
  refine ComplexTransport.linearCombination_domLCongr (generatorMap ha hb) (fun x y => ?_) v
  refine ComplexTransport.diskCount_eq_of_matchesDisks (matchesDisks_classMap ha hb hJ) x y
    fun φ => and_congr
      (forall_congr' fun μ => imp_congr (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ?_
  have hp : ∀ p, (∀ n, IsClassMultiplicity a' b' (σ p) (classMap ha hb x y φ) n ↔ n = 0) ↔
      ∀ n, IsClassMultiplicity a b p φ n ↔ n = 0 := fun p => forall_congr' fun n =>
    iff_congr (isClassMultiplicity_classMap_iff ha hb p φ n) Iff.rfl
  have h1 : (∀ p ∈ range w' ∪ range z',
      ∀ n, IsClassMultiplicity a' b' p (classMap ha hb x y φ) n ↔ n = 0) ↔
      ∀ p ∈ range w ∪ range z, ∀ n, IsClassMultiplicity a b p φ n ↔ n = 0 := by
    rw [← hwz, forall_mem_image]
    exact forall₂_congr fun p _ => hp p
  simp only [mem_union, or_imp, forall_and, forall_mem_range] at h1 ⊢
  exact h1

include ha hb in
/-- **The hat homologies are isomorphic.** -/
theorem nonempty_hatFloerHomology_equiv
    (hJ : ModuliTransport.Intertwines (ModuliTransport.realDiffeomorph (symMap σ)) J J')
    {l l' : ℕ} {w : Fin l → S} {w' : Fin l' → S'} (hw : σ '' range w = range w') :
    Nonempty (hatFloerHomology a b w J ≃ₗ[ZMod 2] hatFloerHomology a' b' w' J') := by
  refine ComplexTransport.nonempty_differentialHomology_equiv
    (Finsupp.domLCongr (generatorMap ha hb)) fun v => ?_
  refine ComplexTransport.linearCombination_domLCongr (generatorMap ha hb) (fun x y => ?_) v
  refine ComplexTransport.diskCount_eq_of_matchesDisks (matchesDisks_classMap ha hb hJ) x y
    fun φ => and_congr
      (forall_congr' fun μ => imp_congr (isMaslovIndex_classMap_iff ha hb φ μ) Iff.rfl) ?_
  rw [← hw, forall_mem_image]
  exact forall₂_congr fun p _ => forall_congr' fun n =>
    iff_congr (isClassMultiplicity_classMap_iff ha hb p φ n) Iff.rfl

end FloerAnalysis.Transport
