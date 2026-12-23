import Canon.AlgebraicTopology.Spectrum.Thom.Units.Setting
import Canon.AlgebraicTopology.Spectrum.Thom.Units.Sanity
import Canon.Models.ThomUnitsShadow
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra

namespace CoordinateFree

open OnePoint

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

namespace UnitsSetting

variable {𝒜 : Type w} [Category.{w'} 𝒜] [ModelCategory 𝒜] (𝒮 : UnitsSetting.{u, v} A 𝒜)

/-- The fibre leg `gl₁R → Ω bgl₁R → p → b` of `Mf` is the constant map: the square (1.8) commutes
for the setting's structure map. -/
theorem toLoops_loopsToFiber_fiberι {b : Spectrum.{u, v} A} (f : b ⟶ 𝒮.bgl1.spectrum) :
    𝒮.toLoops ≫ Prespectrum.loopsToFiber f.hom ≫ Prespectrum.fiberι f.hom =
      Prespectrum.constHom _ _ := by
  rw [Prespectrum.loopsToFiber_comp_fiberι]
  apply Prespectrum.Hom.ext
  funext V
  ext x
  rfl

/-- The fibre leg `gl₁R → p` of `Mf` is the suspension-adjoint structure map
`gl₁R → Ω bgl₁R = F(S¹, gl₁R ∧ S¹)`, `x ↦ η(x, −)`, followed by `Ω bgl₁R → p`, `δ ↦ (∗, δ ∘ e)`
(a bijection at every level when `b` is trivial, `Prespectrum.bijective_loopToFiber`). -/
theorem toLoops_loopsToFiber {b : Spectrum.{u, v} A} (f : b ⟶ 𝒮.bgl1.spectrum) :
    𝒮.toLoops ≫ Prespectrum.loopsToFiber f.hom =
      𝒮.bgl1.toLoop ≫ Prespectrum.loopToFiber f.hom := by
  apply Prespectrum.Hom.ext
  funext V
  ext x
  rfl

/-- The square of a fibre Thom spectrum `Mf`, with its left leg written as the
suspension-adjoint `gl₁R → Ω bgl₁R` followed by `Ω bgl₁R → p`. -/
theorem ThomSpectrumOfFiber.comm_toLoop {b : Spectrum.{u, v} A} {f : b ⟶ 𝒮.bgl1.spectrum}
    (M : 𝒮.ThomSpectrumOfFiber f) :
    𝒮.sigmaInfty.map (𝒮.bgl1.toLoop ≫ Prespectrum.loopToFiber f.hom) ≫ M.fromSigma =
      𝒮.counit ≫ initial.to M.obj := by
  rw [← toLoops_loopsToFiber]
  exact M.comm

/-- If `R ∧ Σ^∞_+Ω^∞ι` is a weak equivalence, the unit `R → M` of a Thom spectrum along `ι` is
one. -/
theorem ThomSpectrum.weakEquivalence_unit {P : Prespectrum.{u, v} A}
    {ι : (𝒮.gl1.obj (⊥_ 𝒜)).obj ⟶ P} (M : 𝒮.ThomSpectrum ι)
    (hι : weakEquivalences 𝒜 (𝒮.sigmaInfty.map ι)) : weakEquivalences 𝒜 (initial.to M.obj) := by
  obtain ⟨X', Y', Z', f', g', x, y, z, hf, hg, -, hcf, -, hx, hy, hz, hw⟩ := M.isHomotopyPushout
  have hf' : weakEquivalences 𝒜 f' := by
    refine (weakEquivalences 𝒜).of_postcomp f' y hy ?_
    rw [hf]
    exact (weakEquivalences 𝒜).comp_mem _ _ hx hι
  have hinr : weakEquivalences 𝒜 (pushout.inr f' g') :=
    ((trivialCofibrations 𝒜).of_isPushout (IsPushout.of_hasPushout f' g').flip ⟨hcf, hf'⟩).2
  have hc : weakEquivalences 𝒜 (z ≫ initial.to M.obj) := by
    have := (weakEquivalences 𝒜).comp_mem _ _ hinr hw
    rwa [pushout.inr_desc] at this
  exact (weakEquivalences 𝒜).of_precomp z _ hz hc

/-- A Thom spectrum along `ι` stays one after a weak equivalence `M → N`. -/
theorem ThomSpectrum.exists_of_weakEquivalence {P : Prespectrum.{u, v} A}
    {ι : (𝒮.gl1.obj (⊥_ 𝒜)).obj ⟶ P} (M : 𝒮.ThomSpectrum ι) {N : 𝒜} (e : M.obj ⟶ N)
    (he : weakEquivalences 𝒜 e) : ∃ M' : 𝒮.ThomSpectrum ι, M'.obj = N := by
  have comm : 𝒮.sigmaInfty.map ι ≫ (M.fromSigma ≫ e) =
      𝒮.counit ≫ initial.to N := by
    rw [← Category.assoc, M.comm, Category.assoc, initial.to_comp]
  obtain ⟨X', Y', Z', f', g', x, y, z, hf, hg, h₁, h₂, h₃, hx, hy, hz, hw⟩ := M.isHomotopyPushout
  refine ⟨⟨N, M.fromSigma ≫ e, comm, X', Y', Z', f', g', x, y, z, hf, hg, h₁, h₂, h₃, hx, hy, hz,
    ?_⟩, rfl⟩
  have := (weakEquivalences 𝒜).comp_mem _ _ hw he
  convert this using 1
  apply pushout.hom_ext
  · rw [pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc]
  · rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, initial.to_comp]

/-- When every level of `g` is a point, `R ∧ Σ^∞_+Ω^∞` of the inclusion `gl₁R → Cj` into the
mapping cone of `j : g → gl₁R` is an isomorphism. -/
theorem isIso_sigmaInfty_inl {g : Spectrum.{u, v} A} [∀ V, Subsingleton (g.obj.space V)]
    {j : g ⟶ 𝒮.gl1.obj (⊥_ 𝒜)} (Cj : Spectrum.MappingCone j) :
    IsIso (𝒮.sigmaInfty.map Cj.inl.hom) :=
  have := Spectrum.MappingCone.isIso_inl Cj
  inferInstanceAs (IsIso (𝒮.sigmaInfty.map ((ObjectProperty.ι _).map Cj.inl)))

/-- Test (`b = 0`, so `g = Σ⁻¹b` is trivial): `R → Mζ` is a weak equivalence, `Mζ ≃ R`
(`Mζ ≃ S` over the sphere). -/
theorem ThomSpectrumOfCofiber.weakEquivalence_unit {g : Spectrum.{u, v} A}
    [∀ V, Subsingleton (g.obj.space V)] {j : g ⟶ 𝒮.gl1.obj (⊥_ 𝒜)}
    {Cj : Spectrum.MappingCone j} (M : 𝒮.ThomSpectrumOfCofiber Cj) :
    weakEquivalences 𝒜 (initial.to M.obj) :=
  have := 𝒮.isIso_sigmaInfty_inl Cj
  ThomSpectrum.weakEquivalence_unit 𝒮 M ((weakEquivalences 𝒜).of_isIso _)

/-- Converse (`g` trivial): every `N` with `R → N` a weak equivalence is the vertex of a cofibre
Thom spectrum `Mζ`. -/
theorem ThomSpectrumOfCofiber.exists_of_weakEquivalence_unit {g : Spectrum.{u, v} A}
    [∀ V, Subsingleton (g.obj.space V)] {j : g ⟶ 𝒮.gl1.obj (⊥_ 𝒜)}
    (Cj : Spectrum.MappingCone j) {N : 𝒜} (hN : weakEquivalences 𝒜 (initial.to N)) :
    ∃ M : 𝒮.ThomSpectrumOfCofiber Cj, M.obj = N := by
  have := 𝒮.isIso_sigmaInfty_inl Cj
  let ε := 𝒮.counit
  let c := MorphismProperty.factorizationData (cofibrations 𝒜) (trivialFibrations 𝒜)
    (initial.to (𝒮.sigmaInfty.obj (𝒮.gl1.obj (⊥_ 𝒜)).obj))
  let d := MorphismProperty.factorizationData (cofibrations 𝒜) (trivialFibrations 𝒜) (c.p ≫ ε)
  have hc : cofibrations 𝒜 (initial.to c.Z) := by
    rw [initial.hom_ext (initial.to c.Z) c.i]
    exact c.hi
  have hy : weakEquivalences 𝒜 (c.p ≫ 𝒮.sigmaInfty.map Cj.inl.hom) :=
    (weakEquivalences 𝒜).comp_mem _ _ c.hp.2 ((weakEquivalences 𝒜).of_isIso _)
  refine ⟨⟨N, inv (𝒮.sigmaInfty.map Cj.inl.hom) ≫ ε ≫ initial.to N,
    IsIso.hom_inv_id_assoc _ _, c.Z, c.Z, d.Z, 𝟙 _, d.i, c.p,
    c.p ≫ 𝒮.sigmaInfty.map Cj.inl.hom, d.p, Category.id_comp _, d.fac, hc,
    (cofibrations 𝒜).id_mem _, d.hi, c.hp.2, hy, d.hp.2, ?_⟩, rfl⟩
  refine (weakEquivalences 𝒜).of_precomp (pushout.inr _ _) _
    ((weakEquivalences 𝒜).of_isIso _) ?_
  rw [pushout.inr_desc]
  exact (weakEquivalences 𝒜).comp_mem _ _ d.hp.2 hN

/-- The cofibre Thom spectrum `Mζ` is homotopy invariant in its vertex. -/
theorem ThomSpectrumOfCofiber.exists_of_weakEquivalence {g : Spectrum.{u, v} A}
    {j : g ⟶ 𝒮.gl1.obj (⊥_ 𝒜)} {Cj : Spectrum.MappingCone j} (M : 𝒮.ThomSpectrumOfCofiber Cj)
    {N : 𝒜} (e : M.obj ⟶ N) (he : weakEquivalences 𝒜 e) :
    ∃ M' : 𝒮.ThomSpectrumOfCofiber Cj, M'.obj = N :=
  ThomSpectrum.exists_of_weakEquivalence 𝒮 M e he

end UnitsSetting

namespace UnitsSetting

section RingShadow

open scoped ThomUnitsShadow

/-- A discrete toy of the setting, over the ring `R = ℤ`. `𝒜` is the category of commutative rings
with the trivial model structure (weak equivalences the isomorphisms), so `⊥_ 𝒜 ≅ ℤ`. Spectra are
over the indexing set `{0}`, where a spectrum is a based space: `gl₁R` is the discrete space of units
`Rˣ`, and `bgl₁R` is the suspension of that space, which for `R = ℤ` is a circle and not a delooping
of the units. In place of `R ∧ Σ^∞_+Ω^∞P` stands the free commutative ring `ℤ[P_0]` on the points of
`P`; the map `ℤ[Rˣ] → R` sends the generator of `u` to `u`. No adjunction `sigmaInfty ⊣ gl1` holds
here. -/
noncomputable def ringShadow :
    UnitsSetting.{0, 0} ComplementaryLemmas.zeroIndexing CommRingCat.{0} where
  sigmaInfty := ThomUnitsShadow.sigmaInfty
  gl1 := ThomUnitsShadow.gl1
  counit := ThomUnitsShadow.counit
  bgl1 := ThomUnitsShadow.smashOfPointed (ThomUnitsShadow.UnitsSpace.one _) (∞ : Sphere 1)
    ComplementaryLemmas.zeroIndexing

/-- Identification: the level of `gl₁R` of the shadow setting is the group of units `Rˣ`. -/
theorem ringShadow_gl1_space (R : CommRingCat.{0}) :
    (ringShadow.gl1.obj R).obj.space ComplementaryLemmas.zeroLevel = ThomUnitsShadow.UnitsSpace R :=
  rfl

/-- In the toy setting the homotopy group of `gl₁R` in degree `0` is the set of units of `R`. -/
theorem nonempty_homotopyGroup_ringShadow_gl1_equiv (R : CommRingCat.{0})
    (h : 0 ≤ (0 : ℤ) + Module.finrank ℝ ComplementaryLemmas.zeroLevel.1) :
    Nonempty ((ringShadow.gl1.obj R).homotopyGroup 0 ComplementaryLemmas.zeroLevel h ≃ (R : Type)ˣ) :=
  ThomUnitsShadow.nonempty_homotopyGroup_gl1_equiv R h

/-- Identification: the counit of the shadow setting sends the generator of a unit `u` of `R`
to `u`. -/
theorem ringShadow_counit_X (u : ThomUnitsShadow.UnitsSpace (⊥_ CommRingCat.{0})) :
    ringShadow.counit.hom (MvPolynomial.X u) = Units.val (α := ⊥_ CommRingCat.{0}) u :=
  ThomUnitsShadow.counit_X u

/-- Separation from `gl₁` constant only (a setting with this `gl₁` and `sigmaInfty` constant at
`R` passes it too; the separation that counts is `ringShadowThom_not_weakEquivalence_unit`):
the level of `gl₁R` has the two distinct points `1` and `-1`. -/
theorem ringShadow_gl1_nontrivial :
    ∃ x y : (ringShadow.gl1.obj (⊥_ CommRingCat.{0})).obj.space ComplementaryLemmas.zeroLevel, x ≠ y :=
  ⟨_, _, ThomUnitsShadow.oneU_ne_negOneU⟩

/-- Separation that reads the counit (a setting with this `gl₁` and the counit sending every
generator to `1` fails it): the counit sends the generators of `1` and `-1` to distinct elements
of `R`. -/
theorem ringShadow_counit_X_one_ne_neg_one :
    ringShadow.counit.hom (MvPolynomial.X ThomUnitsShadow.oneU) ≠
      ringShadow.counit.hom (MvPolynomial.X ThomUnitsShadow.negOneU) :=
  ThomUnitsShadow.counit_X_oneU_ne_negOneU

/-- The Thom spectrum of the shadow setting along the collapse `gl₁ℤ → ∗` (a one-point `P`; not a
`ThomSpectrumOfFiber`: the model's fibre of `id` of `bgl₁R` is a path space, and `sigmaInfty`
counts its points; no fibre Thom spectrum of the setting is built): the chosen pushout `M` of
`ℤ[t] ← ℤ[X₁, X₋₁] → ℤ` (`X_{±1} ↦ t`, `X_{±1} ↦ ±1`); weak equivalences are isomorphisms, so
the homotopy pushout is the pushout. Here `ℤ[−]` is the free commutative ring on a set, not the
group ring.
The definition follows Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, §1.3,
equation (1.9), p. 6: the Thom spectrum is given by a homotopy pushout, and the fields below
supply its vertex, the map from `sigmaInfty`, the commuting square and the homotopy-pushout
property. The nearest example in the source is the discrete case of §1.3, p. 5 (there
`P ≅ G × X`, `Mf ≅ R[X]`; not this term). -/
noncomputable def ringShadowThom : ringShadow.ThomSpectrum ThomUnitsShadow.collapse where
  obj := ThomUnitsShadow.thomObj
  fromSigma := ThomUnitsShadow.thomFromSigma
  comm := ThomUnitsShadow.thom_comm
  isHomotopyPushout := ThomUnitsShadow.thom_isHomotopyPushout

/-- Identification (the construction restated: Mathlib's `IsPushout.of_hasPushout` once
`thomObj` is unfolded; true of any span): the square of `ringShadowThom` is a pushout of
commutative rings. Nothing derived is checked. -/
theorem ringShadowThom_isPushout :
    IsPushout (ringShadow.sigmaInfty.map ThomUnitsShadow.collapse) ringShadow.counit
      ringShadowThom.fromSigma (initial.to ringShadowThom.obj) :=
  ThomUnitsShadow.thom_isPushout

/-- The vertex of `ringShadowThom` is a nonzero ring with `2 = 0`; `1 ≠ 0` uses the pushout
property, `2 = 0` only `comm`. -/
theorem ringShadowThom_two_eq_zero :
    (2 : ringShadowThom.obj) = 0 ∧ (1 : ringShadowThom.obj) ≠ 0 :=
  ⟨ThomUnitsShadow.two_eq_zero_thomObj, ThomUnitsShadow.one_ne_zero_thomObj⟩

/-- The vertex of `ringShadowThom` is `ℤ/2` (after the discrete formula of ABGHR p. 5). -/
theorem ringShadowThom_obj_iso : Nonempty (ringShadowThom.obj ≅ CommRingCat.of (ZMod 2)) :=
  ⟨ThomUnitsShadow.thomObjIsoZModTwo⟩

/-- Every Thom spectrum of the shadow setting along the collapse has `2 = 0` (from `comm`) and
`1 ≠ 0` (from `isHomotopyPushout`) in its vertex. -/
theorem ringShadow_thomSpectrum_two_eq_zero
    (M : ringShadow.ThomSpectrum ThomUnitsShadow.collapse) :
    (2 : M.obj) = 0 ∧ (1 : M.obj) ≠ 0 :=
  ⟨ThomUnitsShadow.two_eq_zero_of_comm M.comm,
    ThomUnitsShadow.one_ne_zero_of_isHomotopyPushout M.isHomotopyPushout⟩

/-- The clause `isHomotopyPushout` bites: some commuting square on the collapse's span is not a
homotopy pushout (witness: zero ring). -/
theorem ringShadow_exists_not_isHomotopyPushout :
    ∃ (N : CommRingCat.{0}) (g : ringShadow.sigmaInfty.obj ThomUnitsShadow.pointPre ⟶ N)
      (h : ringShadow.sigmaInfty.map ThomUnitsShadow.collapse ≫ g =
        ringShadow.counit ≫ initial.to N), ¬ IsHomotopyPushout h :=
  ⟨_, _, _, ThomUnitsShadow.not_isHomotopyPushout_toZeroRing⟩

/-- Separation from the degenerate Thom spectrum `M ≃ R` (the only kind the trivial setting
admits): the unit `R → M` of `ringShadowThom` is not a weak equivalence. -/
theorem ringShadowThom_not_weakEquivalence_unit :
    ¬ weakEquivalences CommRingCat.{0} (initial.to ringShadowThom.obj) :=
  ThomUnitsShadow.not_weakEquivalence_initial_to_thomObj

/-- By `ThomSpectrum.weakEquivalence_unit`, the left leg `R ∧ Σ^∞_+Ω^∞(gl₁ℤ → ∗)` of
`ringShadowThom` is not a weak equivalence. -/
theorem ringShadowThom_not_weakEquivalence_sigmaInfty :
    ¬ weakEquivalences CommRingCat.{0} (ringShadow.sigmaInfty.map ThomUnitsShadow.collapse) :=
  fun h => ringShadowThom_not_weakEquivalence_unit
    (ThomSpectrum.weakEquivalence_unit ringShadow ringShadowThom h)

end RingShadow

end UnitsSetting

end CoordinateFree
