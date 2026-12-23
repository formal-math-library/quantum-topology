import Canon.AlgebraicTopology.Spectrum.Thom.Units

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra

namespace CoordinateFree

open OnePoint

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Auxiliary: the untied data of ABGHR's setting of Thom spectra over an `E∞` ring spectrum `R`:
a model category `𝒜` (standing for `E∞` `R`-algebras, `R = ⊥_ 𝒜`), functors
`sigmaInfty : PA → 𝒜` and `gl1 : 𝒜 → SA` (standing for `R ∧ Σ^∞_+Ω^∞` and `gl₁`), a morphism
`counit : sigmaInfty(gl₁R) → R` (standing for `ε`), and the suspension
`bgl₁R = Σ gl₁R = gl₁R ∧ S¹` (`Spectrum.SuspensionObject`, with its unit `η : gl₁R ∧ S¹ → bgl₁R`).
Nothing here ties `counit` to an adjunction: `AdjointUnitsSetting` adds the adjunction (1.7) on
homotopy categories and ties `counit` to its counit at `R`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.9), p. 6
(auxiliary; the printed notion is AdjointUnitsSetting).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23)
(auxiliary; the printed notion is AdjointUnitsSetting).
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum-2. -/
structure UnitsSetting (A : IndexingSet U) (𝒜 : Type w) [Category.{w'} 𝒜] [ModelCategory 𝒜] where
  /-- `R ∧ Σ^∞_+Ω^∞(−)`. -/
  sigmaInfty : Prespectrum.{u, v} A ⥤ 𝒜
  /-- `gl₁ = gl₁ ∘ U`, the units of the underlying `E∞` ring spectrum. -/
  gl1 : 𝒜 ⥤ Spectrum.{u, v} A
  /-- `ε : R ∧ Σ^∞_+Ω^∞gl₁R → R`, standing for a point-set representative of the counit at `R` of
  the adjunction `Σ^∞_+Ω^∞ ⊣ gl₁` of homotopy categories (ABGHR Theorem 5.2); untied here
  (`AdjointUnitsSetting.counit_eq` ties it). -/
  counit : sigmaInfty.obj (gl1.obj (⊥_ 𝒜)).obj ⟶ ⊥_ 𝒜
  /-- `bgl₁R = Σ gl₁R = gl₁R ∧ S¹`. -/
  bgl1 : Spectrum.SuspensionObject (gl1.obj (⊥_ 𝒜))

namespace UnitsSetting

variable {A : IndexingSet U} {𝒜 : Type w} [Category.{w'} 𝒜] [ModelCategory 𝒜]
  (𝒮 : UnitsSetting.{u, v} A 𝒜)

/-- The structure map `gl₁R → Ω bgl₁R` of `bgl₁R = Σ gl₁R`, adjoint to the unit
`η : gl₁R ∧ S¹ → bgl₁R`: `x ↦ (t ↦ η(x, e t))`, `e : I → S¹` the quotient by `∂I`, paired with the
identity of `gl₁R` as a map into the fibre `gl₁R × Ω bgl₁R` of the constant map `gl₁R → bgl₁R`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.8), p. 6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23).
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum-2. -/
noncomputable def toLoops : (𝒮.gl1.obj (⊥_ 𝒜)).obj ⟶
    Prespectrum.fiber (Prespectrum.constHom (𝒮.gl1.obj (⊥_ 𝒜)).obj 𝒮.bgl1.spectrum.obj) where
  map V := ⟨fun x => ⟨(x, ((𝒮.bgl1.unit.map V).curry x).comp Sphere.intervalQuotient),
      by
        simp only [Sphere.intervalQuotient, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Set.Icc.coe_zero, mul_zero, Circle.exp_zero, one_mul, Homeomorph.symm_apply_apply,
          ContinuousMap.curry_apply]
        exact 𝒮.bgl1.unit.map_base_right V x,
      by
        simp only [Sphere.intervalQuotient, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Set.Icc.coe_one, mul_one, Circle.exp_two_pi, one_mul, Homeomorph.symm_apply_apply,
          ContinuousMap.curry_apply]
        exact 𝒮.bgl1.unit.map_base_right V x⟩,
    (continuous_id.prodMk ((ContinuousMap.continuous_precomp _).comp
      (𝒮.bgl1.unit.map V).curry.continuous)).subtype_mk _⟩
  map_base V := Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun _ => 𝒮.bgl1.unit.map_base_left V _))
  map_structureMap V W h p := Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun _ => 𝒮.bgl1.unit.map_structureMap V W h p _))

/-- The Thom spectrum along `ι : gl₁R → P`: an `E∞` `R`-algebra `M` with a map
`R ∧ Σ^∞_+Ω^∞P → M` making `R ∧ Σ^∞_+Ω^∞P ← R ∧ Σ^∞_+Ω^∞gl₁R → R` (right leg the counit `ε`)
into a homotopy pushout square with vertex `M`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.9), p. 6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.2 (p. 22).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23).
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum, ht-def-thom-spectrum-2. -/
structure ThomSpectrum {P : Prespectrum.{u, v} A} (ι : (𝒮.gl1.obj (⊥_ 𝒜)).obj ⟶ P) where
  /-- The `E∞` `R`-algebra `M`. -/
  obj : 𝒜
  /-- `R ∧ Σ^∞_+Ω^∞P → M`. -/
  fromSigma : 𝒮.sigmaInfty.obj P ⟶ obj
  /-- The square commutes: `M` receives `R` by the unit `R → M`. -/
  comm : 𝒮.sigmaInfty.map ι ≫ fromSigma = 𝒮.counit ≫ initial.to obj
  /-- The square is a homotopy pushout. -/
  isHomotopyPushout : IsHomotopyPushout comm

/-- The `E∞` `R`-algebra Thom spectrum `Mf` of `f : b → bgl₁R`: the homotopy pushout in `E∞`
`R`-algebras of `R ∧ Σ^∞_+Ω^∞p ← R ∧ Σ^∞_+Ω^∞gl₁R → R`, `p` the fibre of `f` and
`gl₁R → Ω bgl₁R → p` the map of (1.8), the right leg the setting's counit `ε`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.9), p. 6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23).
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum-2. -/
abbrev ThomSpectrumOfFiber {b : Spectrum.{u, v} A} (f : b ⟶ 𝒮.bgl1.spectrum) : Type _ :=
  𝒮.ThomSpectrum (𝒮.toLoops ≫ Prespectrum.loopsToFiber f.hom)

/-- The Thom spectrum `Mζ` of `j = Σ⁻¹ζ : g → gl₁R` (over the sphere when `𝒜` is the category of
`E∞` ring spectra, `R = S`): the homotopy pushout of
`Σ^∞_+Ω^∞Cj ← Σ^∞_+Ω^∞gl₁S → S`, `Cj` the cofibre of `j`, the right leg the counit `ε`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.2 (p. 22).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of the spectrum of
topological modular forms, Definition 2.6 (p. 5).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of the spectrum of
topological modular forms, Definition 2.6 (p. 5).
Catalogue: ht-def-thom-spectrum. -/
abbrev ThomSpectrumOfCofiber {g : Spectrum.{u, v} A} {j : g ⟶ 𝒮.gl1.obj (⊥_ 𝒜)}
    (Cj : Spectrum.MappingCone j) : Type _ :=
  𝒮.ThomSpectrum Cj.inl.hom

end UnitsSetting

end CoordinateFree
