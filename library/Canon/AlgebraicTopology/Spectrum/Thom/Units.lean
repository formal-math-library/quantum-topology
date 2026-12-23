import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Sphere

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- The *space of units* `GL₁R ⊆ Ω^∞R` of an `E∞` ring spectrum `R`, `A = Ω^∞R` its `E∞` ring
space: the points `x` whose component `[x] ∈ π₀R` has a two-sided inverse for the product of `π₀R`
(`[x]·[y] = [y]·[x] = [1]`), i.e. the pullback of `(π₀R)^× ⊆ π₀R` along `Ω^∞R → π₀R`.
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of the spectrum of
topological modular forms, Definition 2.1 (p. 4).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 2.1 (p. 8).
See more: Ando–Hopkins–Rezk, Multiplicative orientations of KO-theory and of the spectrum of
topological modular forms, Definition 2.1 (p. 4).
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §6.4, unnumbered (p. 304).
Catalogue: ht-def-space-of-units-of-a-ring-spectrum. -/
def spaceOfUnits : Set A.carrier :=
  {x | ∃ y, A.pi0Mul (.mk x) y = A.pi0One ∧ A.pi0Mul y (.mk x) = A.pi0One}

end EInfinityRingSpace

/-- The *homotopy automorphisms* `Aut(M) = GL₁ End(M)` of a monoid `E = End(M)` with a topology in
which multiplication is separately continuous (`End(M) = Map_{R-mod}(M, M)` under composition,
which is continuous in each variable for the compact-open topology): the elements `f` with some
`g` such that `fg` and `gf` lie in the path component of `1`, i.e. the pullback of
`(π₀E)^× ⊆ π₀E` along `E → π₀E`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 2.2 (p. 9).
Catalogue: ht-def-homotopy-automorphisms-of-a-ring-spectrum. -/
def Submonoid.homotopyAutomorphisms (E : Type*) [Monoid E] [TopologicalSpace E]
    [SeparatelyContinuousMul E] : Submonoid E where
  carrier := {f | ∃ g, Joined (f * g) 1 ∧ Joined (g * f) 1}
  mul_mem' := by
    rintro f f' ⟨g, hfg, hgf⟩ ⟨g', hfg', hgf'⟩
    refine ⟨g' * g, ?_, ?_⟩
    · have h := hfg'.map ((continuous_mul_const g).comp (continuous_const_mul f))
      simp only [Function.comp_apply, mul_one] at h
      simp only [mul_assoc] at h ⊢
      exact h.trans hfg
    · have h := hgf.map ((continuous_mul_const f').comp (continuous_const_mul g'))
      simp only [Function.comp_apply, mul_one] at h
      simp only [mul_assoc] at h ⊢
      exact h.trans hgf'
  one_mem' := ⟨1, by rw [one_mul], by rw [one_mul]⟩

namespace HomotopicalAlgebra

variable {𝒞 : Type w} [Category.{w'} 𝒞] [ModelCategory 𝒞]

/-- A commuting square `f ≫ i = g ≫ j` (`f : X → Y`, `g : X → Z`) in a model category is a
*homotopy pushout* if, for a cofibrant replacement `Y' ← X' → Z'` of the span (`X'` cofibrant, both
legs cofibrations, weak equivalences `X' → X`, `Y' → Y`, `Z' → Z` commuting with the legs), the map
`Y' ⊔_{X'} Z' → W` induced by `i` and `j` is a weak equivalence.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.9), p. 6.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.2 (p. 22).
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, Definition 4.7 (p. 23).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.3.22.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
3.5.14(i), 3.6.1(i); Example 3.6.2(iii); Spitzweck, Operads, algebras and modules in general model
categories, arXiv:math/0101102.
Catalogue: ht-def-homotopy-pushout-square-2, ht-def-thom-spectrum-e-case, ht-def-thom-spectrum,
ht-def-thom-spectrum-2. -/
def IsHomotopyPushout {X Y Z W : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z} {i : Y ⟶ W} {j : Z ⟶ W}
    (w : f ≫ i = g ≫ j) : Prop :=
  ∃ (X' Y' Z' : 𝒞) (f' : X' ⟶ Y') (g' : X' ⟶ Z') (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z)
    (hf : f' ≫ y = x ≫ f) (hg : g' ≫ z = x ≫ g),
    cofibrations 𝒞 (initial.to X') ∧ cofibrations 𝒞 f' ∧ cofibrations 𝒞 g' ∧
    weakEquivalences 𝒞 x ∧ weakEquivalences 𝒞 y ∧ weakEquivalences 𝒞 z ∧
    weakEquivalences 𝒞 (pushout.desc (y ≫ i) (z ≫ j)
      (by rw [reassoc_of% hf, w, ← reassoc_of% hg]))

end HomotopicalAlgebra

namespace CoordinateFree

open OnePoint

/-- The quotient `e : I → I/∂I ≅ S¹ = ℝ ∪ {∞}` collapsing both endpoints to the basepoint `∞`:
`t ↦ h⁻¹(exp(2πit) · h(∞))`, `h : ℝ ∪ {∞} ≅ S¹ ⊆ ℂ` the inverse stereographic projection from `1`
(after a linear identification `ℝ ≅ (ℝ·1)^⊥`). It is the loop along which the unit of
`Σ = − ∧ S¹` is adjoint to the structure map `E → ΩΣE`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.8), p. 6.
Catalogue: ht-def-thom-spectrum-e-case, ht-def-thom-spectrum-2. -/
noncomputable def Sphere.intervalQuotient : C(unitInterval, Sphere 1) :=
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] (ℝ ∙ (1 : ℂ))ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, Submodule.finrank_orthogonal_span_singleton (n := 1)
        one_ne_zero])).some
  let h : Sphere 1 ≃ₜ Circle :=
    L.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere norm_one)
  { toFun := fun t => h.symm (Circle.exp (2 * Real.pi * t) * h ∞)
    continuous_toFun := h.symm.continuous.comp (by fun_prop) }

/-- `e : I → S¹` sends both endpoints of `I` to the basepoint `∞`. -/
theorem Sphere.intervalQuotient_endpoints :
    Sphere.intervalQuotient 0 = ∞ ∧ Sphere.intervalQuotient 1 = ∞ :=
  (fun h : Sphere 1 ≃ₜ Circle => show
      h.symm (Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)) * h ∞) = ∞ ∧
        h.symm (Circle.exp (2 * Real.pi * ((1 : unitInterval) : ℝ)) * h ∞) = ∞ by
    rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi,
      one_mul, Homeomorph.symm_apply_apply]
    exact ⟨rfl, rfl⟩) _

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Auxiliary: the map `X × ΩY → p` into the fibre `p = Ff` of `f : b → Y`, out of the fibre of the
constant map `X → Y` (pairs `(x, γ)`, `γ : I → Y_V` a path from `∗` to `∗`): `(x, γ) ↦ (∗, γ)`.
It forgets `x`. Its source is `ΩY` only when `X` has one point at each level (`egl₁R ≃ ∗` in
(1.8)); for `X = gl₁R` it is `gl₁R × Ω bgl₁R`, not `gl₁R`. The map of (1.8) out of `ΩY` is
`Prespectrum.loopSpaceToFiber`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.8), p. 6
(auxiliary; the printed notion is `Prespectrum.loopSpaceToFiber`).
Catalogue: ht-con-homotopy-pullback-p-classifying-a-spectrum-over-bgl1r. -/
def Prespectrum.loopsToFiber {A : IndexingSet U} {X Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) :
    Prespectrum.fiber (Prespectrum.constHom X Y) ⟶ Prespectrum.fiber f where
  map V := ⟨fun q => ⟨(b.base V, q.1.2), q.2.1.trans (f.map_base V).symm, q.2.2⟩,
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  map_base _ := rfl
  map_structureMap V W h p := Subtype.ext (Prod.ext (b.structureMap_base V W h p.2).symm rfl)

/-- The map `ΩY → p` of the square (1.8) into the fibre `p = Ff` of `f : b → Y` (the homotopy
pullback of `egl₁R ≃ ∗ → Y` along `f`, `Y = bgl₁R`). Its source is the loop prespectrum
`ΩY = F(S¹, Y)`, the fibre of `egl₁R ≃ ∗ → bgl₁R`: `δ ↦ (∗, δ ∘ e)`, a based loop `δ : S¹ → Y_V`
read through `e : I → S¹` (`Sphere.intervalQuotient`) as a path from `f(∗) = ∗` to `∗`. It is the
map on homotopy fibres over `Y` induced by `∗ → b`. With `Y = bgl₁R = Σ gl₁R`, precomposed with
`gl₁R → Ω bgl₁R`, it is the arrow `gl₁R → p` of (1.8).
Not claimed: that `ΩY → p → b` is a fibre sequence of spectra; what is ours is the levelwise
statement that `ΩY` maps injectively onto the points of `p` over `∗`.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, Units of ring spectra, equation (1.8), p. 6.
Catalogue: ht-con-homotopy-pullback-p-classifying-a-spectrum-over-bgl1r. -/
noncomputable def Prespectrum.loopSpaceToFiber {A : IndexingSet U} {Y b : Prespectrum.{u, v} A}
    (f : b ⟶ Y) : Prespectrum.loop Y ⟶ Prespectrum.fiber f where
  map V := ⟨fun δ => ⟨(b.base V, δ.1.comp Sphere.intervalQuotient),
      by
        show δ.1 (Sphere.intervalQuotient 0) = _
        rw [Sphere.intervalQuotient_endpoints.1, δ.2, f.map_base],
      by
        show δ.1 (Sphere.intervalQuotient 1) = _
        rw [Sphere.intervalQuotient_endpoints.2, δ.2]⟩,
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp _).comp
      continuous_subtype_val)).subtype_mk _⟩
  map_base _ := rfl
  map_structureMap V W h p := Subtype.ext (Prod.ext (b.structureMap_base V W h p.2).symm rfl)

end CoordinateFree
