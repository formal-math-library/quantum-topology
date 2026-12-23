import Canon.ClassicalLanglands.DModule.CotangentBundle
import Canon.ClassicalLanglands.DModule.GoodFiltration.Sanity
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.FurtherNotions.CotangentBundle.Coordinates
import Canon.Lemmas.FurtherNotions.CotangentBundle.Dimension
import Canon.Lemmas.FurtherNotions.CotangentBundle.ProjectiveLine
import Canon.Lemmas.SatakeTheory.DModuleFoundations.OperatorSheaf
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Tests for the cotangent bundle

The projection is computed chart by chart and is surjective, with the zero section as a section.
On a smooth scheme the bundle over an affine open `U` is the spectrum of the symmetric algebra of
the derivations of `O(U)`, its sections over `U` are the one-forms on `U`, and the fibre over a
point with `n` coordinates around it is affine `n`-space over the residue field. On a smooth scheme
of dimension `n` the bundle is smooth of dimension `2n`. With coordinates `x₁, …, xₙ` on an affine
scheme `X` the bundle is `X × 𝔸ⁿ`, so the projection is injective only for `n = 0`; in particular
the cotangent bundle of affine `n`-space is affine `2n`-space. On the projective line the fibre
coordinates over the two charts are related by `η = -x² ξ`, and the bundle has one section only: the
tangent bundle has more.
-/

section

universe u

noncomputable section

namespace ClassicalLanglands.CotangentBundleTests

open AlgebraicGeometry CategoryTheory DerivedGeometry GoodFiltrationTests OrderFiltrationTests
  FurtherNotions.CotangentBundle

attribute [local instance] sectionsAlgebra operatorsRing

section Ring

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

theorem projection_chart (U : X.left.affineOpens) (x : PrimeSpectrum (SymbolRing X U.1)) :
    cotangentProjection X (cotangentChart X U x) =
      U.2.fromSpec.base (PrimeSpectrum.comap (functionSymbol X U.1) x) :=
  cotangentProjection_cotangentChart X U x

theorem chart_restrict {U V : X.left.affineOpens} (h : U.1 ≤ V.1)
    (x : PrimeSpectrum (SymbolRing X U.1)) :
    cotangentChart X V (PrimeSpectrum.comap (restrictSymbols X h) x) = cotangentChart X U x :=
  cotangentChart_comap_restrictSymbols X h x

/-- A chart restricts to the charts inside it, as a map of schemes. -/
theorem chartHom_restrict {U V : X.left.affineOpens} (h : U.1 ≤ V.1) :
    Spec.map (CommRingCat.ofHom (restrictSymbols X h)) ≫ cotangentChartHom X V =
      cotangentChartHom X U :=
  cotangentChartHom_restrict X h

/-- The zero section in a chart is a section of the projection. -/
theorem projection_zeroSection (U : X.left.affineOpens) (q : PrimeSpectrum Γ(X.left, U.1)) :
    cotangentProjection X (cotangentChart X U (PrimeSpectrum.comap (zeroSection U.1) q)) =
      U.2.fromSpec.base q := by
  rw [projection_chart, ← PrimeSpectrum.comap_comp_apply,
    show (zeroSection U.1).comp (functionSymbol X U.1) = RingHom.id _ from
      RingHom.ext zeroSection_functionSymbol]
  rfl

theorem projection_surjective : Function.Surjective (cotangentProjection X) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := x) trivial
  have hx : x ∈ Set.range hU.fromSpec.base := by rw [hU.range_fromSpec]; exact hxU
  obtain ⟨q, rfl⟩ := hx
  exact ⟨_, projection_zeroSection X ⟨U, hU⟩ q⟩

variable {X} in
theorem zeroSection_restrictSymbols {U V : X.left.Opens} (h : V ≤ U) (s : SymbolRing X U) :
    zeroSection V (restrictSymbols X h s) = restrictSections X h (zeroSection U s) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  change ((f.1.map (restrictOperators X h).toRingHom).coeff 0).1 ⟨V, le_rfl⟩ 1 =
    restrictSections X h ((f.1.coeff 0).1 ⟨U, le_rfl⟩ 1)
  rw [Polynomial.coeff_map, (f.1.coeff 0).2.1 ⟨U, le_rfl⟩ ⟨V, h⟩ h, map_one (restrictSections X h)]
  rfl

/-- The zero section over an affine open. -/
def chartZeroSection (U : X.left.affineOpens) : Spec Γ(X.left, U.1) ⟶ cotangentBundle X :=
  Spec.map (CommRingCat.ofHom (zeroSection U.1)) ≫ cotangentChartHom X U

theorem chartZeroSection_restrict {U V : X.left.affineOpens} (h : V.1 ≤ U.1) :
    Spec.map (X.left.presheaf.map (homOfLE h).op) ≫ chartZeroSection X U =
      chartZeroSection X V := by
  have e : CommRingCat.ofHom (zeroSection U.1) ≫ X.left.presheaf.map (homOfLE h).op =
      CommRingCat.ofHom (restrictSymbols X h) ≫ CommRingCat.ofHom (zeroSection V.1) :=
    CommRingCat.hom_ext (RingHom.ext fun s => (zeroSection_restrictSymbols h s).symm)
  rw [chartZeroSection, ← Spec.map_comp_assoc, e, Spec.map_comp_assoc, chartHom_restrict]
  rfl

theorem chartZeroSection_projection (U : X.left.affineOpens) :
    chartZeroSection X U ≫ cotangentProjection X = U.2.fromSpec := by
  have e : CommRingCat.ofHom (functionSymbol X U.1) ≫ CommRingCat.ofHom (zeroSection U.1) = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext zeroSection_functionSymbol)
  rw [chartZeroSection, Category.assoc, cotangentChartHom_projection, cotangentChartBase,
    ← Spec.map_comp_assoc, e, Spec.map_id]
  exact Category.id_comp _

open Scheme.AffineZariskiSite in
/-- The zero section of the cotangent bundle. -/
theorem exists_zeroSection :
    ∃ s : X.left ⟶ cotangentBundle X, s ≫ cotangentProjection X = 𝟙 _ ∧
      ∀ U : X.left.affineOpens, U.2.fromSpec ≫ s =
        Spec.map (CommRingCat.ofHom (zeroSection U.1)) ≫ cotangentChartHom X U := by
  let c : Limits.Cocone (toOpensFunctor X.left ⋙ X.left.presheaf.rightOp ⋙ Scheme.Spec) :=
    { pt := cotangentBundle X
      ι :=
        { app := chartZeroSection X
          naturality V U i := (chartZeroSection_restrict X (toOpens_mono i.le)).trans
            (Category.comp_id _).symm } }
  have h := (isColimitCocone X.left).fac c
  exact ⟨(isColimitCocone X.left).desc c, (isColimitCocone X.left).hom_ext fun U =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cotangentProjection X) (h U)).trans
      ((chartZeroSection_projection X U).trans (Category.comp_id _).symm)), h⟩

/-- Where `gr D_X` is not quasi-coherent the projection is an isomorphism. -/
theorem isIso_projection (hX : ¬ (functionSymbols X).Coequifibered) :
    IsIso (cotangentProjection X) := by
  change IsIso (cotangentGluing X).1.hom
  rw [cotangentGluing, dif_neg hX]
  exact inferInstanceAs (IsIso (𝟙 X.left))

/-- Every point of the cotangent bundle lies in a chart. -/
theorem exists_chart_eq (x : cotangentBundle X) :
    ∃ U y, cotangentChart X U y = x := by
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := cotangentProjection X x) trivial
  by_cases hX : (functionSymbols X).Coequifibered
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_cotangentChartHom_of_coequifibered hX ⟨U, hU⟩) x ⟨_, hxU⟩ rfl
    exact ⟨⟨U, hU⟩, p, hp⟩
  · have := isIso_projection X hX
    obtain ⟨q, hq⟩ := hU.range_fromSpec.ge hxU
    exact ⟨⟨U, hU⟩, _, (cotangentProjection X).isOpenEmbedding.injective
      ((projection_zeroSection X ⟨U, hU⟩ q).trans hq)⟩

end Ring

section Coordinates

open MvPolynomial

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsAffine X.left]
  {n : ℕ} (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n))

/-- The whole of an affine scheme, as an affine open. -/
def wholeAffine : X.left.affineOpens :=
  ⟨⊤, isAffineOpen_top X.left⟩

include c in
/-- With coordinates, the bundle over an affine scheme is the spectrum of the graded ring of global
operators. -/
theorem isIso_chart_whole : IsIso (cotangentChartHom X (wholeAffine X)) :=
  isIso_cotangentChartHom c

include c in
/-- With `n` coordinates, the cotangent bundle of an affine scheme `X` is `X × 𝔸ⁿ`. -/
theorem exists_iso_affineSpace : ∃ e : 𝔸(ULift.{u} (Fin n); X.left) ≅ cotangentBundle X,
    e.hom ≫ cotangentProjection X = 𝔸(ULift.{u} (Fin n); X.left) ↘ X.left := by
  have : IsIso (wholeAffine X).1.ι := inferInstanceAs (IsIso X.left.topIso.hom)
  have := isIso_chart_whole X c
  refine ⟨(AffineSpace.functor.obj (.op _)).mapIso (asIso (wholeAffine X).1.ι).symm ≪≫
    affineSpaceIso (wholeAffine X) c ≪≫ asIso (cotangentChartHom X (wholeAffine X)), ?_⟩
  have h := (isPullback_affineSpaceIso (wholeAffine X) c
    (functionSymbols_coequifibered_of_coordinates c)).w
  refine (Category.assoc _ _ _).trans ((congrArg (AffineSpace.map _ (inv _) ≫ ·) h).trans ?_)
  rw [AffineSpace.map_over_assoc, IsIso.inv_hom_id, Category.comp_id]

/-- With coordinates, the cotangent bundle of an affine scheme is `Spec O(X)[ξ₁, …, ξₙ]`. -/
def homeomorphCoordinates :
    PrimeSpectrum (MvPolynomial (Fin n) Γ(X.left, ⊤)) ≃ₜ cotangentBundle X :=
  (PrimeSpectrum.homeomorphOfRingEquiv (RingEquiv.ofBijective _
    (symbolPolynomialMap_bijective (isAffineOpen_top X.left) c))).trans
      (Scheme.homeoOfIso (@asIso _ _ _ _ _ (isIso_chart_whole X c)))

theorem projection_homeomorphCoordinates (q : PrimeSpectrum (MvPolynomial (Fin n) Γ(X.left, ⊤))) :
    cotangentProjection X (homeomorphCoordinates X c q) =
      (isAffineOpen_top X.left).fromSpec.base (PrimeSpectrum.comap C q) := by
  refine (projection_chart X (wholeAffine X) _).trans (congrArg _ ?_)
  apply PrimeSpectrum.ext
  ext a
  change (RingEquiv.ofBijective _ (symbolPolynomialMap_bijective (isAffineOpen_top X.left) c)).symm
    (functionSymbol X ⊤ a) ∈ q.asIdeal ↔ C a ∈ q.asIdeal
  rw [show functionSymbol X ⊤ a = RingEquiv.ofBijective _
      (symbolPolynomialMap_bijective (isAffineOpen_top X.left) c) (C a) from
    (eval₂Hom_C _ _ _).symm, RingEquiv.symm_apply_apply]
  exact Iff.rfl

include c in
/-- In positive dimension the projection is not injective. -/
theorem projection_not_injective [Nontrivial Γ(X.left, ⊤)] (i : Fin n) :
    ¬ Function.Injective (cotangentProjection X) := by
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X.left, ⊤)
  let f (t : Γ(X.left, ⊤)) : PrimeSpectrum (MvPolynomial (Fin n) Γ(X.left, ⊤)) :=
    PrimeSpectrum.comap (eval fun _ => t) ⟨m, hm.isPrime⟩
  have hbase : ∀ t, cotangentProjection X (homeomorphCoordinates X c (f t)) =
      (isAffineOpen_top X.left).fromSpec.base ⟨m, hm.isPrime⟩ := fun t => by
    rw [projection_homeomorphCoordinates, ← PrimeSpectrum.comap_comp_apply,
      show (eval fun _ => t).comp C = RingHom.id Γ(X.left, ⊤) from RingHom.ext fun a => eval_C a]
    rfl
  have e : f 0 = f 1 :=
    (homeomorphCoordinates X c).injective (h ((hbase 0).trans (hbase 1).symm))
  have h0 : MvPolynomial.X i ∈ (f 0).asIdeal := by
    change eval (fun _ => (0 : Γ(X.left, ⊤))) (MvPolynomial.X i) ∈ m
    simp
  rw [e] at h0
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [f] using h0))

/-- In dimension zero the projection is injective. -/
theorem projection_injective (c : CoordinateSystem k Γ(X.left, ⊤) (Fin 0)) :
    Function.Injective (cotangentProjection X) := by
  intro x y h
  obtain ⟨p, rfl⟩ := (homeomorphCoordinates X c).surjective x
  obtain ⟨q, rfl⟩ := (homeomorphCoordinates X c).surjective y
  rw [projection_homeomorphCoordinates, projection_homeomorphCoordinates] at h
  exact congrArg _ (PrimeSpectrum.comap_injective_of_surjective _ (C_surjective (Fin 0))
    ((isAffineOpen_top X.left).fromSpec.isOpenEmbedding.injective h))

end Coordinates

section Smooth

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- On a smooth scheme the chart over an affine open is open in the bundle. -/
theorem isOpenEmbedding_chart (U : X.left.affineOpens) :
    Topology.IsOpenEmbedding (cotangentChart X U) :=
  isOpenEmbedding_cotangentChart U

/-- On a smooth scheme the chart over an affine open is the part of the bundle over it. -/
theorem range_chart (U : X.left.affineOpens) :
    Set.range (cotangentChart X U) = cotangentProjection X ⁻¹' (U.1 : Set X.left) :=
  range_cotangentChart U

variable (X) in
theorem isAffineHom_projection : IsAffineHom (cotangentProjection X) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := x) trivial
  have := isOpenImmersion_cotangentChartHom (X := X) ⟨U, hU⟩
  have h : (cotangentChartHom X ⟨U, hU⟩).opensRange = cotangentProjection X ⁻¹ᵁ U :=
    TopologicalSpace.Opens.ext (range_chart ⟨U, hU⟩)
  exact ⟨U, hxU, hU, h ▸ isAffineOpen_opensRange _⟩

/-- The functions on the part of the cotangent bundle over an affine open are the symbols. -/
theorem exists_ringEquiv_symbolRing (U : X.left.affineOpens) :
    ∃ e : Γ(cotangentBundle X, cotangentProjection X ⁻¹ᵁ U.1) ≃+* SymbolRing X U.1,
      ∀ a, e ((cotangentProjection X).app U.1 a) = functionSymbol X U.1 a := by
  have := isOpenImmersion_cotangentChartHom U
  obtain ⟨e, he⟩ := exists_iso_of_chart (cotangentProjection X) U.2
    (CommRingCat.ofHom (functionSymbol X U.1)) (cotangentChartHom X U)
    (TopologicalSpace.Opens.ext (range_cotangentChart U)) (cotangentChartHom_projection X U)
  exact ⟨e.commRingCatIsoToRingEquiv, fun a => congrArg (fun g => g.hom a) he⟩

/-- The functions on an affine open. -/
abbrev functionsOn (U : X.left.affineOpens) : Type u :=
  Γ(X.left, U.1)

/-- Over an affine open the cotangent bundle is the spectrum of the symmetric algebra of the
derivations of the functions. -/
theorem exists_isPullback_symmetricAlgebra (U : X.left.affineOpens) :
    ∃ f : Spec (CommRingCat.of (SymmetricAlgebra (functionsOn U)
        (Derivation k (functionsOn U) (functionsOn U)))) ⟶ cotangentBundle X,
      IsPullback f (Spec.map (CommRingCat.ofHom (algebraMap (functionsOn U) _)) ≫ U.2.isoSpec.inv)
        (cotangentProjection X) U.1.ι := by
  let e := Scheme.Spec.mapIso (symmetricSymbols (k := k) U.2).toCommRingCatIso.symm.op
  have he : e.hom ≫ Spec.map (CommRingCat.ofHom (functionSymbol X U.1)) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, U.1) _)) :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      (RingEquiv.symm_apply_eq _).2 (symmetricSymbols_algebraMap U.2 a).symm)))
  exact ⟨e.hom ≫ cotangentChartHom X U, (isPullback_cotangentChartHom U).of_iso' e (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (Category.comp_id _).symm
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.2.isoSpec.inv) he).trans
      (Category.comp_id _).symm)) ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)⟩

/-- Over an affine open `U` the sections of the cotangent bundle are the one-forms on `U`: along the
section given by a form `ω` the symbol of a vector field `θ` restricts to `ω(θ)`. -/
theorem exists_forms_equiv_sections (U : X.left.affineOpens) :
    ∃ e : Ω[functionsOn U⁄k] ≃
        {s : U.1.toScheme ⟶ cotangentBundle X // s ≫ cotangentProjection X = U.1.ι},
      ∀ ω, ∃ ψ : SymbolRing X U.1 →+* functionsOn U,
        (e ω).1 = U.2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫ cotangentChartHom X U ∧
          ∀ θ : vectorFields X U.1,
            ψ (vectorSymbol X U.1 θ) = (toDerivation U.1 θ).liftKaehlerDifferential ω := by
  refine ⟨Equiv.ofBijective (fun ω => ⟨formSection U ω, formSection_projection U ω⟩)
    ⟨fun ω ω' h => ?_, fun s => ?_⟩, fun ω => ⟨formValue U.2 ω, rfl, fun θ => ?_⟩⟩
  · exact (existsUnique_formSection_eq U (formSection_projection U ω)).unique rfl
      (congrArg Subtype.val h).symm
  · obtain ⟨ω, hω, -⟩ := existsUnique_formSection_eq U s.2
    exact ⟨ω, Subtype.ext hω⟩
  · have h := formValue_derivationSymbol U.2 ω (vectorFieldsEquivDerivation U.2 θ)
    rw [show derivationSymbol U.2 (vectorFieldsEquivDerivation U.2 θ) = vectorSymbol X U.1 θ from
      congrArg (vectorSymbol X U.1) ((vectorFieldsEquivDerivation U.2).symm_apply_apply θ)] at h
    exact h

/-- The fibre over a point with `n` coordinates around it is affine `n`-space over the residue
field. -/
theorem exists_isPullback_affineSpace (U : X.left.affineOpens) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U.1) (Fin n)) {x : X.left} (hx : x ∈ U.1) :
    ∃ f : 𝔸(ULift.{u} (Fin n); Spec (X.left.residueField x)) ⟶ cotangentBundle X,
      IsPullback f (𝔸(ULift.{u} (Fin n); Spec (X.left.residueField x)) ↘ _)
        (cotangentProjection X) (X.left.fromSpecResidueField x) :=
  exists_isPullback_fibre U c (functionSymbols_coequifibered X) hx

end Smooth

section Dimension

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)
  [SmoothOfRelativeDimension n X.hom]

/-- On a smooth scheme of dimension `n` the projection is smooth of relative dimension `n`. -/
theorem smoothOfRelativeDimension_projection :
    SmoothOfRelativeDimension n (cotangentProjection X) := ⟨fun t => by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  have := isAffineHom_projection X
  obtain ⟨U, hU, h⟩ :=
    exists_isStandardSmoothOfRelativeDimension_functionSymbol X n (cotangentProjection X t)
  obtain ⟨e, he⟩ := exists_ringEquiv_symbolRing U
  refine ⟨U.1, U.2, cotangentProjection X ⁻¹ᵁ U.1, U.2.preimage _, hU, le_rfl, ?_⟩
  rw [Scheme.Hom.appLE_eq_app]
  have h' := (RingHom.IsStandardSmoothOfRelativeDimension.equiv e.symm).comp h
  rw [zero_add] at h'
  exact (RingHom.ext fun a => e.symm_apply_eq.2 (he a).symm :
    e.symm.toRingHom.comp (functionSymbol X U.1) = ((cotangentProjection X).app U.1).hom) ▸ h'⟩

/-- The cotangent bundle of a smooth scheme of dimension `n` is smooth of dimension `2n`. -/
theorem smoothOfRelativeDimension_cotangentBundle :
    SmoothOfRelativeDimension (n + n) (cotangentProjection X ≫ X.hom) :=
  have := smoothOfRelativeDimension_projection X n
  inferInstance

end Dimension

/-- On the projective line, with the coordinates `x` and `y = 1 / x` on the two charts, the symbols
`ξ` and `η` of the derivations `d/dx` and `d/dy` are related by `η = -x² ξ`. -/
theorem restrictSymbols_projectiveLine (k : Type u) [Field k] :
    restrictSymbols (projectiveLine k) (inf_le_right : lineChart k 0 ⊓ lineChart k 1 ≤ _)
        (vectorSymbol (projectiveLine k) _ (lineField k 1)) =
      functionSymbol (projectiveLine k) _ (-restrictSections (projectiveLine k)
          (inf_le_left : lineChart k 0 ⊓ lineChart k 1 ≤ _) ((lineCoordinate k 0).coord 0) ^ 2) *
        restrictSymbols (projectiveLine k) (inf_le_left : lineChart k 0 ⊓ lineChart k 1 ≤ _)
          (vectorSymbol (projectiveLine k) _ (lineField k 0)) :=
  restrictSymbols_lineField k

/-- The cotangent bundle of the projective line has one section only, as there is no one-form on the
whole line but zero. -/
theorem section_unique_projectiveLine (k : Type u) [Field k] [CharZero k]
    {s t : (projectiveLine k).left ⟶ cotangentBundle (projectiveLine k)}
    (hs : s ≫ cotangentProjection (projectiveLine k) = 𝟙 _)
    (ht : t ≫ cotangentProjection (projectiveLine k) = 𝟙 _) : s = t :=
  section_projectiveLine_unique k hs ht

section AffineSpace

open DifferentialOperatorSheafTests

/-- The cotangent bundle of affine `n`-space over a field of characteristic zero is `2n`-space. -/
theorem exists_iso_spec (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    ∃ e : Spec (CommRingCat.of (MvPolynomial (Fin n) (MvPolynomial (Fin n) K))) ≅
        cotangentBundle (specOver K (MvPolynomial (Fin n) K)),
      e.hom ≫ cotangentProjection (specOver K (MvPolynomial (Fin n) K)) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  let A := MvPolynomial (Fin n) K
  have : IsAffine (specOver K A).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨e, he⟩ := exists_iso_affineSpace (specOver K A)
    (CoordinateSystem.ofMvPolynomial (functionsOnSpec K A))
  let i : Spec (CommRingCat.of (MvPolynomial (Fin n) A)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) A)) := Scheme.Spec.mapIso
    (MvPolynomial.renameEquiv A (Equiv.ulift.{u} (α := Fin n))).toRingEquiv.toCommRingCatIso.op
  refine ⟨i ≪≫ (AffineSpace.SpecIso _ (CommRingCat.of A)).symm ≪≫ e, ?_⟩
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of A)).inv ≫ e.hom ≫
      cotangentProjection (specOver K A) = Spec.map (CommRingCat.ofHom MvPolynomial.C) :=
    (congrArg _ he).trans (AffineSpace.SpecIso_inv_over (CommRingCat.of A))
  refine (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).trans h)).trans
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a =>
      MvPolynomial.rename_C _ a)))))

/-- The cotangent bundle of affine `n`-space has dimension `2n`. -/
theorem topologicalKrullDim_affineSpace (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    topologicalKrullDim (cotangentBundle (specOver K (MvPolynomial (Fin n) K))) = n + n := by
  obtain ⟨e, -⟩ := exists_iso_spec K n
  rw [← (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]

end AffineSpace

end ClassicalLanglands.CotangentBundleTests

end

end
