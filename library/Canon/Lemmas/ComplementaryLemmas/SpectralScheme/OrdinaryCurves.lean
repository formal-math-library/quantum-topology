import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Preorientation
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.CommutativeLaw
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LatticeGroup
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LatticeHom
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryDiagram
import Canon.Lemmas.FurtherTheory.StolzTeichner.EtaleSite
import Canon.Lemmas.StableHomotopy.Basic

/-!
# Ordinary elliptic curves as spectral ones

Let `R ↦ HR` be an Eilenberg–MacLane functor. An elliptic curve `E` over a commutative ring `R`,
with a commutative group law, gives a strict elliptic curve over the ring spectrum `HR`: the functor
`Λ ↦ Hom(Λ, E)` on lattices, where `Hom(ℤⁿ, E) = Eⁿ` has the presheaf `U ↦ H(𝒪(U))`. Its underlying
elliptic curve is `E`.

## Main results

* `ComplementaryLemmas.SpectralScheme.OrdinaryRings.exists_curvesOver`: every elliptic curve over `R` with
  a commutative group law underlies a preoriented elliptic curve over `HR`.
* `ComplementaryLemmas.SpectralScheme.OrdinaryRings.exists_curvesOver_curve`: so does every elliptic curve
  in Weierstrass form.
-/

open CategoryTheory Limits FurtherNotions Opposite TopologicalSpace MonObj MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

theorem product_hom {C : Type*} [Category* C] (P : MorphismProperty C) [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] {S : C} [HasFiniteProducts (Over S)] {I : Type*} [Finite I]
    {X : I → Over S} (h : ∀ i, P (X i).hom) : P (∏ᶜ X).hom := by
  have : (P.overObj (X := S)).IsClosedUnderBinaryProducts := .mk' <| by
    rintro _ ⟨F, hF⟩
    have h := Over.isPullback_of_binaryFan_isLimit _
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair F) _).symm (limit.isLimit F))
    exact (congrArg (P ·) (Over.w (BinaryFan.fst ((Cone.postcompose (diagramIsoPair F).hom).obj
      (limit.cone F))))).mp (P.comp_mem _ _ (P.of_isPullback h.flip (hF ⟨.right⟩)) (hF ⟨.left⟩))
  have : (P.overObj (X := S)).IsClosedUnderFiniteProducts := .mk'
  exact (P.overObj (X := S)).prop_product h

theorem isIso_hom_of_isTerminal {C : Type*} [Category* C] {S : C} {X : Over S} (h : IsTerminal X) :
    IsIso X.hom := by
  let e := h.uniqueUpToIso Over.mkIdTerminal
  have h1 : e.hom.left = X.hom := (Category.comp_id _).symm.trans (Over.w e.hom)
  exact h1 ▸ ((Over.forget S).mapIso e).isIso_hom

/-- An elliptic curve over a ring spectrum with the constant map from the two-sphere to its
sections. -/
def trivialPreorientation {X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme}
    (h : ClassicalShadow.strictEllipticCurves X) : PreorientedCurve where
  group := X
  isEllipticCurve := h
  preorientation := Under.homMk (Over.mkIdTerminal.from _ ≫ (pointedSpace X).hom) (by
    rw [← Category.assoc, Over.mkIdTerminal.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp])

namespace OrdinaryRings

variable (H : OrdinaryRings) {R : CommRingCat.{0}} (G : Over (Spec R)) [GrpObj G] [IsCommMonObj G]

instance : IsIso ((latticeHom G).obj (lattice 0)).hom :=
  isIso_hom_of_isTerminal (isTerminalLattice.isTerminalObj (latticeHom G) _)

theorem commGroups_ordinaryOver (hG : Flat G.hom) :
    commGroups (H.ordinaryOver (latticeHom G)) := by
  refine ⟨H.isFlatOverBase _ _ fun L => ?_, H.preservesFiniteProducts_overBase _ _⟩
  obtain ⟨n, ⟨e⟩⟩ := exists_iso_latticeHom G L
  have h : Flat (∏ᶜ fun _ : Fin n => G).hom := product_hom @Flat fun _ => hG
  have : IsIso e.inv.left := ((Over.forget _).mapIso e).isIso_inv
  exact Over.w e.inv ▸ inferInstance

/-- The basis of the lattice `ℤ`. -/
abbrev latticeBasis : Module.Basis (Fin 1) ℤ (lattice 1).unop.obj :=
  .ofEquivFun (AddEquiv.refl (Fin 1 → ℤ)).toIntLinearEquiv

/-- The isomorphism from `R` to `π₀` of the ring spectrum over which the group scheme is given. -/
def baseRing : R ⟶ homotopyRing.obj
    (functions.obj ((H.ordinaryOver (latticeHom G)).obj (lattice 0))).unop :=
  Spec.preimage (H.baseSpecIso (latticeHom G) (z := lattice 0)).inv

theorem isPullback_latticeHomOne : IsPullback (latticeHomOne (G := G) latticeBasis).hom.left
    ((overBase isTerminalLattice (H.ordinaryOver (latticeHom G))).obj (lattice 1)).hom G.hom
    (Spec.map (H.baseRing G)) := by
  have : IsIso (latticeHomOne (G := G) latticeBasis).hom.left :=
    ((Over.forget _).mapIso (latticeHomOne latticeBasis)).isIso_hom
  rw [baseRing, Spec.map_preimage]
  refine .of_horiz_isIso ⟨(Over.w _).trans ((Iso.eq_comp_inv _).2 ?_)⟩
  exact H.hom_comp_baseSpecIso isTerminalLattice (latticeHom G) (lattice 1)

variable {G} (hG : Flat G.hom)

theorem pointedScheme_hom_comp : (pointedScheme (H.commGroups_ordinaryOver G hG)).hom.left ≫
    (latticeHomOne (G := G) latticeBasis).hom.left = Spec.map (H.baseRing G) ≫ η[G].left := by
  have h1 := latticeHom_map_comp (G := G) latticeBasis (f := isInitialLattice.to (lattice 1))
    (Subsingleton.elim (α := Fin 0 → ℤ) _ _)
  let h := H.commGroups_ordinaryOver G hG
  have h2 : (baseIso h).hom.left ≫ ((latticeHom G).obj (lattice 0)).hom =
      Spec.map (H.baseRing G) := by
    rw [baseRing, Spec.map_preimage]
    refine (Iso.comp_hom_eq_id _).1 ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (H.hom_comp_baseSpecIso isTerminalLattice (latticeHom G)
      (lattice 0))).trans (Over.w (baseIso h).hom)
  rw [← h2]
  have h3 := congrArg (fun f => (baseIso h).hom.left ≫ f.left) h1
  exact (Category.assoc _ _ _).trans (h3.trans (Category.assoc _ _ _).symm)

theorem isEllipticCurve_pointedScheme {e : 𝟙_ _ ⟶ G} (h : IsEllipticCurve R (Under.mk e)) :
    IsEllipticCurve _ (pointedScheme (H.commGroups_ordinaryOver G hG)) := by
  have h1 := H.isPullback_latticeHomOne G
  obtain ⟨_, _, _, _⟩ := h
  exact ⟨MorphismProperty.of_isPullback h1 ‹_›,
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback h1 ‹_›,
    MorphismProperty.of_isPullback h1 ‹_›, exists_grpObj_pointedScheme _⟩

section

variable (E : EllipticCurve R)

theorem flat_ellipticCurve : Flat E.obj.right.hom :=
  have := E.property.2.1
  have := SmoothOfRelativeDimension.smooth 1 E.obj.right.hom
  inferInstance

variable [GrpObj E.obj.right] [IsCommMonObj E.obj.right]

theorem strictEllipticCurves_ordinaryOver :
    ClassicalShadow.strictEllipticCurves (H.ordinaryOver (latticeHom E.obj.right)) :=
  strictEllipticCurves_iff.2 ⟨_, H.isEllipticCurve_pointedScheme (flat_ellipticCurve E) E.property⟩

/-- An elliptic curve over a ring `R` as a preoriented elliptic curve over the ring spectrum
`HR`. -/
def preorientedCurve : PreorientedCurve :=
  trivialPreorientation (H.strictEllipticCurves_ordinaryOver E)

/-- The underlying elliptic curve is the given one. -/
def classicalHom (hE : η[E.obj.right] = E.obj.hom) :
    PreorientedCurve.classical.obj (H.preorientedCurve E) ⟶ ⟨R, E⟩ where
  ring := H.baseRing E.obj.right
  map := (latticeHomOne (G := E.obj.right) latticeBasis).hom.left
  isPullback := H.isPullback_latticeHomOne E.obj.right
  zero_comp := (H.pointedScheme_hom_comp (flat_ellipticCurve E)).trans
    (congrArg (fun f => _ ≫ Over.Hom.left f) hE)

/-- The ring spectrum over which the curve is given is `HR`. -/
def baseSpectrumIso : H.functor.obj R ≅
    (functions.obj ((H.ordinaryOver (latticeHom E.obj.right)).obj (lattice 0))).unop :=
  H.functor.mapIso ((Scheme.ΓSpecIso R).symm ≪≫
    Scheme.Γ.mapIso (asIso ((latticeHom E.obj.right).obj (lattice 0)).hom).op)

/-- **Elliptic curves over rings as preoriented elliptic curves.** Every elliptic curve over a ring
`R` with a commutative group law is the underlying curve of a preoriented elliptic curve over
`HR`. -/
theorem exists_curvesOver (hE : η[E.obj.right] = E.obj.hom) :
    ∃ X : PreorientedCurve.CurvesOver (H.functor.obj R),
      Nonempty (PreorientedCurve.classical.obj X.obj.left ≅ ⟨R, E⟩) := by
  refine ⟨⟨CostructuredArrow.mk (Y := H.preorientedCurve E) (H.baseSpectrumIso E).hom.op, ?_⟩, ?_⟩
  · exact SequentialSpectrum.weakEquivalences.of_isIso
      (FurtherTheory.underlyingSpectrum.map (H.baseSpectrumIso E).hom)
  let f := H.classicalHom E hE
  have : IsIso (EllipticCurve.Total.Hom.ring f) := by
    have : IsIso (Spec.map (H.baseRing E.obj.right)) := by
      rw [baseRing, Spec.map_preimage]
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective _).2 (isIso_SpecMap_iff.1 this)
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := EllipticCurve.Total.existsUnique_hom f (𝟙 _) (inv _)
    (IsIso.hom_inv_id _)
  refine ⟨⟨f, g, (EllipticCurve.Total.existsUnique_hom f f (𝟙 _) (Category.comp_id _)).unique
    ⟨?_, ?_⟩ ⟨rfl, Category.id_comp f⟩, hgf⟩⟩
  · exact (congrArg (· ≫ EllipticCurve.Total.Hom.ring f) hg).trans (IsIso.inv_hom_id _)
  · rw [Category.assoc, hgf, Category.comp_id]

end

/-- Every elliptic curve in Weierstrass form over a ring `R` underlies a preoriented elliptic curve
over `HR`. -/
theorem exists_curvesOver_curve {R : Type} [CommRing R] (W : WeierstrassCurve.Projective R)
    [W.IsElliptic] : ∃ X : PreorientedCurve.CurvesOver (H.functor.obj (.of R)),
      Nonempty (PreorientedCurve.classical.obj X.obj.left ≅ WeierstrassScheme.total W) := by
  obtain ⟨g, hg, hc⟩ := exists_commGrpObj_curve W
  let _ : GrpObj (WeierstrassScheme.total W).E.obj.right := g
  have : IsCommMonObj (WeierstrassScheme.total W).E.obj.right := hc
  exact H.exists_curvesOver (WeierstrassScheme.total W).E hg

end OrdinaryRings

end ComplementaryLemmas.SpectralScheme
