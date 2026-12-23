import Canon.Lemmas.CategoryTheory.Abelian.TorsionDevissage
import Canon.Lemmas.EtaleDuality.Coefficients.DirectImage
import Canon.Lemmas.EtaleDuality.Constructible
import Canon.Lemmas.EtaleDuality.LocalVanishing
import Canon.Lemmas.EtaleDuality.Orthogonal
import Canon.Lemmas.EtaleDuality.Scalars.Coextend
import Canon.Lemmas.GeometricCanonicalBasis.SingleTriangle

/-!
# Vanishing of maps for coefficients in a ring, from its residue field

Let `π` be a regular element of a ring `R` that generates a maximal ideal with finite residue field.
If for the coefficients `R ⧸ π` the maps from the direct images of constructible complexes to the
shifts of the constant sheaf vanish near a point, then so they do for constructible complexes of
`R`-modules that a power of `π` kills.

## Main results

* `EtaleDuality.EtaleComplex.leftOrthogonal_restrictScalars`: restriction of scalars keeps
  orthogonality.
* `EtaleDuality.EtaleComplex.leftOrthogonal_push_of_quotient`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

open EtaleSheaf

section Scalars

variable {R κ : Type u} [CommRing R] [CommRing κ] {X : Scheme.{u}} {x : X}

/-- Maps that vanish near a point vanish near the points over it. -/
theorem VanishNear.pull {K M : EtaleComplex R X} (h : VanishNear x K M) {V : Scheme.{u}} {v : V ⟶ X}
    [Etale v] {y : V} (hy : v y = x) :
    VanishNear y ((EtaleComplex.pull R v).obj K) ((EtaleComplex.pull R v).obj M) :=
  fun _ _ _ _ hz g ↦ h.exists_pull_map_eq_zero (by rw [hz, hy]) g

/-- The maps from a complex of `κ`-modules to a complex of `R`-modules vanish near a point, if the
maps to its coextension of scalars do. -/
theorem VanishNear.of_coextendScalars {φ : R →+* κ} {L : EtaleComplex κ X} {N : EtaleComplex R X}
    (h : ∀ ⦃V : Scheme.{u}⦄ (v : V ⟶ X) [Etale v] (y : V), v y = x →
      VanishNear y ((EtaleComplex.pull κ v).obj L)
        ((coextendScalars V φ).rightDerivedFunctorPlus.obj ((EtaleComplex.pull R v).obj N))) :
    VanishNear x ((restrictScalars X φ).mapDerivedPlus.obj L) N := fun V v _ y hy g ↦ by
  let adj := (restrictCoextendScalarsAdj V φ).derivedPlus
  obtain ⟨e⟩ := nonempty_restrictScalars_pull_iso φ v
  let g' := adj.homEquiv _ _ (e.inv.app L ≫ g)
  obtain ⟨W, w, _, z, hz, hw⟩ := exists_pull_map_eq_zero_of_pull (w := 𝟙 V) (g := g') (y' := y) rfl
    (h v y hy (𝟙 V) y rfl ((EtaleComplex.pull κ (𝟙 V)).map g'))
  refine ⟨W, w, ‹_›, z, hz, ?_⟩
  obtain ⟨e'⟩ := nonempty_restrictScalars_pull_iso φ w
  have h₁ : (EtaleComplex.pull R w).map ((restrictScalars V φ).mapDerivedPlus.map g') = 0 :=
    zero_of_comp_mono (e'.hom.app _) ((e'.hom.naturality g').trans
      ((congrArg (_ ≫ (restrictScalars W φ).mapDerivedPlus.map ·) hw).trans
        (by rw [Functor.map_zero, comp_zero])))
  have h₂ : e.inv.app L ≫ g = (restrictScalars V φ).mapDerivedPlus.map g' ≫ adj.counit.app _ :=
    ((adj.homEquiv _ _).symm_apply_apply _).symm.trans (adj.homEquiv_counit _ _ _)
  refine zero_of_epi_comp ((EtaleComplex.pull R w).map (e.inv.app L)) ?_
  rw [← Functor.map_comp, h₂, Functor.map_comp, h₁, zero_comp]

/-- Restriction of scalars from a quotient by a regular element keeps orthogonality. -/
theorem leftOrthogonal_restrictScalars {a : R} (ha : a ∈ nonZeroDivisors R)
    {N : EtaleSheaf (R ⧸ Ideal.span {a}) X} {L : EtaleComplex (R ⧸ Ideal.span {a}) X}
    (h : leftOrthogonal x ((Plus.singleFunctor _ 0).obj N) L) :
    leftOrthogonal x ((restrictScalars X (Ideal.Quotient.mk (Ideal.span {a}))).mapDerivedPlus.obj
        ((Plus.singleFunctor _ 0).obj N))
      ((restrictScalars X (Ideal.Quotient.mk (Ideal.span {a}))).mapDerivedPlus.obj L) :=
  fun n ↦ .of_coextendScalars fun V v _ y hy ↦ by
    let φ := Ideal.Quotient.mk (Ideal.span {a})
    let N' := (Plus.singleFunctor _ 0).obj N
    have h' : rightOrthogonal y ((EtaleComplex.pull _ v).obj L)
        ((Plus.singleFunctor _ 0).obj ((EtaleSheaf.pull _ v).obj N)) :=
      (rightOrthogonal y _).prop_of_iso ((pullSingleIso _ v 0).app N) fun m ↦
        ((h m).pull hy).of_iso_right (((EtaleComplex.pull _ v).commShiftIso m).app N')
    obtain ⟨e⟩ := nonempty_restrictScalars_pull_iso φ v
    let Q := (coextendScalars V φ).rightDerivedFunctorPlus
    let _ := commShiftRightDerivedFunctorPlus (coextendScalars V φ)
    exact (prop_coextendScalars ha h' n).of_iso_right ((Q.commShiftIso n).symm.app _ ≪≫
      Q.mapIso ((shiftFunctor _ n).mapIso ((restrictScalars V φ).mapDerivedPlus.mapIso
        ((pullSingleIso _ v 0).symm.app N) ≪≫ e.symm.app N') ≪≫
          ((EtaleComplex.pull R v).commShiftIso n).symm.app _))

end Scalars

variable {R : Type u} [CommRing R] {π : R} {X U : Scheme.{u}}

/-- Maps from the direct image of a constructible complex of `R`-modules to constant sheaves. -/
theorem leftOrthogonal_push_of_quotient (hπ : π ∈ nonZeroDivisors R) [(Ideal.span {π}).IsMaximal]
    [Finite (R ⧸ Ideal.span {π})] [IsNoetherian X] {j : U ⟶ X} [IsOpenImmersion j] {x : X}
    (h : ∀ K : EtaleComplex (R ⧸ Ideal.span {π}) U, IsConstructible K →
      leftOrthogonal x ((Plus.singleFunctor _ 0).obj (unitConstant (R ⧸ Ideal.span {π}) X))
        ((push _ j).obj K))
    {K : EtaleComplex R U} (hK : IsConstructible K) {a : ℕ}
    (ha : ∀ i, π ^ a • 𝟙 ((Plus.homologyFunctor _ i).obj K) = 0) {M : ModuleCat.{u} R} [Finite M]
    (hM : π ^ a • 𝟙 M = 0) :
    leftOrthogonal x ((Plus.singleFunctor _ 0).obj
      ((constantSheaf X.smallEtaleTopology _).obj M)) ((push R j).obj K) := by
  let φ := Ideal.Quotient.mk (Ideal.span {π})
  let J := X.smallEtaleTopology
  have := isLocallyNoetherian_of_isOpenImmersion j
  have : J.PreservesSheafification (ModuleCat.restrictScalars.{u} φ) :=
    Sheaf.preservesSheafification_of_adjunction J (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ)
  have key {F : EtaleSheaf R U} (hF : isNoetherianObject F) (hF' : π • 𝟙 F = 0) :
      leftOrthogonal x ((Plus.singleFunctor _ 0).obj ((constantSheaf J _).obj M))
        ((push R j).obj ((Plus.singleFunctor _ 0).obj F)) := by
    obtain ⟨F', ⟨e⟩⟩ := essImage_restrictScalars hF'
    have hF' : IsNoetherianObject F' := isNoetherianObject_of_restrictScalars
      ⟨isNoetherianObject.prop_of_iso e.symm hF⟩
    obtain ⟨i⟩ := nonempty_restrictScalars_push_iso φ j
    let P := rightOrthogonal x ((push R j).obj ((Plus.singleFunctor _ 0).obj F))
    have h₁ : P ((restrictScalars X φ).mapDerivedPlus.obj ((Plus.singleFunctor _ 0).obj
        ((constantSheaf J _).obj (.of _ (R ⧸ Ideal.span {π}))))) :=
      (leftOrthogonal x _).prop_of_iso (i.symm.app _ ≪≫ (push R j).mapIso
        ((mapDerivedPlusSingleIso (restrictScalars U φ) 0).app F' ≪≫
          (Plus.singleFunctor _ 0).mapIso e))
        (leftOrthogonal_restrictScalars hπ (h _ (isConstructible_single hF'.1 0)))
    let e₀ : (ModuleCat.restrictScalars φ).obj (.of _ (R ⧸ Ideal.span {π})) ≅
      .of R (R ⧸ Ideal.span {π}) := LinearEquiv.toModuleIso
        { AddEquiv.refl (R ⧸ Ideal.span {π}) with map_smul' _ _ := rfl }
    let C := constantSheaf J (ModuleCat.{u} R)
    have : PreservesFiniteLimits C := comp_preservesFiniteLimits (Functor.const _) _
    have : PreservesFiniteColimits C := comp_preservesFiniteColimits (Functor.const _) _
    have : C.PreservesZeroMorphisms := inferInstance
    exact ModuleCat.prop_of_pow_smul_eq_zero
      (Q := (P.inverseImage (Plus.singleFunctor _ 0)).inverseImage C) (P.prop_of_iso
        ((mapDerivedPlusSingleIso (restrictScalars X φ) 0).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso
          ((constantCommuteCompose J _).app _ ≪≫ C.mapIso e₀)) h₁) hM
  let P := (leftOrthogonal x ((Plus.singleFunctor _ 0).obj
    ((constantSheaf J _).obj M))).inverseImage (push R j)
  obtain ⟨⟨b, hb⟩, hK⟩ := hK
  exact prop_of_homology P hb fun n ↦ P.prop_of_iso
    (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app _) (P.le_shift (-n) _
      (ObjectProperty.prop_of_pow_smul_eq_zero (P := isNoetherianObject)
        (Q := P.inverseImage (Plus.singleFunctor _ 0)) (fun _ ↦ key) (hK n) (ha n)))

end EtaleDuality.EtaleComplex
