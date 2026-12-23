import Canon.Lemmas.CobordismProgram.SpectrumMaps.SmashParameters

/-!
# The spectrum of families of coherent maps

For a simplicial set `K` and a spectrum `F` there is a spectrum such that a strict map into it from
a spectrum `X` is the same as a map from `K` to the space of coherent maps from `X` to `F`. It is
functorial in `K` and `F`, and when `K` is contractible it is level equivalent to `F`.

## Main definitions

* `CobordismProgram.familySpectrum K F`: this spectrum.
* `CobordismProgram.familySpectrum.homEquiv`: the strict maps into it.

## Main statements

* `CobordismProgram.familySpectrum.isWeakEquivalence_unit`: it is level equivalent to `F`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

open CoherentSpectrumMap

/-- The spectrum of families of coherent maps into `F` with parameters `K`. -/
def familySpectrum (K : SSet.{u}) (F : SSet.Spectrum.{u}) : SSet.Spectrum.{u} :=
  strictSpectrum (Cotensor.obj K F)

namespace familySpectrum

variable {K K' K'' : SSet.{u}} {F F' F'' X X' : SSet.Spectrum.{u}}

/-- Families with the product with a point for parameters. -/
def pointEquiv : CoherentSpectrumMap X F (SSet.stdSimplex.obj ⦋0⦌ ⊗ K) ≃
    CoherentSpectrumMap X F K where
  toFun c := c.precomp (SpectrumSmash.pointProd K)
  invFun c := c.precomp (snd _ _)
  left_inv c := (precomp_precomp _ _ c).trans
    ((congrArg (fun w => c.precomp w) (SpectrumSmash.snd_pointProd K)).trans
      (SpectrumSmash.precomp_id c))
  right_inv c := (precomp_precomp _ _ c).trans
    ((congrArg (fun w => c.precomp w) (lift_snd _ _)).trans (SpectrumSmash.precomp_id c))

/-- **Strict maps into the spectrum of families** are maps from the parameters to the space of
coherent maps. -/
def homEquiv : (X ⟶ familySpectrum K F) ≃ (K ⟶ coherentMapsSpace X F) :=
  strictifyEquiv.trans
    (Cotensor.familyEquiv.trans (pointEquiv.trans CoherentSpectrumMap.homEquiv.symm))

/-- Composition on the left is restriction. -/
theorem homEquiv_comp (f : X ⟶ X') (g : X' ⟶ familySpectrum K F) :
    homEquiv (f ≫ g) = homEquiv g ≫ coherentMapsSpace.restriction f F := by
  refine CoherentSpectrumMap.homEquiv.injective ?_
  refine (CoherentSpectrumMap.homEquiv.apply_symm_apply _).trans
    (Eq.trans ?_ (coherentMapsSpace.homEquiv_restriction f (homEquiv g)).symm)
  refine Eq.trans ?_ (congrArg (source f) (CoherentSpectrumMap.homEquiv.apply_symm_apply _)).symm
  exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl

/-- The universal family. -/
def universal (K : SSet.{u}) (F : SSet.Spectrum.{u}) :
    K ⟶ coherentMapsSpace (familySpectrum K F) F :=
  homEquiv (𝟙 _)

/-- Every family is a restriction of the universal one. -/
theorem universal_restriction (g : X ⟶ familySpectrum K F) :
    universal K F ≫ coherentMapsSpace.restriction g F = homEquiv g :=
  (homEquiv_comp g (𝟙 _)).symm.trans (congrArg homEquiv (Category.comp_id g))

/-- Functoriality in the parameters and in the target. -/
def map (κ : K' ⟶ K) (f : F ⟶ F') : familySpectrum K F ⟶ familySpectrum K' F' :=
  homEquiv.symm (κ ≫ universal K F ≫ coherentMapsSpace.map _ f)

/-- Composition with an induced map. -/
theorem homEquiv_comp_map (g : X ⟶ familySpectrum K F) (κ : K' ⟶ K) (f : F ⟶ F') :
    homEquiv (g ≫ map κ f) = κ ≫ homEquiv g ≫ coherentMapsSpace.map X f := by
  rw [homEquiv_comp, map, Equiv.apply_symm_apply, Category.assoc, Category.assoc,
    ← coherentMapsSpace.restriction_map, ← Category.assoc (universal K F), universal_restriction]

theorem map_id : map (𝟙 K) (𝟙 F) = 𝟙 (familySpectrum K F) :=
  homEquiv.injective (by
    have h : coherentMapsSpace.map (familySpectrum K F) (𝟙 F) = 𝟙 _ :=
      (coherentMapsFunctor (familySpectrum K F)).map_id F
    rw [map, Equiv.apply_symm_apply, h, Category.comp_id, Category.id_comp]
    rfl)

theorem map_comp (κ : K' ⟶ K) (κ' : K'' ⟶ K') (f : F ⟶ F') (f' : F' ⟶ F'') :
    map (κ' ≫ κ) (f ≫ f') = map κ f ≫ map κ' f' :=
  homEquiv.injective (by
    have h : coherentMapsSpace.map (familySpectrum K F) (f ≫ f') =
        coherentMapsSpace.map _ f ≫ coherentMapsSpace.map _ f' :=
      (coherentMapsFunctor (familySpectrum K F)).map_comp f f'
    rw [homEquiv_comp_map, map, map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
    simp only [Category.assoc])

/-- The map from a spectrum to the spectrum of families that gives the constant families. -/
def unit (K : SSet.{u}) (F : SSet.Spectrum.{u}) : F ⟶ familySpectrum K F :=
  Cotensor.const K F ≫ strictUnit (Cotensor.obj K F)

/-- The family of the unit is constant at the identity. -/
theorem homEquiv_unit : homEquiv (unit K F) = SSet.const (coherentMapsSpace.ofHom (𝟙 F)) := by
  refine CoherentSpectrumMap.homEquiv.injective
    ((CoherentSpectrumMap.homEquiv.apply_symm_apply _).trans ?_)
  have h : strictifyEquiv (unit K F) = coherentMapsSpace.ofHom (Cotensor.const K F) := by
    refine (source_comp (Cotensor.const K F) (strictUnit (Cotensor.obj K F)) _).trans ?_
    refine (congrArg (source _) (source_strictUnit _)).trans ?_
    exact ext_apply (fun _ _ _ _ => rfl)
      fun n k x _ e _ => (hom_σ_apply (Cotensor.const K F) n k x e).symm
  refine (congrArg (fun c => pointEquiv (Cotensor.familyEquiv c)) h).trans ?_
  refine ext_apply (fun n k x κ => ?_) fun n k x κ e t => ?_
  · exact Cotensor.value_funMap K _ _ κ
  · exact Cotensor.value_funMap K _ _ κ

/-- The unit is natural. -/
theorem unit_map (κ : K' ⟶ K) (f : F ⟶ F') : unit K F ≫ map κ f = f ≫ unit K' F' :=
  homEquiv.injective (by
    rw [homEquiv_comp_map, homEquiv_comp, homEquiv_unit, homEquiv_unit, SSet.const_comp,
      SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const (ext_apply (fun _ _ _ _ => rfl)
      fun n k x _ e _ => (hom_σ_apply f n k x e)))

/-- **For contractible parameters the spectrum of families is level equivalent to the target.** -/
theorem isWeakEquivalence_unit (hK : IsWeakEquivalence (toUnit K)) (p : K _⦋0⦌)
    (hF : ∀ n, SSet.KanComplex (F.X n)) (n : ℕ) : IsWeakEquivalence ((unit K F).app n) := by
  let v : 𝟙_ SSet.{u} ⟶ K := SSet.const p
  have hv : IsWeakEquivalence v := IsWeakEquivalence.of_comp_right hK (by
    rw [toUnit_unique (v ≫ toUnit K) (𝟙 _)]
    exact isWeakEquivalence_id _)
  have h : (Cotensor.const K F).app n ≫ (Cotensor.eval F v).app n = 𝟙 (F.X n) :=
    congrArg (fun t => SSet.Spectrum.Hom.app t n) (Cotensor.const_eval F v)
  refine (IsWeakEquivalence.of_comp_right (Cotensor.isWeakEquivalence_eval v hF hv n) ?_).comp
    (isWeakEquivalence_strictUnit (fun m => have := hF m; Cotensor.kanComplex_funSpace K _) n)
  rw [h]
  exact isWeakEquivalence_id _

end familySpectrum

end CobordismProgram
