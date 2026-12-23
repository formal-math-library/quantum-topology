import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryRings

/-!
# Diagrams of ordinary schemes in spectral algebraic geometry

A diagram of schemes over an affine base gives a diagram of derived schemes. The underlying schemes
are the given ones, and if these are flat over the base, so are the derived schemes.

## Main results

* `ComplementaryLemmas.SpectralScheme.OrdinaryRings.overBaseIso`
* `ComplementaryLemmas.SpectralScheme.OrdinaryRings.isFlatOverBase`
-/

open CategoryTheory Limits FurtherNotions Opposite TopologicalSpace AlgebraicGeometry
  AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

/-- Diagrams over a base, after a change of base. -/
def toOverIso {J C : Type*} [Category* J] [Category* C] {S T : C} (K : J ⥤ Over S) (γ : S ⟶ T)
    {p : ∀ j, (K.obj j).left ⟶ T} (h : ∀ j, (K.obj j).hom ≫ γ = p j) :
    (K ⋙ Over.forget S).toOver T p (fun {i j} _ =>
      (congrArg (_ ≫ ·) (h j).symm).trans ((Over.w_assoc _ _).trans (h i))) ≅ K ⋙ Over.map γ :=
  NatIso.ofComponents (fun j => Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (h j)))
    fun _ => Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

namespace OrdinaryRings

variable (H : OrdinaryRings)

theorem isIso_toSpec (X : Scheme.{0}) [IsAffine X] : IsIso (toSpec.app (H.ordinary.obj X)) :=
  inferInstanceAs (IsIso (X.toSpecΓ ≫ Spec.map (H.iso.hom.app _)))

variable {J : Type*} [Category* J] {z : J} (hz : IsTerminal z) {S : Scheme.{0}} [IsAffine S]
  (K : J ⥤ Over S) [hK : IsIso (K.obj z).hom]

/-- A diagram of ordinary schemes over a base, as one of derived schemes. -/
abbrev ordinaryOver : J ⥤ SpectralScheme :=
  K ⋙ Over.forget S ⋙ H.ordinary

/-- The base as the spectrum of the functions on the first value of the diagram. -/
def baseSpecIso : S ≅ Spec (homotopyRing.obj (functions.obj ((H.ordinaryOver K).obj z)).unop) :=
  have : IsAffine (K.obj z).left := .of_isIso (K.obj z).hom
  (asIso (K.obj z).hom).symm ≪≫ @asIso _ _ _ _ _ (H.isIso_toSpec (K.obj z).left)

theorem hom_comp_baseSpecIso (j : J) : (K.obj j).hom ≫ (H.baseSpecIso K (z := z)).hom =
    ((overBase hz (H.ordinaryOver K)).obj j).hom := by
  have h : (K.obj j).hom = (K.map (hz.from j)).left ≫ (K.obj z).hom := (Over.w _).symm
  rw [h, baseSpecIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.hom_inv_id_assoc]
  rfl

/-- The schemes underlying a diagram of ordinary schemes. -/
def overBaseIso : overBase hz (H.ordinaryOver K) ≅ K ⋙ Over.map (H.baseSpecIso K (z := z)).hom :=
  toOverIso K _ (H.hom_comp_baseSpecIso hz K)

theorem preservesFiniteProducts_overBase [PreservesFiniteProducts K] :
    PreservesFiniteProducts (overBase hz (H.ordinaryOver K)) := by
  have : (Over.map (H.baseSpecIso K (z := z)).hom).IsEquivalence :=
    (Over.mapIso (H.baseSpecIso K (z := z))).isEquivalence_functor
  exact ⟨fun _ => preservesLimitsOfShape_of_natIso (H.overBaseIso hz K).symm⟩

theorem isFlatOverBase (h : ∀ j, Flat (K.obj j).hom) :
    IsFlatOverBase hz (H.ordinaryOver K) := fun j W hW => by
  let f := (K.map (hz.from j)).left
  have : IsAffine (K.obj z).left := .of_isIso (K.obj z).hom
  have h1 : f = (K.obj j).hom ≫ inv (K.obj z).hom := (IsIso.eq_comp_inv _).2 (Over.w _)
  have := h j
  have : Flat f := h1 ▸ inferInstance
  have h3 := H.isFlatMap_map _ (f.flat_appLE (isAffineOpen_top (K.obj z).left) hW.2 le_top)
  exact (congrArg IsFlatMap (H.functor.map_comp (f.app ⊤)
    ((K.obj j).left.presheaf.map (homOfLE le_top).op))).mp h3

end OrdinaryRings

end ComplementaryLemmas.SpectralScheme
