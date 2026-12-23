import Canon.AlgebraicTopology.Spectrum.SModule.Bousfield
import Canon.Lemmas.ComplementaryLemmas.SelfSmash
import Canon.Lemmas.ComplementaryLemmas.SpectrumEquivalence

/-!
# Flat right modules over an S-algebra

An S-algebra is flat as a right module over itself, and a retract of a flat right module is flat.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.FlatRightMod

open CoordinateFree LSmashStructure.SAlgebra SpectrumEquivalence

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra]

/-- `R ∧_R f` is a weak equivalence exactly when `f` is, as `R ∧_R M ≅ M`. -/
theorem isWeakEquivalence_relSmashMap_rightSelf_iff {M N : R.Mod} (f : M ⟶ N) :
    Spectrum.IsWeakEquivalence (relSmashMap (SelfSmash.rightSelf R) f).f ↔
      Mod.weakEquivalences R f := by
  have h : (relSmashMap (SelfSmash.rightSelf R) f).f ≫ (SelfSmash.rightSelfIso N).hom.f =
      (SelfSmash.rightSelfIso M).hom.f ≫ f.hom.hom.f :=
    congrArg Monad.Algebra.Hom.f (SelfSmash.relSmashMap_rightSelfIso f)
  have hiso : ∀ M : R.Mod, Spectrum.IsWeakEquivalence (SelfSmash.rightSelfIso M).hom.f := fun M =>
    have : IsIso (SelfSmash.rightSelfIso M).hom.f :=
      inferInstanceAs (IsIso ((Monad.forget 𝕃).map (SelfSmash.rightSelfIso M).hom))
    isWeakEquivalence_of_isIso _
  exact ⟨fun hf => IsWeakEquivalence.of_precomp (hiso M) (h ▸ IsWeakEquivalence.comp hf (hiso N)),
    fun hf => IsWeakEquivalence.of_postcomp (hiso N)
      (h.symm ▸ IsWeakEquivalence.comp (hiso M) hf)⟩

variable (R) in
/-- An S-algebra as a flat right module over itself. -/
def self : FlatRightMod R where
  toRightMod := SelfSmash.rightSelf R
  isWeakEquivalence_relSmashMap f := (isWeakEquivalence_relSmashMap_rightSelf_iff f).2

/-- A map `φ : E → F` of right `R`-modules induces `φ ∧_R 1 : E ∧_R M → F ∧_R M`. -/
def relSmashMapLeft {E F : R.RightMod} (φ : E.carrier ⟶ F.carrier)
    (hφ : E.ract ≫ φ = (L.smash.map φ).app R.carrier.obj ≫ F.ract) (M : R.Mod) :
    relSmash E M ⟶ relSmash F M :=
  coequalizer.desc ((L.smash.map φ).app M.obj.carrier ≫ relSmashπ F M) (by
    have h₁ : (L.smash.map E.ract).app M.obj.carrier ≫ (L.smash.map φ).app M.obj.carrier =
        (L.smash.map ((L.smash.map φ).app R.carrier.obj)).app M.obj.carrier ≫
          (L.smash.map F.ract).app M.obj.carrier := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, hφ, Functor.map_comp, NatTrans.comp_app]
    rw [reassoc_of% h₁, relSmashπ_condition, Category.assoc, Category.assoc,
      (L.smash.map φ).naturality_assoc, reassoc_of% L.assoc_naturality_left])

/-- On the smash product over the sphere `φ ∧_R 1` is `φ ∧ 1`. -/
theorem relSmashπ_relSmashMapLeft {E F : R.RightMod} (φ : E.carrier ⟶ F.carrier)
    (hφ : E.ract ≫ φ = (L.smash.map φ).app R.carrier.obj ≫ F.ract) (M : R.Mod) :
    relSmashπ E M ≫ relSmashMapLeft φ hφ M =
      (L.smash.map φ).app M.obj.carrier ≫ relSmashπ F M :=
  coequalizer.π_desc _ _

/-- `φ ∧_R 1` is natural in the left module. -/
theorem relSmashMapLeft_naturality {E F : R.RightMod} (φ : E.carrier ⟶ F.carrier)
    (hφ : E.ract ≫ φ = (L.smash.map φ).app R.carrier.obj ≫ F.ract) {M N : R.Mod} (f : M ⟶ N) :
    relSmashMap E f ≫ relSmashMapLeft φ hφ N = relSmashMapLeft φ hφ M ≫ relSmashMap F f := by
  apply relSmash_hom_ext
  rw [relSmashπ_relSmashMap_assoc, relSmashπ_relSmashMapLeft, ← Category.assoc (relSmashπ E M),
    relSmashπ_relSmashMapLeft, Category.assoc, relSmashπ_relSmashMap,
    (L.smash.map φ).naturality_assoc]

/-- A retract of a flat right module is flat. -/
def ofRetract (E : FlatRightMod R) (F : R.RightMod) (i : F.carrier ⟶ E.carrier)
    (r : E.carrier ⟶ F.carrier)
    (hi : F.ract ≫ i = (L.smash.map i).app R.carrier.obj ≫ E.ract)
    (hr : E.ract ≫ r = (L.smash.map r).app R.carrier.obj ≫ F.ract) (hir : i ≫ r = 𝟙 _) :
    FlatRightMod R where
  toRightMod := F
  isWeakEquivalence_relSmashMap {M N} f hf := by
    have key : ∀ M : R.Mod, relSmashMapLeft (F := E.toRightMod) i hi M ≫
        relSmashMapLeft (E := E.toRightMod) r hr M = 𝟙 _ := fun M => by
      apply relSmash_hom_ext
      rw [← Category.assoc, relSmashπ_relSmashMapLeft, Category.assoc, relSmashπ_relSmashMapLeft,
        ← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, hir,
        CategoryTheory.Functor.map_id, Category.comp_id]
      exact Category.id_comp _
    refine isWeakEquivalence_of_retract (g := (relSmashMap E.toRightMod f).f)
      { i := Arrow.homMk (relSmashMapLeft (F := E.toRightMod) i hi M).f
          (relSmashMapLeft (F := E.toRightMod) i hi N).f
          (congrArg Monad.Algebra.Hom.f (relSmashMapLeft_naturality i hi f).symm)
        r := Arrow.homMk (relSmashMapLeft (E := E.toRightMod) r hr M).f
          (relSmashMapLeft (E := E.toRightMod) r hr N).f
          (congrArg Monad.Algebra.Hom.f (relSmashMapLeft_naturality r hr f).symm)
        retract := ?_ } (E.isWeakEquivalence_relSmashMap f hf)
    ext1
    · exact congrArg Monad.Algebra.Hom.f (key M)
    · exact congrArg Monad.Algebra.Hom.f (key N)

end ComplementaryLemmas.FlatRightMod
