import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.FreeModule.Universal
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.MappingSpaces.FromPoint
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Maps out of a free module are tuples

The value of an animated module at `m` basis vectors is the `m`-fold power of its value at one, the
space of the module.  So the maps from the free module of rank `m` over `B` to a module over `B`
form the `m`-fold power of the space of the module.

## Main results

* `DerivedGeometry.exists_isHomotopyEquivalence_basisPair`: the tuples form a power.
* `DerivedGeometry.exists_isHomotopyEquivalence_mapSpace_free`: maps are tuples.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat Limits

noncomputable section

namespace DerivedGeometry

open PolynomialModuleCat

variable {k : Type u} [CommRing k]

/-- The value of an animated module at `m` basis vectors is the `m`-fold power of that at one. -/
theorem exists_isHomotopyEquivalence_basisPair
    {M : opIndex (PolynomialModuleCat k) ⟶ SSet.infinityCategoryOfSpaces.{u}}
    (hM : IsProductPreservingModule k M) (m : ℕ) :
    ∃ f : spaceAt M (basisPair k m) ⟶ ∏ᶜ fun _ : Fin m => spaceAt M (basisPair k 1),
      InfinityCat.IsHomotopyEquivalence f := by
  have := kanComplex_spaceAt M
  have := fun m : ℕ => FoundationalLemmas.SigmaInfinity.kanComplex_pi.{u}
    fun _ : Fin m => spaceAt M (basisPair k 1)
  induction m with
  | zero =>
    let e : 𝟙_ SSet.{u} ≅ ∏ᶜ fun _ : Fin 0 => spaceAt M (basisPair k 1) :=
      { hom := Pi.lift fun i => i.elim0
        inv := toUnit _
        hom_inv_id := toUnit_unique _ _
        inv_hom_id := Pi.hom_ext _ _ fun i => i.elim0 }
    exact ⟨toUnit _ ≫ e.hom, hM.1.of_arrow_iso (Iso.refl _) e (Category.id_comp _).symm⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨e⟩ : Nonempty ((∏ᶜ fun _ : Fin m => spaceAt M (basisPair k 1)) ⊗
        spaceAt M (basisPair k 1) ≅ ∏ᶜ fun _ : Fin (m + 1) => spaceAt M (basisPair k 1)) :=
      ⟨{ hom := Pi.lift (Fin.lastCases (snd _ _) fun i => fst _ _ ≫ Pi.π _ i)
         inv := lift (Pi.lift fun i => Pi.π _ i.castSucc) (Pi.π _ (Fin.last m))
         hom_inv_id := by
          refine CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_) ?_ <;> simp
         inv_hom_id := Pi.hom_ext _ _ fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp }⟩
    have h := hM.2 (basisPair k m) (basisPair k 1)
    exact ⟨_, isHomotopyEquivalence_of_isWeakEquivalence (h.isWeakEquivalence.comp
      ((hf.tensorHom (isHomotopyEquivalence_of_isIso (𝟙 _))).isWeakEquivalence.comp
        (HigherCat.isWeakEquivalence_of_isIso e.hom)))⟩

/-- **Maps out of the free module of rank `m` are `m`-tuples**: they form the `m`-fold power of the
space of their target. -/
theorem exists_isHomotopyEquivalence_mapSpace_free (m : ℕ) {B : (animatedAlgebras k) _⦋0⦌} (h)
    (X : (modulesOver B) _⦋0⦌) :
    ∃ f : SSet.mapSpace (modulesOver B) ⟨animatedModules.free m B, h⟩ X ⟶
        SSet.uliftFunctor.{u + 1}.obj
          (∏ᶜ fun _ : Fin m => spaceAt (SSet.homOfVertex X.1.1) (basisPair k 1)),
      InfinityCat.IsHomotopyEquivalence f := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := Cotangent.quasicategory_modulesOver B
  let ev := SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))
  obtain ⟨e, he⟩ := exists_isUniversalArrow_free m B
    ((isStronglyFinal_iff_isHomTerminal SSet.kanComplexNerve.point.{u}).2
      SSet.isHomTerminal_pt.{u}) h
  obtain ⟨φ, -, hφ⟩ := he X
  have hX : ev.app _ X.1.1 = (SSet.homOfVertex X.1.1).app _ (opVertex (basisPair k m)) :=
    (congrArg (ev.app _) (SSet.diagramVertex_homOfVertex_eq X.1.1).symm).trans
      (SSet.evalAt_app_diagramVertex _ _)
  obtain ⟨ν, hν⟩ : ∃ ν : SSet.uliftFunctor.{u + 1}.obj (spaceAt (SSet.homOfVertex X.1.1)
      (basisPair k m)) ⟶ SSet.mapSpace SSet.infinityCategoryOfSpaces.{u} SSet.kanComplexNerve.point
        (ev.app _ X.1.1), HigherCat.IsWeakEquivalence ν := by
    rw [hX]
    exact exists_isWeakEquivalence_mapSpace_point _
  obtain ⟨p, hp⟩ := exists_isHomotopyEquivalence_basisPair
    ((vertex_mem_fullSubcomplex_iff _).1 X.1.2) m
  have := kanComplex_spaceAt (SSet.homOfVertex X.1.1)
  have := FoundationalLemmas.SigmaInfinity.kanComplex_pi.{u}
    fun _ : Fin m => spaceAt (SSet.homOfVertex X.1.1) (basisPair k 1)
  have : KanComplex (SSet.mapSpace SSet.infinityCategoryOfSpaces.{u} SSet.kanComplexNerve.point
    (ev.app _ X.1.1)) := kanComplex_homSpace_of_quasicategory _ _
  have : KanComplex (SSet.mapSpace (modulesOver B) ⟨animatedModules.free m B, h⟩ X) :=
    kanComplex_homSpace_of_quasicategory _ _
  have := (Ulift.kanComplex_iff.{u + 1} (spaceAt (SSet.homOfVertex X.1.1) (basisPair k m))).2
    inferInstance
  have := (Ulift.kanComplex_iff.{u + 1}
    (∏ᶜ fun _ : Fin m => spaceAt (SSet.homOfVertex X.1.1) (basisPair k 1))).2 inferInstance
  obtain ⟨g, h₁, h₂⟩ := isHomotopyEquivalence_of_isWeakEquivalence hν
  have hg : InfinityCat.IsHomotopyEquivalence g := ⟨ν, h₂, h₁⟩
  exact ⟨_, isHomotopyEquivalence_of_isWeakEquivalence
    ((InfinityCat.IsHomotopyEquivalence.isWeakEquivalence hφ).comp (hg.isWeakEquivalence.comp
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 ((Ulift.isWeakEquivalence_map_iff p).2
        ((Ulift.isWeakEquivalence_iff_higherCat _).2 hp.isWeakEquivalence)))))⟩

end DerivedGeometry
