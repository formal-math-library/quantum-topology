import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.AnimatedModule.Limits
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.FreeModule.HomotopyClasses
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.UniversalArrowFibre

/-!
# The universal property of free modules

A module over an animated algebra `B` has a space of `m`-tuples, its value at the pair of the
algebra in no variables and the free module of rank `m`.  The standard basis is such a tuple of the
free module of rank `m` over `B`, and it is universal: maps out of the free module are the tuples of
their targets.  Among all animated modules they are the pairs of a map of algebras and a tuple.

## Main results

* `DerivedGeometry.isUniversalArrow_algebraAndTuples`: among all animated modules.
* `DerivedGeometry.exists_isUniversalArrow_free`: among the modules over `B`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open PolynomialModuleCat

variable {k : Type u} [CommRing k] (m : ℕ) (B : (animatedAlgebras k) _⦋0⦌)

/-- The value of an animated algebra at the algebra in no variables is a point. -/
theorem isStronglyFinal_app_ground :
    IsStronglyFinal ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k))) :=
  isStronglyFinal_of_contractible ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 B.2).1

/-- The algebra of an animated module and the space of its `m`-tuples. -/
abbrev algebraAndTuples (k : Type u) [CommRing k] (m : ℕ) :
    animatedModules k ⟶ animatedAlgebras k ⊗ SSet.infinityCategoryOfSpaces.{u} :=
  lift (animatedModules.toAlgebra k)
    (animatedModules.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m)))

/-- The free module is the restriction of its algebra along the coordinates. -/
theorem mapVertex_coordinates_comp :
    MapEdge.mapVertex (opIndexMap (coordinates k m) ≫ SSet.homOfVertex B.1) =
      (animatedModules.free m B).1 :=
  mapVertex_eq_of_homOfVertex_eq (SSet.homOfVertex_pre_app_vertex _ _)

/-- The standard basis, as an edge from a final space to the tuples of the free module. -/
theorem exists_edge_basis {t : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (ht : IsStronglyFinal t) :
    ∃ (e₀ : SSet.Edge t ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k))))
      (β : SSet.Edge ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
        ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _
          (animatedModules.free m B).1))
      (e : SSet.Edge t ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (basisPair k m))).app _ (animatedModules.free m B).1)),
      IsIso (homotopyHom e₀) ∧
        β.edge = (SSet.homOfVertex B.1).app _ (opEdge ((basisCounit k m).app ⟨0⟩)) ∧
          homotopyHom e₀ ≫ homotopyHom β = homotopyHom e := by
  have hb := isStronglyFinal_app_ground B
  obtain ⟨e₀⟩ := hb.nonempty_edge t
  obtain ⟨g⟩ := ht.nonempty_edge
    ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
  let β : SSet.Edge ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
      ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _
        (animatedModules.free m B).1) :=
    ((opEdgeAt ((basisCounit k m).app ⟨0⟩)).map (SSet.homOfVertex B.1)).ofEq rfl (by
      rw [← SSet.diagramVertex_homOfVertex_eq (animatedModules.free m B).1,
        SSet.evalAt_app_diagramVertex]
      exact congrArg ((SSet.homOfVertex B.1).app _)
        (opIndexMap_opVertex (coordinates k m) (basisPair k m)).symm)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (homotopyHom e₀ ≫ homotopyHom β)
  have hg : homotopyHom e₀ ≫ homotopyHom g = 𝟙 _ :=
    ((TwoCells.nonempty_compStruct_iff e₀ g (SSet.Edge.id t)).1
      (ht.nonempty_compStruct _ _ _)).trans (Truncated.HomotopyCategory.homMk_id _)
  have hg' : homotopyHom g ≫ homotopyHom e₀ = 𝟙 _ :=
    ((TwoCells.nonempty_compStruct_iff g e₀ (SSet.Edge.id _)).1
      (hb.nonempty_compStruct _ _ _)).trans (Truncated.HomotopyCategory.homMk_id _)
  exact ⟨e₀, β, e, ⟨homotopyHom g, hg, hg'⟩, rfl, he.symm⟩

section universal

variable {m B} {t : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
  {e₀ : SSet.Edge t ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))}
  {β : SSet.Edge ((SSet.homOfVertex B.1).app _ (opVertex (⟨0⟩ : PolynomialAlgebraCat k)))
    ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m))).app _
      (animatedModules.free m B).1)}
  (hβ : β.edge = (SSet.homOfVertex B.1).app _ (opEdge ((basisCounit k m).app ⟨0⟩)))
  {e : SSet.Edge t ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
    (opVertex (basisPair k m))).app _ (animatedModules.free m B).1)}
  (he : homotopyHom e₀ ≫ homotopyHom β = homotopyHom e)
  {ε : SSet.Edge (X := animatedAlgebras k ⊗ SSet.infinityCategoryOfSpaces.{u}) (B, t)
    ((algebraAndTuples k m).app _ (animatedModules.free m B))}
  (hε : ε.edge = ((animatedAlgebras k).σ 0 B, e.edge)) [IsIso (homotopyHom e₀)]

include hβ he hε

/-- All pairs of a map of algebras and a tuple come from maps out of the free module. -/
theorem exists_comp_algebraAndTuples_eq (x : (animatedModules k) _⦋0⦌)
    (a : SSet.Edge (B, t) ((algebraAndTuples k m).app _ x)) :
    ∃ φ : SSet.Edge (animatedModules.free m B) x,
      homotopyHom ε ≫ homotopyHom (φ.map (algebraAndTuples k m)) = homotopyHom a := by
  have hF := animatedModules.toAlgebra_free m B
  let c : SSet.Edge B ((animatedModules.toAlgebra k).app _ x) :=
    a.map (fst (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u})
  obtain ⟨φ, h₁, h₂⟩ := exists_edge_of_free (mapVertex_coordinates_comp m B)
    (mapVertex_eq_of_homOfVertex_eq rfl) ((vertex_mem_fullSubcomplex_iff _).1 x.2) hβ he
    ((c.map (animatedAlgebras.ι k)).ofEq (congrArg Subtype.val hF.symm) rfl)
    (a.map (snd (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u}))
  refine ⟨edgeOfFullSubcomplex φ, homotopyHom_comp_of_components ?_ ?_⟩
  · refine homotopyHom_comp_congr (a := SSet.Edge.id B)
      (b := ((edgeOfFullSubcomplex φ).map (animatedModules.toAlgebra k)).ofEq hF rfl) (c := c)
      ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.id_comp _).trans
        (homotopyHom_eq_of_map_ι _ _ (homotopyHom_eq_congr h₁ rfl rfl))))
      (congrArg Prod.fst hε).symm rfl rfl
  · exact homotopyHom_comp_congr h₂ (congrArg Prod.snd hε).symm rfl rfl

/-- Only the identity of the free module fixes the algebra and the standard basis. -/
theorem eq_id_of_comp_algebraAndTuples_eq
    {φ : SSet.Edge (animatedModules.free m B) (animatedModules.free m B)}
    (h : homotopyHom ε ≫ homotopyHom (φ.map (algebraAndTuples k m)) = homotopyHom ε) :
    homotopyHom φ = 𝟙 _ := by
  have hF := animatedModules.toAlgebra_free m B
  have := quasicategory_tensorObj (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u}
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨s.map (fst (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u})⟩
  have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1
    ⟨s.map (snd (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u})⟩
  refine (homotopyHom_eq_of_map_ι φ (SSet.Edge.id _)
    (homotopyHom_eq_of_free (mapVertex_coordinates_comp m B) (mapVertex_eq_of_homOfVertex_eq rfl)
      ((vertex_mem_fullSubcomplex_iff _).1 (animatedModules.free m B).2) hβ he ?_ ?_)).trans
    (Truncated.HomotopyCategory.homMk_id _)
  · have h' : homotopyHom ((φ.map (animatedModules.toAlgebra k)).ofEq hF hF) =
        homotopyHom (SSet.Edge.id B) :=
      (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
        (Truncated.HomotopyCategory.homMk_id _).symm).trans (homotopyHom_comp_congr h₁
          (congrArg Prod.fst hε) rfl (congrArg Prod.fst hε)))
    refine homotopyHom_eq_congr (congrArg (mapHomotopyCategory ((truncation 2).map
      (animatedAlgebras.ι k))).map h') rfl ?_
    exact (congrArg (fun z => (SSet.Edge.map (SSet.Edge.id z) (animatedAlgebras.ι k)).edge)
      hF.symm).trans (congrArg ((animatedAlgebras.ι k).app _) (congrArg SSet.Edge.edge
        (SSet.Edge.map_id (animatedModules.free m B) (animatedModules.toAlgebra k)).symm))
  · refine (homotopyHom_comp_congr h₂ (congrArg Prod.snd hε) rfl (congrArg Prod.snd hε)).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))
    exact (Truncated.HomotopyCategory.homMk_id _).symm.trans (congrArg (fun e => homotopyHom e)
      ((congrArg (fun e => SSet.Edge.map e (SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (basisPair k m)))) (SSet.Edge.map_id (animatedModules.free m B)
          (animatedModules.ι k))).trans (SSet.Edge.map_id _ _)).symm)

/-- **The free module is universal** among all animated modules: maps out of it are the pairs of a
map of algebras and a tuple. -/
theorem isUniversalArrow_algebraAndTuples : IsUniversalArrow (algebraAndTuples k m) ε := by
  have := quasicategory_tensorObj (animatedAlgebras k) SSet.infinityCategoryOfSpaces.{u}
  have hS := FoundationalLemmas.SigmaInfinity.hasSmallFillers_spaces.{u}
  exact IsUniversalArrow.of_homotopyClasses.{u}
    (HasSmallFillers.prod (FurtherTheory.AnimatedColimits.hasSmallFillers k) hS)
    ((hS.functors (CoherentNerve.Subdiagram.small_opIndex _)).fullSubcomplex _)
    hasSmallLimits_animatedModules (preservesSmallLimits_algebraAndValue k _)
    (exists_comp_algebraAndTuples_eq hβ he hε) fun _ => eq_id_of_comp_algebraAndTuples_eq hβ he hε

end universal

/-- **The free module is universal** among the modules over an algebra: maps out of it are the
tuples. -/
theorem exists_isUniversalArrow_free {t : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (ht : IsStronglyFinal t) (h) :
    ∃ e : SSet.Edge t ((SSet.evalAt SSet.infinityCategoryOfSpaces.{u}
        (opVertex (basisPair k m))).app _ (animatedModules.free m B).1),
      IsUniversalArrow ((fibre (animatedModules.toAlgebra k) B).ι ≫ animatedModules.ι k ≫
        SSet.evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex (basisPair k m)))
          (d := ⟨animatedModules.free m B, h⟩) e := by
  obtain ⟨e₀, β, e, _, hβ, he⟩ := exists_edge_basis m B ht
  have := Cotangent.quasicategory_modulesOver B
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have := Cotangent.quasicategory_animatedAlgebras k
  let ε : SSet.Edge (X := animatedAlgebras k ⊗ SSet.infinityCategoryOfSpaces.{u}) (B, t)
      ((algebraAndTuples k m).app _ (animatedModules.free m B)) :=
    SSet.Edge.mk (X := animatedAlgebras k ⊗ SSet.infinityCategoryOfSpaces.{u})
      ((animatedAlgebras k).σ 0 B, e.edge)
      (Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) B) e.src_eq)
      (Prod.ext ((δ_comp_σ_self_apply (i := (0 : Fin 1)) B).trans
        (animatedModules.toAlgebra_free m B).symm) e.tgt_eq)
  exact ⟨e, IsUniversalArrow.fibre_of_pair (ε := ε) rfl
    (isUniversalArrow_algebraAndTuples hβ he rfl)⟩

end DerivedGeometry
