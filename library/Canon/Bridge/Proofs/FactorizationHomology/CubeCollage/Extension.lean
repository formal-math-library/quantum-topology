import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.OfNerveSection

/-!
# The extension of an algebra over cubes to all families of pieces

A section over families of cubes, with values in a good symmetric monoidal quasicategory,
extends to cubes and families of pieces so that its value at every family is a colimit, kept by
every map of the diagram, over the cubes over it, as soon as the active cubes over every family
are sifted and weakly contractible.

## Main results

* `FactorizationHomology.CubeCollage.exists_extension`
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite

universe u

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon Canon.coherentNerve Canon.RelativeExtension

variable {n : ℕ} {m : SimplexCategoryᵒᵖ} {S : SymmetricMonoidalQuasicategory.{u + 1}}

/-- The families of cubes as a property of vertices, in the universe of the values. -/
def IsCubesPoint (v : (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌) : Prop :=
  IsCubesVertex v.down

/-- A family of pieces as a vertex, in the universe of the values. -/
abbrev familyPoint (X : FrFam.{0} n) : (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌ :=
  ⟨familyVertex X⟩

theorem not_isCubesPoint_familyPoint (X : FrFam.{0} n) :
    ¬ IsCubesPoint (familyPoint.{u} X) :=
  not_isCubesVertex_familyVertex X

/-- A vertex which is no family of cubes is a family of pieces. -/
theorem exists_eq_familyPoint (v : (SSet.uliftFunctor.{u, 0}.obj (nerve n)) _⦋0⦌)
    (h : ¬ IsCubesPoint v) : ∃ X, v = familyPoint X := by
  obtain ⟨v⟩ := v
  obtain ⟨l, hl⟩ | ⟨X, hX⟩ : (∃ l, point v = cubesObj n l) ∨ ∃ X, point v = familyObj X := by
    rcases point v with l | X
    exacts [Or.inl ⟨l, rfl⟩, Or.inr ⟨X, rfl⟩]
  · exact (h (show IsCubes (point v) by rw [hl]; exact isCubes_cubesObj l)).elim
  · exact ⟨X, congrArg ULift.up (vertex_ext hX)⟩

/-- A section on the families of cubes as a partial section. -/
def cubesPartialSection (D : NerveSection ((cubesPart n).ι ≫ (toGamma n).toNerve) S.diagram) :
    PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {m} σ =>
      σ ∈ ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)).fullSubcomplex_o IsCubesPoint).obj m :=
  PartialSection.ofNerveSection (p₀ := (toGamma n).toNerve) (j := (cubesPart n).ι) D
    (fun _ => Subtype.val_injective) fun σ h => ⟨⟨σ.down, fun i => h i⟩, rfl⟩

/-- The active cubes over a family, in the universe of the values, in all cubes over it. -/
abbrev activeIncl (X : FrFam.{0} n) :
    SSet.uliftFunctor.{u, 0}.obj (activeSlice X : SSet.{0}) ⟶
      (RelativeExtension.slice IsCubesPoint (familyPoint.{u} X) : SSet.{u}) :=
  SSet.uliftFunctor.{u, 0}.map (SSet.Subcomplex.homOfLE (activeSlice_le X)) ≫
    sliceUp IsCubesVertex (familyVertex X)

theorem rightAnodyne_activeIncl (X : FrFam.{0} n) :
    SSet.rightAnodyne (activeIncl.{u} X) := by
  have : IsIso (sliceUp.{u} IsCubesVertex (familyVertex X)) := isIso_sliceUp _ _
  have h := SSet.rightAnodyne.of_isIso (sliceUp.{u} IsCubesVertex (familyVertex X))
  exact SSet.rightAnodyne.comp_mem _ _
    (SSet.rightAnodyne_uliftFunctor_map (rightAnodyne_activeSlice X)) h

open SSet in
/-- The diagram of a section on the cubes over a family has a colimit kept by every map of the
diagram, if the active cubes over it are sifted and weakly contractible. -/
theorem exists_isColimitCylinder_cubesSlice (hS : S.IsGood)
    (D : NerveSection ((cubesPart n).ι ≫ (toGamma n).toNerve) S.diagram) (X : FrFam.{0} n)
    (hK : IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice X : SSet.{0})))
    (hK' : IsWeakEquivalence (terminal.from (activeSlice X : SSet.{0}))) :
    ∃ k z, ι₀ ≫ k = sliceDiagram _ (cubesPartialSection D) (familyPoint X) (𝟙 _) ∧
      ∀ c (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ c),
        IsColimitCylinder (k ≫ S.diagram.map h) ((S.diagram.map h).app _ z) := by
  have := S.isQuasicategory
  let d := sliceDiagram _ (cubesPartialSection D) (familyPoint X) (𝟙 _)
  obtain ⟨η, hη⟩ := hS.exists_isColimitCocone_level (m := X.card) hK (activeIncl X ≫ d)
  obtain ⟨H, hH⟩ := coconeSpace_o.exists_ofHomotopy_eq η
  rw [← hH] at hη
  have : Mono (activeIncl.{u + 1} X) :=
    rightAnodyne_le_monomorphisms _ (rightAnodyne_activeIncl.{u + 1} X)
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne (activeIncl X)
    (rightAnodyne_activeIncl X) d H.h₀ H.h₁
  refine ⟨k, η.apex, hk₀, fun c h => ?_⟩
  have hc := hS.preservesColimitOf_map hK hK' h (activeIncl X ≫ d) H.h η.apex H.h₀
    ((isColimitCylinder_iff H).2 hη)
  refine (IsColimitCylinder.precomp_iff_rightAnodyne ?_ (activeIncl X)
    (rightAnodyne_activeIncl X)).1 ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk₁)).trans (const_comp _ _)
  · exact (congrArg (fun f => IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ S.diagram.map h) hk))).mpr hc

/-- A section on the families of cubes extends to cubes and families of pieces with colimit
cocones at every family, if the active cubes over every family are sifted and weakly
contractible. -/
theorem exists_extension (hS : S.IsGood)
    (D : NerveSection ((cubesPart n).ι ≫ (toGamma n).toNerve) S.diagram)
    (hsift : ∀ X : FrFam.{0} n,
      SSet.IsSifted_o (SSet.uliftFunctor.{u, 0}.obj (activeSlice X : SSet.{0})))
    (hcontr : ∀ X : FrFam.{0} n,
      IsWeakEquivalence (terminal.from (activeSlice X : SSet.{0}))) :
    ∃ Φ : PartialSection (upMap.{u + 1} (toGamma n).toNerve) S.diagram fun {_} _ => True,
      Φ.toNerveSection.pullback (cubesPart n).ι = D ∧
      ∀ (X : FrFam.{0} n) c
        (h : vertexObj (upMap.{u + 1} (toGamma n).toNerve) (familyPoint X) ⟶ c),
        SSet.IsColimitCylinder (sliceCocone _ (P := IsCubesPoint) Φ (familyPoint X) h)
          (vertexValue _ Φ (familyPoint X) h) := by
  have hX : SSet.Quasicategory (SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)) :=
    SSet.quasicategory_uliftFunctor (nerve n)
  obtain ⟨Φ, hΦ, hcol⟩ := @RelativeExtension.exists_extension _ _ _
    (upMap.{u + 1} (toGamma n).toNerve) _ _ hX S.isQuasicategory (cubesPartialSection D)
      fun x hx => by
        obtain ⟨X, rfl⟩ := exists_eq_familyPoint x hx
        exact exists_isColimitCylinder_cubesSlice hS D X (hsift X) (hcontr X)
  refine ⟨Φ, ?_, fun X => hcol _ (not_isCubesPoint_familyPoint X)⟩
  refine NerveSection.ext (funext₂ fun m σ => ?_)
  let y : (over (upMap.{u + 1} (toGamma n).toNerve) _ : SSet.{u + 1}).obj m :=
    RelativeExtension.mk (upMap.{u + 1} (toGamma n).toNerve) (m := m) ⟨σ.1⟩ (𝟙 _)
  have hy : under y ∈
      ((SSet.uliftFunctor.{u + 1, 0}.obj (nerve n)).fullSubcomplex_o IsCubesPoint).obj m :=
    fun i => σ.2 i
  refine (hΦ _ y hy).trans
    ((PartialSection.ofNerveSection_val (p₀ := (toGamma n).toNerve) (j := (cubesPart n).ι)
      D (fun _ => Subtype.val_injective) (fun τ h => ⟨⟨τ.down, fun i => h i⟩, rfl⟩) y hy σ
        rfl).trans ?_)
  show (S.diagram.map (eqToHom rfl ≫ lastHom y)).app m _ = _
  refine ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg S.diagram.map ?_).trans (S.diagram.map_id _)) m) _
  exact (Category.id_comp _).trans (lastHom_mk _ _)

end FactorizationHomology.CubeCollage
