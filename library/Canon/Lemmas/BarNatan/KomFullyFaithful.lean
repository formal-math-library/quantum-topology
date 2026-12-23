/-
A fully faithful functor reflects homotopy equivalences of formal complexes.
-/
import Canon.Lemmas.BarNatan.OperationBaseChange
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MatEquivalence

/-!
# Formal complexes under a fully faithful functor

A fully faithful additive functor `F` is also fully faithful on complexes of formal direct sums,
and it reflects their homotopies.  So two such complexes are isomorphic, or homotopy equivalent, if
their images are.

## Main results

* `BarNatan.nonempty_homotopy_iff_map`: homotopies.
* `BarNatan.nonempty_homotopyEquiv_iff_map`: homotopy equivalences of complexes.
* `BarNatan.nonempty_komH_iso_iff_komMapMat`: homotopy equivalences of formal complexes.
-/

open CategoryTheory

namespace BarNatan

section Homotopy

variable {V W : Type*} [Category V] [Category W] [Preadditive V] [Preadditive W]
  (F : V ⥤ W) [F.Additive] [F.Full] [F.Faithful] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex V c}

/-- A fully faithful additive functor reflects homotopies of chain maps. -/
theorem nonempty_homotopy_iff_map {f g : K ⟶ L} :
    Nonempty (Homotopy f g) ↔ Nonempty (Homotopy ((F.mapHomologicalComplex c).map f)
      ((F.mapHomologicalComplex c).map g)) := by
  refine ⟨fun ⟨h⟩ => ⟨F.mapHomotopy h⟩, fun ⟨h⟩ => ?_⟩
  have hs : ∀ i j, ∃ k : K.X i ⟶ L.X j, F.map k = h.hom i j := fun i j => F.map_surjective _
  choose k hk using hs
  refine ⟨⟨k, fun i j hij => F.map_injective ?_, fun i => F.map_injective ?_⟩⟩
  · rw [F.map_zero]
    exact (hk i j).trans (h.zero i j hij)
  · refine (h.comm i).trans ?_
    rw [F.map_add, F.map_add]
    refine congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)
    · exact ((F.map_comp _ _).trans (congrArg (F.map _ ≫ ·) (hk _ _))).symm
    · exact ((F.map_comp _ _).trans (congrArg (· ≫ F.map _) (hk _ _))).symm

/-- A fully faithful additive functor reflects homotopy equivalence of complexes. -/
theorem nonempty_homotopyEquiv_iff_map :
    Nonempty (HomotopyEquiv K L) ↔ Nonempty (HomotopyEquiv ((F.mapHomologicalComplex c).obj K)
      ((F.mapHomologicalComplex c).obj L)) := by
  refine ⟨fun ⟨h⟩ => ⟨F.mapHomotopyEquiv h⟩, fun ⟨h⟩ => ?_⟩
  set M := F.mapHomologicalComplex c
  obtain ⟨f, hf⟩ := M.map_surjective h.hom
  obtain ⟨g, hg⟩ := M.map_surjective h.inv
  obtain ⟨h₁⟩ : Nonempty (Homotopy (f ≫ g) (𝟙 K)) := (nonempty_homotopy_iff_map F).2
    ⟨(Homotopy.ofEq ((M.map_comp f g).trans (congrArg₂ (· ≫ ·) hf hg))).trans
      (h.homotopyHomInvId.trans (Homotopy.ofEq (M.map_id K).symm))⟩
  obtain ⟨h₂⟩ : Nonempty (Homotopy (g ≫ f) (𝟙 L)) := (nonempty_homotopy_iff_map F).2
    ⟨(Homotopy.ofEq ((M.map_comp g f).trans (congrArg₂ (· ≫ ·) hg hf))).trans
      (h.homotopyInvHomId.trans (Homotopy.ofEq (M.map_id L).symm))⟩
  exact ⟨⟨f, g, h₁, h₂⟩⟩

end Homotopy

universe v u u'

variable {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'} [Category.{v} B]
  [Preadditive B] (G : A ⥤ B) [G.Additive]

instance komMapMat_faithful [G.Faithful] : (komMapMat G).Faithful where
  map_injective {K L} f g h := by
    refine ObjectProperty.hom_ext _ ?_
    exact (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map_injective
      (congrArg (fun x => x.hom) h)

instance komMapMat_full [G.Full] [G.Faithful] : (komMapMat G).Full where
  map_surjective {K L} f := by
    obtain ⟨g, hg⟩ := (G.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).map_surjective f.hom
    exact ⟨⟨g⟩, ObjectProperty.hom_ext _ hg⟩

/-- **A fully faithful functor reflects homotopy equivalence of formal complexes.** -/
theorem nonempty_komH_iso_iff_komMapMat [G.Full] [G.Faithful] {K L : Kom (Mat_ A)} :
    Nonempty ((⟨K⟩ : KomH (Mat_ A)) ≅ ⟨L⟩) ↔
      Nonempty ((⟨(komMapMat G).obj K⟩ : KomH (Mat_ B)) ≅ ⟨(komMapMat G).obj L⟩) := by
  rw [KomH.nonempty_iso_iff, KomH.nonempty_iso_iff]
  exact nonempty_homotopyEquiv_iff_map G.mapMat_

end BarNatan
