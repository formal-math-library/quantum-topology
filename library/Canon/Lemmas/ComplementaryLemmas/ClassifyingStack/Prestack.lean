import Canon.Lemmas.ComplementaryLemmas.ClassifyingStack.Transition
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Isomorphisms of torsors glue

For a covering family `f i : X i ⟶ S` the isomorphisms between two torsors over `S` are those of
their descent data. So the isomorphisms between two torsors form a sheaf.

## Main definitions

* `ComplementaryLemmas.SheafTorsor.Members f`: the objects over the members of a family over `S`.

## Main results

* `ComplementaryLemmas.SheafTorsor.isPrestack_pseudofunctor`: **isomorphisms of torsors glue.**
-/

noncomputable section

universe t w v u

open CategoryTheory Bicategory Opposite CategoryTheory.PresheafOfGroups Pseudofunctor

namespace ComplementaryLemmas.SheafTorsor

attribute [local instance] groupoid mulActionSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒢 : Cᵒᵖ ⥤ GrpCat.{w}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The objects over the members of a family over `S`, with all maps over `S` between them. -/
abbrev Members (f : ∀ i, X i ⟶ S) :=
  InducedCategory (Over S) fun x : Σ i, Over (X i) ↦ (Over.map (f x.1)).obj x.2

/-- The objects over the members of a family over `S`, as objects over `S`. -/
abbrev membersFunctor (f : ∀ i, X i ⟶ S) : Members f ⥤ Over S := inducedFunctor _

/-- If the family covers `S`, then every object over `S` is covered by objects over the members. -/
theorem isCoverDense_membersFunctor (hf : Sieve.ofArrows X f ∈ J S) :
    (membersFunctor f).IsCoverDense (J.over S) where
  is_cover T := by
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ (J.pullback_stable T.hom hf)
    intro Z c hc
    obtain ⟨i, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hc
    rw [Sieve.overEquiv_iff]
    exact ⟨⟨⟨i, Over.mk b⟩, Over.homMk (𝟙 Z) ((Category.id_comp _).trans hb.symm),
      Over.homMk c hb, Over.OverMorphism.ext (Category.id_comp c)⟩⟩

/-- Isomorphisms of torsors that agree on the members of a covering family are equal. -/
theorem map_toDescentData_injective (hf : Sieve.ofArrows X f ∈ J S)
    (P Q : (pseudofunctor J 𝒢).obj (.mk (op S))) :
    Function.Injective (((pseudofunctor J 𝒢).toDescentData f).map : (P ⟶ Q) → _) := by
  have := isCoverDense_membersFunctor hf
  intro e e' h
  have h' (i : ι) (U : Over (X i)) : sectionMap e ((Over.map (f i)).obj U) =
      sectionMap e' ((Over.map (f i)).obj U) :=
    congrArg (fun φ ↦ sectionMap (DescentData.Hom.hom φ i) U) h
  refine hom_ext fun T x ↦ ?_
  refine Functor.IsCoverDense.ext (membersFunctor f) ⟨(torsor Q).obj, (torsor Q).isSheaf⟩ T
    fun Y g ↦ ?_
  have hn (e : P ⟶ Q) : (torsor Q).obj.map g.op (sectionMap e T x) =
      sectionMap e _ ((torsor P).obj.map g.op x) :=
    (ConcreteCategory.congr_hom (sectionMap_naturality e g) x).symm
  exact (hn e).trans ((ConcreteCategory.congr_hom (h' Y.1 Y.2) _).trans (hn e').symm)

/-- Isomorphisms of torsors over the members of a covering family that agree where the members meet
come from an isomorphism over `S`. -/
theorem map_toDescentData_surjective (hf : Sieve.ofArrows X f ∈ J S)
    (P Q : (pseudofunctor J 𝒢).obj (.mk (op S))) :
    Function.Surjective (((pseudofunctor J 𝒢).toDescentData f).map : (P ⟶ Q) → _) := by
  have := isCoverDense_membersFunctor hf
  intro φ
  let G := membersFunctor f
  let i : G.op ⋙ (torsor P).obj ≅ G.op ⋙ (torsor Q).obj :=
    NatIso.ofComponents (fun Y ↦ (SheafTorsor.Iso.iso (φ.hom Y.unop.1)).app (op Y.unop.2)) (by
      intro Y Z g
      ext x
      have h := ConcreteCategory.congr_hom (transition_naturality φ g.unop.hom) x
      exact (congrArg _ (transition_ofObj P g.unop.hom x).symm).trans
        (h.trans (transition_ofObj Q g.unop.hom _)))
  let e := Functor.IsCoverDense.Types.presheafIso (K := J.over S) (G := G)
    (ℱ := ⟨(torsor P).obj, (torsor P).isSheaf⟩) (ℱ' := ⟨(torsor Q).obj, (torsor Q).isSheaf⟩) i
  have he {T : Over S} {Y : Members f} (g : G.obj Y ⟶ T) (x : (torsor P).obj.obj (op T)) :
      (torsor Q).obj.map g.op (e.hom.app (op T) x) =
        sectionMap (φ.hom Y.1) Y.2 ((torsor P).obj.map g.op x) :=
    Functor.IsCoverDense.Types.appHom_restrict (K := J.over S) (G := G)
      (ℱ' := ⟨(torsor Q).obj, (torsor Q).isSheaf⟩) i.hom g.op x
  refine ⟨homMk e fun T γ x ↦ ?_, DescentData.hom_ext fun j ↦ hom_ext fun U x ↦ ?_⟩
  · refine Functor.IsCoverDense.ext G ⟨(torsor Q).obj, (torsor Q).isSheaf⟩ T fun Y g ↦ ?_
    refine (he g _).trans (Eq.trans ?_ (map_smul_sections g γ _).symm)
    rw [map_smul_sections, he]
    exact sectionMap_smul _ _ _ _
  · have h := he (Y := ⟨j, U⟩) (𝟙 ((Over.map (f j)).obj U)) x
    exact (ConcreteCategory.congr_hom ((torsor Q).obj.map_id _) _).symm.trans
      (h.trans (congrArg _ (ConcreteCategory.congr_hom ((torsor P).obj.map_id _) _)))

variable (J 𝒢) in
/-- **Isomorphisms of torsors glue**: the isomorphisms between the restrictions of two torsors over
`S` form a sheaf on the objects over `S`. -/
theorem isPrestack_pseudofunctor : (pseudofunctor J 𝒢).IsPrestack J :=
  IsPrestack.of_isPrestackFor fun S R hR ↦ by
    rw [isPrestackFor_iff, Functor.FullyFaithful.nonempty_iff_map_bijective]
    have h : Sieve.ofArrows _ (fun f : R.arrows.category ↦ f.obj.hom) ∈ J S := by
      rwa [Sieve.ofArrows_category', Sieve.generate_sieve]
    exact fun P Q ↦ ⟨map_toDescentData_injective h P Q, map_toDescentData_surjective h P Q⟩

end ComplementaryLemmas.SheafTorsor
