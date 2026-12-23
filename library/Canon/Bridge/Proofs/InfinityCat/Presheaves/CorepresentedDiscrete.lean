import Canon.Bridge.Proofs.InfinityCat.Presheaves.DiscreteUniversal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Bridge.Proofs.InfinityCat.Presheaves.NerveSmallness
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.DiscreteValuesComponents
import Canon.Lemmas.InfinityCat.EdgeFields
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.SpacesIsDiscrete

/-!
# Discrete values of corepresentable functors

The discrete spaces are those joined to discrete spaces of sets by invertible edges, and an edge
between two of them is invertible when it is bijective on the maps out of the point.  A functor
corepresented at an object of a full subcategory that is the nerve of a category has discrete
values on that subcategory.

See more: Lurie, *Higher topos theory*, Proposition 2.3.4.18 and Section 5.1.3.

## Main results

* `InfinityCat.isDiscrete_iff_exists_isInvertibleEdge`
* `InfinityCat.isInvertibleEdge_of_isDiscrete_of_bijective`
* `InfinityCat.isDiscrete_app_of_isUniversalArrow`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A space is discrete exactly when it is joined to the discrete space of a set by an invertible
edge. -/
theorem isDiscrete_iff_exists_isInvertibleEdge (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :
    SSet.infinityCategoryOfSpaces.IsDiscrete x ↔
      ∃ (T : Type u) (e : Edge x (discreteSpaceVertex T)), IsInvertibleEdge e := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine ⟨fun h => ⟨nerveEquiv (componentsMap.app _ x),
    (componentsEdge x).ofEq rfl
      (congrArg (discreteMap.app _) (nerveEquiv.symm_apply_apply _).symm), ?_⟩, ?_⟩
  · refine isInvertibleEdge_of_edge_eq (f := componentsEdge x) (edgeSimplex_ofEq _ _ _).symm
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_eq_app_σ _ x)
        (isInvertibleEdge_mk'_of_isInvertibleEdge (isInvertibleEdge_componentsTransformation x
          ((isDiscrete_iff_isHomotopyEquivalence_componentsUnit _ x rfl).1 h))))
  · rintro ⟨T, e, he⟩
    obtain ⟨I⟩ := he.nonempty_invStruct
    exact IsInvertibleEdge.isDiscrete
      (CoreKan.isInvertibleEdge_of_invStruct (e := I.inv) ⟨e, I.invHomId, I.homInvId⟩)
      ((isDiscrete_iff_isHomotopyEquivalence_componentsUnit
        (DerivedGeometry.discreteKanComplex.obj T) (discreteSpaceVertex T) rfl).2
        (isHomotopyEquivalence_componentsUnit_discrete T))

/-- An edge between discrete spaces that is bijective on the classes of maps out of the point is
invertible. -/
theorem isInvertibleEdge_of_isDiscrete_of_bijective
    [Quasicategory SSet.infinityCategoryOfSpaces.{u}]
    {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hx : SSet.infinityCategoryOfSpaces.IsDiscrete x)
    (hy : SSet.infinityCategoryOfSpaces.IsDiscrete y) (e : Edge x y)
    (h : Function.Bijective fun c : SSet.hoObj SSet.kanComplexNerve.point.{u} ⟶ SSet.hoObj x =>
      c ≫ HomotopyCategory.homMk e.toTruncated) : IsInvertibleEdge e := by
  obtain ⟨S, s, hs⟩ := (isDiscrete_iff_exists_isInvertibleEdge x).1 hx
  obtain ⟨T, t, ht⟩ := (isDiscrete_iff_exists_isInvertibleEdge y).1 hy
  obtain ⟨ε, -, hε⟩ := exists_isInvertibleEdge_point.{u}
  let P₀ := nerveEquiv (C := Type u) (componentsMap.app _ SSet.kanComplexNerve.point.{u})
  have hone : Nonempty (P₀ ≃ PUnit.{u + 1}) := by
    have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (hε.map componentsMap)
    exact ⟨((@asIso _ _ _ _ _ this).trans
      ((componentsConstantIso.app PUnit.{u + 1}))).toEquiv⟩
  obtain ⟨one⟩ := hone
  obtain ⟨hxinj, hxsurj⟩ := bijective_componentsOfEdge hε hs
  obtain ⟨hyinj, hysurj⟩ := bijective_componentsOfEdge hε ht
  have hcomp : ∀ {a b c : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (f : Edge a b) (g : Edge b c),
      ∃ r : Edge a c, HomotopyCategory.homMk f.toTruncated ≫
          HomotopyCategory.homMk (V := (truncation 2).obj SSet.infinityCategoryOfSpaces.{u})
            g.toTruncated =
        HomotopyCategory.homMk r.toTruncated ∧
          componentsOfEdge f ≫ componentsOfEdge g = componentsOfEdge r := fun f g => by
    obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
      (E := SSet.infinityCategoryOfSpaces.{u})
      (HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated)
    exact ⟨r, hr.symm, componentsOfEdge_comp hr.symm⟩
  have hbij : Function.Bijective (componentsOfEdge e) := by
    refine ⟨fun a a' haa => ?_, fun b => ?_⟩
    · obtain ⟨m, hm⟩ := hxsurj (↾fun _ => a)
      obtain ⟨m', hm'⟩ := hxsurj (↾fun _ => a')
      obtain ⟨r, hr, hrc⟩ := hcomp m e
      obtain ⟨r', hr', hrc'⟩ := hcomp m' e
      have hrr : componentsOfEdge r = componentsOfEdge r' := by
        rw [← hrc, ← hrc', hm, hm']
        exact ConcreteCategory.hom_ext _ _ fun _ => haa
      have := componentsOfEdge_congr (h.1 (hr.trans ((hyinj r r' hrr).trans hr'.symm)))
      rw [hm, hm'] at this
      exact congrArg (fun φ => φ (one.symm PUnit.unit)) this
    · obtain ⟨r, hr⟩ := hysurj (↾fun _ => b)
      obtain ⟨c, hc⟩ := h.2 (HomotopyCategory.homMk r.toTruncated)
      obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq c
      have hmr := (componentsOfEdge_comp hc).trans hr
      exact ⟨componentsOfEdge m (one.symm PUnit.unit),
        congrArg (fun φ => φ (one.symm PUnit.unit)) hmr⟩
  have : IsIso (componentsOfEdge e) := (isIso_iff_bijective _).2 hbij
  obtain ⟨hinjx, -⟩ := bijective_componentsOfEdge hs hs
  obtain ⟨hinjy, -⟩ := bijective_componentsOfEdge ht ht
  obtain ⟨-, hsurj⟩ := bijective_componentsOfEdge ht hs
  obtain ⟨m, hm⟩ := hsurj (inv (componentsOfEdge e))
  have hid : ∀ (z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌),
      componentsOfEdge (Edge.id z) = 𝟙 _ := fun z =>
    (congrArg nerve.homEquiv (Edge.map_id z componentsMap)).trans (nerve.homEquiv_id _)
  refine (CoreKan.isInvertibleEdge_iff_isIso e).2 ⟨HomotopyCategory.homMk m.toTruncated, ?_, ?_⟩
  · obtain ⟨r, hr, hrc⟩ := hcomp e m
    rw [hm, IsIso.hom_inv_id] at hrc
    rw [hr, hinjx r (Edge.id x) (hrc.symm.trans (hid x).symm)]
    exact HomotopyCategory.homMk_id _
  · obtain ⟨r, hr, hrc⟩ := hcomp m e
    rw [hm, IsIso.inv_hom_id] at hrc
    rw [hr, hinjy r (Edge.id y) (hrc.symm.trans (hid y).symm)]
    exact HomotopyCategory.homMk_id _

/-- **A functor corepresented at an object of a fully faithful nerve is discrete there.** -/
theorem isDiscrete_app_of_isUniversalArrow {E : Type (u + 1)} [Category.{u} E]
    {C : SSet.{u + 1}} [Quasicategory C] {m : (nerve E : SSet.{u + 1}) ⟶ C}
    (hm : InfinityCat.IsFullyFaithful m) {g : C ⟶ SSet.infinityCategoryOfSpaces.{u}} {z : E}
    {η : Edge (X := SSet.infinityCategoryOfSpaces.{u}) SSet.kanComplexNerve.point.{u}
      (g.app _ (m.app _ (nerveEquiv.symm z)))}
    (hη : IsUniversalArrow g η) (w : E) :
    SSet.infinityCategoryOfSpaces.IsDiscrete (g.app _ (m.app _ (nerveEquiv.symm w))) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let R : E ⥤ Type u := coyoneda.obj (op z)
  let e₀ := nerveArrow R (x := PUnit.{u + 1}) (z := z) (↾fun _ => 𝟙 z)
  have he₀ : IsUniversalArrow (nerveMap R) e₀ := by
    refine isUniversalArrow_of_bijective.{u, u} (D := E) (E := Type u) (P := nerveMap R) e₀
      fun y => ?_
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    refine (Function.Bijective.of_comp_iff _ (g := fun h : z ⟶ b => nerve.edgeMk h)
      ⟨fun h h' hh => (nerve.homEquiv_edgeMk h).symm.trans
          ((congrArg nerve.homEquiv hh).trans (nerve.homEquiv_edgeMk h')),
        nerve.edgeMk_surjective⟩).1 ?_
    let E₂ : (z ⟶ b) ≃ (PUnit.{u + 1} ⟶ R.obj b) :=
      { toFun := fun s => ↾fun _ => s
        invFun := fun φ => φ PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun h : z ⟶ b => nerve.homEquiv e₀ ≫
        nerve.homEquiv ((nerve.edgeMk h).map (nerveMap R))) = fun h => E₂ h := funext fun h => by
      refine (congrArg₂ (· ≫ ·) ((nerve.homEquiv_apply e₀).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
        (nerve.homEquiv_edgeMk_map_nerveMap h R)).trans ?_
      exact ConcreteCategory.hom_ext _ _ fun _ => Category.id_comp h
    show Function.Bijective (fun h : z ⟶ b => _)
    exact (congrArg Function.Bijective hfun).mpr E₂.bijective
  obtain ⟨η₀, hη₀⟩ := exists_isUniversalArrow_comp_discreteMap (D := (nerve E : SSet.{u + 1})) he₀
  have hgm : IsUniversalArrow (m ≫ g) (d := nerveEquiv.symm z) η :=
    IsUniversalArrow.comp_of_compStruct hη
      (isUniversalArrow_id_of_isHomotopyEquivalence m fun y => isFullyFaithful_iff.1 hm _ y)
      ((Edge.CompStruct.compId η).ofEq rfl (congrArg Edge.edge (Edge.map_id _ g)).symm rfl)
  have hN := areNaturallyEquivalent_of_isUniversalArrow_point (hasSmallSimplices_nerve E) hgm hη₀
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent hN (nerveEquiv.symm w)
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  exact (isDiscrete_iff_exists_isInvertibleEdge _).2
    ⟨R.obj w, e.ofEq rfl (congrArg (discreteMap.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)),
      isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

end InfinityCat

end
