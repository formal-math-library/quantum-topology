import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.KanNerveConstColimit
import Canon.Lemmas.SSet.UliftUniverse
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# Colimits of the point on a small space

A small Kan complex `M` is the space of maps from the point to some space, so the constant diagram
at the point of shape `M` has a colimit by a cocone whose adjoint is a weak equivalence to the
mapping space.  As two colimits differ by an invertible morphism, the adjoint of every colimit
cocone of this diagram is a weak equivalence.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.9.

## Main results

* `InfinityCat.exists_weakEquivalence_pointFamily`
* `InfinityCat.isWeakEquivalence_of_isColimitCocone_pointFamily`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd lift)

universe w v u

noncomputable section

namespace SSet

/-- The simplices of maps out of a one-point simplicial set are the simplices of the target. -/
def pointsIso (Z X : SSet.{v}) [∀ c, Unique (Z.obj c)] : sHom Z X ≅ X :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := pointValue
        invFun := pointSimplex
        left_inv := pointSimplex_pointValue
        right_inv := pointValue_pointSimplex })
    fun θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg pointValue ((congrArg ((sHom Z X).map θ) (pointSimplex_pointValue x).symm).trans
        (pointSimplex_map θ (pointValue x)))).trans (pointValue_pointSimplex _)

end SSet

namespace InfinityCat

open MapSpace

variable {C M : SSet.{u}} [SSet.Quasicategory C] {c y y' : C _⦋0⦌}

/-- Composing families of arrows with an invertible edge at their end is a homotopy equivalence
of mapping spaces. -/
theorem exists_postcomp_isHomotopyEquivalence (e : SSet.Edge y y') (he : IsInvertibleEdge e) :
    ∃ p : SSet.mapSpace C c y ⟶ SSet.mapSpace C c y',
      InfinityFoundations.IsHomotopyEquivalence p ∧
      ∀ {N : SSet.{u}} (ψ : N ⟶ SSet.mapSpace C c y),
        MapSpace.cls ψ ≫ edgeCls e N = MapSpace.cls (ψ ≫ p) := by
  have hpost : ∀ {a b : C _⦋0⦌} (k : SSet.Edge a b),
      ∃ p : SSet.mapSpace C c a ⟶ SSet.mapSpace C c b, ∀ {N : SSet.{u}}
        (ψ : N ⟶ SSet.mapSpace C c a), MapSpace.cls ψ ≫ edgeCls k N = MapSpace.cls (ψ ≫ p) := by
    intro a b k
    obtain ⟨h, h₀, h₁, hh⟩ :=
      MapEdge.exists_cls_eq (MapSpace.cls (𝟙 (SSet.mapSpace C c a)) ≫ edgeCls k _)
    obtain ⟨p, rfl⟩ := exists_family_eq h h₀ h₁
    obtain ⟨σ, e₂, e₀, e₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hh.symm
    refine ⟨p, fun ψ ↦ (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨ψ ▷ _ ≫ σ, ?_, ?_, ?_⟩⟩
    · rw [whisker_exchange_assoc, e₂, ← family_comp, Category.comp_id]
    · rw [whisker_exchange_assoc, e₀, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, e₁, ← family_comp]
  obtain ⟨g, l, ⟨sg⟩, ⟨sl⟩⟩ := he
  obtain ⟨p, hp⟩ := hpost e
  obtain ⟨pg, hpg⟩ := hpost g
  obtain ⟨pl, hpl⟩ := hpost l
  have hcomp : ∀ {a b : C _⦋0⦌} {k : SSet.Edge a b} {m : SSet.Edge b a}
      (_ : SSet.Edge.CompStruct k m (SSet.Edge.id a))
      {q : SSet.mapSpace C c a ⟶ SSet.mapSpace C c b}
      {r : SSet.mapSpace C c b ⟶ SSet.mapSpace C c a}
      (_ : ∀ {N : SSet.{u}} (ψ : N ⟶ SSet.mapSpace C c a),
        MapSpace.cls ψ ≫ edgeCls k N = MapSpace.cls (ψ ≫ q))
      (_ : ∀ {N : SSet.{u}} (ψ : N ⟶ SSet.mapSpace C c b),
        MapSpace.cls ψ ≫ edgeCls m N = MapSpace.cls (ψ ≫ r)),
      MapSpace.cls (q ≫ r) = MapSpace.cls (𝟙 (SSet.mapSpace C c a)) := by
    intro a b k m s q r hq hr
    have h₁ := hq (𝟙 (SSet.mapSpace C c a))
    rw [Category.id_comp] at h₁
    rw [← hr q, ← h₁, Category.assoc, edgeCls_comp s, edgeCls_id, Category.comp_id]
  have h₁ := hcomp sg hp hpg
  have h₂ := hcomp sl hpl hp
  refine ⟨p, (isHomotopyEquivalence_iff p).2 ⟨pg, h₁, ?_⟩, hp⟩
  have e₁ : MapSpace.cls (pl ≫ p ≫ pg) = MapSpace.cls pl := by
    simpa only [Category.comp_id] using comp_cls_eq h₁ pl
  have e₂ : MapSpace.cls (pl ≫ p ≫ pg) = MapSpace.cls pg := by
    simpa only [Category.assoc, Category.id_comp] using cls_comp_eq h₂ pg
  exact (cls_comp_eq (e₂.symm.trans e₁) p).trans h₂

section Spaces

variable (M : SSet.{w + 1}) [SSet.KanComplex M] [∀ n, Small.{w} (M.obj n)]

/-- A small Kan complex is the space of maps from the point to some space, by the adjoint of a
colimit cocone of the constant diagram at the point. -/
theorem exists_weakEquivalence_pointFamily :
    ∃ (z : SSet.kanComplexNerve.{w} _⦋0⦌)
      (θ : M ⟶ SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point z),
      HigherCat.IsWeakEquivalence θ ∧ IsColimitCocone (MapSpace.family θ) z := by
  obtain ⟨K, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{w + 1, w} M
  have hK : SSet.KanComplex K :=
    (SSet.Ulift.kanComplex_iff.{w + 1, w} K).1 (Canon.kanComplex_of_iso e.symm)
  let Z := SSet.kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩
  let P : ObjectProperty.FullSubcategory fun Y : SSet.{w} ↦ KanComplex Y := ⟨K, hK⟩
  let _ : ∀ c, Unique (Z.obj.obj c) := fun c ↦
    { default := SSet.stdSimplex.const 0 0 c
      uniq := fun _ ↦ SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _ }
  let i : M ≅ CoherentNerve.liftedHom Z P :=
    e.symm ≪≫ SSet.uliftFunctor.{w + 1, w}.mapIso (SSet.pointsIso Z.obj K).symm
  obtain ⟨ν, hνw, hν⟩ := KanExtensions.exists_isColimitCocone_points
    (KanExtensions.detectsByPoints_fullSubcategory Z) P
  rw [show SSet.kanComplexNerve.point = CoherentNerve.vertexOf Z from
    KanNerveConstColimit.eq_vertexOf _]
  refine ⟨CoherentNerve.vertexOf P, i.hom ≫ ν, (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.of_isIso _).comp hνw), ?_⟩
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  rw [MapSpace.family_comp, isColimitCocone_iff_isColimitCylinder]
  exact Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso i.hom
    (isColimitCocone_iff_isColimitCylinder.1 hν)

/-- The adjoint of a colimit cocone of the constant diagram at the point on a small Kan complex is
a weak equivalence. -/
theorem isWeakEquivalence_of_isColimitCocone_pointFamily {z : SSet.kanComplexNerve.{w} _⦋0⦌}
    (θ : M ⟶ SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point z)
    (hθ : IsColimitCocone (MapSpace.family θ) z) : HigherCat.IsWeakEquivalence θ := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨z₀, θ₀, hθ₀, h₀⟩ := exists_weakEquivalence_pointFamily M
  obtain ⟨e, he⟩ := h₀.exists_cls_comp_constCls_eq (MapSpace.ι₀_family θ₀)
    (MapSpace.ι₁_family θ₀) (MapSpace.cls θ)
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (MapSpace.ι₀_family θ₀)
    (MapSpace.ι₁_family θ₀) (MapSpace.ι₀_family θ) (MapSpace.ι₁_family θ) e he
  have hei : IsInvertibleEdge e := by
    have h := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (MapSpace.ι₀_family θ₀)
      (MapSpace.ι₁_family θ₀)).1 h₀
    have h' := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (MapSpace.ι₀_family θ)
      (MapSpace.ι₁_family θ)).1 hθ
    exact isInvertibleEdge_of_edge_eq
      (f := v.map (altSlice.forget _)) hv ((h.isInvertibleEdge h' v).map _)
  obtain ⟨p, hp, hpc⟩ := exists_postcomp_isHomotopyEquivalence e hei
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff (θ₀ ≫ p) θ).2 ((hpc θ₀).symm.trans he)
  obtain ⟨q, ⟨H₁⟩, ⟨H₂⟩⟩ := hp
  exact HigherCat.IsWeakEquivalence.of_homotopyClass_eq
    (hθ₀.comp (HigherCat.isWeakEquivalence_of_homotopyInverse p q
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₁)
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H₂)))
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H)

end Spaces

end InfinityCat
