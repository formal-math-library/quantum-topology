import Canon.DerivedGeometry.FibreProductMap
import Canon.Lemmas.DerivedGeometry.IntegralTransform.MonoidalPullback
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.PathFibreProduct.StrictCones

/-!
# Sheaves on strict and homotopy fibre products

A map of prestacks that is a trivial fibration on points, or a section of one, is an equivalence
on quasi-coherent sheaves.  So a strict fibre product along a map that is a left fibration on
points has the sheaves of the fibre product by paths, and a prestack those of the path
replacement of any map out of it.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_of_rlp`
* `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_incl`
* `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_lift_left`,
  `DerivedGeometry.Prestack.isEquivalence_qcohHo_map_lift_right`
-/

universe u

open CategoryTheory Limits SSet Simplicial

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {X U V T : Prestack k}

/-- Pullback along a map that is a trivial fibration on points is an equivalence of sheaves. -/
theorem isEquivalence_qcohHo_map_of_rlp (φ : T ⟶ X)
    (hφ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points φ)) :
    (qcohHo.map φ.op).toFunctor.IsEquivalence := by
  refine InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_underlying_pullback_of_fibrewise φ fun A => ?_)
  let s := SSet.const (X := Δ[0]) A
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (f' := pullback.fst T.proj s) (f := pullback.fst X.proj s) ?_ hφ)
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback X.proj s)
  convert IsPullback.of_hasPullback T.proj s using 1
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  · exact Hom.points_proj φ

/-- Pullback along a section of a map that is a trivial fibration on points is an equivalence of
sheaves. -/
theorem isEquivalence_qcohHo_map_of_section (φ : T ⟶ X) (s : X ⟶ T) (hs : s ≫ φ = 𝟙 X)
    (hφ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points φ)) :
    (qcohHo.map s.op).toFunctor.IsEquivalence := by
  have := isEquivalence_qcohHo_map_of_rlp φ hφ
  have : ((qcohHo.map φ.op).toFunctor ⋙ (qcohHo.map s.op).toFunctor).IsEquivalence := by
    rw [← Cat.Hom.comp_toFunctor, ← qcohHo.map_comp, ← op_comp, hs, op_id, qcohHo.map_id]
    exact inferInstanceAs (𝟭 _).IsEquivalence
  exact Functor.isEquivalence_of_comp_left (qcohHo.map φ.op).toFunctor _

/-- A prestack has the sheaves of the path replacement of a map out of it. -/
theorem isEquivalence_qcohHo_map_incl (g : U ⟶ V) :
    (qcohHo.map (pathReplacement.incl g).op).toFunctor.IsEquivalence :=
  isEquivalence_qcohHo_map_of_section _ _ (pathReplacement.incl_snd g)
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property)

variable {f : X ⟶ V} {g : U ⟶ V} (a : T ⟶ X) (b : T ⟶ U)

/-- Along a map `f` that is a left fibration on points a strict fibre product has the sheaves of
the fibre product. -/
theorem isEquivalence_qcohHo_map_lift_left (hf : SSet.leftFibrations f.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g) :
    (qcohHo.map (fibreProduct.lift a b w).op).toFunctor.IsEquivalence := by
  obtain ⟨Q, p, q, s, hp, hq, hsp, hsq⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_left
    a.hom b.hom X.property V.property hf h (congrArg InducedCategory.Hom.hom w)
  have hQ : SSet.leftFibrations Q.hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _
      (fun _ _ i hi => hp i (by
        cases hi; exact MorphismProperty.monomorphisms.infer_property _)) T.property
  let Q' : Prestack k := ⟨Q, hQ⟩
  let p' : Q' ⟶ T := ObjectProperty.homMk p
  let q' : Q' ⟶ fibreProduct f g := ObjectProperty.homMk q
  let s' : T ⟶ Q' := ObjectProperty.homMk s
  have := isEquivalence_qcohHo_map_of_rlp q' hq
  have := isEquivalence_qcohHo_map_of_section p' s' (ObjectProperty.hom_ext _ hsp) hp
  have e : fibreProduct.lift a b w = s' ≫ q' := ObjectProperty.hom_ext _ hsq.symm
  rw [e, op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]
  infer_instance

/-- Along a map `g` that is a left fibration on points a strict fibre product has the sheaves of
the fibre product. -/
theorem isEquivalence_qcohHo_map_lift_right (hg : SSet.leftFibrations g.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g) :
    (qcohHo.map (fibreProduct.lift a b w).op).toFunctor.IsEquivalence := by
  obtain ⟨Q, p, q, s, hp, hq, hsp, hsq⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_right
    a.hom b.hom U.property V.property hg h (congrArg InducedCategory.Hom.hom w)
  have hQ : SSet.leftFibrations Q.hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _
      (fun _ _ i hi => hp i (by
        cases hi; exact MorphismProperty.monomorphisms.infer_property _)) T.property
  let Q' : Prestack k := ⟨Q, hQ⟩
  let p' : Q' ⟶ T := ObjectProperty.homMk p
  let q' : Q' ⟶ fibreProduct f g := ObjectProperty.homMk q
  let s' : T ⟶ Q' := ObjectProperty.homMk s
  have := isEquivalence_qcohHo_map_of_rlp q' hq
  have := isEquivalence_qcohHo_map_of_section p' s' (ObjectProperty.hom_ext _ hsp) hp
  have e : fibreProduct.lift a b w = s' ≫ q' := ObjectProperty.hom_ext _ hsq.symm
  rw [e, op_comp, qcohHo.map_comp, Cat.Hom.comp_toFunctor]
  infer_instance

end DerivedGeometry.Prestack
