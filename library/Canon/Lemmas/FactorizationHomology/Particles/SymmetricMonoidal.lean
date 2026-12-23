import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.InertFunctor
import Canon.Lemmas.FactorizationHomology.Particles.Covers
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.Inclusion
import Canon.Lemmas.InfinityCat.CatInftyTimes.Operations

/-!
# Configurations of particles as a symmetric monoidal functor

The configurations of particles on a disjoint union of surfaces are the product of those on its
parts, so they are a symmetric monoidal functor from surfaces to spaces.

## Main results

* `FactorizationHomology.ParticleKind.isSymMonFunctor_toSpaces`
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {X Y : Families s} {f : X ⟶ Y}

variable (f) in
/-- The morphism of families of spaces that a morphism of families of surfaces gives. -/
theorem underlying_ofFamilies_map_hom : ((CoherentNerve.underlying K.ofFamilies).map f).hom =
    K.configMap (CoherentNerve.constSimplex f (op ⦋0⦌)) := by
  rw [CoherentNerve.underlying_map, CoherentNerve.constSimplex_zero]
  exact (SSet.unitHomEquiv _).apply_symm_apply _

/-- The functor lies over pointed finite sets. -/
theorem toSpaces_comp_proj : K.toSpaces ≫ SpacesTimes.proj = (Mfld2Op.{0} s).2 := by
  ext d S
  refine FurtherTheory.GluedHomology.toNerveApp_comp_enriched K.ofFamilies
    (OperadicNerve.Fam.isConstantOnEdges_indexFunctor _ _)
    SpaceFamily.isConstantOnEdges_indexFunctor (CategoryTheory.Functor.hext (fun _ => rfl)
      fun X Y f => heq_of_eq ?_) d.unop.len S
  exact (congrArg Sigma.fst (K.underlying_ofFamilies_map_hom f)).trans
    (congrArg OperadicNerve.Fam.Hom.index (OperadicNerve.Fam.simplexMap_constSimplex f _ _))

/-- A morphism whose sources cover its targets goes to a strictly coCartesian morphism. -/
theorem isStrictlyCoCartesian_ofFamilies_map (hf : ∀ j, Covers f j) :
    CoherentNerve.IsStrictlyCoCartesian SpaceFamily.indexFunctor
      ((CoherentNerve.underlying K.ofFamilies).map f) := by
  refine SpaceFamily.isStrictlyCoCartesian_homMk
    (e := ((CoherentNerve.underlying K.ofFamilies).map f).hom) ?_
  rw [K.underlying_ofFamilies_map_hom]
  let G := CoherentNerve.constSimplex f (op ⦋0⦌)
  refine CatFamily.isStrictlyCoCartesian_of_isIso (K.configMap G) fun j => ?_
  have : ∀ c, IsIso ((CatFamily.operation (K.configMap G) j).app c) := fun c => by
    let φ : op ⦋0⦌ ⟶ c := (c.unop.const ⦋0⦌ 0).op
    have hG (p) : OperadicNerve.Fam.simplexMap ((sHom X Y).map φ G) p = f :=
      (congrArg (fun H => OperadicNerve.Fam.simplexMap H p)
        (CoherentNerve.map_constSimplex f φ)).trans
          (OperadicNerve.Fam.simplexMap_constSimplex f c p)
    rw [isIso_iff_bijective]
    exact (congrArg Function.Bijective (funext fun x =>
      CatFamily.operation_app (K.configMap G) j φ x)).mpr
        ((hf j).bijective_images (K := K) hG (index_map G φ))
  exact NatIso.isIso_of_isIso_app _

/-- Configurations of particles are a symmetric monoidal functor. -/
theorem isSymMonFunctor_toSpaces :
    IsSymMonFunctor (Mfld2Op.{0} s).2 SpacesTimes.proj K.toSpaces := by
  refine ⟨K.toSpaces_comp_proj, fun e he => ?_⟩
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  choose Z inc _ hZ using fun j : Fin Y.1 =>
    exists_isDisjointUnion (U := Surface.forget.{0} s) (Surface.continuous_comp.{0} s)
      (fun _ => True)
      ⟨(Surface.plane.{0} s).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun W => Surface.nonempty_unique_hom_of_isEmpty _ W⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      {i : Fin X.1 // OperadicNerve.Fam.Hom.index F i = some j} (fun i => X.2 i)
      fun _ => trivial
  let P := OperadicNerve.Fam.pushHom X (OperadicNerve.Fam.Hom.index F) Z inc hZ
  have hP (j : Fin Y.1) : Covers P j := fun y => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((hZ j).2.2.1.symm ▸ Set.mem_univ y)
    exact ⟨i.1, inc j i, OperadicNerve.Fam.pushHom_apply_of_eq_some X _ Z inc hZ i.2, hi⟩
  have : SSet.Quasicategory NFin.{1} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{1}))
  have : SSet.Quasicategory (Mfld2Op.{0} s).1 := inferInstanceAs
    (SSet.Quasicategory (OperadicNerve (Surface.forget.{0} s) (Surface.continuous_comp.{0} s)))
  refine ComplementaryLemmas.InertFunctor.isCoCartesianEdge_app
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _)
    SpacesTimes.isCoCartesianFibration_proj.1 K.toSpaces
    (OperadicNerve.isCoCartesianEdge_edge_pushHom X _ Z inc hZ) ?_ he
    ((OperadicNerve.δ_one_edge F).trans (OperadicNerve.δ_one_edge P).symm) ?_
  · refine (congrArg (IsCoCartesianEdge SpacesTimes.proj)
      (ComplementaryLemmas.InertFunctor.mapOfEnriched_app_mk₁ K.ofFamilies P)).mpr ?_
    exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ _
      SpaceFamily.isConstantOnEdges_indexFunctor SpacesTimes.proj (fun _ _ => rfl) _
        (K.isStrictlyCoCartesian_ofFamilies_map hP)
  · exact (OperadicNerve.proj_app_edge P).trans ((congrArg (fun α => ComposableArrows.mk₁ α)
      (OperadicNerve.Fam.index_pushHom X _ Z inc hZ)).trans (OperadicNerve.proj_app_edge F).symm)

end FactorizationHomology.ParticleKind

end
