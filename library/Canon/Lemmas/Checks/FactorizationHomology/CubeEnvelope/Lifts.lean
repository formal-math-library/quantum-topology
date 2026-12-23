/-
Lifts of little cubes to families of unions of cubes.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Pairs
import Canon.Lemmas.InfinityCat.LittleCubesOperad

/-!
# Lifts to families of unions of cubes

Over a map of pointed sets the morphisms of families of unions of cubes are the little cubes over
it.  So a simplicial set of little cubes over a map of pointed sets lifts to the morphisms of
`Pair n`, in one way.

## Main results

* `Checks.CubeEnvelope.hom_ext_toCubes`: the lift is unique.
* `Checks.CubeEnvelope.exists_comp_toCubes`: the lift exists.
* `Checks.CubeEnvelope.index_chain_cubes`: all little cubes between two vertices of a simplex have
  one map of pointed sets.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- The little cubes of a simplex of morphisms at a point of the simplex. -/
abbrev cubesAt {X Y : Pair n} {d : SimplexCategoryᵒᵖ}
    (s : (SimplicialCategory.sHom X.cubes Y.cubes).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : CubeFam.Hom n X.size Y.size :=
  TopCat.toSSetObjEquiv (TopCat.of (X.cubes ⟶ Y.cubes)) d s t

/-- The map of pointed sets of a simplex of morphisms at a point of the simplex. -/
abbrev indexAt {X Y : Pair n} {d : SimplexCategoryᵒᵖ} (s : (SimplicialCategory.sHom X Y).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) : Fin X.card → Option (Fin Y.card) :=
  OperadicNerve.Fam.Hom.index
    (OperadicNerve.Fam.simplexMap (X := X.family) (Y := Y.family) s t)

/-- Morphisms with the same little cubes and the same map of pointed sets are equal. -/
theorem forget_injective {X Y : Pair n} {F G : X.family ⟶ Y.family}
    (h : OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G)
    (h' : CubeObj.forget X.number Y.number F = CubeObj.forget X.number Y.number G) : F = G := by
  obtain ⟨φ, hφ⟩ := CubeObj.exists_forget_homeomorph X.number Y.number
    (OperadicNerve.Fam.Hom.index G)
  exact congrArg Subtype.val (φ.injective (a₁ := ⟨F, h⟩) (a₂ := ⟨G, rfl⟩)
    (Subtype.ext ((hφ ⟨F, h⟩).trans (h'.trans (hφ ⟨G, rfl⟩).symm))))

/-- Maps to the morphisms are determined by the little cubes and the maps of pointed sets. -/
theorem hom_ext_toCubes {X Y : Pair n} {K : SSet.{0}} {l l' : K ⟶ SimplicialCategory.sHom X Y}
    (h : l ≫ (toCubes n).map X Y = l' ≫ (toCubes n).map X Y)
    (hi : ∀ d (e : K.obj d) t, indexAt (l.app d e) t = indexAt (l'.app d e) t) : l = l' := by
  ext d e
  refine OperadicNerve.Fam.simplexMap_injective (X := X.family) (Y := Y.family)
    (ContinuousMap.ext fun t => forget_injective (hi d e t) ?_)
  exact congrArg (fun f => cubesAt (X := X) (Y := Y) (f.app d e) t) h

/-- Maps to the little cubes over a map of pointed sets lift. -/
theorem exists_comp_toCubes {X Y : Pair n} (β : Fin X.card → Option (Fin Y.card)) {K : SSet.{0}}
    (g : K ⟶ SimplicialCategory.sHom X.cubes Y.cubes)
    (hg : ∀ d (e : K.obj d) t c,
      ((cubesAt (g.app d e) t).index c).map Y.index = β (X.index c)) :
    ∃ l : K ⟶ SimplicialCategory.sHom X Y, l ≫ (toCubes n).map X Y = g ∧
      ∀ d (e : K.obj d) t, indexAt (l.app d e) t = β := by
  obtain ⟨φ, hφ⟩ := CubeObj.exists_forget_homeomorph X.number Y.number β
  have hg' : ∀ d (e : K.obj d) t c, ((cubesAt (g.app d e) t).index c).map
      (fun c' => (Y.number.symm c').1) = β (X.number.symm c).1 := fun d e t c => by
    rw [X.number_symm_fst, ← hg d e t c]
    exact congrArg (fun f => Option.map f _) (funext Y.number_symm_fst)
  let E : ∀ (d : SimplexCategoryᵒᵖ) (_ : K.obj d),
      C(stdSimplex ℝ (Fin (d.unop.len + 1)), TopCat.of (X.family ⟶ Y.family)) := fun d e =>
    ⟨fun t => (φ.symm ⟨cubesAt (g.app d e) t, hg' d e t⟩).1,
      continuous_subtype_val.comp (φ.symm.continuous.comp
        ((TopCat.toSSetObjEquiv (TopCat.of (X.cubes ⟶ Y.cubes)) d (g.app d e)).continuous.subtype_mk
          (hg' d e)))⟩
  have hE : ∀ d (e : K.obj d) t, CubeObj.forget X.number Y.number (E d e t) =
      cubesAt (g.app d e) t := fun d e t =>
    (hφ _).symm.trans (congrArg Subtype.val (φ.apply_symm_apply _))
  let l : K ⟶ SimplicialCategory.sHom X Y :=
    { app := fun d => ↾fun e => (TopCat.toSSetObjEquiv (TopCat.of (X.family ⟶ Y.family)) d).symm
        (E d e)
      naturality := fun d d' f => by
        ext e
        apply (TopCat.toSSetObjEquiv (TopCat.of (X.family ⟶ Y.family)) d').injective
        ext t
        have h : cubesAt (g.app d' (K.map f e)) t =
            cubesAt (g.app d e) (stdSimplex.map f.unop t) := by
          rw [NatTrans.naturality_apply g f e]
          rfl
        exact congrArg (fun c => (φ.symm c).1) (Subtype.ext h) }
  refine ⟨l, ?_, fun d e t => ?_⟩
  · ext d e
    apply (TopCat.toSSetObjEquiv (TopCat.of (X.cubes ⟶ Y.cubes)) d).injective
    ext t
    exact hE d e t
  · exact (φ.symm ⟨cubesAt (g.app d e) t, hg' d e t⟩).2

section Chains

variable {J : Type} [LinearOrder J] {a b : J} (h : a ≤ b) (d : SimplexCategoryᵒᵖ)
  (v : (CoherentNerve.Chains a b).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1)))

include h

/-- All little cubes between two vertices of a simplex have the same map of pointed sets. -/
theorem index_chain_cubes (S : EnrichedFunctor SSet.{0} (SimplicialThickening J) (CubeFam n)) :
    CubeFam.Hom.index (k := n) (m := S.obj ⟨a⟩) (n := S.obj ⟨b⟩)
      (TopCat.toSSetObjEquiv (TopCat.of (S.obj ⟨a⟩ ⟶ S.obj ⟨b⟩)) d ((S.map ⟨a⟩ ⟨b⟩).app d v) t) =
    (CoherentNerve.orderFunctor (CubeFam.isConstantOnEdges_indexFunctor n) S).map (homOfLE h) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1
      (convex_stdSimplex ℝ (Fin (d.unop.len + 1))).isPreconnected
  have hloc := (show IsLocallyConstant fun f : S.obj ⟨a⟩ ⟶ S.obj ⟨b⟩ => CubeFam.Hom.index f from
    CubeFam.isLocallyConstant_hom_index _ _).comp_continuous
      (TopCat.toSSetObjEquiv (TopCat.of (S.obj ⟨a⟩ ⟶ S.obj ⟨b⟩)) d
        ((S.map ⟨a⟩ ⟨b⟩).app d v)).continuous
  refine (hloc.apply_eq_of_preconnectedSpace t
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ d.unop 0) default)).trans ?_
  refine Eq.trans ?_ (CoherentNerve.map_app_vertex_eq_map_edgePath
    (CubeFam.isConstantOnEdges_indexFunctor n) S h
      ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op v))
  rw [NatTrans.naturality_apply]
  refine congrArg CubeFam.Hom.index ?_
  exact (CubeFam.homEquiv'_symm_eq ((SimplicialCategory.sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).map
    (SimplexCategory.const ⦋0⦌ d.unop 0).op ((S.map ⟨a⟩ ⟨b⟩).app d v))).symm

end Chains

end Checks.CubeEnvelope
