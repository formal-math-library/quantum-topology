import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PairFamily
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.SheafEdges

/-!
# The homotopy from pairs of lines to their products

The natural maps from the pairs of lines over the points of the plane to their products along a map
of positions form a homotopy of families of modules, constant on the algebras and over the edge of
the map of positions.

## Main definitions and results

* `LanglandsStatement.PlanePoint.pairHomotopy β`: the homotopy, with `pairHomotopy_toAlgebra`,
  `pairHomotopy_toNFin` and `pairHomotopy_app_edge`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.PlanePoint

variable {k : Type u} [CommRing k] {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n)

/-- The homotopy from the pairs of lines to their products. -/
def pairHomotopy : SimplicialNerve (ForgetEnrichment SSet.{u} (PlanePoint k)) ⊗ Δ[1] ⟶
    moduleFamily k :=
  transformation _ (isNatural_pairMap β)

/-- The value of a map of lines between two ends. -/
theorem endApp_pairMap (i j : Fin 2) (h : i ≤ j)
    {X Y : ForgetEnrichment SSet.{u} (PlanePoint k)} {d : SimplexCategoryᵒᵖ}
    (q : (sHom X Y).obj d) :
    ((moduleTuplesToAlgebras k).map _ _).app d (endApp (F₀ := toLines (k := k) (𝟙 (FinPtd.of.{u}
      2)))
      (F₁ := toLines β) (fun X => pairMap β (ForgetEnrichment.to SSet.{u} X).alg) i j h q) =
        sCast (by fin_cases i <;> rfl) (by fin_cases j <;> rfl)
          (show (sHom (ForgetEnrichment.to SSet.{u} X).alg (ForgetEnrichment.to SSet.{u}
            Y).alg).obj d
            from (show (paths _ _ : SSet.{u}).obj d from q).1.1.1.1) := by
  fin_cases i <;> fin_cases j
  · exact Subtype.ext (lineSimplex_spec _ _ _).1
  · let ψ : (sHom (ForgetEnrichment.to SSet.{u} X).alg (ForgetEnrichment.to SSet.{u} Y).alg).obj d
      :=
      (show (paths (ForgetEnrichment.to SSet.{u} X) (ForgetEnrichment.to SSet.{u} Y) :
        SSet.{u}).obj d
        from q).1.1.1.1
    have h₁ : sComp (C := (moduleTuples k).Obj) (linesSimplex (𝟙 (FinPtd.of.{u} 2)) q)
        (constSimplex (pairMap β (ForgetEnrichment.to SSet.{u} Y).alg) d) =
          lineSimplex (sComp ψ (sId _ d)) _ _ :=
      (congrArg (sComp (C := (moduleTuples k).Obj) (linesSimplex (𝟙 (FinPtd.of.{u} 2)) q))
        (constSimplex_pairMap β (ForgetEnrichment.to SSet.{u} Y).alg d)).trans
          (lineSimplex_comp _ _ _ _ _ _)
    refine (congrArg (((moduleTuplesToAlgebras k).map _ _).app d) h₁).trans ?_
    exact (Subtype.ext (lineSimplex_spec _ _ _).1).trans (sComp_id ψ)
  · exact absurd h (by decide)
  · exact Subtype.ext (lineSimplex_spec _ _ _).1

/-- The algebras of the lines. -/
theorem pairHomotopy_toAlgebra : pairHomotopy β ≫ moduleFamilyToAlgebra k =
    CartesianMonoidalCategory.fst _ _ ≫ mapOfEnriched ((toLeft k).comp SSet (CyclePoint.toAlgebras
      k)) := by
  ext d ⟨S, τ⟩
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (ForgetEnrichment SSet.{u} (PlanePoint k)) := S
  have h (i : Fin 2) (X : ForgetEnrichment SSet.{u} (PlanePoint k)) :
      (moduleTuplesToAlgebras k).obj (endValue (toLines (𝟙 (FinPtd.of.{u} 2))) (toLines β) i X) =
        (ForgetEnrichment.to SSet.{u} X).alg := by fin_cases i <;> rfl
  refine functor_ext_values (fun a => h (stdSimplex.asOrderHom τ a.down) (T.obj ⟨a⟩)) fun a b e s
    => ?_
  exact (congrArg (sCast _ _) (endApp_pairMap β _ _ _ _)).trans (sCast_sCast _ _ _ _ _)

/-- The map of positions of a vertex of maps. -/
theorem toFinPtd_map_symm {X Y : (moduleTuples k).Obj} (F : (sHom X Y) _⦋0⦌) :
    (moduleTuplesToFinPtd k).map ((homEquiv' X Y).symm F) = (F.1.app (op ⦋0⦌) (𝟙 _)).indexHom :=
  congrArg (fun θ => (F.1.app (op ⦋0⦌) θ).indexHom) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The products of lines keep their positions. -/
theorem toLines_toNFin : mapOfEnriched (toLines (k := k) β) ≫ moduleFamilyToNFin k =
    SSet.const (NFin.pt.{u + 1} n) := by
  ext d S
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (ForgetEnrichment SSet.{u} (PlanePoint k)) := S
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ (Category.id_comp _ |>.trans (Category.comp_id _)).symm
  have hij : ULift.up.{u} i ≤ ULift.up j := ULift.up_le.mpr (leOfHom f)
  let q : (paths (ForgetEnrichment.to SSet.{u} (T.obj ⟨⟨i⟩⟩))
      (ForgetEnrichment.to SSet.{u} (T.obj ⟨⟨j⟩⟩)) : SSet.{u}).obj (op ⦋0⦌) :=
    (T.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ (edgePath _ _ hij))
  refine (congrArg (moduleTuplesToFinPtd k).map (underlying_map (T.comp SSet (toLines β))
    (edgePath _ _ hij))).trans ?_
  exact (toFinPtd_map_symm _).trans (lineSimplex_spec q.1.1.1.1 (𝟙 (FinPtd.of.{u} n))
    fun l => ∏ j ∈ Koszul.fibre β l, values q j).2.1

/-- The edge of the homotopy at a point. -/
theorem pairHomotopy_app_edge (S : (SimplicialNerve (ForgetEnrichment SSet.{u} (PlanePoint k)))
  _⦋0⦌) :
    (pairHomotopy β).app (op ⦋1⦌) ((SimplicialNerve _).σ 0 S, yonedaEquiv (𝟙 Δ[1])) =
      (ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁
        (pairMap β (ForgetEnrichment.to SSet.{u} (S.obj ⟨⟨0⟩⟩)).alg)) := by
  have h : yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})) = stdSimplex.objMk₁ 1 := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  exact (congrArg (fun z => (pairHomotopy β).app (op ⦋1⦌) ((SimplicialNerve _).σ 0 S, z)) h).trans
    (transformation_app_edge _ (isNatural_pairMap β) S)

/-- The map of positions of the map from the pairs of lines. -/
theorem toFinPtd_map_pairMap (R : (semifreeAlgebras k).Obj) :
    (moduleTuplesToFinPtd k).map (pairMap β R) =
      (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of n from β) :=
  (toFinPtd_map_symm _).trans (lineSimplex_spec (sId R (op ⦋0⦌)) β fun _ => 1).2.1

/-- The homotopy lies over the map of positions. -/
theorem pairHomotopy_toNFin : pairHomotopy (k := k) β ≫ moduleFamilyToNFin k =
    CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm
      (nerve.edgeMk (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of n from β)).edge := by
  have : NFin.{u + 1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun S => ?_
  · refine (congrArg (· ≫ moduleFamilyToNFin k) (ι₀_comp_transformation _
      (isNatural_pairMap β))).trans ((toLines_toNFin _).trans ?_)
    exact ((ι₀_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (SSet.Edge.src_eq _))).symm
  · refine (congrArg (· ≫ moduleFamilyToNFin k) (ι₁_comp_transformation _
      (isNatural_pairMap β))).trans ((toLines_toNFin _).trans ?_)
    exact ((ι₁_snd_yonedaEquiv_symm _).trans (congrArg SSet.const (SSet.Edge.tgt_eq _))).symm
  · refine (congrArg ((moduleFamilyToNFin k).app _) (pairHomotopy_app_edge β S)).trans ?_
    refine (toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k) 1 _).trans ?_
    let c := (nerve.edgeMk (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of n from β)).edge
    have hc : (CartesianMonoidalCategory.snd (SimplicialNerve (ForgetEnrichment SSet.{u}
        (PlanePoint k))) Δ[1] ≫ yonedaEquiv.symm c).app (op ⦋1⦌)
          ((SimplicialNerve _).σ 0 S, yonedaEquiv (𝟙 Δ[1])) = c := yonedaEquiv_symm_app_id c
    refine Eq.trans ?_ hc.symm
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_ ((Category.id_comp _).trans
      (Category.comp_id _)).symm)
    exact toFinPtd_map_pairMap β _

end LanglandsStatement.PlanePoint
