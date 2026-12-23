import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.FibrewiseCartesian.CoreFibration
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeFibreFunctor
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeMappingFunctor
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictPullback
import Canon.InfinityCat.ConeLeg
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# The limit of a diagram of infinity-categories

For a diagram of infinity-categories and a vertex `x`, the universal strict cones give a natural
map from the spaces of maps into the infinity-categories of cones to the cones with apex `x` over
the pullbacks of the diagram.  Both sides are glued from simplices, restriction to boundaries is
a Kan fibration on both, and over a simplex both restrict by weak equivalences to the first
vertex, where the map is a weak equivalence.  So it is one for every shape, and the cone of the
universal strict cone is a limit.

## Main definitions and results

* `InfinityCat.CatLimits.coneComparison`: the natural map.
* `InfinityCat.CatLimits.isWeakEquivalence_toConeFibre`: it is a weak equivalence for all shapes.
* `InfinityCat.CatLimits.universalLimit p`: the limit of a diagram of infinity-categories.

See more: Lurie, *Higher topos theory*, Section 3.3.3.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite Limits SSet
  CoherentNerve HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet.coneSlice (point homSpace)

namespace InfinityCat.CatLimits

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
  (x : CatInfty.{u} _⦋0⦌)

instance (C : (Over K)ᵒᵖ) : KanComplex ((coneMappingFunctor p (point x)).obj C) :=
  (SSet.Ulift.kanComplex_iff.{u + 1} _).2 (CatObj.kanComplex_sHom _ _)

/-- The map to the cones with apex `x` given by the universal strict cone. -/
noncomputable def coneComparisonApp (A : Over K) :
    (coneMappingFunctor p (point x)).obj (op A) ⟶
      (coneFibreFunctor.{u, u + 1} p x).obj (op A) :=
  (coneStrictCone (pullDiagram p A.hom)).toConeFibre (a := coneVertex (pullDiagram p A.hom)) x ≫
    toFibreObj.{u, u + 1} p x A

theorem coneComparisonApp_ι (A : Over K) :
    coneComparisonApp p x A ≫ fibreι.{u, u + 1} p x A =
      (coneStrictCone (pullDiagram p A.hom)).toConeFibre (a := coneVertex (pullDiagram p A.hom))
        x ≫ Subcomplex.ι _ :=
  (Category.assoc _ _ _).trans (congrArg _ (toFibreObj_ι.{u, u + 1} p x A))

/-- Strict cones with the same values, one over a diagram and one over its restriction to a
smaller shape, give maps that agree up to restriction of cones. -/
theorem toConeFibre_ι_coneRestrict {L L' : SSet.{u}} {b : CatInfty.{u} _⦋0⦌} (f : L' ⟶ L)
    {P : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ CatInfty.{u}}
    {P' : SSet.uliftFunctor.{u + 1, u}.obj L' ⟶ CatInfty.{u}}
    (h : SSet.uliftFunctor.{u + 1, u}.map f ≫ P = P')
    (U : StrictCone P (b.obj ⟨⟨0⟩⟩)) (U' : StrictCone P' (b.obj ⟨⟨0⟩⟩))
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : L'.obj e) (j : ULift.{u} (Fin (e.unop.len + 1)))
      (d : SimplexCategoryᵒᵖ)
      (s : (Chains (⊥ : WithBot (ULift.{u} (Fin (e.unop.len + 1)))) ↑j).obj d),
      (⟨_, U'.app σ j s⟩ : Σ Y : CatObj.{u}, (sHom (b.obj ⟨⟨0⟩⟩) Y).obj d) =
        ⟨_, (U.restrict f).app σ j s⟩) :
    U'.toConeFibre x ≫ Subcomplex.ι _ =
      U.toConeFibre x ≫ Subcomplex.ι _ ≫ SSet.coneRestrict _ h := by
  subst h
  obtain rfl : U' = U.restrict f := by
    ext e σ j d s
    exact eq_of_heq (Sigma.mk.inj_iff.1 (hU e σ j d s)).2
  refine (StrictCone.toConeFibre_comp_coneSpaceMap U x f).symm.trans ?_
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _).symm

/-- The comparison is natural in the shape. -/
theorem coneComparisonApp_naturality {A B : Over K} (g : B ⟶ A) :
    (coneMappingFunctor p (point x)).map g.op ≫ coneComparisonApp p x B =
      coneComparisonApp p x A ≫ (coneFibreFunctor.{u, u + 1} p x).map g.op := by
  refine (cancel_mono (fibreι.{u, u + 1} p x B)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coneComparisonApp_ι p x B)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (coneFibreFunctor_map_ι.{u, u + 1} p x g)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (coneComparisonApp_ι p x A)).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans (congrArg (· ≫ Subcomplex.ι _)
    (StrictCone.toConeFibre_precomp (a := coneVertex (pullDiagram p A.hom))
      (a' := coneVertex (pullDiagram p B.hom)) (coneStrictCone (pullDiagram p B.hom)) x
      (pulledConeMap p g) (CatObj.postcomp (point x) (pulledConeMap p g))
      (CatObj.postcomp_app (point x) (pulledConeMap p g))).symm) ?_
  exact (toConeFibre_ι_coneRestrict (b := coneVertex (pullDiagram p A.hom)) x g.left
    (uliftMap_comp_pullDiagram p g) (coneStrictCone (pullDiagram p A.hom)) _
    fun e σ j d s => coneStrictCone_restrict_app g.left (uliftMap_comp_pullDiagram p g)
      σ j s).trans (Category.assoc _ _ _).symm

/-- The comparison of maps into cones with cones with apex `x`, natural in the shape. -/
noncomputable def coneComparison :
    coneMappingFunctor p (point x) ⟶ coneFibreFunctor.{u, u + 1} p x where
  app C := coneComparisonApp p x C.unop
  naturality _ _ g := coneComparisonApp_naturality p x g.unop

/-- Restriction to the boundary of a simplex is an isofibration on the spaces of maps into
cones. -/
theorem isIsofibration_coneMappingFunctor_boundary {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    InfinityCat.IsIsofibration ((coneMappingFunctor p (point x)).map (boundaryOver s).op) := by
  let F := (coneLimFunctor p).map (boundaryOver s).op
  have h : F = coneRestrict p (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι s := by
    ext d c
    exact coneLim_ext fun e σ j d' v t =>
      coneLimMap_leg _ (uliftMap_comp_pullDiagram p (boundaryOver s)) c σ j v t
  have hF : InfinityCat.IsIsofibration F := h ▸ isIsofibration_coneRestrict p s _
  have := hF.2.2.1
  have hfib : Fibration (CatObj.postcomp (point x) (pulledConeMap p (boundaryOver s).op.unop)) := by
    refine fibration_coreMap_ihom_map F (fun a e ha he => ?_) (point x).carrier
    obtain ⟨I⟩ := he
    obtain ⟨a', e', ⟨I'⟩, he'⟩ := hF.2.2.2 a _ (Edge.mk e ha rfl) ⟨I.ofEq rfl⟩
    exact ⟨e'.edge, e'.src_eq, he', ⟨I'.ofEq rfl⟩⟩
  have : Fibration ((coneMappingFunctor p (point x)).map (boundaryOver s).op) :=
    SSet.Ulift.fibration_map.{u + 1} _
  exact isIsofibration_of_fibration _

/-- The comparison is a weak equivalence over a simplex. -/
theorem isWeakEquivalence_coneComparison_simplex {n : ℕ} (s : (Δ[n] : SSet.{u}) ⟶ K) :
    Canon.IsWeakEquivalence ((coneComparison p x).app (op (Over.mk s))) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  let g : Over.mk (firstVertexMap n ≫ s) ⟶ Over.mk s := Over.homMk (firstVertexMap n)
  have hpt : Canon.IsWeakEquivalence
      ((coneComparison p x).app (op (Over.mk (firstVertexMap n ≫ s)))) :=
    have := isIso_toFibreObj.{u, u + 1} p x (Over.mk (firstVertexMap n ≫ s))
    (isWeakEquivalence_toConeFibre_point (pullDiagram p (firstVertexMap n ≫ s)) x).comp
      (.of_isIso (toFibreObj.{u, u + 1} p x (Over.mk (firstVertexMap n ≫ s))))
  have hF : Canon.IsWeakEquivalence ((coneMappingFunctor p (point x)).map g.op) := by
    have h : (coneLimFunctor p).map g.op = coneRestrict p (firstVertexMap n) s := by
      ext d c
      exact coneLim_ext fun e σ j d' v t =>
        coneLimMap_leg _ (uliftMap_comp_pullDiagram p g) c σ j v t
    have he : IsEquivalence ((coneLimFunctor p).map g.op) :=
      h ▸ isEquivalence_coneRestrict_firstVertex p s
    change Canon.IsWeakEquivalence
      (SSet.uliftFunctor.{u + 1, u}.map (CatObj.postcomp (point x) (pulledConeMap p g)))
    rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
      Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
      ← HigherCat.Bridge.isWeakEquivalence_iff]
    exact CatObj.isWeakEquivalence_postcomp _ he
  have hG := isWeakEquivalence_coneFibreFunctor_map_firstVertex.{u, u + 1} p x s
  exact (Canon.IsWeakEquivalence.comp_iff_left hG).1
    ((coneComparison p x).naturality g.op ▸ hF.comp hpt)

/-- The comparison is a weak equivalence for every shape. -/
theorem isWeakEquivalence_coneComparison (A : Over K) :
    Canon.IsWeakEquivalence ((coneComparison p x).app (op A)) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← isEquivalence_iff_isWeakEquivalence]
  refine isEquivalence_app_of_simplices (coneComparison p x)
    (isGluedOnSimplices_coneMappingFunctor p (point x))
    (isGluedOnSimplices_coneFibreFunctor p x)
    (fun n s => isIsofibration_coneMappingFunctor_boundary p x s)
    (fun n s =>
      have : Mono (boundaryOver s).left := inferInstanceAs (Mono ∂Δ[n].ι)
      isIsofibration_coneFibreFunctor_map p x _) (fun n s => ?_) A
  rw [isEquivalence_iff_isWeakEquivalence, ← HigherCat.Bridge.isWeakEquivalence_iff]
  exact isWeakEquivalence_coneComparison_simplex p x s

/-- The universal strict cone over a diagram of infinity-categories gives weak equivalences from
the spaces of maps into the infinity-category of cones to the cones with a given apex. -/
theorem isWeakEquivalence_toConeFibre :
    Canon.IsWeakEquivalence ((coneStrictCone p).toConeFibre (a := coneVertex p) x) := by
  suffices h : ∀ P : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u},
      P = pullDiagram p (𝟙 K) →
      Canon.IsWeakEquivalence ((coneStrictCone P).toConeFibre (a := coneVertex P) x) from
    h p (by rw [pullDiagram, CategoryTheory.Functor.map_id, Category.id_comp])
  rintro P rfl
  have := isIso_toFibreObj.{u, u + 1} p x (Over.mk (𝟙 K))
  exact (Canon.IsWeakEquivalence.comp_iff_left
    (.of_isIso (toFibreObj.{u, u + 1} p x (Over.mk (𝟙 K))))).1
      (isWeakEquivalence_coneComparison p x (Over.mk (𝟙 K)))

/-- The cone of the universal strict cone over a diagram of infinity-categories is a limit. -/
theorem isLimitOfDiagram_coneStrictCone :
    IsLimitOfDiagram p ((StrictCone.coneMap (a := coneVertex p) (coneStrictCone p)).app _
      (overVertex.idVertex (coneVertex p))) :=
  have : Quasicategory (SimplicialNerve CatObj.{u}) := quasicategory_catInfty
  have : ∀ y, KanComplex (homSpace y (coneVertex p)) := fun _ =>
    (SSet.Ulift.kanComplex_iff.{u + 1} _).2 (CatObj.kanComplex_sHom _ _)
  StrictCone.isLimitOfDiagram_of_isWeakEquivalence_toConeFibre (a := coneVertex p)
    (coneStrictCone p) fun y => isWeakEquivalence_toConeFibre p y

/-- The limit of a diagram of infinity-categories: the infinity-category of cones with the cone
of the universal strict cone. -/
noncomputable def universalLimit : DiagramLimit p :=
  ⟨_, isLimitOfDiagram_coneStrictCone p⟩

end InfinityCat.CatLimits
