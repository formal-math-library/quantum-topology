import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.InfinityCat.CoherentNerveZero
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Quotient squares of modules

In the coherent nerve of the semifree modules a module without generators is a zero object, and
the square of a quotient by cells `L ⟶ K ⟶ P` with it is both a pushout and a pullback square.

## Main results

* `DerivedGeometry.isZeroVertex_of_isEmpty`;
* `DerivedGeometry.isPushoutSquare_quotientSquare`, `isPullbackSquare_quotientSquare`;
* `CoherentNerve.exists_invertibleEdge_edgeMap`: squares with invertible sides are invertible
  edges between edges.
-/

universe w v u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

attribute [local instance 2000] Preorder.smallCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- A commutative square with invertible vertical maps gives an invertible edge between its
horizontal maps. -/
theorem exists_invertibleEdge_edgeMap [Quasicategory (SimplicialNerve C)] {x y x' y' : C}
    {g : x ⟶ y} {g' : x' ⟶ y'} {s : x ⟶ x'} {t : y ⟶ y'} (w : g ≫ t = s ≫ g')
    (hs : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ s))
    (ht : InvertsEdge (ofNerve C) (ComposableArrows.mk₁ t)) :
    ∃ b : Edge (homVertexEquiv (Δ[1] : SSet.{max u v}) (SimplicialNerve C) (edgeMap g))
        (homVertexEquiv (Δ[1] : SSet.{max u v}) (SimplicialNerve C) (edgeMap g')),
      ((ihom (Δ[1] : SSet.{max u v})).obj (SimplicialNerve C)).IsInvertibleEdge b.edge := by
  let H := strictSquare (squareOf w)
  have h₀ : ι₀ ≫ H = edgeMap g :=
    (comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0)) rfl rfl).trans
      (congrArg edgeMap (squareOf_first w _))
  have h₁ : ι₁ ≫ H = edgeMap g' :=
    (comp_strictSquare_eq_edgeMap _ (by decide : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl).trans
      (congrArg edgeMap (squareOf_fourth w _))
  obtain ⟨b, hb⟩ := exists_edge_of_homotopy H h₀ h₁
  refine ⟨b, isInvertibleEdge_of_components b fun k => ?_⟩
  have hk : InfinityCat.IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 (Δ[1] : SSet.{max u v})) ≫ H))) := by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases j
    · rw [comp_strictSquare_eq_edgeMap _ (by decide : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1)) rfl rfl,
        Equiv.apply_symm_apply, squareOf_second]
      exact hs
    · rw [comp_strictSquare_eq_edgeMap _ (by decide : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1)) rfl rfl,
        Equiv.apply_symm_apply, squareOf_third]
      exact ht
  obtain ⟨I⟩ := hk.nonempty_invStruct
  rw [hb k]
  exact ⟨I.ofEq rfl⟩

end CoherentNerve

namespace DerivedGeometry

open DGModule (LevelHom levelHom levelMod)

namespace SemifreeModule.IsCellQuotient

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L K P : SemifreeModule A}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis} (hq : IsCellQuotient i q h e)

include hq in
/-- The differentials of the generators of `L` are those in `K`. -/
theorem differential_eq (l : L.basis) :
    K.differential (h l) = Finsupp.mapDomain h (L.differential l) :=
  ((K.d_gen (h l)).symm.trans ((congrArg K.toDGModule.d (hq.map_gen l)).symm.trans
    ((i.map_d _).symm.trans ((congrArg i.toLinearMap (L.d_gen l)).trans (hq.incl_apply _)))) :)

include hq in
/-- The inclusion is the map of the generators. -/
theorem incl_eq_mapBasis : i = mapBasis h hq.degree hq.differential_eq :=
  L.hom_ext fun l => (hq.map_gen l).trans (mapBasis_gen h _ _ l).symm

end SemifreeModule.IsCellQuotient

variable {k : Type u} [Field k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

section

variable {L K P Z : (semifreeModules R).Obj}
  [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))]

/-- Simplices of maps out of a module without generators agree. -/
theorem levelHom_eq_of_isEmpty {T : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (a b : LevelHom (Z : SemifreeModule R.1.obj) T d) : a = b :=
  (levelMod (Z : SemifreeModule R.1.obj) d).hom_ext fun i => isEmptyElim (α := SemifreeModule.basis
    (Z : SemifreeModule R.1.obj)) i

/-- Simplices of maps into a module without generators agree. -/
theorem levelHom_eq_of_isEmpty_target {T : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (a b : LevelHom T (Z : SemifreeModule R.1.obj) d) : a = b :=
  (levelMod (T : SemifreeModule R.1.obj) d).hom_ext fun _ =>
    Finsupp.ext fun i => isEmptyElim (α := SemifreeModule.basis (Z : SemifreeModule R.1.obj)) i

/-- A module without generators is a zero object. -/
theorem isZeroVertex_of_isEmpty (x : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌)
    (hx : EnrichedFunctor.obj x ⟨0⟩ = Z) :
    IsZeroVertex (SimplicialNerve (semifreeModules R).Obj) x :=
  CoherentNerve.isZeroVertex_of_unique
    (fun _ _ => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective (levelHom_eq_of_isEmpty _ _) })
    (fun _ _ => {
      default := (toMapSimplex_surjective 0).choose
      uniq := fun _ => toMapSimplex_injective (levelHom_eq_of_isEmpty_target _ _) })
    x hx

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
/-- Postcomposition with a strict map, on simplices of maps. -/
theorem toMapSimplex_eHomWhiskerLeft {A B : (semifreeModules R).Obj}
    (g : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (B : SemifreeModule R.1.obj)) (T : (semifreeModules R).Obj)
    {d : SimplexCategoryᵒᵖ} (F : (sHom T A).obj d) :
    toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom g)).app d F) =
      toMapSimplex F ≫ levelHom g d :=
  (congrArg toMapSimplex (CoherentNerve.eHomWhiskerLeft_app T (moduleHom g) d F)).trans
    ((toMapSimplex_sComp _ _).trans
      (congrArg (toMapSimplex F ≫ ·) (toMapSimplex_constSimplex_moduleHom g)))

variable {i : SemifreeModule.toDGModule (L : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (K : SemifreeModule R.1.obj)}
  {q : SemifreeModule.toDGModule (K : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)}
  {h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
    SemifreeModule.basis (K : SemifreeModule R.1.obj)}
  {e : SemifreeModule.basis (P : SemifreeModule R.1.obj) →
    SemifreeModule.basis (K : SemifreeModule R.1.obj)}
  (hq : SemifreeModule.IsCellQuotient i q h e)

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
include hq in
/-- The square of a quotient commutes. -/
theorem quotient_w : moduleHom (M := L) (N := K) i ≫ moduleHom (N := P) q =
    moduleHom (M := L) (N := Z) 0 ≫ moduleHom (N := P) 0 := by
  rw [← moduleHom_comp, ← moduleHom_comp, hq.incl_comp_proj]
  exact congrArg moduleHom (DGModule.hom_ext fun _ => rfl)

/-- The square of a quotient by cells. -/
noncomputable abbrev quotientSquare : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj :=
  CoherentNerve.squareOf (quotient_w (Z := Z) hq)

include hq

/-- The maps out of a quotient form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerRight_quotient (T : (semifreeModules R).Obj) :
    IsPullback (eHomWhiskerRight SSet (moduleHom (M := K) (N := P) q) T)
      (eHomWhiskerRight SSet (moduleHom (M := Z) (N := P) 0) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := K) i) T)
      (eHomWhiskerRight SSet (moduleHom (M := L) (N := Z) 0) T) := by
  refine isPullback_eHomWhiskerRight (D := P) ?_ T fun d x y hxy => ?_
  · rw [hq.incl_comp_proj]
    exact DGModule.hom_ext fun _ => rfl
  obtain ⟨z, hz, huniq⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_desc y (by
    rw [← hxy]
    exact (congrArg (· ≫ x) (levelHom_eq_of_isEmpty_target (Z := Z) (T := L) _ 0)).trans
      Limits.zero_comp)
  exact ⟨z, ⟨levelHom_eq_of_isEmpty _ _, hz⟩, fun z' hz' => huniq z' hz'.2⟩

/-- The maps into a quotient square form a pullback of mapping objects. -/
theorem isPullback_eHomWhiskerLeft_quotient (T : (semifreeModules R).Obj) :
    IsPullback (eHomWhiskerLeft SSet T (moduleHom (M := L) (N := K) i))
      (eHomWhiskerLeft SSet T (moduleHom (M := L) (N := Z) 0))
      (eHomWhiskerLeft SSet T (moduleHom (M := K) (N := P) q))
      (eHomWhiskerLeft SSet T (moduleHom (M := Z) (N := P) 0)) := by
  have hlz : ∀ d, levelHom (0 : SemifreeModule.toDGModule (Z : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)) d = 0 := fun d =>
    levelHom_eq_of_isEmpty _ _
  have hiq : ∀ d, levelHom i d ≫ levelHom q d = 0 := fun d =>
    (DGModule.isCellQuotient_levelHom hq d).incl_comp_proj
  refine IsPullback.of_forall_isPullback_app fun d =>
    (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y hxy => ?_, fun y z hyz => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun F => ?_
    apply toMapSimplex_injective
    show toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom q)).app d
        ((eHomWhiskerLeft SSet T (moduleHom i)).app d F)) =
      toMapSimplex ((eHomWhiskerLeft SSet T (moduleHom (M := Z) (N := P) 0)).app d
        ((eHomWhiskerLeft SSet T (moduleHom (M := L) (N := Z) 0)).app d F))
    simp only [toMapSimplex_eHomWhiskerLeft, Category.assoc, hiq, hlz, Limits.comp_zero]
  · refine toMapSimplex_injective ?_
    obtain ⟨c, -, huniq⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift
      (toMapSimplex x ≫ levelHom i d) (by rw [Category.assoc, hiq, Limits.comp_zero])
    refine (huniq _ rfl).trans (huniq _ ?_).symm
    exact ((toMapSimplex_eHomWhiskerLeft i T y).symm.trans
      (congrArg toMapSimplex hxy.1).symm).trans (toMapSimplex_eHomWhiskerLeft i T x)
  · have hy : toMapSimplex y ≫ levelHom q d = 0 := by
      refine ((toMapSimplex_eHomWhiskerLeft q T y).symm.trans
        ((congrArg toMapSimplex hyz).trans (toMapSimplex_eHomWhiskerLeft _ T z))).trans ?_
      rw [hlz, Limits.comp_zero]
    obtain ⟨c, hc, -⟩ := (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift
      (toMapSimplex y) hy
    obtain ⟨F, rfl⟩ := toMapSimplex_surjective c
    exact ⟨F, toMapSimplex_injective ((toMapSimplex_eHomWhiskerLeft i T F).trans hc),
      toMapSimplex_injective (levelHom_eq_of_isEmpty_target _ _)⟩

omit [IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj))] in
/-- Composition with a quotient by cells is a Kan fibration of mapping objects. -/
theorem fibration_eHomWhiskerLeft_quotient [CharZero k] (T : (semifreeModules R).Obj) :
    Fibration (eHomWhiskerLeft SSet T (moduleHom (M := K) (N := P) q)) := by
  have hF := DGModule.fibration_postcompMap_cellQuotient (T := T) hq
  rw [fibration_iff] at hF ⊢
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (mapSpaceIso T K) (mapSpaceIso T P) ?_)).2 hF
  ext d F
  exact (toMapSimplex_eHomWhiskerLeft q T F).symm

/-- The square of a quotient by cells is a pullback square. -/
theorem isPullbackSquare_quotientSquare [CharZero k] :
    IsPullbackSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq)))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq))) :=
  CoherentNerve.isPullbackSquare_strictSquare _
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerLeft_quotient (Z := Z) hq T)
    (fun T => by
      rw [CoherentNerve.squareOf_third]
      exact fibration_eHomWhiskerLeft_quotient hq T)

/-- The square of a quotient by cells is a pushout square. -/
theorem isPushoutSquare_quotientSquare [CharZero k] :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq)))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (quotientSquare (Z := Z) hq))) :=
  CoherentNerve.isPushoutSquare_strictSquare _
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerRight_quotient (Z := Z) hq T)
    (fun T => by
      rw [CoherentNerve.squareOf_first]
      have hF := fibration_eHomWhiskerRight_mapBasis (L := L) (K := K) h hq.injective hq.degree
        hq.differential_eq T
      rw [← hq.incl_eq_mapBasis] at hF
      exact hF)

end

end DerivedGeometry
