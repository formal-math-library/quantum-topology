import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleTransport
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleOrthogonal
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIsoHomology
import Canon.Lemmas.InfinityCat.Stable.SuspensionUnique

/-!
# The standard t-structure on modules

The cofibre of a map of semifree modules is the quotient by the cells of its source in a
cylinder.  So suspension shifts homology by one, and the connective covers of modules give
coexact triangles: the modules without homology in negative and those without homology in
positive degrees form a t-structure.

## Main results

* `DerivedGeometry.homologyVanishes_iff_of_isSuspension`;
* `DerivedGeometry.isTStructure_moduleCategory`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

open DGModule (homCycleOfHom)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Isomorphic objects have vanishing homology in the same degrees. -/
theorem homologyVanishes_moduleOf_of_iso {x y : (moduleCategory R) _⦋0⦌}
    (e : hoObj x ≅ hoObj y) {n : ℤ} (hx : (moduleOf R x).toDGModule.HomologyVanishes n) :
    (moduleOf R y).toDGModule.HomologyVanishes n := by
  obtain ⟨g, h, hgh⟩ := exists_maps_of_retract
    ({ i := e.inv, r := e.hom, retract := e.inv_hom_id } : Retract (hoObj y) (hoObj x))
  exact hx.of_maps g h hgh

omit [CharZero k] in
/-- Quasi-isomorphic semifree modules are isomorphic in the homotopy category. -/
theorem nonempty_hoObj_iso_of_quasiIso {M N : SemifreeModule R.1.obj}
    {r : M.toDGModule ⟶ N.toDGModule} (hr : DGModule.quasiIsomorphisms R.1.obj r) :
    Nonempty (hoObj (moduleObject R M) ≅ hoObj (moduleObject R N)) := by
  have := quasicategory_moduleCategory R
  obtain ⟨I⟩ := (invertsEdge_moduleHom (M := (M : (semifreeModules R).Obj))
    (N := (N : (semifreeModules R).Obj)) hr).nonempty_invStruct
  have : IsIso (Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := R) (homCycleOfHom r)).toTruncated) :=
    isIso_homMk_of_invStruct ((I.map (toModuleCategory R)).ofEq (toModuleCategory_edge r))
  exact ⟨@asIso _ _ _ _ _ this⟩

omit [CharZero k] in
/-- A corner of the square of a commutative square. -/
theorem semifreeSquare_vertex (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj) (a b : Fin 2) :
    (CoherentNerve.strictSquare S).app _ (unitSquareVertex a b) =
      CoherentNerve.vertexOf (S.obj (a, b)) :=
  (CoherentNerve.eq_vertexOf_obj _).trans (congrArg CoherentNerve.vertexOf rfl)

/-- The cofibre square of a quotient by cells. -/
theorem exists_nullPushout_quotient {L K P : SemifreeModule R.1.obj}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule}
    {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : SemifreeModule.IsCellQuotient i q h e) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      z.app _ (unitSquareVertex 0 0) = moduleObject R L ∧
      z.app _ (unitSquareVertex 1 0) = moduleObject R K ∧
      z.app _ (unitSquareVertex 1 1) = moduleObject R P := by
  have := quasicategory_moduleCategory R
  let Z : (semifreeModules R).Obj :=
    SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
  have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
    ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  let S := quotientSquare (L := (L : (semifreeModules R).Obj))
    (K := (K : (semifreeModules R).Obj)) (P := (P : (semifreeModules R).Obj)) (Z := Z) hq
  have hv : ∀ a b, (CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom).app _
      (unitSquareVertex a b) = moduleObject R (S.obj (a, b)) := fun a b =>
    (congrArg ((moduleNerveIso R).hom.app _) (semifreeSquare_vertex S a b)).trans
      (toModuleCategory_vertexOf _)
  exact ⟨CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom,
    isZeroVertex_app_iso (moduleNerveIso R) (isZeroVertex_of_isEmpty (Z := Z) _ rfl),
    (isPushoutSquare_comp_iso_iff _ _).2 (isPushoutSquare_quotientSquare hq),
    hv 0 0, hv 1 0, hv 1 1⟩

omit [CharZero k] in
/-- A module quasi-isomorphic to one without generators is a zero object. -/
theorem isZeroVertex_moduleObject_of_quasiIso {K Z : SemifreeModule R.1.obj} [IsEmpty Z.basis]
    {r : K.toDGModule ⟶ Z.toDGModule} (hr : DGModule.quasiIsomorphisms R.1.obj r) :
    IsZeroVertex (moduleCategory R) (moduleObject R K) := by
  have := quasicategory_moduleCategory R
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_quasiIso hr
  refine isZeroVertex_of_iso i.symm (toModuleCategory_vertexOf Z ▸ ?_)
  exact isZeroVertex_app_iso (moduleNerveIso R)
    (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)

/-- **Suspension shifts the vanishing of homology by one.** -/
theorem homologyVanishes_iff_of_isSuspension {x y : (moduleCategory R) _⦋0⦌}
    (h : InfinityCat.IsSuspension (moduleCategory R) x y) (n : ℤ) :
    (moduleOf R y).toDGModule.HomologyVanishes n ↔
      (moduleOf R x).toDGModule.HomologyVanishes (n - 1) := by
  have := quasicategory_moduleCategory R
  obtain ⟨L, rfl⟩ := exists_eq_moduleObject x
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  obtain ⟨K, P, i, q, hb, e, r, hq, -, hr⟩ :=
    SemifreeModule.exists_cylinder_quotient (N := Z) (0 : L.toDGModule ⟶ Z.toDGModule)
  have hZ : ∀ m, Z.toDGModule.HomologyVanishes m := fun m x _ => by
    have hx : x = 0 := Finsupp.ext fun b => isEmptyElim b
    exact hx ▸ zero_mem _
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  have hs := isSuspension_of_square z h₀₁
    (h₁₀ ▸ isZeroVertex_moduleObject_of_quasiIso hr) hpo
  rw [h₀₀, h₁₁] at hs
  obtain ⟨j⟩ := nonempty_iso_of_isSuspension h hs
  rw [moduleOf_moduleObject, ← hq.homologyVanishes_iff_of_acyclic
    (fun m => (hZ m).of_injOn r (hr m).2) n]
  refine ⟨fun hy => ?_, fun hP => homologyVanishes_moduleOf_of_iso j.symm ?_⟩
  · have := homologyVanishes_moduleOf_of_iso j hy
    rwa [moduleOf_moduleObject] at this
  · rwa [moduleOf_moduleObject]

omit [CharZero k] in
/-- The entries of the tuple of an object are its one module. -/
theorem forall_tupleOf_iff (x : (moduleCategory R) _⦋0⦌) (n : ℤ) :
    (∀ a, ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes n) ↔
      (moduleOf R x).toDGModule.HomologyVanishes n := by
  rw [tupleOf_moduleCategoryIncl R x]
  exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

/-- Every module is an extension of one without homology from degree zero on by one without
homology in negative degrees. -/
theorem exists_isCoexactTriangle_connective (x : (moduleCategory R) _⦋0⦌) :
    ∃ F, IsCoexactTriangle (moduleCategory R) F ∧ squareCorner (moduleCategory R) F 1 0 = x ∧
      (∀ n < 0, (moduleOf R (squareCorner (moduleCategory R) F 0 0)).toDGModule.HomologyVanishes
        n) ∧
      ∀ n, 0 ≤ n → (moduleOf R (squareCorner (moduleCategory R) F 1 1)).toDGModule.HomologyVanishes
        n := by
  have := quasicategory_moduleCategory R
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨L, f, hlow, hiso, -, -⟩ :=
    DGModule.exists_semifree_connectiveCover M.toDGModule 0 (IsSemifree.deg_eq_bot R.2)
  obtain ⟨K, P, i, q, hb, e, r, hq, hir, hr⟩ := SemifreeModule.exists_cylinder_quotient f
  obtain ⟨z, h₀₁, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  obtain ⟨j⟩ := nonempty_hoObj_iso_of_quasiIso hr
  obtain ⟨z', hx, hk, hpo'⟩ :=
    exists_square_corner_eq z 1 0 (eqToIso (congrArg hoObj h₁₀) ≪≫ j)
  refine ⟨diagramVertex z', ?_⟩
  simp only [IsCoexactTriangle, squareCorner, homOfVertex_diagramVertex_eq]
  refine ⟨⟨isZeroVertex_of_iso (hk _).some h₀₁, hpo' hpo⟩, hx, fun n hn => ?_, fun n hn => ?_⟩
  · refine homologyVanishes_moduleOf_of_iso (hk _).some ?_
    rw [h₀₀, moduleOf_moduleObject]
    exact hlow n hn
  · refine homologyVanishes_moduleOf_of_iso (hk _).some ?_
    rw [h₁₁, moduleOf_moduleObject]
    refine hq.homologyVanishes_of_comp hr hir (hiso n hn).1 fun x hx hb => ?_
    rcases hn.lt_or_eq with hn' | rfl
    · exact (hiso (n - 1) (by omega)).2 x hx hb
    · exact hlow _ (by omega) hx

variable (R) in
/-- **The standard t-structure on modules**: the modules without homology in negative degrees
and those without homology in positive degrees form a t-structure. -/
theorem isTStructure_moduleCategory :
    IsTStructure (moduleCategory R)
      {x | ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i}
      {x | ∀ a, ∀ i : ℤ, 0 < i →
        ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes i} where
  isStableCategory := isStableCategory_moduleCategory R
  connective_of_iso := fun {x y} ⟨e⟩ hx a n hn => (forall_tupleOf_iff y n).2
    (homologyVanishes_moduleOf_of_iso e ((forall_tupleOf_iff x n).1 fun b => hx b n hn)) a
  coconnective_of_iso := fun {x y} ⟨e⟩ hx a n hn => (forall_tupleOf_iff y n).2
    (homologyVanishes_moduleOf_of_iso e ((forall_tupleOf_iff x n).1 fun b => hx b n hn)) a
  connective_suspension := fun {x y} h hx a n hn => (forall_tupleOf_iff y n).2
    ((homologyVanishes_iff_of_isSuspension h n).2
      ((forall_tupleOf_iff x _).1 fun b => hx b (n - 1) (by omega))) a
  coconnective_loop := fun {x y} h hy a n hn => (forall_tupleOf_iff x n).2 (by
    simpa using (homologyVanishes_iff_of_isSuspension h (n + 1)).1
      ((forall_tupleOf_iff y _).1 fun b => hy b (n + 1) (by omega))) a
  hom_subsingleton := fun {x y y'} hx hy h =>
    subsingleton_hoHom_of_homologyVanishes hx fun a n hn => (forall_tupleOf_iff y' n).2 (by
      simpa using (homologyVanishes_iff_of_isSuspension h (n + 1)).1
        ((forall_tupleOf_iff y _).1 fun b => hy b (n + 1) (by omega))) a
  exists_triangle x := by
    obtain ⟨F, hF, hx, hP, hw⟩ := exists_isCoexactTriangle_connective x
    obtain ⟨y, hy⟩ := exists_isSuspension (isStableCategory_moduleCategory R)
      (squareCorner (moduleCategory R) F 1 1)
    refine ⟨F, hF, hx, fun a n hn => (forall_tupleOf_iff _ n).2 (hP n hn) a, y, ?_, hy⟩
    exact fun a n hn => (forall_tupleOf_iff y n).2
      ((homologyVanishes_iff_of_isSuspension hy n).2 (hw (n - 1) (by omega))) a

end DerivedGeometry
