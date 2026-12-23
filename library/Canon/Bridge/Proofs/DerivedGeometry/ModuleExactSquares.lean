import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSquareEdge
import Canon.Lemmas.DerivedGeometry.DGModule.CellPushoutQuasiIso
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Squares of modules from short exact sequences

An acyclic semifree module is a zero object.  A commutative square of semifree modules whose lower
left corner is acyclic and whose other corners are quasi-isomorphic, compatibly, to a short exact
sequence of dg modules is both a pushout and a pullback square of the modules.

## Main results

* `DerivedGeometry.isZeroVertex_of_acyclic`;
* `DerivedGeometry.isPushoutSquare_of_shortExact`, `isPullbackSquare_of_shortExact`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
omit [CharZero k] in
/-- The coherent nerve of the semifree modules over `R` is a quasicategory. -/
theorem quasicategory_semifreeModulesNerve :
    Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
  have := quasicategory_moduleCategory R
  InfinityCat.quasicategory_of_iso (moduleNerveIso R).symm

omit [CharZero k] in
/-- An acyclic semifree module is a zero object. -/
theorem isZeroVertex_of_acyclic {W : (semifreeModules R).Obj}
    (hW : ∀ n, (SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)).cycles n ≤
      (SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)).boundaries n) :
    IsZeroVertex (SimplicialNerve (semifreeModules R).Obj) (CoherentNerve.vertexOf W) := by
  have := quasicategory_semifreeModulesNerve R
  let Z : (semifreeModules R).Obj :=
    SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))
  have : IsEmpty (SemifreeModule.basis (Z : SemifreeModule R.1.obj)) :=
    ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hz : ∀ x : (SemifreeModule.toDGModule (Z : SemifreeModule R.1.obj)).carrier, x = 0 :=
    fun x => Finsupp.ext fun i => isEmptyElim i
  have hq : DGModule.quasiIsomorphisms R.1.obj
      (0 : SemifreeModule.toDGModule (Z : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)) := fun n =>
    ⟨fun y hy => ⟨0, zero_mem _, by
      rw [DGModule.zero_apply, zero_sub]
      exact neg_mem (hW n hy)⟩, fun x _ _ => by rw [hz x]; exact zero_mem _⟩
  let e : Edge (CoherentNerve.vertexOf Z) (CoherentNerve.vertexOf W) :=
    edgeOfHom (CoherentNerve.edgeMap (moduleHom (M := Z) (N := W) 0)) |>.ofEq
      (congrArg SSet.yonedaEquiv (CoherentNerve.intervalZero_edgeMap _) |>.trans
        (SSet.yonedaEquiv_const _))
      (congrArg SSet.yonedaEquiv (CoherentNerve.intervalOne_edgeMap _) |>.trans
        (SSet.yonedaEquiv_const _))
  obtain ⟨I⟩ := (invertsEdge_moduleHom hq).nonempty_invStruct
  have hi := isIso_homMk_of_invStruct (e := e) (I.ofEq (by
    exact (Equiv.apply_symm_apply _ _).symm))
  exact isZeroVertex_of_iso (@asIso _ _ _ _ _ hi)
    (isZeroVertex_of_isEmpty (Z := Z) (CoherentNerve.vertexOf Z) rfl)

section Square

variable {X Y W V : (semifreeModules R).Obj}
  {g : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj)}
  {w : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)}
  {p : SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (V : SemifreeModule R.1.obj)}
  {q : SemifreeModule.toDGModule (W : SemifreeModule R.1.obj) ⟶
    SemifreeModule.toDGModule (V : SemifreeModule R.1.obj)}
  (hsq : g ≫ p = w ≫ q)
  (hsq' : moduleHom g ≫ moduleHom p = moduleHom w ≫ moduleHom q)
  (hW : ∀ n, (SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)).cycles n ≤
    (SemifreeModule.toDGModule (W : SemifreeModule R.1.obj)).boundaries n)
  {A' B' C' : DGModule R.1.obj}
  {a : SemifreeModule.toDGModule (X : SemifreeModule R.1.obj) ⟶ A'}
  {b : SemifreeModule.toDGModule (Y : SemifreeModule R.1.obj) ⟶ B'}
  {c : SemifreeModule.toDGModule (V : SemifreeModule R.1.obj) ⟶ C'}
  (ha : DGModule.quasiIsomorphisms R.1.obj a) (hb : DGModule.quasiIsomorphisms R.1.obj b)
  (hc : DGModule.quasiIsomorphisms R.1.obj c) {f' : A' ⟶ B'} {g' : B' ⟶ C'}
  (hf : Function.Injective f'.toLinearMap) (hfg : f' ≫ g' = 0)
  (hg : ∀ n, ∀ z ∈ C'.deg n, ∃ y ∈ B'.deg n, g'.toLinearMap y = z)
  (hex : ∀ n, ∀ y ∈ B'.deg n, g'.toLinearMap y = 0 → ∃ x ∈ A'.deg n, f'.toLinearMap x = y)
  (hga : g ≫ b = a ≫ f') (hpb : p ≫ c = b ≫ g') (hqc : q ≫ c = 0)

include hsq hW ha hb hc hf hfg hg hex hga hpb hqc

/-- **A square over a short exact sequence is a pushout square.** -/
theorem isPushoutSquare_of_shortExact :
    IsPushoutSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (CoherentNerve.squareOf hsq')))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (CoherentNerve.squareOf hsq'))) := by
  have := quasicategory_semifreeModulesNerve R
  obtain ⟨K, h, hinj, hdeg, hδ, r, hr, hr'⟩ := SemifreeModule.exists_cylinder g
  let K' : (semifreeModules R).Obj := K
  let P : (semifreeModules R).Obj := cellPushoutObj (K := K') h hinj hdeg hδ w
  obtain ⟨m, hml, hmr⟩ := SemifreeModule.exists_cellPushout_desc (hinj := hinj) (f := w) q (r ≫ p)
    (by rw [← Category.assoc, hr, hsq])
  have hmc : DGModule.quasiIsomorphisms R.1.obj (m ≫ c) :=
    SemifreeModule.quasiIsomorphisms_cellPushout hW ha
      ((DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _ hr' hb) hf hfg hg hex
      (by rw [← Category.assoc, hr, hga])
      (by rw [← Category.assoc, hmr, Category.assoc, hpb, Category.assoc])
      (by rw [← Category.assoc, hml, hqc])
  have hm : DGModule.quasiIsomorphisms R.1.obj m :=
    (DGModule.quasiIsomorphisms R.1.obj).of_postcomp _ _ hc hmc
  have w₀ : moduleHom (M := X) (N := K') (SemifreeModule.mapBasis h hdeg hδ) ≫
      moduleHom (M := K') (N := P) (SemifreeModule.cellPushoutInr h hinj hdeg hδ w) =
        moduleHom (M := X) (N := W) w ≫
          moduleHom (M := W) (N := P) (SemifreeModule.cellPushoutInl h hinj hdeg hδ w) :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (SemifreeModule.cellPushout_w h hinj hdeg hδ w).symm).trans (moduleHom_comp _ _))
  have hpush := CoherentNerve.isPushoutSquare_strictSquare (CoherentNerve.squareOf w₀)
    (fun T => by
      rw [CoherentNerve.squareOf_first, CoherentNerve.squareOf_second,
        CoherentNerve.squareOf_third, CoherentNerve.squareOf_fourth]
      exact isPullback_eHomWhiskerRight_cellPushout h hinj hdeg hδ w T)
    (fun T => by
      rw [CoherentNerve.squareOf_first]
      exact fibration_eHomWhiskerRight_mapBasis h hinj hdeg hδ T)
  let α : ComposableArrows.mk₁ (moduleHom (M := X) (N := W) w) ⟶
      ComposableArrows.mk₁ (moduleHom (M := X) (N := W) w) := 𝟙 _
  let β : ComposableArrows.mk₁
      (moduleHom (M := K') (N := P) (SemifreeModule.cellPushoutInr h hinj hdeg hδ w)) ⟶
        ComposableArrows.mk₁ (moduleHom (M := Y) (N := V) p) :=
    ComposableArrows.homMk₁ (moduleHom (M := K') (N := Y) r) (moduleHom (M := P) (N := V) m)
      ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom hmr).trans (moduleHom_comp _ _)))
  let Θ : CoherentNerve.squareChain w₀ ⟶ CoherentNerve.squareChain hsq' :=
    ComposableArrows.homMk₁ α β (ComposableArrows.hom_ext₁
      ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom hr).trans (Category.id_comp _).symm))
      ((moduleHom_comp _ _).symm.trans ((congrArg moduleHom hml).trans (Category.id_comp _).symm)))
  let τ : CoherentNerve.squareOf w₀ ⟶ CoherentNerve.squareOf hsq' :=
    { app := fun x => (Θ.app x.1).app x.2
      naturality := fun x y e => by
        show (((CoherentNerve.squareChain w₀).map _).app x.2 ≫
            ((CoherentNerve.squareChain w₀).obj y.1).map _) ≫ (Θ.app y.1).app y.2 =
          (Θ.app x.1).app x.2 ≫ ((CoherentNerve.squareChain hsq').map _).app x.2 ≫
            ((CoherentNerve.squareChain hsq').obj y.1).map _
        rw [Category.assoc, (Θ.app y.1).naturality, ← Category.assoc, ← Category.assoc,
          ← NatTrans.comp_app, ← NatTrans.comp_app, Θ.naturality] }
  obtain ⟨e, he⟩ := CoherentNerve.exists_invertibleEdge_strictSquare τ (by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact CoherentNerve.invertsEdge_id X
    · exact CoherentNerve.invertsEdge_id W
    · exact invertsEdge_moduleHom hr'
    · exact invertsEdge_moduleHom hm)
  obtain ⟨I⟩ := he
  let J : (e.ofEq rfl rfl).InvStruct := I.ofEq rfl
  exact isPushoutSquare_of_invertible J.inv
    ⟨({ inv := e.ofEq rfl rfl, homInvId := J.invHomId, invHomId := J.homInvId } :
      J.inv.InvStruct).ofEq rfl⟩ hpush

/-- **A square over a short exact sequence is a pullback square.** -/
theorem isPullbackSquare_of_shortExact :
    IsPullbackSquare
      ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare (CoherentNerve.squareOf hsq')))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare (CoherentNerve.squareOf hsq'))) :=
  have hz : IsZeroVertex (SimplicialNerve (semifreeModules R).Obj)
      ((CoherentNerve.strictSquare (CoherentNerve.squareOf hsq')).app _ (unitSquareVertex 0 1)) :=
    cast (congrArg (IsZeroVertex (SimplicialNerve (semifreeModules R).Obj))
      (eq_vertexOf_semifreeModules R _).symm) (isZeroVertex_of_acyclic hW)
  (isPullbackSquare_iff_isPushoutSquare
    (isStableCategory_of_iso (moduleNerveIso R).symm (isStableCategory_moduleCategory R)) _ hz).2
    (isPushoutSquare_of_shortExact hsq hsq' hW ha hb hc hf hfg hg hex hga hpb hqc)

end Square

end DerivedGeometry
