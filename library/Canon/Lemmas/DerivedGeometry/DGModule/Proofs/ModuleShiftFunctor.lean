import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Lemmas.DerivedGeometry.BaseChange.ModuleSquare
import Canon.Lemmas.DerivedGeometry.DGModule.ConeExtension
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeShift
import Canon.Lemmas.FurtherTheory.InfinityCat.StrictSpans
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableShiftNatural

/-!
# Modules and their shifts in the homotopy category

A semifree module, the cone of its identity and its shift by one form a bicartesian square, so the
functor from semifree modules to the homotopy category of modules commutes with the shifts.

## Main definitions

* `DerivedGeometry.hoModule`: a module in the homotopy category of modules.
* `DerivedGeometry.SemifreeModuleCat.toHo`: the functor to the homotopy category.
* `DerivedGeometry.SemifreeModuleCat.toHoShiftOneIso`: its compatibility with the shift by one.

## Main results

* `DerivedGeometry.moduleClass_comp_strictSuspensionIso`: maps of strict suspension squares.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Opposite MonoidalCategory SatakeTheory
open DerivedGeometry.DGModule

noncomputable section

attribute [local instance 2000] Preorder.smallCategory

namespace CoherentNerve

variable {C : Type*} [Category* C]

variable {a b c d a' b' c' d' : C} {i : a ⟶ b} {f : a ⟶ c} {p : b ⟶ d} {q : c ⟶ d}
  {i' : a' ⟶ b'} {f' : a' ⟶ c'} {p' : b' ⟶ d'} {q' : c' ⟶ d'} (w : i ≫ p = f ≫ q)
  (w' : i' ≫ p' = f' ≫ q') (α : a ⟶ a') (β : b ⟶ b') (γ : c ⟶ c') (δ : d ⟶ d')
  (hi : i ≫ β = α ≫ i') (hf : f ≫ γ = α ≫ f') (hp : p ≫ δ = β ≫ p') (hq : q ≫ δ = γ ≫ q')

/-- A map of commutative squares, by maps of the corners. -/
def squareMap : squareOf w ⟶ squareOf w' :=
  let T : squareChain w ⟶ squareChain w' :=
    ComposableArrows.homMk₁ (ComposableArrows.homMk₁ α γ hf) (ComposableArrows.homMk₁ β δ hp)
      (ComposableArrows.hom_ext₁ hi hq)
  { app := fun x => (T.app x.1).app x.2
    naturality := fun x y h => by
      have h₁ := congrArg (fun t => t.app x.2) (T.naturality (homOfLE (leOfHom h).1))
      have h₂ := (T.app y.1).naturality (homOfLE (leOfHom h).2)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)) }

/-- A map from a commutative square to the image of one. -/
theorem exists_squareMap_comp {D : Type*} [Category* D] {a b c d : D} {i : a ⟶ b} {f : a ⟶ c}
    {p : b ⟶ d} {q : c ⟶ d} (w : i ≫ p = f ≫ q) (G : D ⥤ C) {a' b' c' d' : C} {i' : a' ⟶ b'}
    {f' : a' ⟶ c'} {p' : b' ⟶ d'} {q' : c' ⟶ d'} (w' : i' ≫ p' = f' ≫ q') (α : a' ⟶ G.obj a)
    (β : b' ⟶ G.obj b) (γ : c' ⟶ G.obj c) (δ : d' ⟶ G.obj d) (hi : i' ≫ β = α ≫ G.map i)
    (hf : f' ≫ γ = α ≫ G.map f) (hp : p' ≫ δ = β ≫ G.map p) (hq : q' ≫ δ = γ ≫ G.map q) :
    ∃ τ : squareOf w' ⟶ squareOf w ⋙ G, τ.app (0, 0) = α ∧ τ.app (1, 1) = δ := by
  have hG := squareOf_comp w G
  exact ⟨squareMap w' _ α β γ δ hi hf hp hq ≫ eqToHom hG.symm,
    (congrArg (α ≫ ·) ((eqToHom_app hG.symm (0, 0)).trans (eqToHom_refl (G.obj a) _))).trans
      (Category.comp_id _),
    (congrArg (δ ≫ ·) ((eqToHom_app hG.symm (1, 1)).trans (eqToHom_refl (G.obj d) _))).trans
      (Category.comp_id _)⟩

end CoherentNerve

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A module in the homotopy category of modules. -/
def hoModule (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (P : SemifreeModule R.1.obj) :
    StableHomotopy (isStableCategory_moduleCategory R) :=
  hoObj (moduleObject R P)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The functor from modules to their homotopy category. -/
def SemifreeModuleCat.toHo (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    SemifreeModuleCat R.1.obj ⥤ StableHomotopy (isStableCategory_moduleCategory R) where
  obj := hoModule R
  map f := moduleClass f.hom
  map_id _ := homMk_chainMapEdge_id
  map_comp f g := (moduleClass_comp f.hom g.hom).symm

/-- Edges with the same simplex have the same class, up to identifications. -/
private theorem homMk_eq_of_edge_eq {C : SSet.{u}} {X Y X' Y' : C _⦋0⦌} (e : Edge X Y)
    (e' : Edge X' Y') (hX : X = X') (hY : Y = Y') (h : e.edge = e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated = eqToHom (congrArg hoObj hX) ≫
      Truncated.HomotopyCategory.homMk e'.toTruncated ≫ eqToHom (congrArg hoObj hY).symm := by
  subst hX hY
  obtain rfl : e = e' := Edge.ext h
  exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

section

variable {S S' : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj}

omit [CharZero k] in
variable (S) in
/-- The corners of a strict square of modules. -/
theorem strictSquare_toModuleCategory_vertex (i j : Fin 2) :
    (CoherentNerve.strictSquare S ≫ toModuleCategory R).app _ (unitSquareVertex i j) =
      moduleObject R (S.obj (i, j) : SemifreeModule R.1.obj) := by
  refine Eq.trans ?_ (toModuleCategory_vertexOf _)
  exact congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)

variable (S) in
/-- The corners of a strict square of modules, in the homotopy category. -/
theorem hoModule_strictSquare (i j : Fin 2) : hoModule R (S.obj (i, j)) =
    (hoObj ((CoherentNerve.strictSquare S ≫ toModuleCategory R).app _ (unitSquareVertex i j)) :
      StableHomotopy (isStableCategory_moduleCategory R)) :=
  congrArg hoObj (strictSquare_toModuleCategory_vertex S i j).symm

/-- The last corner of a strict suspension square is the shift of the first. -/
def strictSuspensionIso (hS : diagramVertex (CoherentNerve.strictSquare S ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌)) :
    hoModule R (S.obj (1, 1)) ≅ (shiftFunctor _ (1 : ℤ)).obj (hoModule R (S.obj (0, 0))) :=
  eqToIso (hoModule_strictSquare S 1 1) ≪≫
    StableHomotopy.suspensionIso (isStableCategory_moduleCategory R) hS ≪≫
      (shiftFunctor (StableHomotopy (isStableCategory_moduleCategory R)) (1 : ℤ)).mapIso
        (eqToIso (hoModule_strictSquare S 0 0).symm)

/-- A map of strict suspension squares is compatible with the identification of the last corners
with the shifts of the first. -/
theorem moduleClass_comp_strictSuspensionIso
    (hS : diagramVertex (CoherentNerve.strictSquare S ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌))
    (hS' : diagramVertex (CoherentNerve.strictSquare S' ≫ toModuleCategory R) ∈
      (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌)) (τ : S ⟶ S')
    {a : SemifreeModule.toDGModule (S.obj (0, 0) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S'.obj (0, 0) : SemifreeModule R.1.obj)}
    {c : SemifreeModule.toDGModule (S.obj (1, 1) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S'.obj (1, 1) : SemifreeModule R.1.obj)}
    (ha : τ.app (0, 0) = moduleHom a) (hc : τ.app (1, 1) = moduleHom c) :
    (SemifreeModuleCat.toHo R).map (InducedCategory.homMk c) ≫ (strictSuspensionIso hS').hom =
      (strictSuspensionIso hS).hom ≫ (shiftFunctor _ (1 : ℤ)).map
        ((SemifreeModuleCat.toHo R).map (InducedCategory.homMk a)) := by
  let H := FurtherTheory.StrictSpans.cylinder τ ≫ toModuleCategory R
  have h₀ : ι₀ ≫ H = CoherentNerve.strictSquare S ≫ toModuleCategory R := by
    rw [← Category.assoc, FurtherTheory.StrictSpans.ι₀_cylinder]
  have h₁ : ι₁ ≫ H = CoherentNerve.strictSquare S' ≫ toModuleCategory R := by
    rw [← Category.assoc, FurtherTheory.StrictSpans.ι₁_cylinder]
  have hcomp : ∀ (i j : Fin 2) (g : SemifreeModule.toDGModule (S.obj (i, j) :
      SemifreeModule R.1.obj) ⟶ SemifreeModule.toDGModule (S'.obj (i, j) : SemifreeModule R.1.obj)),
      τ.app (i, j) = moduleHom g → edgeHoClass (MapEdge.component H h₀ h₁ (unitSquareVertex i j)) =
        eqToHom (congrArg hoObj (strictSquare_toModuleCategory_vertex S i j)) ≫ moduleClass g ≫
          eqToHom (congrArg hoObj (strictSquare_toModuleCategory_vertex S' i j)).symm :=
    fun i j g hg => homMk_eq_of_edge_eq _ _ (strictSquare_toModuleCategory_vertex S i j)
      (strictSquare_toModuleCategory_vertex S' i j) (by
      refine Eq.trans ?_ (toModuleCategory_edge g)
      rw [← hg]
      refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((toModuleCategory R).app (op ⦋1⦌)) ?_))
      exact FurtherTheory.StrictSpans.component_cylinder τ (unitSquareVertex i j))
  have key := StableHomotopy.component_comp_suspensionIso (isStableCategory_moduleCategory R)
    hS hS' H h₀ h₁
  exact StableHomotopy.square_conj (shiftFunctor (StableHomotopy _) (1 : ℤ))
    ((congrArg (· ≫ _) (hcomp 1 1 c hc)).symm.trans (key.trans
      (congrArg (fun t => _ ≫ (shiftFunctor (StableHomotopy _) (1 : ℤ)).map t) (hcomp 0 0 a ha))))

end

section

variable (M : SemifreeModule R.1.obj)

/-- A module without generators. -/
def emptyModule (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : (semifreeModules R).Obj :=
  SemifreeModule.sigma (fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj))

instance : IsEmpty (SemifreeModule.basis (emptyModule R : SemifreeModule R.1.obj)) :=
  ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩

/-- The projection of the cone of an identity to the shift. -/
def coneProj : (SemifreeModule.cone (𝟙 M.toDGModule)).toDGModule ⟶ (M.shift 1).toDGModule :=
  (M.exists_isCellQuotient_cone_inr (𝟙 M.toDGModule)).choose

omit [CharZero k] in
theorem isCellQuotient_coneProj :
    SemifreeModule.IsCellQuotient (SemifreeModule.coneIncl (𝟙 M.toDGModule)) (coneProj M) Sum.inl
      fun p => (Sum.inr p : M.basis ⊕ M.basis) :=
  (M.exists_isCellQuotient_cone_inr (𝟙 M.toDGModule)).choose_spec

/-- The square of a module, the cone of its identity and its shift. -/
def coneSquare : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj :=
  quotientSquare (L := (M : (semifreeModules R).Obj))
    (K := (SemifreeModule.cone (𝟙 M.toDGModule) : (semifreeModules R).Obj))
    (P := (M.shift 1 : (semifreeModules R).Obj)) (Z := emptyModule R) (isCellQuotient_coneProj M)

/-- The square of a module, the cone of its identity and its shift is a suspension square. -/
theorem coneSquare_mem : diagramVertex (CoherentNerve.strictSquare (coneSquare M) ≫
    toModuleCategory R) ∈ (suspensionDiagrams (moduleCategory R)).obj (op ⦋0⦌) := by
  have := quasicategory_moduleCategory R
  rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq]
  refine ⟨⟨isZeroVertex_app_iso (moduleNerveIso R)
    (isZeroVertex_of_isEmpty (Z := emptyModule R) _ rfl), ?_⟩, ?_⟩
  · exact (isPushoutSquare_comp_iso_iff _ _).2 (isPushoutSquare_quotientSquare
      (isCellQuotient_coneProj M))
  · rw [strictSquare_toModuleCategory_vertex]
    exact isZeroVertex_cone_id M

end

namespace SemifreeModuleCat

omit [CharZero k] in
/-- A map of modules is one of their cone squares. -/
theorem exists_coneSquare_map {M N : SemifreeModuleCat R.1.obj} (f : M ⟶ N) :
    ∃ τ : coneSquare M ⟶ coneSquare N, τ.app (0, 0) = moduleHom f.hom ∧
      τ.app (1, 1) = moduleHom ((shiftFunctor _ (1 : ℤ)).map f).hom := by
  obtain ⟨b, hb, hc⟩ := SemifreeModule.exists_coneMap (isCellQuotient_coneProj M) f.hom
    (isCellQuotient_coneProj N)
  refine ⟨CoherentNerve.squareMap _ _ (moduleHom f.hom) (moduleHom b) (𝟙 _)
    (moduleHom ((shiftFunctor _ (1 : ℤ)).map f).hom) ?_ ?_ ?_ ?_, rfl, rfl⟩
  · exact (moduleHom_comp _ _).symm.trans ((congrArg moduleHom hb).trans (moduleHom_comp _ _))
  · refine (Category.comp_id _).trans (Eq.trans ?_ (moduleHom_comp _ _))
    exact congrArg moduleHom Limits.comp_zero.symm
  · exact (moduleHom_comp _ _).symm.trans ((congrArg moduleHom hc).trans (moduleHom_comp _ _))
  · refine (moduleHom_comp _ _).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg moduleHom Limits.zero_comp

variable (R) in
/-- The functor to the homotopy category commutes with the shift by one. -/
def toHoShiftOneIso : shiftFunctor (SemifreeModuleCat R.1.obj) (1 : ℤ) ⋙ toHo R ≅
    toHo R ⋙ shiftFunctor _ (1 : ℤ) :=
  NatIso.ofComponents (fun M => strictSuspensionIso (coneSquare_mem M)) fun {M N} f => by
    obtain ⟨τ, h₀, h₁⟩ := exists_coneSquare_map f
    exact moduleClass_comp_strictSuspensionIso (coneSquare_mem M) (coneSquare_mem N) τ h₀ h₁

instance : (toHo R).CommShift ℤ :=
  .ofOne (toHoShiftOneIso R)

end SemifreeModuleCat

end DerivedGeometry
