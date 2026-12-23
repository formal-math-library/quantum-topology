import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerImage
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovingPair
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedModule
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictCorners

/-!
# The endomorphism of a paired corner at a step into the module

Over a module that is one strict arrow, the cells of a 3-cell give at a step into the module the
endomorphism whose class the 3-cell is. So their product with the degenerate cells over a second
module, carried along a product of two variables, gives the image of that endomorphism and an
identity.

## Main results

* `HigherFusion.exists_arrowCell_eq`: cells with the objects as ends are strict arrows.
* `HigherFusion.cubeValue_collapseModule`: the values of an arrow as a module.
* `HigherFusion.CornerCells.endo_ofCell`: the endomorphism at a step into the module.
* `HigherFusion.CornerCells.exists_endo_prod_map`: the endomorphism of an image of a product.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (Hom identity)

noncomputable section

namespace HigherFusion

/-- An endomorphism that two maps send to an identity and to `e₂`, and a third one to `e₃`,
compares `e₂` and `e₃` under a functor of two variables between them. -/
theorem exists_map_mkHom_comp_eq_of_objMap {V V₁ V₂ V₃ : NUpleSimplicialSpace.{0} 1}
    (f₁ : V ⟶ V₁) (f₂ : V ⟶ V₂) (f₃ : V ⟶ V₃) {Φ : hoCat V₁ × hoCat V₂ ⥤ hoCat V₃}
    (ι : (hoCat.map f₁).prod' (hoCat.map f₂) ⋙ Φ ≅ hoCat.map f₃) {p : V.Obj}
    (η : hoCat.mk p ⟶ hoCat.mk p) {p₁ : V₁.Obj} {p₂ : V₂.Obj} {p₃ : V₃.Obj}
    (g₁ : objMap f₁ p = p₁) (g₂ : objMap f₂ p = p₂) (g₃ : objMap f₃ p = p₃)
    (e₂ : hoCat.mk p₂ ⟶ hoCat.mk p₂) (e₃ : hoCat.mk p₃ ⟶ hoCat.mk p₃)
    (k₁ : eqToHom (congrArg hoCat.mk g₁).symm ≫ (hoCat.map f₁).map η =
      𝟙 _ ≫ eqToHom (congrArg hoCat.mk g₁).symm)
    (k₂ : eqToHom (congrArg hoCat.mk g₂).symm ≫ (hoCat.map f₂).map η =
      e₂ ≫ eqToHom (congrArg hoCat.mk g₂).symm)
    (k₃ : eqToHom (congrArg hoCat.mk g₃).symm ≫ (hoCat.map f₃).map η =
      e₃ ≫ eqToHom (congrArg hoCat.mk g₃).symm) :
    ∃ k : Φ.obj (hoCat.mk p₁, hoCat.mk p₂) ≅ hoCat.mk p₃,
      Φ.map (Prod.mkHom (𝟙 _) e₂) ≫ k.hom = k.hom ≫ e₃ := by
  have key : ∀ {P C D H : Type} [Category P] [Category C] [Category D] [Category H] {F₁ : P ⥤ C}
      {F₂ : P ⥤ D} {F₃ : P ⥤ H} {Φ : C × D ⥤ H} (ι : F₁.prod' F₂ ⋙ Φ ≅ F₃) {s : P} (η : s ⟶ s)
      {c : C} {d : D} {x : H} (h₁ : F₁.obj s = c) (h₂ : F₂.obj s = d) (h₃ : F₃.obj s = x)
      (a : d ⟶ d) (b : x ⟶ x), eqToHom h₁.symm ≫ F₁.map η = 𝟙 c ≫ eqToHom h₁.symm →
      eqToHom h₂.symm ≫ F₂.map η = a ≫ eqToHom h₂.symm →
      eqToHom h₃.symm ≫ F₃.map η = b ≫ eqToHom h₃.symm →
      ∃ k : Φ.obj (c, d) ≅ x, Φ.map (Prod.mkHom (𝟙 c) a) ≫ k.hom = k.hom ≫ b := by
    intro P C D H _ _ _ _ F₁ F₂ F₃ Φ ι s η c d x h₁ h₂ h₃ a b e₁ e₂ e₃
    subst h₁ h₂ h₃
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₁ e₂ e₃
    exact ⟨ι.app s, by rw [← e₂, ← e₃, ← e₁]; exact ι.hom.naturality η⟩
  exact key ι η (congrArg hoCat.mk g₁) (congrArg hoCat.mk g₂) (congrArg hoCat.mk g₃) e₂ e₃ k₁ k₂ k₃

variable {X Y Z : NUpleSimplicialSpace.{0} 3}

/-- The values of an arrow as a right module are its restrictions along the cuts. -/
theorem cubeValue_collapseModule (v : (X.obj (op (CobordismProgram.arrowIndex 2))) _⦋0⦌) {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) :
    cubeValue (S := rightModuleCells₂) ((truncation 2 1).map (collapseModule v)) w =
      (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
        ((X.map (arrowCollapse (K := cubeIndex 1 0 (zeroIndex 1)) (𝟙 ⦋1⦌)).op).app (op ⦋0⦌) v) := by
  refine (cubeValue_truncation (collapseModule v) w).trans ?_
  let K := cubeIndex a b (zeroIndex 1)
  refine Eq.trans (congrArg (fun t => (X.obj (op K)).map t ((X.map (collapseIndex (K := K)
    ((moduleCells {0}ᶜ).map (nestInv a b).op w)).op).app (op ⦋0⦌) v))
      (?_ : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌))) ?_
  · exact Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  rw [(X.obj (op K)).map_id]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) v)
  refine congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) v) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | succ j => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- **A cell with the objects as its ends is a strict arrow.** -/
theorem exists_arrowCell_eq {x y : X.Obj} (c : (X.obj (op (cubeIndex 1 0 (zeroIndex 1)))) _⦋0⦌)
    (hc : ∀ r : Fin 2,
      (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 ⦋0⦌) (𝟙 _)).op).app (op ⦋0⦌) c =
        (X.map (toZero (cubeIndex 0 0 (zeroIndex 1))).op).app (op ⦋0⦌) (![x, y] r)) :
    ∃ M : (Hom x y).Object, arrowCell M = c := by
  let g : (Canon.MultiSimplex.cons 2).obj (⦋1⦌, Canon.MultiSimplex.zero 2) ⟶
      cubeIndex 1 0 (zeroIndex 1) := fun i => eqToHom (by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl)
  let σ := (X.map g.op).app (op ⦋0⦌) c
  have key : ∀ (r : Fin 2) (φ : ⦋0⦌ ⟶ ⦋1⦌), φ.toOrderHom 0 = r →
      (((Canon.MultiSimplicialSpace.slice X).map φ.op).app (op (Canon.MultiSimplex.zero 2))).app
          (op ⦋0⦌) σ =
      Canon.MultiSimplicialSpace.objectSimplex (![x, y] r) (Canon.MultiSimplex.zero 2) := by
    intro r φ hφ
    let q : (Canon.MultiSimplex.cons 2).obj (⦋0⦌, Canon.MultiSimplex.zero 2) ⟶
        cubeIndex 0 0 (zeroIndex 1) := fun i => eqToHom (by
      induction i using Fin.cases with
      | zero => rfl
      | succ j => induction j using Fin.cases <;> rfl)
    have h := congrArg ((X.map q.op).app (op ⦋0⦌)) (hc r)
    change (X.map _ ≫ X.map _).app (op ⦋0⦌) c = (X.map _ ≫ X.map _).app (op ⦋0⦌) _ at h
    rw [← X.map_comp, ← X.map_comp] at h
    refine Eq.trans ?_ (h.trans (congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) _)
      (hom_zeroIndex_ext _ _)))
    refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌))
      c).symm ?_
    refine congrArg (fun t => (X.map t).app (op ⦋0⦌) c)
      (congrArg Quiver.Hom.op (funext fun i => ?_))
    induction i using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_))
      obtain rfl : t = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hφ
    | succ j =>
      induction j using Fin.cases <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  let M : (Hom x y).Object := ⟨σ,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, Eq.trans (ConcreteCategory.congr_hom
      (CategoryTheory.Functor.map_id _ _) _) (key 0 _ rfl).symm⟩,
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, Eq.trans (ConcreteCategory.congr_hom
      (CategoryTheory.Functor.map_id _ _) _) (key 1 _ rfl).symm⟩⟩
  refine ⟨M, ?_⟩
  change (X.map _ ≫ X.map _ ≫ X.map _).app (op ⦋0⦌) c = c
  rw [← X.map_comp, ← X.map_comp]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) c)
  refine congrArg (fun t => (X.map t).app (op ⦋0⦌) c) (Quiver.Hom.unop_inj (funext fun i => ?_))
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | succ j =>
    induction j using Fin.cases <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The product of two truncated maps followed by a map is that of their product. -/
theorem pairCells_comp_map (m : rightModuleShape ⟶ X) (k : rightModuleShape ⟶ Y) (G : X ⊗ Y ⟶ Z) :
    (CornerCells.pairCells (S := rightModuleCells₂) ((truncation 2 1).map m)
        ((truncation 2 1).map k) ≫ (truncation 2 1).map G :
      rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj Z) =
      (truncation 2 1).map (lift m k ≫ G) :=
  rfl

namespace CornerCells

section OfCell

variable {x y : X.Obj} {M : (Hom x y).Object}
  {κ κ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
  {hκ : ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
    (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
      (arrowCell M)}

/-- A cut between the two objects is the identity. -/
theorem moduleCut₂_eq_id {b : ℕ} (w : rightModuleCells₂.obj (op (biIndex 1 b)))
    (h₀ : (gridOf w).obj 0 ≠ 2) (h₁ : (gridOf w).obj 1 = 2) : moduleCut₂ w = 𝟙 ⦋1⦌ :=
  SimplexCategory.Hom.ext_one_left _ _ (if_neg h₀) (if_pos h₁)

include hκ in
/-- The row of the arrow, as a module, is the arrow. -/
theorem isRow_arrowPoint {u : rightModuleCells₂.obj (op (biIndex 1 0))}
    (hu : IsOver κ ![x, y] u) (hcut : moduleCut₂ u = 𝟙 ⦋1⦌) :
    IsRow κ (arrowsSpan x y) u (arrowPoint M) := by
  refine isRow_of_objZero_eq hu ?_
  have e : cubeValue κ u = arrowCell M := by
    rw [hκ u, hcut]
    exact (congrArg (fun t => (X.map (cubeHom (𝟙 ⦋1⦌) t (𝟙 _)).op).app (op ⦋0⦌) (arrowCell M))
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)).trans (map_cubeHom_id _)
  refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homTo X x y).naturality (toZero (arrowIndex 0)).op) (op ⦋0⦌)) M).symm.trans
      (homTo_app_app _)).trans ?_
  exact fibrePoint_congr (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects) e.symm
    (const_strictVal_ends _) ((arrowsSpan x y).const_unnestedMap_vertices κ u hu)

variable {ε : (X.obj (op (cubeIndex 1 1 edgeLevel))) _⦋0⦌} {hc} {hb} {ha}
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → κ.app k = κ'.app k)
  (w : rightModuleCells₂.obj (op (biIndex 1 1))) (hw : IsOver κ ![x, y] w)
  (hA : IsRow κ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) (arrowPoint M))
  (hT : IsRow κ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) (arrowPoint M))
  (hcut : moduleCut₂ w = 𝟙 ⦋1⦌)
  {e : hoCat.mk (arrowUnit M) ⟶ hoCat.mk (arrowUnit M)}
  (he : ∃ (h₁ : _) (h₂ : _) (hs : _) (ht : _),
    hoCat.homOfEdge (X := (X.homSpace x y).homSpace (arrowPoint M) (arrowPoint M))
      (cornerFibrePoint (f := stepEnds (arrowsSpan x y))
        (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M)) (j := op edgeLevel)
        (cornerFibrePoint (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects)
          (j := op ((consFunctor 1).obj (⦋1⦌, edgeLevel))) ε h₁) h₂) hs ht = e)

include hκ hcut in
/-- At a step into the module the value of the arrow is its identity. -/
theorem self_eq_arrowUnit :
    (pairsChart κ κ' h (arrowsSpan x y) w hw (arrowPoint M) (arrowPoint M) hA hT).self =
      arrowUnit M := by
  obtain ⟨h₁, h₂, k⟩ := exists_homTo₂_app_app (M := M) (J := zeroIndex 1) (identity M)
  refine (pairsChart_self κ (arrowsSpan x y) h w hw hA hT).trans (Eq.trans ?_ (Eq.symm k))
  change cornerFibrePoint (f := stepEnds (arrowsSpan x y))
    (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M)) (j := op (zeroIndex 1))
    ((arrowsSpan x y).valueAt κ w hw)
    (const_valueAt_ends κ (arrowsSpan x y) w hA hT (fun _ _ => rfl) hw) = _
  refine fibrePoint_congr (f := stepEnds (arrowsSpan x y))
    (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M)) ?_ _ _
  refine fibrePoint_congr (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects) ?_ _ _
  refine (hκ w).trans ?_
  rw [hcut]
  exact (map_arrowCell M _ _).trans (congrArg strictVal (strictVal_identity_arrow M).symm)

include hcut he in
/-- **At a step into the module the endomorphism of the cells of a 3-cell is its class.** -/
theorem endo_ofCell (hs : (pairsChart κ κ' h (arrowsSpan x y) w hw (arrowPoint M) (arrowPoint M)
      hA hT).self = arrowUnit M) :
    eqToHom (congrArg hoCat.mk hs).symm ≫
        (ofCell κ (arrowCell M) hκ ε hc hb ha).endo (hasCells_arrowsSpan x y) w hw hA hT h
          (𝟙 _) ≫ eqToHom (congrArg hoCat.mk hs) = e := by
  obtain ⟨h₁, h₂, _, _, rfl⟩ := he
  have key : ∀ {V : NUpleSimplicialSpace.{0} (0 + 1)} {p p' : V.Obj} (hp : p = p')
      {d d' : (V.zeroSlice _⦋1⦌) _⦋0⦌} (_ : d = d') (ds dt ds' dt'),
      eqToHom (congrArg hoCat.mk hp).symm ≫ hoCat.homOfEdge (x := p) (y := p) d ds dt ≫
          eqToHom (congrArg hoCat.mk hp) = hoCat.homOfEdge (x := p') (y := p') d' ds' dt' := by
    rintro V p _ rfl d _ rfl ds dt ds' dt'
    simp
  refine key hs (fibrePoint_congr (f := stepEnds (arrowsSpan x y))
    (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M)) (fibrePoint_congr
      (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects) ?_ _ _) _ _) _ _ _ _
  change (X.map (cubeHom (moduleCut₂ w) (𝟙 ⦋1⦌) (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε = ε
  rw [hcut, map_cubeHom_id]

end OfCell

section Image

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} {μ μ₁ : S ⋙ discrete ⟶ (truncation 2 1).obj X}
  {ν ν₁ : S ⋙ discrete ⟶ (truncation 2 1).obj Y} (E : CornerCells μ) (E' : CornerCells ν)
  (G : X ⊗ Y ⟶ Z) {ζ : S ⋙ discrete ⟶ (truncation 2 1).obj Z}
  (hμ : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ₁.app k)
  (hν : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ν.app k = ν₁.app k)
  (hζ : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
    (pairCells μ ν ≫ (truncation 2 1).map G).app k = ζ.app k)
  {x y : (X ⊗ Y).Obj} {x₁ y₁ : X.Obj} {x₂ y₂ : Y.Obj} {x' y' : Z.Obj}
  (ex₁ : objMap (fst X Y) x = x₁) (ey₁ : objMap (fst X Y) y = y₁)
  (ex₂ : objMap (snd X Y) x = x₂) (ey₂ : objMap (snd X Y) y = y₂)
  (ex : objMap G x = x') (ey : objMap G y = y')
  {A T : (arrowsSpan x y).space.Obj} {A₁ T₁ : (arrowsSpan x₁ y₁).space.Obj}
  {A₂ T₂ : (arrowsSpan x₂ y₂).space.Obj} {A' T' : (arrowsSpan x' y').space.Obj}
  (eA₁ : objMap (homSpaceMapOfEq (fst X Y) ex₁ ey₁) A = A₁)
  (eT₁ : objMap (homSpaceMapOfEq (fst X Y) ex₁ ey₁) T = T₁)
  (eA₂ : objMap (homSpaceMapOfEq (snd X Y) ex₂ ey₂) A = A₂)
  (eT₂ : objMap (homSpaceMapOfEq (snd X Y) ex₂ ey₂) T = T₂)
  (eA : objMap (homSpaceMapOfEq G ex ey) A = A') (eT : objMap (homSpaceMapOfEq G ex ey) T = T')
  (w : S.obj (op (biIndex 1 1))) (hw : IsOver (pairCells μ ν) ![x, y] w)
  (hw₁ : IsOver μ ![x₁, y₁] w) (hw₂ : IsOver ν ![x₂, y₂] w)
  (hw' : IsOver (pairCells μ ν ≫ (truncation 2 1).map G) ![x', y'] w)
  (hA : IsRow (pairCells μ ν) (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow (pairCells μ ν) (arrowsSpan x y) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
  (hA₁ : IsRow μ (arrowsSpan x₁ y₁) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A₁)
  (hT₁ : IsRow μ (arrowsSpan x₁ y₁) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T₁)
  (hA₂ : IsRow ν (arrowsSpan x₂ y₂) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A₂)
  (hT₂ : IsRow ν (arrowsSpan x₂ y₂) (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T₂)
  (hA' : IsRow (pairCells μ ν ≫ (truncation 2 1).map G) (arrowsSpan x' y')
    (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A')
  (hT' : IsRow (pairCells μ ν ≫ (truncation 2 1).map G) (arrowsSpan x' y')
    (S.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T')

include hw hA hT in
/-- **The endomorphism of the image of a product**: where the first cells are fixed, it is the
product of the identity and the second endomorphism, for any functor of two variables that agrees
with the map on the arrows. -/
theorem exists_endo_prod_map (hE : E.IsFixed w (𝟙 _))
    (Φ : hoCat ((arrowsSpan x₁ y₁).space.homSpace A₁ T₁) ×
      hoCat ((arrowsSpan x₂ y₂).space.homSpace A₂ T₂) ⥤
        hoCat ((arrowsSpan x' y').space.homSpace A' T'))
    (ι : (hoCat.map (stepImage (fst X Y) ex₁ ey₁ eA₁ eT₁)).prod'
      (hoCat.map (stepImage (snd X Y) ex₂ ey₂ eA₂ eT₂)) ⋙ Φ ≅
        hoCat.map (stepImage G ex ey eA eT)) :
    ∃ k : Φ.obj (hoCat.mk (pairsChart μ μ₁ hμ (arrowsSpan x₁ y₁) w hw₁ A₁ T₁ hA₁ hT₁).self,
          hoCat.mk (pairsChart ν ν₁ hν (arrowsSpan x₂ y₂) w hw₂ A₂ T₂ hA₂ hT₂).self) ≅
        hoCat.mk (pairsChart (pairCells μ ν ≫ (truncation 2 1).map G) ζ hζ (arrowsSpan x' y') w
          hw' A' T' hA' hT').self,
      Φ.map (Prod.mkHom (𝟙 _)
          (E'.endo (hasCells_arrowsSpan x₂ y₂) w hw₂ hA₂ hT₂ hν (𝟙 _))) ≫ k.hom =
        k.hom ≫ ((E.prod E').map G).endo (hasCells_arrowsSpan x' y') w hw' hA' hT' hζ (𝟙 _) := by
  have hp : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
      (pairCells μ ν).app k = (pairCells μ₁ ν₁).app k := fun k hk => by
    change lift (μ.app k) (ν.app k) = lift (μ₁.app k) (ν₁.app k)
    rw [hμ k hk, hν k hk]
  obtain ⟨s₁, k₁⟩ := (E.prod E').map_endo E (fst X Y) hp hμ ex₁ ey₁ eA₁ eT₁ w hw hw₁ hA hT hA₁ hT₁
    (fun f g => rfl) (𝟙 _)
  obtain ⟨s₂, k₂⟩ := (E.prod E').map_endo E' (snd X Y) hp hν ex₂ ey₂ eA₂ eT₂ w hw hw₂ hA hT hA₂ hT₂
    (fun f g => rfl) (𝟙 _)
  obtain ⟨s₃, k₃⟩ := (E.prod E').map_endo ((E.prod E').map G) G hp hζ ex ey eA eT w hw hw' hA hT
    hA' hT' (fun f g => rfl) (𝟙 _)
  have k₁' := k₁.trans (congrArg (· ≫ eqToHom (congrArg hoCat.mk s₁).symm)
    (E.endo_of_isFixed (hasCells_arrowsSpan x₁ y₁) w hw₁ hA₁ hT₁ hμ _ hE))
  exact exists_map_mkHom_comp_eq_of_objMap _ _ _ ι _ s₁ s₂ s₃ _ _ k₁' k₂ k₃

end Image

end CornerCells

end HigherFusion
