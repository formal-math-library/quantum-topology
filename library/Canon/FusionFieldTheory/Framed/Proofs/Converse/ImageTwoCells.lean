/-
2-morphisms over the image of a part with adjoints have right adjoints among the arrows.
-/
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.FusionFieldTheory.Framed.Proofs.Converse.HomReflect
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageAdjunctions

/-!
# 2-morphisms over the image of a part with adjoints

Let `f` be a map into a complete (n+3)-fold Segal space from one that admits adjoints for
2-morphisms. A 2-morphism between two arrows from `x` to `y` that lies over the image of `f` has,
when the loops of loops of pairs of objects at `(x, y)` are connected, a right adjoint among the
arrows from `x` to `y`; such an adjoint gives one in the homotopy bicategory of the cells.

* `FusionFieldTheory.secondCells`: 2-morphisms as 1-morphisms of the space of all arrows.
* `FusionFieldTheory.exists_isAdjointPair_homSpace_of_mem_range`: the adjoint.
* `FusionFieldTheory.exists_adjunction_of_isAdjointPair`,
  `FusionFieldTheory.exists_adjunction_arrFunctor_of_isAdjointPair`: the adjunction of the
  bicategory.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge NUpleSimplicialSpace CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
  FusionFieldTheory.Dualizable

namespace FusionFieldTheory

variable {n : ℕ}

/-- The indices of the cells of degree one of the arrows, at those of degree two. -/
def secondCellsHom (n : ℕ) :
    cellIndexFunctor 1 (n + 2) ⋙ Prod.sectR ⦋1⦌ _ ⋙ consFunctor (n + 2) ⟶
      cellIndexFunctor 2 (n + 3) where
  app _ := fun i => Fin.cases (𝟙 _)
    (fun j => Fin.cases (𝟙 _) (fun l => Fin.cases (𝟙 _) (fun _ => 𝟙 _) l) j) i
  naturality {p q} φ := funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases with
      | zero => rfl
      | succ l => induction l using Fin.cases <;> rfl

/-- The cells of degree two as cells of degree one of the space of all arrows. -/
noncomputable def secondCells (X : NUpleSimplicialSpace.{u} (n + 3)) :
    X.cells 2 ⟶ (X.curry.obj (op ⦋1⦌)).cells 1 where
  app a :=
    { app := fun b => X.map ((secondCellsHom n).app (a.unop, b.unop)).op
      naturality := fun b b' β => by
        refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
        exact congrArg X.map (Quiver.Hom.unop_inj
          ((secondCellsHom n).naturality ((𝟙 _, β.unop) : (a.unop, b'.unop) ⟶ (a.unop, b.unop))).symm) }
  naturality a a' α := NatTrans.ext (funext fun b => by
    refine (X.map_comp _ _).symm.trans (Eq.trans ?_ (X.map_comp _ _))
    exact congrArg X.map (Quiver.Hom.unop_inj
      ((secondCellsHom n).naturality ((α.unop, 𝟙 _) : (a'.unop, b.unop) ⟶ (a.unop, b.unop))).symm))

/-- An edge over a left adjoint of an adjoint pair has a right adjoint in the homotopy
bicategory. -/
theorem exists_adjunction_of_isAdjointPair {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hr hc)} (c : a ⟶ b) {r : levelPoint Y 1}
    (h : AdmitsAdjoints.IsAdjointPair Y (mapPoint (pinnedι Y) c.edge) r) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction c g) := by
  obtain ⟨z, hz, ⟨e, he, hs, ht⟩, -⟩ := h
  obtain ⟨ω, α, β, _, _, η, ε, hω, -, hd⟩ :=
    CobordismGeneral.Algebras.exists_pinned_adjunction_left hr hc hc₂ hz c.edge
      ((congrArg SSet.π₀.mk hs).symm.trans ((π₀_eq_of_isIso_arrow hc₁ e he).trans
        (congrArg SSet.π₀.mk ht)))
  obtain ⟨a', b', f, g, hf, -, ⟨adj⟩⟩ := exists_adjunction (h := isMarked_pinned hr hc) hd
  have e : SSet.π₀.mk f.edge = SSet.π₀.mk c.edge := by rw [hf]; exact hω
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : b' = b := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point f ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨g, ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩

/-- Two maps of multi-indices into one whose places after the first two are zero agree when they
agree at the first two. -/
theorem hom_ext_two {K : Fin (n + 3) → SimplexCategory}
    {θ θ' : K ⟶ (consFunctor (n + 2)).obj (⦋1⦌, (consFunctor (n + 1)).obj
      (⦋1⦌, zeroIndex (n + 1)))}
    (h₀ : θ 0 = θ' 0) (h₁ : θ (Fin.succ 0) = θ' (Fin.succ 0)) : θ = θ' := by
  funext i
  induction i using Fin.cases with
  | zero => exact h₀
  | succ j => induction j using Fin.cases with
    | zero => exact h₁
    | succ l => exact Subsingleton.elim (α := K l.succ.succ ⟶ ⦋0⦌) _ _

/-- The point of the pins of an arrow is a restriction of its underlying point. -/
theorem mapPoint_pinnedι_pairPins_objZero (H : NUpleSimplicialSpace.{u} (n + 2)) (M N : H.Obj)
    (p : (H.homSpace M N).Obj) :
    mapPoint (pinnedι (H.cells 1)) (((pairPins H M N).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((H.homSpace M N).objZero p)) =
      (H.map ((cellPlaceIso (n := n) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor (n + 1)).map
        ((𝟙 ⦋1⦌, toZero ((onePlace n).obj ⦋0⦌)) :
          (⦋1⦌, (onePlace n).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex (n + 1)))).op).app (op ⦋0⦌)
        (((hoPullbackFunctor.fst (lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (lift (H.objPoint M) (H.objPoint N))).app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) p) := by
  let t : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      (onePlace n).op.obj (op ⦋0⦌) := (toZero _).op
  let E := lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let O := lift (H.objPoint M) (H.objPoint N)
  refine (congrArg (fun k => k.app (op ⦋0⦌) ((H.homSpace M N).objZero p))
    (pinnedι_pairPins H M N (op ⦋0⦌))).trans ?_
  refine (congrArg (((placeInv H (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (fun k => k.app (op ⦋0⦌) p) ((hoPullbackFunctor.fst E O).naturality t))).trans ?_
  exact congrArg (fun k : H.obj (op ((consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1)))) ⟶ _ =>
      k.app (op ⦋0⦌) ((hoPullback.fst (E.app (op (zeroIndex (n + 1)))) (O.app _)).app (op ⦋0⦌) p))
    (H.map_comp ((consFunctor (n + 1)).map ((𝟙 ⦋1⦌, t.unop) :
        (⦋1⦌, (onePlace n).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex (n + 1)))).op
      (cellPlaceIso (n := n) ⦋1⦌ ⦋0⦌).inv.op).symm

/-- A 2-morphism over the image of a part with adjoints for 2-morphisms has a right adjoint among
the arrows between its two objects. -/
theorem exists_isAdjointPair_homSpace_of_mem_range {X' X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {f : X' ⟶ X} (hf : ∀ K, IsComponentInclusion (f.app K))
    (hd : AdmitsAdjoints 2 X') {x y : X.Obj}
    (hK : Subsingleton (SSet.π₀ (hoPullback
      (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core))
        ((x, y) : (X.core ⊗ X.core) _⦋0⦌)) : Δ[0] ⟶ _)
      (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core))
        ((x, y) : (X.core ⊗ X.core) _⦋0⦌)) : Δ[0] ⟶ _))))
    {M N : (X.homSpace x y).Obj} (p : ((X.homSpace x y).homSpace M N).Obj)
    (h : SSet.mapπ₀ ((pairPins X x y).app (op ⦋1⦌) ≫
        ((pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
        (zeroArrow (Y := X.homSpace x y) p).edgeClass ∈
      Set.range (SSet.mapπ₀ (((Bridge.cellsMap 1 f).app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ r, AdmitsAdjoints.IsAdjointPair ((X.homSpace x y).cells 1)
      (mapPoint (pinnedι ((X.homSpace x y).cells 1))
        (((pairPins (X.homSpace x y) M N).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((X.homSpace x y).homSpace M N).objZero p))) r := by
  let H := X.homSpace x y
  let K₁ : Fin (n + 2) → SimplexCategory := (consFunctor (n + 1)).obj (⦋1⦌, zeroIndex (n + 1))
  let K₀ : Fin (n + 3) → SimplexCategory := (consFunctor (n + 2)).obj (⦋1⦌, K₁)
  let E := lift (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (H.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let O := lift (H.objPoint M) (H.objPoint N)
  let Q : (H.obj (op K₁)) _⦋0⦌ :=
    (hoPullback.fst (E.app (op (zeroIndex (n + 1)))) (O.app _)).app (op ⦋0⦌) p
  let q : (X.obj (op K₀)) _⦋0⦌ :=
    ((TensorCat.TCPresentation.homSpaceArrow X x y).app (op K₁)).app (op ⦋0⦌) Q
  -- the component of the 2-morphism is in the image
  rw [pinnedι_pairPins] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  let μ := (cellPlaceIso (n := n + 1) ⦋1⦌ ⦋1⦌)
  have hμ : ∀ z, (X.map μ.hom.op).app (op ⦋0⦌) ((X.map μ.inv.op).app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun t => t.app (op ⦋0⦌) z) ((X.mapIso μ.op).inv_hom_id)
  obtain ⟨w, hw⟩ : q ∈ Set.range ((f.app (op K₀)).app (op ⦋0⦌)) := by
    refine ((hf _).mem_range_of_π₀_eq ?_).1 ⟨(X'.map μ.hom.op).app (op ⦋0⦌) v, rfl⟩
    refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) v)
      (f.naturality μ.hom.op))).trans ((SSet.mapπ₀_mk (X.map μ.hom.op) _).symm.trans
        ((congrArg (SSet.mapπ₀ (X.map μ.hom.op)) ((SSet.mapπ₀_mk _ _).symm.trans hc)).trans ?_))
    exact (congrArg (SSet.mapπ₀ (X.map μ.hom.op))
      ((congrArg _ (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _))).trans
        ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk (hμ q)))
  -- its adjoint in the part
  let ρ : (cellIndexFunctor 2 (n + 3)).obj (⦋1⦌, ⦋0⦌) ⟶ K₀ := fun i => Fin.cases (𝟙 _)
    (fun j => Fin.cases (𝟙 _) (fun l => SimplexCategory.isTerminalZero.from _) j) i
  let e : levelPoint (X'.cells 2) 1 := (X'.map ρ.op).app (op ⦋0⦌) w
  obtain ⟨-, r, hr⟩ := hd e
  have hr₂ := isAdjointPair_map (secondCells X) (isAdjointPair_map (Bridge.cellsMap 2 f) hr)
  refine Converse.exists_isAdjointPair_homSpace hX hK ⟨_, Eq.mp (congrArg
    (fun z => AdmitsAdjoints.IsAdjointPair ((X.curry.obj (op ⦋1⦌)).cells 1) z _) ?_) hr₂⟩
  -- the two points agree
  let t : (op (zeroIndex (n + 1)) : (Fin (n + 1) → SimplexCategory)ᵒᵖ) ⟶
      (onePlace n).op.obj (op ⦋0⦌) := (toZero _).op
  let θ : (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌) ⟶ K₁ :=
    (cellPlaceIso (n := n) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor (n + 1)).map
      ((𝟙 ⦋1⦌, t.unop) : (⦋1⦌, (onePlace n).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex (n + 1)))
  have e₁ : mapPoint (pinnedι (H.cells 1)) (((pairPins H M N).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((H.homSpace M N).objZero p)) = (H.map θ.op).app (op ⦋0⦌) Q :=
    mapPoint_pinnedι_pairPins_objZero H M N p
  let θ' : (consFunctor (n + 2)).obj (⦋1⦌, (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)) ⟶ K₀ :=
    (consFunctor (n + 2)).map ((𝟙 ⦋1⦌, θ) :
      (⦋1⦌, (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)) ⟶ (⦋1⦌, K₁))
  have hθ : (secondCellsHom n).app (⦋1⦌, ⦋0⦌) ≫ ρ = θ' := hom_ext_two rfl rfl
  refine Eq.trans ?_ (congrArg (mapPoint (Bridge.cellsMap 1
    (TensorCat.TCPresentation.homSpaceArrow X x y))) e₁).symm
  refine Eq.trans ?_ (congrArg (fun k => k.app (op ⦋0⦌) Q)
    ((TensorCat.TCPresentation.homSpaceArrow X x y).naturality θ.op)).symm
  change (X.map ((secondCellsHom n).app (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌)
    ((f.app _).app (op ⦋0⦌) ((X'.map ρ.op).app (op ⦋0⦌) w)) = (X.map θ'.op).app (op ⦋0⦌) q
  refine (congrArg ((X.map ((secondCellsHom n).app (⦋1⦌, ⦋0⦌)).op).app (op ⦋0⦌))
    ((congrArg (fun k => k.app (op ⦋0⦌) w) (f.naturality ρ.op)).trans
      (congrArg ((X.map ρ.op).app (op ⦋0⦌)) hw))).trans ?_
  exact (congrArg (fun k : X.obj (op K₀) ⟶ _ => k.app (op ⦋0⦌) q)
    (X.map_comp ρ.op ((secondCellsHom n).app (⦋1⦌, ⦋0⦌)).op)).symm.trans
      (congrArg (fun k => (X.map (Quiver.Hom.op k)).app (op ⦋0⦌) q) hθ)

/-- An arrow of a complete (n+2)-fold Segal space whose point is a left adjoint is one in the
homotopy bicategory of the cells. -/
theorem exists_adjunction_arrFunctor_of_isAdjointPair {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (p : (X.homSpace x y).Obj)
    (h : ∃ r, AdmitsAdjoints.IsAdjointPair (X.cells 1) (mapPoint (pinnedι (X.cells 1))
      (((pairPins X x y).app (op ⦋0⦌)).app (op ⦋0⦌) ((X.homSpace x y).objZero p))) r) :
    ∃ g : pt hX y ⟶ pt hX x, Nonempty (Bicategory.Adjunction
      ((arrFunctor hX x y).obj (hoCat.mk p) : pt hX x ⟶ pt hX y) g) := by
  obtain ⟨r, hr⟩ := h
  have hrow := fun a => CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1)
    (by omega : 1 < n + 2) (hX.2.2 _) a
  exact exists_adjunction_of_isAdjointPair (fun a => (hrow a).1)
    (fun b => hX.1.1.isSegalSpace_cells_column (j := 1) one_pos (by omega) b) (hrow _) (hrow _)
    (a := pt hX x) (b := pt hX y) ((arrFunctor hX x y).obj (hoCat.mk p)) hr

end FusionFieldTheory
