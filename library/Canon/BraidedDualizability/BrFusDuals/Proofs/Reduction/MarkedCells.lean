/-
Adjoints of 1-cells from adjoints in the homotopy bicategory between chosen objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.FirstCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins

/-!
# Adjoints of 1-cells from the homotopy bicategory between chosen objects

Every point of the space of objects of a complete (n+2)-fold Segal space lies in the component
of a chosen object, so every 1-cell has pins marked by chosen objects. Hence the space admits
adjoints for 1-morphisms once every 1-morphism of the homotopy bicategory between two chosen
objects has a left and a right adjoint there.

## Main results

* `BraidedDualizability.levelObject`, `BraidedDualizability.levelHomotopyBicat`
* `BraidedDualizability.exists_pin_of_π₀_eq`
* `BraidedDualizability.admitsAdjointCells_one_of_markedBicat`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

/-- A point in the component of a mark has a pin with that mark. -/
theorem exists_pin_of_π₀_eq {Y : SimplicialObject (SimplicialObject SSet.{u})}
    [SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌)] {w m : levelPoint Y 0}
    (h : SSet.π₀.mk w = SSet.π₀.mk m) :
    ∃ p : levelPoint (pinned Y) 0, mapPoint (pinnedι Y) p = w ∧
      markOf (pinnedMark Y) p = m := by
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)) _⦋0⦌) _⦋0⦌) :=
    kanComplex_vertexPower (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
  let B := ((vertexRows (discreteSpace (levelPoint Y 0))).obj (op ⦋0⦌)).obj (op ⦋0⦌)
  let q : B _⦋0⦌ := SSet.yonedaEquiv (vertexPower.lift (op ⦋0⦌) fun _ =>
    (SSet.const m : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)))
  have hq : (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) m =
      (((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) q := by
    have e := congrArg SSet.yonedaEquiv (const_comp_vertexLeg m)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at e
    exact e
  obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
    (nonempty_edge_of_π₀_mk_eq _
      (((SSet.mapπ₀_mk (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌)) w).symm.trans
        ((congrArg (SSet.mapπ₀ (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))) h).trans
          (SSet.mapπ₀_mk _ m))).trans (congrArg SSet.π₀.mk hq)))
  refine ⟨SSet.yonedaEquiv (hoPullback.mk (SSet.const w) (SSet.const q) c
    (by rw [SSet.const_comp, h₀]) (by rw [SSet.const_comp, h₁])), ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const w))
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv ((hoPullback.mk_snd_assoc _ _ _ _ _ _).trans ?_)).trans
        (SSet.yonedaEquiv_const (X := (discreteSpace (levelPoint Y 0)).obj (op ⦋0⦌)) m))
    rw [← eq_const_yonedaEquiv]
    exact vertexPower.lift_π _ _

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}

/-- An object as a point of the objects of the bisimplicial space of 1-cells. -/
noncomputable def levelObject (x : X.Obj) : levelPoint (X.cells 1) 0 :=
  (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

/-- The marks of objects commute with maps. -/
theorem mapPoint_levelObject {X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X') (x : X.Obj) :
    mapPoint (cellsMap 1 φ) (levelObject x) = levelObject (objMap φ x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)

/-- The pinned cells of 1- and 2-morphisms of an n-fold Segal space form a marked space. -/
theorem isMarked_levelCells (hX : IsNUpleSegal X) : IsMarked (pinnedMark (X.cells 1)) :=
  isMarked_pinned (fun a => hX.isSegalSpace_cells_row (by omega) a)
    (fun b => hX.isSegalSpace_cells_column one_pos (by omega) b)

/-- The homotopy bicategory of 1- and 2-morphisms of an n-fold Segal space. -/
abbrev levelHomotopyBicat (hX : IsNUpleSegal X) : Type u :=
  MarkedBicat (isMarked_levelCells hX)

/-- Every point of the objects lies in the component of a chosen object. -/
theorem exists_levelObject_π₀_eq (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x) (w : levelPoint (X.cells 1) 0) :
    ∃ r ∈ R, SSet.π₀.mk w = SSet.π₀.mk (levelObject r) := by
  have hK : ∀ i, (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) i = ⦋0⦌ := fun i => by
    simp only [cellIndexFunctor, Functor.pi'_obj]
    split_ifs <;> first | rfl | omega
  have h : IsWeakEquivalence
      (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (0 : Fin (n + 2)))
      (hX.1.2 0) _ (fun m hm => absurd hm (Fin.not_lt_zero m)) (hK 0) rfl
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨r, hr, e⟩ := hR x
  exact ⟨r, hr, hc.symm.trans
    (π₀_mk_degeneracy_congr ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX r x).1 e) _).symm⟩

/-- A 1-cell has adjoints when the 1-morphisms of the homotopy bicategory between two objects in
the components of its ends have. -/
theorem hasAdjointCells_of_ends (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {c : levelPoint (X.cells 1) 1}
    (ex : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) c) = SSet.π₀.mk (levelObject x))
    (ey : SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) c) = SSet.π₀.mk (levelObject y))
    (h : ∀ f : (⟨levelObject x⟩ : levelHomotopyBicat hX.1.1) ⟶ ⟨levelObject y⟩,
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) :
    HasAdjointCells (X.cells 1) c := by
  have : SSet.KanComplex (((X.cells 1) _⦋0⦌) _⦋0⦌) := hX.2.1 _
  obtain ⟨p, hp, mp⟩ := exists_pin_of_π₀_eq ex
  obtain ⟨q, hq, mq⟩ := exists_pin_of_π₀_eq ey
  obtain ⟨s, hs, hv⟩ := exists_pinned_point c ![p, q] (Fin.forall_fin_two.2 ⟨hp, hq⟩)
  have e₀ : startOf s = p := by
    refine Eq.trans ?_ (hv 0)
    exact congrArg (levelMap · s) (SimplexCategory.eq_const_of_zero _)
  have e₁ : endOf s = q := by
    refine Eq.trans ?_ (hv 1)
    exact congrArg (levelMap · s) (SimplexCategory.eq_const_of_zero _)
  let f : (⟨levelObject x⟩ : levelHomotopyBicat hX.1.1) ⟶ ⟨levelObject y⟩ :=
    ⟨s, (congrArg (markOf _) e₀).trans mp, (congrArg (markOf _) e₁).trans mq⟩
  exact hasAdjointCells_pinnedι_of_adjunctions
    (hrows := fun a => hX.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => hX.1.1.isSegalSpace_cells_column one_pos (by omega) b) (f := f)
    (congrArg SSet.π₀.mk hs)
    (h f).1 (h f).2

/-- **Adjoints of 1-cells from the homotopy bicategory between chosen objects.** -/
theorem admitsAdjointCells_one_of_markedBicat (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x)
    (h : ∀ x ∈ R, ∀ y ∈ R, ∀ f : (⟨levelObject x⟩ : levelHomotopyBicat hX.1.1) ⟶ ⟨levelObject y⟩,
      (∃ g, Nonempty (f ⊣ g)) ∧ ∃ g, Nonempty (g ⊣ f)) :
    AdmitsAdjointCells (X.cells 1) := by
  intro c
  obtain ⟨x, hx, ex⟩ := exists_levelObject_π₀_eq hX R hR
    (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) c)
  obtain ⟨y, hy, ey⟩ := exists_levelObject_π₀_eq hX R hR
    (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) c)
  exact hasAdjointCells_of_ends hX ex ey (h x hx y hy)

end BraidedDualizability
