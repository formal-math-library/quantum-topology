import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RegularMembers
import Canon.CobordismGeneral.Slices.Proofs.Setting
import Canon.CobordismGeneral.Values.Proofs.Targets.LastTwo

/-!
# Invertible boxes from diagrams that are constant in the last direction

Call a diagram constant in the last direction when every map of indices that is invertible once
the last direction is forgotten is surjective on components.  Bordisms without critical points
of the last time form such a diagram, and so does a diagram with its first index fixed.  A box
whose value comes from such a diagram is invertible in every target, so the two regular boxes of
old data of a cancelling pair are invertible as soon as they have no critical points.

## Main definitions

* `CobordismGeneral.Values.IsConstantLast`: constancy in the last direction, on components.
* `CobordismGeneral.Values.HasRegularBoxes`: both regular boxes come from a given diagram.

## Main results

* `CobordismGeneral.Values.IsConstantLast.of_forgetLast`, `IsConstantLast.fixIndex`,
  `IsConstantLast.lastTwo`
* `CobordismGeneral.Values.isIso_ofEdge_cellValue_precomp`: such boxes are invertible.
* `CobordismGeneral.Values.HasRegularBoxes.isIso_old`: all maps are regular on such old data.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (vertexApp vertexApp_naturality
    isIso_ofEdge_of_π₀_mk_eq_σ)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {m : ℕ}

/-- A diagram is constant in the last direction when the maps of indices which are invertible
without that direction are surjective on components. -/
def IsConstantLast (R : Local.Diagram (m + 1)) : Prop :=
  ∀ ⦃d d' : Local.Index (m + 1)⦄ (f : d ⟶ d'), IsIso ((Slices.forgetLast m).map f) →
    Function.Surjective (SSet.mapπ₀ (R.map f))

/-- A diagram levelwise equivalent to one read from one direction less is constant in the last
direction. -/
theorem IsConstantLast.of_forgetLast {W : Local.Diagram m} {R : Local.Diagram (m + 1)}
    (φ : Slices.forgetLast m ⋙ W ⟶ R) (hφ : ∀ d, Canon.IsWeakEquivalence (φ.app d)) :
    IsConstantLast R := fun d d' f _ ↦ by
  have : IsIso ((Slices.forgetLast m ⋙ W).map f) :=
    inferInstanceAs (IsIso (W.map ((Slices.forgetLast m).map f)))
  have h : Function.Surjective (SSet.mapπ₀ (φ.app d ≫ R.map f)) := by
    rw [← φ.naturality f]
    exact ((Canon.IsWeakEquivalence.of_isIso _).comp (hφ d')).bijective_mapπ₀.2
  intro c
  obtain ⟨b, hb⟩ := h c
  obtain ⟨x, rfl⟩ := b.mk_surjective
  refine ⟨SSet.π₀.mk ((φ.app d).app (op ⦋0⦌) x), ?_⟩
  rw [← hb, SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply]

/-- A diagram levelwise equivalent to one constant in the last direction is so. -/
theorem IsConstantLast.of_levelwise {R R' : Local.Diagram (m + 1)} (hR : IsConstantLast R)
    (φ : R ⟶ R') (hφ : ∀ d, Canon.IsWeakEquivalence (φ.app d)) : IsConstantLast R' :=
  fun d d' f hf c ↦ by
    obtain ⟨b, rfl⟩ := (hφ d').bijective_mapπ₀.2 c
    obtain ⟨a, rfl⟩ := hR f hf b
    obtain ⟨x, rfl⟩ := a.mk_surjective
    refine ⟨SSet.π₀.mk ((φ.app d).app (op ⦋0⦌) x), ?_⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, φ.naturality f]

/-- A diagram constant in the last direction stays so when its first index is fixed. -/
theorem IsConstantLast.fixIndex {R : Local.Diagram (m + 2)} (hR : IsConstantLast R)
    (q : SimplexCategory) : IsConstantLast (CobordismGeneral.Values.fixIndex q (m + 1) ⋙ R) :=
  fun d d' f hf ↦ by
  refine hR ((CobordismGeneral.Values.fixIndex q (m + 1)).map f) ?_
  obtain ⟨h₁, h₂⟩ := (isIso_prod_iff ..).1 hf
  refine (isIso_prod_iff ..).2 ⟨h₁, ?_⟩
  refine (isIso_unop_iff _).1 ((isIso_pi_iff _).2 fun i ↦ ?_)
  have h₂' := (isIso_pi_iff _).1 ((isIso_unop_iff _).2 h₂)
  induction i using Fin.cases with
  | zero => exact inferInstanceAs (IsIso (𝟙 q))
  | succ i => exact h₂' i

/-- A diagram constant in the last direction stays so when read in its last two directions. -/
theorem IsConstantLast.lastTwo {j : ℕ} {R : Local.Diagram (j + 2)} (hR : IsConstantLast R) :
    IsConstantLast (m := 1) (CobordismGeneral.Values.lastTwo j ⋙ R) := by
  induction j with
  | zero => exact hR
  | succ j ih => exact ih (hR.fixIndex (.mk 1))

variable {R Y Z : Local.Diagram 2}

/-- **A box with value from a diagram constant in the last direction is invertible.** -/
theorem isIso_ofEdge_cellValue_precomp (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {s : LowerSet (Local.Face 1 Local.pairIndex)} (v : (Local.part s).toDiagram ⟶ Y)
    (y : (mapSpace Y Z) _⦋0⦌) {a : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a 1)) (pairFace α β) ∈ s)
    (hR : IsConstantLast R) (g : R ⟶ Y)
    {z : (R.obj (Local.Index.mk 1 (cellIndex a 1))) _⦋0⦌}
    (hz : SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
      SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) z)) :
    (HoArrow.ofEdge (cellValue ((mapSpace.precomp v Z).app (op ⦋0⦌) y) α β h)).IsIso := by
  let σ' : cellIndex a 1 ⟶ cellIndex a 0 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋a⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋a⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋0⦌))
  let f := Local.vertexIndex 1 σ'
  have hf : IsIso ((Slices.forgetLast 1).map f) := by
    refine (isIso_prod_iff ..).2 ⟨inferInstanceAs (IsIso (𝟙 _)), (isIso_unop_iff _).1
      ((isIso_pi_iff _).2 fun i ↦ ?_)⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 ⦋a⦌))
  obtain ⟨c, hc⟩ := hR f hf (SSet.π₀.mk z)
  obtain ⟨z', rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have e : SSet.π₀.mk ((vertexApp y _).app (op ⦋0⦌) ((g.app _).app (op ⦋0⦌) z)) =
      SSet.π₀.mk ((vertexApp y _).app (op ⦋0⦌)
        ((v.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩)) := by
    have := congrArg (SSet.mapπ₀ (vertexApp y _)) hz
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact this.symm
  have e' := congrArg (SSet.mapπ₀ (g.app _ ≫ vertexApp y _)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, NatTrans.comp_app_apply, NatTrans.comp_app_apply, e] at e'
  refine isIso_ofEdge_of_π₀_mk_eq_σ
    (fun k ↦ (isSegalSpace_cells_row hZ (1 : ℕ) (op ⦋a⦌)).kanComplex_obj (op ⦋k⦌))
    (x := (vertexApp y (Local.Index.mk 1 (cellIndex a 0))).app (op ⦋0⦌)
      ((g.app _).app (op ⦋0⦌) z')) ?_
  refine Eq.trans ?_ (Eq.trans e'.symm (congrArg SSet.π₀.mk ?_))
  · refine congrArg SSet.π₀.mk ?_
    exact congrArg (fun q ↦ (y.app (Local.Index.mk 1 (cellIndex a 1))).app (op ⦋0⦌) q)
      (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))
  · refine (congrArg ((vertexApp y _).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality f) (op ⦋0⦌)) z')).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (vertexApp_naturality y f) (op ⦋0⦌))
      ((g.app _).app (op ⦋0⦌) z')

/-- Both regular boxes of a map out of the old data come, up to components, from `g`. -/
def HasRegularBoxes (v : (Local.part Local.pairOld).toDiagram ⟶ Y) (g : R ⟶ Y) : Prop :=
  (∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
        (SimplexCategory.δ (2 : Fin 3)), pairFace_mem_old (pairFace_mem (by decide) (by decide))
          (by decide) (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)) ∧
  ∃ z, SSet.π₀.mk ((v.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌)
      ⟨pairFace (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)), pairFace_mem_old (pairFace_mem (by decide) (by decide))
          (by decide) (by decide) (by decide)⟩) =
    SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z)

/-- **Maps on old data with regular boxes have both regular boxes invertible.** -/
theorem HasRegularBoxes.isIso_old {v : (Local.part Local.pairOld).toDiagram ⟶ Y} {g : R ⟶ Y}
    (h : HasRegularBoxes v g) (hR : IsConstantLast R)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) (y : (mapSpace Y Z) _⦋0⦌)
    {o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌}
    (ho : SSet.π₀.mk o = SSet.π₀.mk ((mapSpace.precomp v Z).app (op ⦋0⦌) y)) :
    (oldLeftBox o).IsIso ∧ (oldRightBox o).IsIso :=
  ⟨isIso_ofEdge_cellValue_congr hZ ho.symm
      (isIso_ofEdge_cellValue_precomp hZ v y _ hR g h.1.choose_spec),
    isIso_ofEdge_cellValue_congr hZ ho.symm
      (isIso_ofEdge_cellValue_precomp hZ v y _ hR g h.2.choose_spec)⟩

end CobordismGeneral.Values
