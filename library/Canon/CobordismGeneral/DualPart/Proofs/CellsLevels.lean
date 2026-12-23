import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# The cells of higher morphisms at a simplex of a lower direction

The bisimplicial space of `j`- and `(j + 1)`-morphisms of an n-fold Segal space has complete rows
when the space is complete in the direction `j`.  Letting one of the lower directions `i` take any
simplex gives a simplicial object in bisimplicial spaces: a Segal space at every level, whose
value at the edge is the cells themselves and whose value at the point is essentially constant.
The bar construction of a symmetric monoidal complete n-fold Segal space is complete in all
directions but the first.

## Main definitions and results

* `CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row`
* `CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ`
* `CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular`: the levels do not depend on the
  directions after a point.
* `CobordismGeneral.DualPart.cellsAt`: the cells with a simplex in one more direction, with
  `isSegalSpace_cellsAt` and `isCompleteSegalSpace_cellsAt_row`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.DualPart

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N}

/-- The rows of the cells of `j`-morphisms are complete, the space being complete in the
direction `j`. -/
theorem isCompleteSegalSpace_cells_row {j : ℕ} (hj : j < N) (h : SatisfiesCSS X ⟨j, hj⟩)
    (a : SimplexCategoryᵒᵖ) : IsCompleteSegalSpace ((X.cells j).obj a) := by
  have h' : IsCompleteSegalSpace
      ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor j N).op ⋙ X) := by
    rw [sectR_comp_cellIndexFunctor hj a.unop]
    have := h ((cellIndexFunctor j N).obj (a.unop, ⦋0⦌))
    rwa [show zeroAfter (⟨j, hj⟩ : Fin N) ((cellIndexFunctor j N).obj (a.unop, ⦋0⦌)) =
      (cellIndexFunctor j N).obj (a.unop, ⦋0⦌) from funext fun i => by
        simp only [zeroAfter, cellIndexFunctor, Functor.pi'_obj, Fin.lt_def]
        split_ifs <;> first | rfl | omega] at this
  exact h'

/-- The bar construction of a `Γ`-object with complete values is complete in every direction but
the first. -/
theorem satisfiesCSS_deloopingSpace_succ {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {i : Fin n} (h : ∀ m, SatisfiesCSS (B.obj m) i) :
    SatisfiesCSS (deloopingSpace B) i.succ := by
  intro K
  have e : (fun j : Fin n => zeroAfter i.succ K j.succ) = zeroAfter i fun j => K j.succ :=
    funext fun j => by simp only [zeroAfter, Fin.succ_lt_succ_iff]
  have h' : IsCompleteSegalSpace
      ((((joinFirst n).obj (SegalGamma.ofSimplex ⋙ B)).curry.obj
        (op (zeroAfter i.succ K 0))).slice i fun j => zeroAfter i.succ K j.succ) := by
    refine IsCompleteSegalSpace.of_iso (Functor.isoWhiskerLeft (sliceFunctor i _).op
      (joinFirstCurryObjIso (SegalGamma.ofSimplex ⋙ B) (zeroAfter i.succ K 0))) ?_
    rw [e]
    exact h _ _
  rw [NUpleSimplicialSpace.slice_curry_obj, consAt_obj_succ] at h'
  exact h'

/-- In a globular space a change of indices which is invertible before a place where both
indices are points is a weak homotopy equivalence. -/
theorem isWeakEquivalence_map_of_globular {i : Fin N}
    (h : ∀ k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X)) {K L : Fin N → SimplexCategory}
    (f : K ⟶ L) (hf : ∀ m, m < i → IsIso (f m)) (hK : K i = ⦋0⦌) (hL : L i = ⦋0⦌) :
    IsWeakEquivalence (X.map f.op) := by
  let P := freezeFunctor i L
  have hlt : ∀ (M : Fin N → SimplexCategory) m, m < i → P.obj M m = L m := fun M m hm => by
    simp [P, freezeFunctor, hm]
  have heq : ∀ M : Fin N → SimplexCategory, P.obj M i = ⦋0⦌ := fun M => by
    simp [P, freezeFunctor]
  have hgt : ∀ (M : Fin N → SimplexCategory) m, i < m → P.obj M m = M m := fun M m hm => by
    simp [P, freezeFunctor, not_lt.2 hm.le, hm.ne']
  let α : K ⟶ P.obj K := fun m =>
    if hm : m < i then f m ≫ eqToHom (hlt K m hm).symm
    else if he : m = i then eqToHom (he ▸ hK.trans (heq K).symm)
    else eqToHom (hgt K m (lt_of_le_of_ne (not_lt.1 hm) (Ne.symm he))).symm
  let β : P.obj L ⟶ L := fun m =>
    if hm : m < i then eqToHom (hlt L m hm)
    else if he : m = i then eqToHom (he ▸ (heq L).trans hL.symm)
    else eqToHom (hgt L m (lt_of_le_of_ne (not_lt.1 hm) (Ne.symm he)))
  have : IsIso α := by
    have : ∀ m, IsIso (α m) := fun m => by
      dsimp only [α]
      split_ifs with hm he
      · have := hf m hm
        infer_instance
      all_goals infer_instance
    exact (Pi.isoMk fun m => asIso (α m)).isIso_hom
  have : IsIso β := by
    have : ∀ m, IsIso (β m) := fun m => by
      dsimp only [β]
      split_ifs <;> infer_instance
    exact (Pi.isoMk fun m => asIso (β m)).isIso_hom
  have e : f = α ≫ P.map f ≫ β := funext fun m => by
    rcases lt_trichotomy m i with hm | rfl | hm
    · have e' : P ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m =
          (Functor.const _).obj (L m) := by
        simp [P, freezeFunctor, Functor.pi'_eval, hm]
      have hP : (P.map f) m = _ := Functor.congr_hom e' f
      simp only [α, β, hm, dif_pos, Pi.comp_apply, hP, Category.assoc, Functor.const_obj_map]
      exact ((congrArg (f m ≫ ·)
        ((congrArg (fun x ↦ eqToHom _ ≫ x ≫ eqToHom _)
          ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))).trans
          ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)))).trans
        (Category.comp_id _)).symm
    · exact (SimplexCategory.isTerminalZero.ofIso (eqToIso hL.symm)).hom_ext _ _
    · have e' : P ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m = Pi.eval _ m := by
        simp [P, freezeFunctor, Functor.pi'_eval, not_lt.2 hm.le, hm.ne']
      have hP : (P.map f) m = _ := Functor.congr_hom e' f
      simp only [α, β, Pi.comp_apply, dif_neg (not_lt.2 hm.le), dif_neg hm.ne']
      exact (conj_eqToHom_iff_heq _ _ (hgt K m hm).symm (hgt L m hm).symm).2
        (Functor.hcongr_hom e' f).symm
  rw [e, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact ((isWeakEquivalence_of_isIso _).comp ((h L).isWeakEquivalence_map_op f)).comp
    (isWeakEquivalence_of_isIso _)

/-! ### Replacing one index -/

/-- A simplex put at the place `i` of an index. -/
def replaceFunctor (i : ℕ) (N : ℕ) :
    SimplexCategory × (Fin N → SimplexCategory) ⥤ (Fin N → SimplexCategory) :=
  Functor.pi' fun m =>
    if (m : ℕ) = i then CategoryTheory.Prod.fst _ _
    else CategoryTheory.Prod.snd _ _ ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m

/-- With the index fixed, replacing the place `i` is the slice there. -/
theorem sectL_comp_replaceFunctor (i : Fin N) (k : Fin N → SimplexCategory) :
    Prod.sectL SimplexCategory k ⋙ replaceFunctor i N = sliceFunctor i k := by
  refine Functor.pi_ext _ _ fun m => ?_
  rw [sliceFunctor, replaceFunctor, Functor.assoc, Functor.pi'_eval, Functor.pi'_eval]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- Replacing the place `i` keeps the slices at the other places. -/
theorem slice_comp_replaceFunctor {i : ℕ} {p : Fin N} (hp : (p : ℕ) ≠ i) (q : SimplexCategory)
    (k : Fin N → SimplexCategory) :
    sliceFunctor p k ⋙ Prod.sectR q _ ⋙ replaceFunctor i N =
      sliceFunctor p fun m => if (m : ℕ) = i then q else k m := by
  refine Functor.pi_ext _ _ fun m => ?_
  simp only [sliceFunctor, replaceFunctor, Functor.assoc, Functor.pi'_eval, Fin.ext_iff]
  split_ifs with h₁ h₂ h₃
  · exact absurd (h₂ ▸ h₁) hp
  · rfl
  · exact (Functor.pi'_eval _ m).trans (if_pos h₃)
  · exact (Functor.pi'_eval _ m).trans (if_neg h₃)

/-- The cells of `j`-morphisms with a simplex at the place `i`, contravariantly in the simplex. -/
def cellsAt (j i : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    SimplicialObject (SimplicialObject (SimplicialObject SSet.{u})) where
  obj q :=
    NUpleSimplicialSpace.cells j ((Prod.sectR q.unop _ ⋙ replaceFunctor i N).op ⋙ X)
  map {q q'} θ := Bridge.cellsMap j (Functor.whiskerRight
    (NatTrans.op ((Functor.curry.obj (replaceFunctor i N)).map θ.unop)) X)
  map_id q := by
    ext a b : 4
    simp [Bridge.cellsMap, NUpleSimplicialSpace.cells]
    rfl
  map_comp θ η := by
    ext a b : 4
    simp [Bridge.cellsMap, NUpleSimplicialSpace.cells]
    rfl

/-- At an edge in a direction below `j` the cells are those of the space. -/
theorem cellIndexFunctor_replaceOne {i j : ℕ} (hi : i + 1 < j) :
    cellIndexFunctor j N ⋙ Prod.sectR ⦋1⦌ _ ⋙ replaceFunctor i N = cellIndexFunctor j N := by
  refine Functor.pi_ext _ _ fun m => ?_
  simp only [cellIndexFunctor, replaceFunctor, Functor.assoc, Functor.pi'_eval]
  split_ifs with h₁ h₂ h₃ h₄ <;> first | rfl | omega |
    exact (Functor.pi'_eval _ m).trans (by simp [*])

/-- At every level the cells with a simplex at the place `i` are the slice there. -/
theorem isSegalSpace_cellsAt {j : ℕ} (i : Fin N) (hX : IsNUpleSegal X)
    (a b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (cellsAt j i X ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b) := by
  let k := (cellIndexFunctor j N).obj (a.unop, b.unop)
  have h : IsSegalSpace ((Prod.sectL SimplexCategory k ⋙ replaceFunctor i N).op ⋙ X) := by
    rw [sectL_comp_replaceFunctor]
    exact hX i k
  refine IsSegalSpace.of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun {q q'} θ => ?_) h
  simp [cellsAt, Bridge.cellsMap, NUpleSimplicialSpace.cells]

/-- The rows of the cells with a simplex in a direction below `j` are Segal spaces. -/
theorem isSegalSpace_cellsAt_row {i j : ℕ} (hi : i < j) (hj : j < N) (hX : IsNUpleSegal X)
    (q a : SimplexCategoryᵒᵖ) : IsSegalSpace (((cellsAt j i X).obj q).obj a) := by
  have h : IsSegalSpace
      (((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor j N) ⋙
        Prod.sectR q.unop _ ⋙ replaceFunctor i N).op ⋙ X) := by
    rw [sectR_comp_cellIndexFunctor hj a.unop, slice_comp_replaceFunctor (by simp; omega)]
    exact hX _ _
  exact h

/-- The columns of the cells with a simplex in a direction below `j - 1` are Segal spaces. -/
theorem isSegalSpace_cellsAt_column {i j : ℕ} (hi : i + 1 < j) (hj : j < N) (hX : IsNUpleSegal X)
    (q b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((cellsAt j i X).obj q ⋙ (evaluation _ _).obj b) := by
  have h : IsSegalSpace
      (((Prod.sectL SimplexCategory b.unop ⋙ cellIndexFunctor j N) ⋙
        Prod.sectR q.unop _ ⋙ replaceFunctor i N).op ⋙ X) := by
    rw [sectL_comp_cellIndexFunctor (by omega) hj b.unop,
      slice_comp_replaceFunctor (by simp; omega)]
    exact hX _ _
  exact h

/-- The rows of the cells with a simplex in a direction below `j` are complete. -/
theorem isCompleteSegalSpace_cellsAt_row {i j : ℕ} (hi : i < j) (hj : j < N)
    (hX : SatisfiesCSS X ⟨j, hj⟩) (q a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace (((cellsAt j i X).obj q).obj a) := by
  refine isCompleteSegalSpace_cells_row hj (fun k => ?_) a
  change IsCompleteSegalSpace ((sliceFunctor ⟨j, hj⟩ (zeroAfter ⟨j, hj⟩ k) ⋙
    Prod.sectR q.unop _ ⋙ replaceFunctor i N).op ⋙ X)
  rw [slice_comp_replaceFunctor (by simp; omega)]
  have := hX fun m => if (m : ℕ) = i then q.unop else k m
  rwa [show zeroAfter (⟨j, hj⟩ : Fin N) (fun m => if (m : ℕ) = i then q.unop else k m) =
    fun m : Fin N => if (m : ℕ) = i then q.unop else zeroAfter (⟨j, hj⟩ : Fin N) k m from
    funext fun (m : Fin N) => by
      simp only [zeroAfter, Fin.lt_def]
      split_ifs <;> first | rfl | omega] at this

end CobordismGeneral.DualPart
