import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.HigherCat.LineNerveKMonoidal

/-!
# The homotopy 2-category of graded lines

The double nerve of the lines graded by a monoid is a 2-fold Segal space whose homotopy
2-category is not locally thin: a zero map joins any two parallel lines, so every two opposite
1-morphisms have candidates for a unit and a counit. The triangle identities still force the
degrees of adjoint lines to be inverse to each other.

## Main results

* `CobordismLurie.isCompleteNFoldSegal_lineNerveSpace`: completeness, when `1` is the
  only invertible degree.
* `CobordismLurie.lineDegree_comp`, `lineDegree_id`: composition and identities.
* `CobordismLurie.nonempty_unit_counit`: candidates for units and counits.
* `CobordismLurie.lineDegree_mul_of_adjunction`, `nonempty_lineAdjunction_iff`: the adjunctions.
-/

universe u

namespace CobordismLurie

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

section Space

variable (A : Type u) [Monoid A]

/-- The double nerve of the lines graded by `A`, as a 2-uple simplicial space. -/
abbrev lineNerveSpace : NUpleSimplicialSpace.{u} (1 + 1) := lineNerveSet A ⋙ discrete

/-- The double nerve of graded lines is a 2-fold Segal space. -/
theorem isNFoldSegal_lineNerveSpace : IsNFoldSegal (lineNerveSpace A) :=
  (isKMonoidal_one_lineNerveSet_comp_discrete A).1.1

/-- The space of arrows between two objects of the double nerve of graded lines. -/
noncomputable abbrev lineHom (a b : (lineNerveSpace A).Obj) : NUpleSimplicialSpace.{u} (0 + 1) :=
  homSpace (n := 0 + 1) (lineNerveSpace A) a b

end Space

variable {A : Type u} [Monoid A]

/-- When a product of lines is the unit only for unit factors, the lines form a complete 2-fold
Segal space. -/
theorem isCompleteNFoldSegal_lineNerveSpace (hA : ∀ x y : A, x * y = 1 → x = 1) :
    IsCompleteNFoldSegal (lineNerveSpace A) := by
  refine ⟨isNFoldSegal_lineNerveSpace A, fun _ => discrete_kanComplex _,
    fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  fin_cases i
  · refine @isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ (lineColumn.isStrictSegal A 0)
      fun t _ ⟨v, hv⟩ _ _ => ⟨v, ?_⟩
    have h : (show LineCell A 2 0 from t).obj 0 1 0 = 1 := hA _ _
      (((show LineCell A 2 0 from t).obj_mul_obj 0 1 2 0 (by decide) (by decide)).trans
        ((congrArg (fun z => (show LineCell A 1 0 from z).obj 0 1 0) hv).symm.trans
          ((show LineCell A 0 0 from v).obj_of_le 0 0 0 le_rfl)))
    exact lineNerve.ext_one
      (((show LineCell A 0 0 from v).obj_of_le 0 0 0 le_rfl).trans h.symm)
  · exact isCompleteSegalSpace_lineRow A (zeroAfter (1 : Fin 2) k 0).len

/-- The degree of a 1-morphism of graded lines. -/
noncomputable def lineDegree {a b : (lineNerveSpace A).Obj} (f : (lineHom A a b).Obj) : A :=
  lineNerve.entry (show (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ from
    objMap (hoPullbackFunctor.fst _ _ : lineHom A a b ⟶ _) f) 0 1

/-- The space of arrows of graded lines is the row of single lines. -/
theorem isIso_fst_homSpace_lineNerveSpace (a b : (lineNerveSpace A).Obj) :
    IsIso (hoPullbackFunctor.fst
      (lift ((lineNerveSpace A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((lineNerveSpace A).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift ((lineNerveSpace A).objPoint a) ((lineNerveSpace A).objPoint b))) :=
  isIso_fst_homSpace_of_subsingleton (lineNerveSpace A)
    (fun K _ => lineNerveSet_subsingleton A ((consFunctor 1).obj (⦋0⦌, K.unop)) rfl) a b

/-- A 1-morphism of graded lines is determined by its degree. -/
theorem lineDegree_injective (a b : (lineNerveSpace A).Obj) :
    Function.Injective (lineDegree (a := a) (b := b)) := fun f g h => by
  let ψ : lineHom A a b ⟶ _ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_lineNerveSpace a b
  have hi : ∀ z, objMap (inv ψ) (objMap ψ z) = z := fun z =>
    congrArg (fun t : lineHom A a b ⟶ lineHom A a b => objMap t z) (IsIso.hom_inv_id ψ)
  rw [← hi f, ← hi g]
  exact congrArg (objMap (inv ψ)) (lineNerve.ext_one h :)

/-- Every degree is that of a 1-morphism between any two objects. -/
theorem lineDegree_surjective (a b : (lineNerveSpace A).Obj) :
    Function.Surjective (lineDegree (a := a) (b := b)) := fun x => by
  let X := lineNerveSpace A
  let c : (X.zeroSlice _⦋1⦌) _⦋0⦌ := lineNerve.arrow x
  have hs : ∀ s t : (X.zeroSlice _⦋0⦌) _⦋0⦌, s = t := fun s t =>
    (lineNerveSet_subsingleton A ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl).elim s t
  refine ⟨mapSpace.point X.zeroSlice c (hs _ _) (hs _ _), ?_⟩
  have h : objMap (hoPullbackFunctor.fst _ _ : lineHom A a b ⟶ _)
      (mapSpace.point X.zeroSlice c (x := X.objZero a) (y := X.objZero b) (hs _ _) (hs _ _)) = c :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const c))
  exact (congrArg (fun z => lineNerve.entry
    (show (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ from z) 0 1) h).trans (lineNerve.entry_arrow x)

/-- The identity arrow has the degree `1`. -/
theorem lineDegree_idHom (a : (lineNerveSpace A).Obj) :
    lineDegree (a := a) (b := a) (idHom (n := 0 + 1) (lineNerveSpace A) a) = 1 := by
  let d : ((lineNerveSpace A).curry _⦋0⦌).Obj :=
    SSet.yonedaEquiv (((lineNerveSpace A).objPoint a).app (op (zeroIndex 1)))
  have h : objMap (hoPullbackFunctor.fst _ _ : lineHom A a a ⟶ _)
      (idHom (n := 0 + 1) (lineNerveSpace A) a) = objMap ((lineNerveSpace A).curry.σ 0) d :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_comp _ _))
  refine (congrArg (fun z => lineNerve.entry
    (show (((lineNerve A) _⦋1⦌) _⦋0⦌) _⦋0⦌ from z) 0 1) h).trans ?_
  exact (show LineCell A 0 0 from d).obj_of_le _ _ _ le_rfl

/-- The degree between two vertices of the chain of a simplex of graded lines. -/
noncomputable def lineEntry {N : ℕ} {v : Fin (N + 1) → (lineNerveSpace A).Obj}
    (w : (simplexSpace (lineNerveSpace A) v).Obj) (i j : Fin (N + 1)) : A :=
  lineNerve.entry (show (((lineNerve A) _⦋N⦌) _⦋0⦌) _⦋0⦌ from
    objMap (hoPullbackFunctor.fst _ _ : simplexSpace (lineNerveSpace A) v ⟶ _) w) i j

/-- An edge of a simplex of graded lines has the degree between its end points. -/
theorem lineEntry_simplexMap {s t : LabelledSimplex (lineNerveSpace A).Obj} (e : s ⟶ t)
    (w : (simplexSpace (lineNerveSpace A) t.vert).Obj) (i j : Fin (s.len + 1)) :
    lineEntry (objMap (simplexMap (lineNerveSpace A) e) w) i j =
      lineEntry w (LabelledSimplex.pos e i) (LabelledSimplex.pos e j) := by
  have h : simplexMap (lineNerveSpace A) e ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (lineNerveSpace A).curry.map e.1.op :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  have h' := congrArg (fun ψ : simplexSpace (lineNerveSpace A) t.vert ⟶ _ => objMap ψ w) h
  unfold lineEntry
  exact congrArg (fun z => lineNerve.entry
    (show (((lineNerve A) _⦋s.len⦌) _⦋0⦌) _⦋0⦌ from z) i j) h'

section Bicategory

variable {hX : IsNFoldSegal (lineNerveSpace A)} {a b c : HomotopyBicategory (lineNerveSpace A) hX}

/-- Any two parallel 1-morphisms of graded lines are joined by a 2-morphism, a zero map. -/
theorem nonempty_hom_lineNerveSpace (f g : a ⟶ b) : Nonempty (f ⟶ g) := by
  let ψ : lineHom A a.obj b.obj ⟶ _ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_lineNerveSpace a.obj b.obj
  let Y : NUpleSimplicialSpace.{u} (0 + 1) := (lineNerveSpace A).curry _⦋1⦌
  let x := objMap ψ (HomotopyBicategory.Hom.arrow f)
  let y := objMap ψ (HomotopyBicategory.Hom.arrow g)
  obtain ⟨u, hu, hu'⟩ := lineNerve.exists_src_tgt (A := A) (k := 1) (Y.objZero x) (Y.objZero y)
  obtain ⟨e, rfl⟩ := lineNerve.exists_eq_ofEdge u
  have z : (Y.homSpace x y).Obj := mapSpace.point Y.zeroSlice e hu hu'
  have hi : ∀ z, objMap (inv ψ) (objMap ψ z) = z := fun z =>
    congrArg (fun t : lineHom A a.obj b.obj ⟶ lineHom A a.obj b.obj => objMap t z)
      (IsIso.hom_inv_id ψ)
  have z' := objMap (homSpaceMap (inv ψ) x y) z
  rw [hi, hi] at z'
  exact nonempty_hom_of_cell z'

/-- Any two opposite 1-morphisms of graded lines have candidates for a unit and a counit. -/
theorem nonempty_unit_counit (l : a ⟶ b) (r : b ⟶ a) :
    Nonempty (𝟙 a ⟶ l ≫ r) ∧ Nonempty (r ≫ l ⟶ 𝟙 b) :=
  ⟨nonempty_hom_lineNerveSpace _ _, nonempty_hom_lineNerveSpace _ _⟩

/-- A 2-morphism with a left inverse joins 1-morphisms of the same degree: its scalar is not
zero. -/
theorem lineDegree_eq_of_comp_eq_id {f g : a ⟶ b} {u : f ⟶ g} {v : g ⟶ f} (h : u ≫ v = 𝟙 f) :
    lineDegree (HomotopyBicategory.Hom.arrow f) = lineDegree (HomotopyBicategory.Hom.arrow g) := by
  let Y : NUpleSimplicialSpace.{u} (0 + 1) := (lineNerveSpace A).curry _⦋1⦌
  have hY : IsSegalSpace Y.zeroSlice := (isCompleteSegalSpace_lineRow A 1).1
  let F : level (simplexDiagram hX).toFunctor (LabelledSimplex.pair a.obj b.obj) ⥤
      FirstHoCat Y hY :=
    FirstHoCat.map (hoPullbackFunctor.fst _ _)
  have e : F.map u ≫ F.map v = 𝟙 (F.obj f) :=
    (F.map_comp u v).symm.trans ((congrArg F.map h).trans (F.map_id f))
  have hc := FirstHoCat.isComposite_comp (F.map u) (F.map v)
  rw [show FirstHoCat.comp (F.map u) (F.map v) = 𝟙 (F.obj f) from e] at hc
  let x : HoArrow ((lineNerve A) _⦋1⦌) :=
    ⟨Y.objZero (F.obj f).obj, Y.objZero (F.obj g).obj, F.map u⟩
  let y : HoArrow ((lineNerve A) _⦋1⦌) :=
    ⟨Y.objZero (F.obj g).obj, Y.objZero (F.obj f).obj, F.map v⟩
  have hxy : HoArrow.IsComposite x y (HoArrow.id (X := (lineNerve A) _⦋1⦌)
      (Y.objZero (F.obj f).obj)) :=
    ⟨_, _, _, _, _, _, hc, rfl, rfl, rfl⟩
  have hx := lineNerve.coeff_of_isComposite hxy
  replace hx := hx.symm.trans (lineNerve.coeff_id _)
  rw [Bool.and_eq_true] at hx
  have he := congrArg (fun z => lineNerve.entry z 0 1) (lineNerve.src_eq_tgt_of_coeff hx.1)
  exact he

/-- 1-morphisms of the same degree are equal. -/
theorem eq_of_lineDegree_eq {f g : a ⟶ b} (h : lineDegree (HomotopyBicategory.Hom.arrow f) =
    lineDegree (HomotopyBicategory.Hom.arrow g)) : f = g :=
  congrArg HomotopyBicategory.homMk (lineDegree_injective a.obj b.obj h)

/-- An edge of an object of the diagram has the degree between its end points. -/
theorem lineDegree_arrow_pr {t : LabelledSimplex (lineNerveSpace A).Obj}
    (d : LabelledSimplex.pair a.obj b.obj ⟶ t) (w : level (simplexDiagram hX).toFunctor t) :
    lineDegree (HomotopyBicategory.Hom.arrow (a := a) (b := b)
      ((pr (simplexDiagram hX).toFunctor d).obj w)) =
      lineEntry w.obj (LabelledSimplex.pos d 0) (LabelledSimplex.pos d 1) :=
  (congrArg (fun z => lineEntry z 0 1) (obj_pr d w)).trans (lineEntry_simplexMap d w.obj 0 1)

/-- The degree of a composite is the product of the degrees. -/
theorem lineDegree_comp (f : a ⟶ b) (g : b ⟶ c) :
    lineDegree (HomotopyBicategory.Hom.arrow (f ≫ g)) =
      lineDegree (HomotopyBicategory.Hom.arrow f) *
        lineDegree (HomotopyBicategory.Hom.arrow g) := by
  have := (isSegalDiagram_simplexDiagram hX).isEquivalence_pairFunctor a.obj b.obj c.obj
  let E :=
    (IsSegalDiagram.pairFunctor (simplexDiagram hX).toFunctor a.obj b.obj c.obj).asEquivalence
  let t := E.inverse.obj (f, g)
  let e := E.counitIso.app (f, g)
  have hf : lineEntry t.obj _ _ = lineDegree (HomotopyBicategory.Hom.arrow f) :=
    (lineDegree_arrow_pr (edge₀₁ a.obj b.obj c.obj) t).symm.trans
    (lineDegree_eq_of_comp_eq_id (v := e.inv.1) (congrArg Prod.fst e.hom_inv_id))
  have hg : lineEntry t.obj _ _ = lineDegree (HomotopyBicategory.Hom.arrow g) :=
    (lineDegree_arrow_pr (edge₁₂ a.obj b.obj c.obj) t).symm.trans
    (lineDegree_eq_of_comp_eq_id (v := e.inv.2) (congrArg Prod.snd e.hom_inv_id))
  rw [← hf, ← hg]
  refine (lineDegree_arrow_pr (edge₀₂ a.obj b.obj c.obj) t).trans ?_
  exact (lineNerve.entry_mul_entry _ (Fin.zero_le 1) (Fin.le_last _)).symm

/-- The degree of an identity is `1`. -/
theorem lineDegree_id (a : HomotopyBicategory (lineNerveSpace A) hX) :
    lineDegree (HomotopyBicategory.Hom.arrow (𝟙 a)) = 1 := by
  rw [HomotopyBicategory.arrow_id]
  exact lineDegree_idHom a.obj

/-- The triangle identities of an adjunction of graded lines make the degrees generalised
inverses of each other. -/
theorem lineDegree_mul_of_adjunction {l : a ⟶ b} {r : b ⟶ a} (adj : Bicategory.Adjunction l r) :
    lineDegree (HomotopyBicategory.Hom.arrow l) =
        lineDegree (HomotopyBicategory.Hom.arrow l) * lineDegree (HomotopyBicategory.Hom.arrow r) *
          lineDegree (HomotopyBicategory.Hom.arrow l) ∧
      lineDegree (HomotopyBicategory.Hom.arrow r) =
        lineDegree (HomotopyBicategory.Hom.arrow r) *
          (lineDegree (HomotopyBicategory.Hom.arrow l) *
            lineDegree (HomotopyBicategory.Hom.arrow r)) := by
  have h₁ : IsIso (Bicategory.leftZigzag adj.unit adj.counit) := by
    rw [adj.left_triangle]
    infer_instance
  have h₂ : IsIso (Bicategory.rightZigzag adj.unit adj.counit) := by
    rw [adj.right_triangle]
    infer_instance
  have e₁ := lineDegree_eq_of_comp_eq_id
    ((Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (I := h₁) _))
  have e₂ := lineDegree_eq_of_comp_eq_id
    ((Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id (I := h₂) _))
  simp only [lineDegree_comp, lineDegree_id, one_mul, mul_one] at e₁ e₂
  exact ⟨e₁, e₂⟩

/-- For a cancellative monoid, lines are adjoint exactly when their degrees are inverse. -/
theorem nonempty_lineAdjunction_iff [IsCancelMul A] (l : a ⟶ b) (r : b ⟶ a) :
    Nonempty (Bicategory.Adjunction l r) ↔
      lineDegree (HomotopyBicategory.Hom.arrow l) *
          lineDegree (HomotopyBicategory.Hom.arrow r) = 1 ∧
        lineDegree (HomotopyBicategory.Hom.arrow r) *
          lineDegree (HomotopyBicategory.Hom.arrow l) = 1 := by
  constructor
  · rintro ⟨adj⟩
    obtain ⟨h, -⟩ := lineDegree_mul_of_adjunction adj
    exact ⟨mul_eq_right.mp h.symm, mul_eq_left.mp ((mul_assoc _ _ _).symm.trans h.symm)⟩
  · rintro ⟨h₁, h₂⟩
    rw [← lineDegree_comp, ← lineDegree_id a] at h₁
    rw [← lineDegree_comp, ← lineDegree_id b] at h₂
    let e := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso (eq_of_lineDegree_eq h₁.symm))
      (eqToIso (eq_of_lineDegree_eq h₂))
    exact ⟨{ unit := e.unit.hom
             counit := e.counit.hom
             left_triangle := e.left_triangle_hom
             right_triangle := e.right_triangle_hom }⟩

end Bicategory

end CobordismLurie
