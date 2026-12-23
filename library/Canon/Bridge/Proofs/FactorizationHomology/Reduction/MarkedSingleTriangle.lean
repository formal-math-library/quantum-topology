/-
The triangles of values at families of marked surfaces, read at one-member families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSingleRestrict

/-!
# The coherent functors of the extension on marked surfaces

* `FamPseudoOn.valuesTri_coveredSingle`: the triangle of values out of two unions of marked discs
  to a value at a one-member family is that of its cocone on unions of marked discs.
* `FamPseudoOn.extendsCocone_markedExtension`, `FamPseudoOn.extendsCocone_markedTaut`: the
  coherent functors of the extension extend these cocones and the functor on unions of marked
  discs.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.LinearStructure

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
  {N : CoveredSurface.{w + 1}} {E : Pr.{w, w, w + 1} k}
  (q : V.Pick IsLargeMarked (coveredSingle.obj N) fun _ => E)

theorem isLargeMarked_of_hom {M M' : MarkedPointSurface.{w + 1}} (f : M ⟶ M')
    (h : IsLargeMarked.{w} M) : IsLargeMarked.{w} M' :=
  isLargeSurface_of_hom f.1 h

/-- The unions of marked discs are not too large. -/
theorem not_isLarge_coveredDiscs (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    ¬ IsLargeSurface.{w + 1, w} K.1.marked.surface :=
  not_isLargeMarked_of_isDiskUnion K.2

/-- The index of the values of the data at a union of marked discs. -/
abbrev markedTautIndex (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    PickIndex V IsLargeMarked :=
  tautIndex (V := V) (D := discSingle K) fun _ => not_isLargeMarked_of_isDiskUnion K.2

theorem isUnaryHom_coveredStep {K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}}
    (j : PickIndex V IsLargeMarked) (f : coveredSingle.obj K.1 ⟶ j.1)
    (hj : ∀ i, OperadicNerve.Fam.Hom.index f.1 i ≠ none) :
    ∀ i, PrOp.Fam.Hom.index (step isLargeMarked_of_hom (i := markedTautIndex (V := V) K) (j := j)
      f).hom i ≠ none := by
  intro i
  rw [Factor.index_hom]
  exact hj i

/-- The triangle of values out of two unions of marked discs to a value at a one-member family is
the triangle of the cocone on unions of marked discs. -/
theorem valuesTri_coveredSingle (hN : ¬ IsLargeSurface.{w + 1, w} N.marked.surface)
    (hG : V.discsStructure.IsUniversal (D := asPresentable E) (markedValueCocone q))
    {K K' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}} {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ N}
    {h : K.1 ⟶ N} (c : Path.Homotopic.Quotient h (f ≫ g)) :
    valuesTri isLargeMarked_of_hom (markedTautIndex (V := V) K) (markedTautIndex (V := V) K')
        ⟨coveredSingle.obj N, _, q⟩ (coveredClass c) =
      sideTriangle (D := K) (D' := K')
        (Pick.ofUniversal (L := V.discsStructure)
          (Large := fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface)
          hN (D := asPresentable E) (markedValueCocone q) hG) c := by
  induction c using Quotient.ind with | _ γ =>
  let hD : ∀ K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}, ∀ _ : Fin 1,
      ¬ IsLargeMarked.{w} K.1.marked :=
    fun K _ => not_isLargeMarked_of_isDiskUnion K.2
  let j : PickIndex V IsLargeMarked := ⟨coveredSingle.obj N, _, q⟩
  let eE : PrOp.Fam.single E = PrOp.Fam.single E := rfl
  have eh := fn_out (V := V) isLargeMarked_of_hom (D := discSingle K) (hD K) j
    (coveredSingle.map h)
  have eg := fn_out (V := V) isLargeMarked_of_hom (D := discSingle K') (hD K') j
    (coveredSingle.map g)
  have ef := fn_out (V := V) isLargeMarked_of_hom (D := discSingle K) (hD K)
    (markedTautIndex (V := V) K') (coveredSingle.map f)
  let T := valuesTri isLargeMarked_of_hom (markedTautIndex (V := V) K)
    (markedTautIndex (V := V) K') j (coveredClass (Path.Homotopic.Quotient.mk γ))
  refine Eq.trans (tri_eq_membTri (A := V.value K.1.marked K.2) (B := V.value K'.1.marked K'.2)
    (D := E) rfl rfl rfl
    (isUnaryHom_coveredStep (markedTautIndex (V := V) K') _ (index_coveredSingle_map_ne_none f))
    (isUnaryHom_coveredStep j _ (index_coveredSingle_map_ne_none g))
    (isUnaryHom_coveredStep j _ (index_coveredSingle_map_ne_none h)) T.cell) ?_
  refine tri_compCell_eq _ _ _ _ _ _ _ _
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K.1.marked K.2) = _) ⋙ Φ) ⋙
      oneEval eE) eh)
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K.1.marked K.2) = _) ⋙ Φ) ⋙
      oneEval (rfl : PrOp.Fam.single (V.value K'.1.marked K'.2) = _)) ef)
    (congrArg (fun Φ => (oneIncl (rfl : PrOp.Fam.single (V.value K'.1.marked K'.2) = _) ⋙ Φ) ⋙
      oneEval eE) eg) (NatTrans.ext (funext fun x => ?_))
  let x₀ : (V.obj (discSingle K)).total := (V.discIncl K).obj x
  let γ' : Path (coveredSingle.map h) (coveredSingle.map f ≫ coveredSingle.map g) :=
    (γ.map (continuous_coveredSingle_map K.1 N)).cast rfl (coveredSingle.map_comp f g).symm
  have h₁ := NatTrans.congr_app (pathMap_out (V := V) isLargeMarked_of_hom (D := discSingle K)
    (hD K) j γ') x₀
  have h₂ := NatTrans.congr_app (mapComp_out (V := V) isLargeMarked_of_hom (D := discSingle K)
    (D' := discSingle K') (hD K) (hD K') j (coveredSingle.map f) (coveredSingle.map g)
    (coveredSingle.map f ≫ coveredSingle.map g) rfl) x₀
  have h₃ := NatTrans.congr_app (q.col.move_cast_cell (X := discSingle K) (D := discSingle K')
    (γ.map (continuous_coveredSingle_map K.1 N)) (coveredSingle.map_comp f g).symm
    (a := coveredSingle.map f) (b := coveredSingle.map g)
    (coveredSingle.map_comp f g).symm rfl) x₀
  refine (membTri_app (A := V.value K.1.marked K.2) (B := V.value K'.1.marked K'.2) (D := E)
    rfl rfl rfl rfl T.cell x).trans
      (Eq.trans ?_ (FamPseudo.valuesTri_single.sandwich_app _ _ _ _).symm)
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ _)
    (congrArg (_ ≫ ·) (markedRestrict_cell_app
      (q.col.postcomp (oneEval eE)) f g (f ≫ g) rfl x).symm)))
  exact FamPseudo.valuesTri_single.paste (oneEval eE)
    (congrArg₂ (· ≫ ·) (h₁.trans (FamPseudo.valuesTri_single.sandwich_app _ _ _ _))
      (h₂.trans (FamPseudo.valuesTri_single.sandwich_app _ _ _ _))) h₃ rfl
    (s' := congrArg (fun y => (oneEval eE).obj
      ((q.col.cocone.leg (discSingle K') (coveredSingle.map g)).obj y))
        (DiskFunctor.obj_of_comp_eq_id (discEval_comp_incl K') _).symm)

/-- The triangle at three unions of marked discs of the functor on them is that of the data. -/
theorem sideTriangle_markedValueCocone_taut
    {K K' K'' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}}
    (hG : V.discsStructure.IsUniversal (D := asPresentable (V.value K''.1.marked K''.2))
      (markedValueCocone (tautMarkedSingle K'')))
    {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ K''.1} {h : K.1 ⟶ K''.1}
    (c : Path.Homotopic.Quotient h (f ≫ g)) :
    sideTriangle (D := K) (D' := K')
        (Pick.ofUniversal (L := V.discsStructure)
          (Large := fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface)
          (not_isLarge_coveredDiscs K'')
          (D := asPresentable (V.value K''.1.marked K''.2))
          (markedValueCocone (tautMarkedSingle K'')) hG) c =
      sideTriangle (D := K) (D' := K')
        (DiskFunctor.LinearStructure.Pick.taut (L := V.discsStructure)
          (Large := fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface)
          K'' (not_isLarge_coveredDiscs K'')) c := by
  induction c using Quotient.ind with | _ γ =>
  exact tri_compCell_eq _ _ _ _ _ _ _ _ rfl rfl rfl
    (NatTrans.ext (funext fun x => (taut_cell_app γ x).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
where
  taut_cell_app {K K' K'' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}} {f : K.1 ⟶ K'.1}
      {g : K'.1 ⟶ K''.1} {h : K.1 ⟶ K''.1}
      (γ : Path h (f ≫ g)) (x : (V.value K.1.marked K.2).carrier) :
      (((markedValueCocone (tautMarkedSingle (V := V) K'')).classMove K
            (Path.Homotopic.Quotient.mk γ)) ≪≫
        (markedValueCocone (tautMarkedSingle K'')).cocone.cell f g (f ≫ g) rfl).hom.app x =
      (((V.discsFunctor.tautCocone K'').classMove K (Path.Homotopic.Quotient.mk γ)) ≪≫
        (V.discsFunctor.tautCocone K'').cocone.cell f g (f ≫ g) rfl).hom.app x :=
    congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) (Category.comp_id _) rfl)

variable (hV : V.HasMarkedProjections)

theorem classTri_markedExtension {K K' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}}
    {f : K.1 ⟶ K'.1} {g : K'.1 ⟶ N} {h : K.1 ⟶ N} (c : Path.Homotopic.Quotient h (f ≫ g)) :
    (markedExtension hV).coveredData.classTri c =
      valuesTri isLargeMarked_of_hom (markedTautIndex (V := V) K) (markedTautIndex (V := V) K')
        (pickIndex (markedExtValue V) (markedExtPick hV) (coveredSingle.obj N))
        (coveredClass c) := by
  refine ((markedExtension hV).classTri_coveredData c).trans ?_
  refine Eq.trans (b := valuesTri isLargeMarked_of_hom
    (pickIndex (markedExtValue V) (markedExtPick hV) (coveredSingle.obj K.1))
    (pickIndex (markedExtValue V) (markedExtPick hV) (coveredSingle.obj K'.1))
    (pickIndex (markedExtValue V) (markedExtPick hV) (coveredSingle.obj N)) (coveredClass c))
    rfl ?_
  exact congr (pickIndex_markedExtPick hV (discSingle K))
    (pickIndex_markedExtPick hV (discSingle K'))
    (pickIndex (markedExtValue V) (markedExtPick hV) (coveredSingle.obj N))
    (f := coveredSingle.map f) (g := coveredSingle.map g) (h := coveredSingle.map h)
    (coveredClass c) _ HEq.rfl HEq.rfl HEq.rfl HEq.rfl
where
  congr {i i' j j' : PickIndex V IsLargeMarked} (hi : i = i') (hj : j = j')
      (l : PickIndex V IsLargeMarked) {f : i.1 ⟶ j.1}
      {g : j.1 ⟶ l.1} {h : i.1 ⟶ l.1} (t : Path.Homotopic.Quotient h (f ≫ g)) {f' : i'.1 ⟶ j'.1}
      {g' : j'.1 ⟶ l.1} {h' : i'.1 ⟶ l.1} (t' : Path.Homotopic.Quotient h' (f' ≫ g'))
      (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (ht : HEq t t') :
      valuesTri isLargeMarked_of_hom i j l t = valuesTri isLargeMarked_of_hom i' j' l t' := by
    subst hi hj
    obtain rfl := eq_of_heq hf
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq ht
    rfl

/-- The coherent functors of the extension extend the cocone of its value at a small marked
surface. -/
theorem extendsCocone_markedExtension (N : CoveredSurface.{w + 1}) [Small.{w} N.marked.surface] :
    (markedExtension hV).coveredData.ExtendsCocone (L := V.discsStructure)
      (Pick.ofUniversal (L := V.discsStructure)
        (Large := fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface)
        (not_not.2 ‹Small.{w} N.marked.surface›)
        (D := asPresentable (markedExtValue V N.marked))
        (markedValueCocone (markedSinglePick hV N)) (isUniversal_markedValueCocone hV N)) :=
  fun {_ _ _ _ _} c => (classTri_markedExtension hV c).trans
    (valuesTri_coveredSingle (markedSinglePick hV N) (not_not.2 ‹Small.{w} N.marked.surface›)
      (isUniversal_markedValueCocone hV N) c)

/-- The coherent functors of the extension extend the functor on unions of marked discs. -/
theorem extendsCocone_markedTaut (K'' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) :
    (markedExtension hV).coveredData.ExtendsCocone
      (DiskFunctor.LinearStructure.Pick.taut (L := V.discsStructure)
        (Large := fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface)
        K'' (not_isLarge_coveredDiscs K'')) := by
  intro c
  rename_i K K' f g h
  refine (classTri_markedExtension hV c).trans ?_
  refine Eq.trans ?_ (sideTriangle_markedValueCocone_taut
    (isUniversal_markedValueCocone_taut K'') c)
  refine Eq.trans ?_ (valuesTri_coveredSingle (tautMarkedSingle K'')
    (not_isLarge_coveredDiscs K'') (isUniversal_markedValueCocone_taut K'') c)
  exact target (i := markedTautIndex (V := V) K) (j := markedTautIndex (V := V) K')
    (pickIndex_markedExtPick hV (discSingle K'')) (f := coveredSingle.map f)
    (g := coveredSingle.map g) (h := coveredSingle.map h) (coveredClass c) _
    HEq.rfl HEq.rfl HEq.rfl
where
  target {i j l l' : PickIndex V IsLargeMarked} (hl : l = l')
      {f : i.1 ⟶ j.1} {g : j.1 ⟶ l.1} {h : i.1 ⟶ l.1} (t : Path.Homotopic.Quotient h (f ≫ g))
      {g' : j.1 ⟶ l'.1} {h' : i.1 ⟶ l'.1} (t' : Path.Homotopic.Quotient h' (f ≫ g'))
      (hg : HEq g g') (hh : HEq h h') (ht : HEq t t') :
      valuesTri isLargeMarked_of_hom i j l t = valuesTri isLargeMarked_of_hom i j l' t' := by
    subst hl
    obtain rfl := eq_of_heq hg
    obtain rfl := eq_of_heq hh
    obtain rfl := eq_of_heq ht
    rfl

end FamPseudoOn

end FactorizationHomology.Bridge

end
