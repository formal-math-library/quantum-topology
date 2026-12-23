/-
Left Kan extensions from marked discs give universal cocones at small marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.MapUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadRestricted
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMember
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSlices
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnions

/-!
# The value of a marked factorization homology at a small marked surface

A map on marked surfaces gives a functor on the unions of marked discs, with the members of its
values at their one-member families as values.  At every marked surface the values of the
morphisms into it form a cocone on this functor.

* `markedDiscsReading`, `markedDiscsLinear`: the functor and its linear structure.
* `markedTautCocone`: the cocone at a marked surface.
* `isUniversal_markedTautCocone`: it is universal where the map is a left Kan extension from the
  marked discs at a small marked surface.
* `isUniversal_markedTautCocone_of_isFactorizationHomology`: so at every small marked surface for
  a factorization homology.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.LinearStructure

variable {k : Type w} [CommRing k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)

/-- The category at a marked surface: the member of the value at its one-member family. -/
def markedSingleValue (X : CoveredSurface.{w + 1}) : Pr.{w, w, w + 1} k :=
  (readObj (markedData 𝔾) ⟨coveredSingle.obj X, trivial⟩).2
    ⟨0, (card_markedData h ⟨coveredSingle.obj X, trivial⟩).symm ▸ Nat.one_pos⟩

theorem readObj_coveredSingle (X : CoveredSurface.{w + 1}) :
    readObj (markedData 𝔾) ⟨coveredSingle.obj X, trivial⟩ = single (markedSingleValue h X) :=
  eq_single_member (card_markedData h ⟨coveredSingle.obj X, trivial⟩)

/-- The functor on unions of marked discs read from a map on marked surfaces. -/
def markedDiscsReading :
    DiskFunctor.{w, w + 1} (C := CoveredSurface.{w + 1}) CoveredSurface.continuous_comp
      IsMarkedDiscs :=
  ((markedReading 𝔾).comap coveredSingle continuous_coveredSingle_map fun _ _ => trivial).conj
    (fun X => Cat.of (markedSingleValue h X.1).carrier)
    (fun X => oneIncl (readObj_coveredSingle h X.1))
    (fun X => oneEval (readObj_coveredSingle h X.1))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)

/-- The functor of members of an embedding. -/
abbrev markedSingleMap {X Y : CoveredSurface.{w + 1}} (f : X ⟶ Y) :
    (markedSingleValue h X).carrier ⥤ (markedSingleValue h Y).carrier :=
  (oneIncl (readObj_coveredSingle h X) ⋙ Hom.functor (readHom (markedData 𝔾)
    (X := ⟨coveredSingle.obj X, trivial⟩) (Y := ⟨coveredSingle.obj Y, trivial⟩)
    (coveredSingle.map f))) ⋙ oneEval (readObj_coveredSingle h Y)

include h in
theorem index_readHom_coveredSingle {X Y : CoveredSurface.{w + 1}} (f : X ⟶ Y)
    (i : Fin (readObj (markedData 𝔾) ⟨coveredSingle.obj X, trivial⟩).1) :
    Hom.index (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj X, trivial⟩)
      (Y := ⟨coveredSingle.obj Y, trivial⟩) (coveredSingle.map f)) i ≠ none :=
  index_readHom_ne_none (markedData_proj h) _ (fun j => by
    change OperadicNerve.Fam.Hom.index (coveredSingle.map f).1 j ≠ none
    rw [index_coveredSingle_map f j]
    exact Option.some_ne_none _) i

theorem good_markedDiscsReading {X Y : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}}
    (f : X.1 ⟶ Y.1) :
    IsCocontinuousLinear (D := markedSingleValue h X.1) (E := markedSingleValue h Y.1)
      (((markedDiscsReading h).map X Y).obj ⟨f⟩) :=
  additive_linear_preservesColimits_oneMap (readObj_coveredSingle h X.1)
    (readObj_coveredSingle h Y.1) _ (index_readHom_coveredSingle h f)

/-- The presentable linear structures of the values. -/
def markedDiscsLinear : (markedDiscsReading h).LinearStructure k where
  preadditive X := (asPresentable (markedSingleValue h X.1)).preadditive
  linear X := (asPresentable (markedSingleValue h X.1)).linear
  isLocallyPresentable X := (asPresentable (markedSingleValue h X.1)).isLocallyPresentable
  map_additive f := (good_markedDiscsReading h f).1
  map_linear f := (good_markedDiscsReading h f).2.1
  map_preservesColimits f := (good_markedDiscsReading h f).2.2

theorem isStrictId_markedDiscsReading : (markedDiscsReading h).IsStrictId :=
  DiskFunctor.IsStrictId.conj _ _ _ _ _ _
    (DiskFunctor.IsStrictId.comap _ _ _ _ (isStrictId_markedReading 𝔾))

/-- The values of the morphisms into a marked surface, on unions of marked discs. -/
def markedTautCocone (N : CoveredSurface.{w + 1}) :
    (markedDiscsReading h).PathCocone N (markedSingleValue h N).carrier :=
  DiskFunctor.PathCocone.conj
    (F := (markedReading 𝔾).comap (hC := CoveredSurface.continuous_comp) (P := IsMarkedDiscs)
      coveredSingle continuous_coveredSingle_map fun _ _ => trivial)
    (fun X => Cat.of (markedSingleValue h X.1).carrier)
    (fun X => oneIncl (readObj_coveredSingle h X.1))
    (fun X => oneEval (readObj_coveredSingle h X.1))
    (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _)
    ((((markedReading 𝔾).tautCocone ⟨coveredSingle.obj N, trivial⟩).postcomp
      (oneEval (readObj_coveredSingle h N))).comap (hC := CoveredSurface.continuous_comp)
        (P := IsMarkedDiscs) coveredSingle continuous_coveredSingle_map fun _ _ => trivial)

theorem isLinearLeg_markedTautCocone (N : CoveredSurface.{w + 1})
    (X : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) (f : X.1 ⟶ N) :
    (markedDiscsLinear h).IsLinearLeg (E := asPresentable (markedSingleValue h N))
      ((markedTautCocone h N).cocone.leg X f) := by
  obtain ⟨h₁, h₂, h₃⟩ := additive_linear_preservesColimits_oneMap (readObj_coveredSingle h X.1)
    (readObj_coveredSingle h N) _ (index_readHom_coveredSingle h f)
  exact ⟨h₁, h₂, h₃⟩

variable (𝔾) in
/-- The map on the underlying ∞-category of the embeddings that hit every mark. -/
abbrev coveredMap :
    (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}) ⟶ PrOp.{w} k :=
  coveredToMarked ≫ (underlying (Mkd2Op.{w + 1}).2).ι ≫ 𝔾

/-- A path of embeddings as one of covering morphisms of one-member families. -/
abbrev coveredWidePath {X Y Z : CoveredSurface.{w + 1}} {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    (γ : Path e (f ≫ g)) : Path (coveredSingle.map e) (coveredSingle.map f ≫ coveredSingle.map g) :=
  (γ.map (continuous_coveredSingle_map X Z)).cast rfl (coveredSingle.map_comp f g).symm

/-- The value at a triangle is read on the covering morphisms of one-member families. -/
theorem imageTri_coveredMap {X Y Z : CoveredSurface.{w + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) {e : X ⟶ Z}
    (γ : Path e (f ≫ g)) :
    imageTri (coveredMap 𝔾) (underTriangle injective_coveredForget_map f g γ)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      (markedData 𝔾).tri (partTriangle (P := coveringPart.{w})
        (X := ⟨coveredSingle.obj X, trivial⟩) (Y := ⟨coveredSingle.obj Y, trivial⟩)
        (Z := ⟨coveredSingle.obj Z, trivial⟩) (coveredSingle.map f) (coveredSingle.map g)
        (coveredWidePath γ)) := by
  refine Eq.trans ?_ (tri_ofHom _ _).symm
  refine congrArg (fun τ => imageTri 𝔾 τ (by decide : (0 : Fin 3) ≤ 1)
    (by decide : (1 : Fin 3) ≤ 2)) (Subtype.ext ?_)
  exact (coveredToMarked_underTriangle f g γ).trans (triangle_congr rfl rfl fun _ => rfl)

/-- The value at a triangle is that of functors of members and an isomorphism read as the path and
the comparison. -/
theorem imageTri_coveredMap_eq {X Y Z : CoveredSurface.{w + 1}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {e : X ⟶ Z} (γ : Path e (f ≫ g)) (hΦ : IsCocontinuousLinear (markedSingleMap h f))
    (hΓ : IsCocontinuousLinear (markedSingleMap h g))
    (hΗ : IsCocontinuousLinear (markedSingleMap h e))
    (θ : markedSingleMap h e ≅ markedSingleMap h f ⋙ markedSingleMap h g)
    (hθ : ∀ x, ∃ q : (oneEval (readObj_coveredSingle h Z)).obj
        ((Hom.functor (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj X, trivial⟩)
            (Y := ⟨coveredSingle.obj Y, trivial⟩) (coveredSingle.map f) ≫
          readHom (markedData 𝔾) (X := ⟨coveredSingle.obj Y, trivial⟩)
            (Y := ⟨coveredSingle.obj Z, trivial⟩) (coveredSingle.map g))).obj
          ((oneIncl (readObj_coveredSingle h X)).obj x)) =
        (markedSingleMap h f ⋙ markedSingleMap h g).obj x,
      θ.hom.app x = ((oneEval (readObj_coveredSingle h Z)).map
        (cellApp (readPath (markedData 𝔾) (X := ⟨coveredSingle.obj X, trivial⟩)
            (Y := ⟨coveredSingle.obj Z, trivial⟩) (γ.map (continuous_coveredSingle_map X Z)))
          ((oneIncl (readObj_coveredSingle h X)).obj x)) ≫
      (oneEval (readObj_coveredSingle h Z)).map
        (cellApp (readComp (markedData 𝔾) (X := ⟨coveredSingle.obj X, trivial⟩)
            (Y := ⟨coveredSingle.obj Y, trivial⟩) (Z := ⟨coveredSingle.obj Z, trivial⟩)
            (coveredSingle.map f) (coveredSingle.map g) (coveredSingle.map (f ≫ g))
            (coveredSingle.map_comp f g).symm)
          ((oneIncl (readObj_coveredSingle h X)).obj x))) ≫ eqToHom q) :
    imageTri (coveredMap 𝔾) (underTriangle injective_coveredForget_map f g γ)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      ⟨single (markedSingleValue h X), single (markedSingleValue h Y),
        single (markedSingleValue h Z), Hom.ofFunctor (markedSingleMap h f) hΦ,
        Hom.ofFunctor (markedSingleMap h g) hΓ, Hom.ofFunctor (markedSingleMap h e) hΗ,
        compCell hΗ hΦ hΓ θ⟩ := by
  refine (imageTri_coveredMap f g γ).trans ?_
  refine tri_eq_compCell (readObj_coveredSingle h X) (readObj_coveredSingle h Y)
    (readObj_coveredSingle h Z) _ _ _ (index_readHom_coveredSingle h f)
    (index_readHom_coveredSingle h g) (index_readHom_coveredSingle h e) _ hΦ hΓ hΗ θ
    (fun x => (hθ x).choose) fun x => ?_
  refine (hθ x).choose_spec.trans (congrArg (· ≫ _) (Eq.symm ?_))
  refine (congrArg (fun m => (oneEval (readObj_coveredSingle h Z)).map (cellApp m
    ((oneIncl (readObj_coveredSingle h X)).obj x)))
      (readCell_eq (markedData 𝔾) (X := ⟨coveredSingle.obj X, trivial⟩)
        (Y := ⟨coveredSingle.obj Y, trivial⟩) (Z := ⟨coveredSingle.obj Z, trivial⟩)
        (coveredSingle.map_comp f g).symm (coveredWidePath γ)
        (γ.map (continuous_coveredSingle_map X Z)) (Path.Homotopic.refl _))).trans ?_
  exact (congrArg (oneEval _).map (cellApp_comp _ _ _)).trans ((oneEval _).map_comp _ _)

variable {N : CoveredSurface.{w + 1}}

/-- At unions of marked discs the map has the triangles of the functor read from it. -/
theorem imageTri_coveredMap_taut {Large : CoveredSurface.{w + 1} → Prop}
    {D D' D'' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}} (a : D.1 ⟶ D'.1)
    (b : D'.1 ⟶ D''.1) {c : D.1 ⟶ D''.1} (α : Path c (a ≫ b)) (hD'' : ¬ Large D''.1) :
    imageTri (coveredMap 𝔾) (underTriangle injective_coveredForget_map a b α)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      sideTriangle (Pick.taut (L := markedDiscsLinear h) (Large := Large) D'' hD'')
        (Path.Homotopic.Quotient.mk α) :=
  imageTri_coveredMap_eq h a b α _ _ _ _ fun x => ⟨congrArg (fun Φ => Φ.obj x) (congrArg
      (fun Ψ => ((oneIncl (readObj_coveredSingle h D.1) ⋙
        Hom.functor (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj D.1, trivial⟩)
          (Y := ⟨coveredSingle.obj D'.1, trivial⟩) (coveredSingle.map a))) ⋙ Ψ) ⋙
          Hom.functor (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj D'.1, trivial⟩)
            (Y := ⟨coveredSingle.obj D''.1, trivial⟩) (coveredSingle.map b)) ⋙
            oneEval (readObj_coveredSingle h D''.1))
      (oneEval_comp_oneIncl (readObj_coveredSingle h D'.1)).symm), by
    refine (NatTrans.comp_app _ _ x).trans ?_
    refine Eq.trans (congrArg₂ (· ≫ ·) rfl (NatTrans.comp_app _ _ x)) ?_
    rw [eqToIso.hom]
    exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_app _ x))).trans
      (Category.assoc _ _ _).symm⟩

/-- At a marked surface the map has the triangles of the cocone of morphisms into it. -/
theorem imageTri_coveredMap_markedTautCocone
    {D D' : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ N)
    {f : D.1 ⟶ N} (γ : Path f (a ≫ f')) :
    imageTri (coveredMap 𝔾) (underTriangle injective_coveredForget_map a f' γ)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) =
      coconeTriangle (markedTautCocone h N) (isLinearLeg_markedTautCocone h N)
        (Path.Homotopic.Quotient.mk γ) :=
  imageTri_coveredMap_eq h a f' γ _ _ _ _ fun x => ⟨congrArg (fun Φ => Φ.obj x) (congrArg
      (fun Ψ => ((oneIncl (readObj_coveredSingle h D.1) ⋙
        Hom.functor (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj D.1, trivial⟩)
          (Y := ⟨coveredSingle.obj D'.1, trivial⟩) (coveredSingle.map a))) ⋙ Ψ) ⋙
          Hom.functor (readHom (markedData 𝔾) (X := ⟨coveredSingle.obj D'.1, trivial⟩)
            (Y := ⟨coveredSingle.obj N, trivial⟩) (coveredSingle.map f')) ⋙
            oneEval (readObj_coveredSingle h N))
      (oneEval_comp_oneIncl (readObj_coveredSingle h D'.1)).symm), by
    refine (NatTrans.comp_app _ _ x).trans ?_
    refine (congrArg₂ (· ≫ ·) rfl (DiskFunctor.PathCocone.conjCell_hom_app
      (F := (markedReading 𝔾).comap (hC := CoveredSurface.continuous_comp) (P := IsMarkedDiscs)
        coveredSingle continuous_coveredSingle_map fun _ _ => trivial)
      (fun X => Cat.of (markedSingleValue h X.1).carrier)
      (fun X => oneIncl (readObj_coveredSingle h X.1))
      (fun X => oneEval (readObj_coveredSingle h X.1))
      (fun _ => oneEval_comp_oneIncl _) _ a f' (a ≫ f') rfl x)).trans ?_
    exact (congrArg (_ ≫ ·) (congrArg (· ≫ _) (Category.comp_id _))).trans
      (Category.assoc _ _ _).symm⟩

/-- Values at all marked surfaces that are those of the functor at the unions of marked discs. -/
theorem exists_markedDiscsPick :
    ∃ pick : ∀ X : CoveredSurface.{w + 1}, (markedDiscsLinear h).Pick
        (fun X : CoveredSurface.{w + 1} => IsLargeSurface.{w + 1, w} X.marked.surface) X,
      ∀ D : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X},
        pick D.1 = Pick.taut D (not_not.2 (small_of_markedDiscs D.2)) := by
  classical
  refine ⟨fun X => if hP : IsMarkedDiscs X then
      Pick.taut ⟨X, hP⟩ (not_not.2 (small_of_markedDiscs hP))
    else if hs : Small.{w} X.marked.surface then
      Pick.ofUniversal (L := markedDiscsLinear h) (not_not.2 hs)
        (exists_universal_marked (markedDiscsLinear h) X).choose_spec.choose
        (exists_universal_marked (markedDiscsLinear h) X).choose_spec.choose_spec
    else Pick.zero hs, fun D => dif_pos D.2⟩

/-- **Left Kan extensions from marked discs give universal cocones.**  At a small marked surface
where a map is a left Kan extension from the marked discs, the values of the morphisms into it
form a universal cocone. -/
theorem isUniversal_markedTautCocone (hN : Small.{w} N.marked.surface)
    (hLKE : IsLeftKanExtendedAt (PrOp.proj k) (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1} 𝔾
      (Mkd2Op.vertex N.marked)) :
    (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N) := by
  obtain ⟨pick, hpick⟩ := exists_markedDiscsPick h
  obtain ⟨g, x, hh, hxv, hx⟩ := (isLeftKanExtendedAt_marked_iff (PrOp.proj k) 𝔾 N).1 hLKE
  refine isUniversal_of_isColimitCocone_map injective_coveredForget_map (coveredMap 𝔾)
    pt_mem_coveredDiscs_iff rfl (fun {_ _} f => isLargeSurface_of_hom f.1.1) pick
    (fun D => not_not.2 (small_of_markedDiscs D.2)) hpick (isStrictId_markedDiscsReading h)
    (fun {_ _ _} a b {_} α => imageTri_coveredMap_taut h a b α _) (not_not.2 hN) (markedTautCocone h N)
    (isLinearLeg_markedTautCocone h N)
    (fun {_ _} a f' {_} γ => imageTri_coveredMap_markedTautCocone h a f' γ) ?_ hh
    (hxv.trans ?_) hx
  · refine Eq.trans ?_ (readObj_coveredSingle h N)
    refine Eq.symm ((CellMap.obj_eq_family _ _).trans ?_)
    refine (congrArg (fun G : (coveringPart.{w}.sub : SSet.{w + 2}) ⟶ PrOp.{w} k =>
      PrOp.family (G.app (op ⦋0⦌) (partVertex (P := coveringPart.{w})
        ⟨coveredSingle.obj N, trivial⟩))) (CellMap.toHom_ofHom 𝔾)).trans ?_
    exact congrArg PrOp.family (congrArg (𝔾.app (op ⦋0⦌)) (Subtype.ext rfl))
  · exact congrArg (𝔾.app (op ⦋0⦌)) (Subtype.ext rfl)

/-- **At every small marked surface a factorization homology of marked surfaces gives a universal
cocone on the marked discs over it.** -/
theorem isUniversal_markedTautCocone_of_isFactorizationHomology
    (hG : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k) 𝔾)
    (hN : Small.{w} N.marked.surface) :
    (markedDiscsLinear h).IsUniversal (D := asPresentable (markedSingleValue h N))
      (markedTautCocone h N) :=
  isUniversal_markedTautCocone h hN (hG.2.2.2 N.marked hN)

end FactorizationHomology.Bridge

end
