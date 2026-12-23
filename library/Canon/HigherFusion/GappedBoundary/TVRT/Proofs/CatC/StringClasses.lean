import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveSpans
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Segal

/-!
# Classes of strings

A string of length one in a simplicial category is an arrow of its space. Its class in the homotopy
category depends only on its isomorphism class, triangles compose classes, degenerate strings are
identities, and maps of simplicial categories act on the strings. So invertible strings are
equivalences.

## Main definitions

* `FurtherProofs.CatC.stringClass`

## Main results

* `FurtherProofs.CatC.stringClass_comp`, `FurtherProofs.CatC.stringClass_eq_id`
* `FurtherProofs.CatC.map_stringClass`
* `FurtherProofs.CatC.isEquivalentObj_point_of_isInvertibleString`
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
  HigherCat.NUpleSimplicialSpace

universe w

noncomputable section

namespace FurtherProofs.CatC

/-- Comparison maps of squares of functors, at a point. -/
theorem comp_lift_app {J : Type*} [Category J] {W F G H : J ⥤ SSet.{w}} {f : F ⟶ H} {g : G ⟶ H}
    {p : W ⟶ F} {q : W ⟶ G} (h : p ≫ f = q ≫ g) (j : J) {T : SSet.{w}} (t : T ⟶ W.obj j) :
    t ≫ (hoPullbackFunctor.lift h).app j = hoPullback.lift
      (show (t ≫ p.app j) ≫ f.app j = (t ≫ q.app j) ≫ g.app j by
        rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, h, NatTrans.comp_app]) :=
  hoPullback.comp_lift (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]) t

variable {C C' : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

/-- A string as a simplex of the underlying simplicial space. -/
def stringSimplex {n : ℕ} (s : C.obj (op ⦋n⦌)) : ((columnNerve.obj C).zeroSlice _⦋n⦌) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ s⟩ : Core (ComposableArrows (C.obj (op ⦋n⦌)) 0))

theorem restrict_point (x : C.obj (op ⦋0⦌)) (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) :
    (restrictFunctor C f).obj x = x := by
  rw [Subsingleton.elim f (𝟙 _)]
  exact congrArg (fun F => F.toFunctor.obj x) (C.map_id _)

theorem objZero_point (x : C.obj (op ⦋0⦌)) :
    (columnNerve.obj C).objZero (point C x) = stringSimplex x :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ (restrict_point x _)))

theorem zeroSlice_map_stringSimplex {m n : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (s : C.obj (op ⦋n⦌)) :
    ((columnNerve.obj C).zeroSlice.map f.op).app (op ⦋0⦌) (stringSimplex s) =
      stringSimplex ((restrictFunctor C f).obj s) :=
  ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

section Classes

variable {x y z : C.obj (op ⦋0⦌)}

theorem edgeSource_stringSimplex (f : Strings ![x, y]) :
    edgeSource (columnNerve.obj C).zeroSlice (stringSimplex f.obj) =
      (columnNerve.obj C).objZero (point C x) :=
  (zeroSlice_map_stringSimplex _ _).trans
    ((congrArg stringSimplex (f.property 0)).trans (objZero_point x).symm)

theorem edgeTarget_stringSimplex (f : Strings ![x, y]) :
    edgeTarget (columnNerve.obj C).zeroSlice (stringSimplex f.obj) =
      (columnNerve.obj C).objZero (point C y) :=
  (zeroSlice_map_stringSimplex _ _).trans
    ((congrArg stringSimplex (f.property 1)).trans (objZero_point y).symm)

/-- The class of a string. -/
def stringClass (f : Strings ![x, y]) : hoCat.mk (point C x) ⟶ hoCat.mk (point C y) :=
  hoCat.homOfEdge (stringSimplex f.obj) (edgeSource_stringSimplex f) (edgeTarget_stringSimplex f)

/-- The class of a string is that of its arrow. -/
theorem homMk_edgesMap [Quiver.IsThin (C.obj (op ⦋0⦌))] (f : Strings ![x, y]) :
    hoCat.homMk (objMap (edgesMap x y) (chainVertex f)) = stringClass f := by
  refine congrArg (fun a => hoCat.homMk a) ((congrArg (objMap (edgesMap x y))
    (SSet.yonedaEquiv.apply_symm_apply (chainVertex f)).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)))
  refine (comp_lift_app _ _ _).trans (hoPullback.lift_congr _ ?_ ?_)
  · refine SSet.yonedaEquiv.injective (((SSet.yonedaEquiv_comp _ _).trans (congrArg _
      (SSet.yonedaEquiv.apply_symm_apply _))).trans (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm))
    exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Isomorphic strings have one class. -/
theorem stringClass_congr [Quiver.IsThin (C.obj (op ⦋0⦌))] {f g : Strings ![x, y]}
    (i : f.obj ≅ g.obj) : stringClass f = stringClass g := by
  rw [← homMk_edgesMap, ← homMk_edgesMap]
  exact hoCat.homMk_eq_of_isEquivalentObj (IsEquivalentObj.map (edgesMap x y)
    (isEquivalentObj_chainVertex_iff.2 ⟨ObjectProperty.isoMk _ i⟩))

/-- Triangles compose classes. -/
theorem stringClass_comp (t : Strings ![x, y, z]) :
    stringClass ((firstEdge x y z).obj t) ≫ stringClass ((secondEdge x y z).obj t) =
      stringClass ((longEdge x y z).obj t) := by
  have hv (i : Fin 3) : triangleVertex (columnNerve.obj C).zeroSlice (stringSimplex t.obj) i =
      (columnNerve.obj C).objZero (point C (![x, y, z] i)) :=
    (zeroSlice_map_stringSimplex _ _).trans
      ((congrArg stringSimplex (t.property i)).trans (objZero_point _).symm)
  have key := hoCat.homOfEdge_comp_of_triangle (columnNerve.obj C) (x := point C x)
    (y := point C y) (z := point C z) (stringSimplex t.obj) (hv 0) (hv 1) (hv 2)
  have e₂ := hoCat.homOfEdge_congr (columnNerve.obj C) (x := point C x) (y := point C y)
    (zeroSlice_map_stringSimplex (SimplexCategory.δ (2 : Fin 3)) t.obj).symm
    (edgeSource_stringSimplex ((firstEdge x y z).obj t))
    (edgeTarget_stringSimplex ((firstEdge x y z).obj t))
    ((edgeSource_δ _ _ 2).trans (hv 0)) ((edgeTarget_δ _ _ 2).trans (hv 1))
  have e₀ := hoCat.homOfEdge_congr (columnNerve.obj C) (x := point C y) (y := point C z)
    (zeroSlice_map_stringSimplex (SimplexCategory.δ (0 : Fin 3)) t.obj).symm
    (edgeSource_stringSimplex ((secondEdge x y z).obj t))
    (edgeTarget_stringSimplex ((secondEdge x y z).obj t))
    ((edgeSource_δ _ _ 0).trans (hv 1)) ((edgeTarget_δ _ _ 0).trans (hv 2))
  have e₁ := hoCat.homOfEdge_congr (columnNerve.obj C) (x := point C x) (y := point C z)
    (zeroSlice_map_stringSimplex (SimplexCategory.δ (1 : Fin 3)) t.obj).symm
    (edgeSource_stringSimplex ((longEdge x y z).obj t))
    (edgeTarget_stringSimplex ((longEdge x y z).obj t))
    ((edgeSource_δ _ _ 1).trans (hv 0)) ((edgeTarget_δ _ _ 1).trans (hv 2))
  exact (congrArg₂ (· ≫ ·) e₂ e₀).trans (key.trans e₁.symm)

/-- Degenerate strings are identities. -/
theorem stringClass_eq_id [Quiver.IsThin (C.obj (op ⦋0⦌))] (f : Strings ![x, x])
    (i : f.obj ≅ (restrictFunctor C (SimplexCategory.σ 0)).obj x) :
    stringClass f = 𝟙 _ := by
  have hx (j : Fin 2) : (stringVertex C (a := ⦋1⦌) j).obj
      ((restrictFunctor C (SimplexCategory.σ 0)).obj x) = ![x, x] j := by
    refine Eq.trans (congrArg (fun F : _ ⥤ _ => F.obj x) (restrictFunctor_comp _ _).symm)
      ((restrict_point x _).trans ?_)
    fin_cases j <;> rfl
  exact (stringClass_congr (g := ⟨_, hx⟩) i).trans ((hoCat.homOfEdge_congr (columnNerve.obj C)
    (zeroSlice_map_stringSimplex (SimplexCategory.σ (0 : Fin 1)) x).symm _ _
    ((mapSpace.edgeSource_σ _ _).trans (objZero_point x).symm)
    ((mapSpace.edgeTarget_σ _ _).trans (objZero_point x).symm)).trans (hoCat.homOfEdge_σ _ _ _ _ _))

end Classes

theorem objMap_point (φ : C ⟶ C') {x : C.obj (op ⦋0⦌)} {x' : C'.obj (op ⦋0⦌)}
    (h : (φ.app (op ⦋0⦌)).toFunctor.obj x = x') :
    objMap (columnNerve.map φ) (point C x) = point C' x' := by
  subst h
  exact ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))

/-- Maps of simplicial categories act on classes of strings. -/
theorem map_stringClass [Quiver.IsThin (C'.obj (op ⦋0⦌))] (φ : C ⟶ C') {x y : C.obj (op ⦋0⦌)}
    {x' y' : C'.obj (op ⦋0⦌)} (hx : (φ.app (op ⦋0⦌)).toFunctor.obj x = x')
    (hy : (φ.app (op ⦋0⦌)).toFunctor.obj y = y') {f : Strings ![x, y]} {g : Strings ![x', y']}
    (i : (φ.app (op ⦋1⦌)).toFunctor.obj f.obj ≅ g.obj) :
    (hoCat.map (columnNerve.map φ)).map (stringClass f) =
      eqToHom (congrArg hoCat.mk (objMap_point φ hx)) ≫ stringClass g ≫
        eqToHom (congrArg hoCat.mk (objMap_point φ hy)).symm := by
  let f' : Strings ![x', y'] := (stringsLift φ (forall_fin_two_eq hx hy)).obj f
  rw [← stringClass_congr (f := f') i]
  have he : (((curryMap (columnNerve.map φ)).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (stringSimplex f.obj) = stringSimplex f'.obj :=
    ComposableArrows.ext₀ (congrArg Core.mk (ComposableArrows.ext₀ rfl))
  have hs := (congrArg (edgeSource (columnNerve.obj C').zeroSlice) he).trans
    ((edgeSource_stringSimplex f').trans (congrArg _ (objMap_point φ hx).symm))
  have ht := (congrArg (edgeTarget (columnNerve.obj C').zeroSlice) he).trans
    ((edgeTarget_stringSimplex f').trans (congrArg _ (objMap_point φ hy).symm))
  refine (map_homOfEdge _ _ _ _ hs ht).trans ((hoCat.homOfEdge_congr _ he _ _
    (he ▸ hs) (he ▸ ht)).trans ?_)
  exact hoCat.homOfEdge_eq_eqToHom_comp _ (objMap_point φ hx) (objMap_point φ hy) _ _ _ _ _

/-- Isomorphic objects of the homotopy category of a fold Segal space are equivalent. -/
theorem isEquivalentObj_of_iso_of_isNFoldSegal {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    (hX : IsNFoldSegal X) {x y : X.Obj} (i : hoCat.mk x ≅ hoCat.mk y) : IsEquivalentObj X x y := by
  obtain ⟨Y, c, -, hY, hc⟩ := HigherFusion.Condensation.exists_isCompletion hX
  exact hc.isEquivalentObj_of_map_of_isNFoldSegal hX hY.1
    (isEquivalentObj_of_hoCat_iso hY ((hoCat.map c).mapIso i))

theorem vertex_restrict {m n : ℕ} (f : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (s : C.obj (op ⦋n⦌))
    (i : Fin (m + 1)) : (stringVertex C (a := ⦋m⦌) i).obj ((restrictFunctor C f).obj s) =
      (stringVertex C (a := ⦋n⦌) (f.toOrderHom i)).obj s :=
  congrArg (fun F => F.toFunctor.obj s) (C.map_comp f.op (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).symm

/-- An invertible string gives an isomorphism. -/
theorem isIso_stringClass [Quiver.IsThin (C.obj (op ⦋0⦌))]
    (hd : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y) {x y : C.obj (op ⦋0⦌)} (f : Strings ![x, y])
    (hf : IsInvertibleString C f.obj) : IsIso (stringClass f) := by
  obtain ⟨⟨s, z, ⟨i⟩, ⟨j⟩⟩, t, z', ⟨i'⟩, ⟨j'⟩⟩ := hf
  have hv {n : ℕ} {a b : C.obj (op ⦋n⦌)} (e : a ≅ b) (k : Fin (n + 1)) :
      (stringVertex C (a := ⦋n⦌) k).obj a = (stringVertex C (a := ⦋n⦌) k).obj b :=
    hd _ _ ((stringVertex C (a := ⦋n⦌) k).map e.hom)
  have hz (z : C.obj (op ⦋0⦌)) (k : Fin 2) : (stringVertex C (a := ⦋1⦌) k).obj
      ((restrictFunctor C (SimplexCategory.σ 0)).obj z) = z :=
    (vertex_restrict _ _ _).trans (restrict_point z _)
  have s₀ : (stringVertex C (a := ⦋2⦌) 0).obj s = x :=
    (vertex_restrict (SimplexCategory.δ (2 : Fin 3)) s 0).symm.trans ((hv i 0).trans (f.property 0))
  have s₁ : (stringVertex C (a := ⦋2⦌) 1).obj s = y :=
    (vertex_restrict (SimplexCategory.δ (2 : Fin 3)) s 1).symm.trans ((hv i 1).trans (f.property 1))
  have s₂ : (stringVertex C (a := ⦋2⦌) 2).obj s = z :=
    (vertex_restrict (SimplexCategory.δ (1 : Fin 3)) s 1).symm.trans ((hv j 1).trans (hz z 1))
  obtain rfl : z = x := ((hv j 0).trans (hz z 0)).symm.trans
    ((vertex_restrict (SimplexCategory.δ (1 : Fin 3)) s 0).trans s₀)
  have t₀ : (stringVertex C (a := ⦋2⦌) 1).obj t = z :=
    (vertex_restrict (SimplexCategory.δ (0 : Fin 3)) t 0).symm.trans
      ((hv i' 0).trans (f.property 0))
  have t₁ : (stringVertex C (a := ⦋2⦌) 2).obj t = y :=
    (vertex_restrict (SimplexCategory.δ (0 : Fin 3)) t 1).symm.trans
      ((hv i' 1).trans (f.property 1))
  have t₂ : (stringVertex C (a := ⦋2⦌) 0).obj t = z' :=
    (vertex_restrict (SimplexCategory.δ (1 : Fin 3)) t 0).symm.trans ((hv j' 0).trans (hz z' 0))
  obtain rfl : z' = y := ((hv j' 1).trans (hz z' 1)).symm.trans
    ((vertex_restrict (SimplexCategory.δ (1 : Fin 3)) t 1).trans t₁)
  let S : Strings ![z, z', z] := ⟨s, fun k => by fin_cases k; exacts [s₀, s₁, s₂]⟩
  let T : Strings ![z', z, z'] := ⟨t, fun k => by fin_cases k; exacts [t₂, t₀, t₁]⟩
  have h : stringClass f ≫ stringClass ((secondEdge _ _ _).obj S) = 𝟙 _ := by
    rw [stringClass_congr (g := (firstEdge _ _ _).obj S) i.symm, stringClass_comp]
    exact stringClass_eq_id _ j
  have h' : stringClass ((firstEdge _ _ _).obj T) ≫ stringClass f = 𝟙 _ := by
    rw [stringClass_congr (g := (secondEdge _ _ _).obj T) i'.symm, stringClass_comp]
    exact stringClass_eq_id _ j'
  refine ⟨_, h, ?_⟩
  rw [← h', ← Category.id_comp (stringClass ((secondEdge _ _ _).obj S)), ← h', Category.assoc,
    Category.assoc, reassoc_of% h]

/-- The space of a simplicial category of strings is a fold Segal space. -/
theorem isNFoldSegal_columnNerve {C : SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}} (hC : IsStringColumn C) :
    IsNFoldSegal (columnNerve.obj C) :=
  isNFoldSegal_nerveGamma (Q := CategoryTheory.Prod.snd SegalGamma SimplexCategoryᵒᵖ ⋙ C) (1 : ℕ) hC

/-- An invertible string gives an equivalence. -/
theorem isEquivalentObj_point_of_isInvertibleString {C : SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}
    (hC : IsStringColumn C) (hd : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y) {x y : C.obj (op ⦋0⦌)}
    (f : Strings ![x, y]) (hf : IsInvertibleString C f.obj) :
    IsEquivalentObj (columnNerve.obj C) (point C x) (point C y) := by
  have := hC.isThin
  have := isIso_stringClass hd f hf
  exact isEquivalentObj_of_iso_of_isNFoldSegal (isNFoldSegal_columnNerve hC)
    (asIso (stringClass f))

end FurtherProofs.CatC
