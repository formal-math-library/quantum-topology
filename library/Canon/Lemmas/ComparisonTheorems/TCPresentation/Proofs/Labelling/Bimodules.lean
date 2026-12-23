/-
The finite bimodule categories exhaust the 1-morphisms between finite tensor categories in the
space of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleEnds
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.EdgeDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.EndDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomPaths
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.LabelDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Objects
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.UnitCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringTrans

/-!
# The 1-morphisms between finite tensor categories

Every 1-morphism between the images of two finite tensor categories in the space of composite
algebras lies in the component of the image of a finite bimodule category over them.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.comap_endMap_eq`: the ends of the diagram of a 1-morphism.
* `ComparisonTheorems.TCPresentation.labelTrans`: the maps from the strings of finite tensor categories to
  their part of the space of composite algebras.
* `ComparisonTheorems.TCPresentation.partDiagram_obj`, `partDiagram_bimodule`: the diagrams of the images
  of finite tensor categories and of finite bimodule categories.
* `ComparisonTheorems.TCPresentation.exists_π₀_mk_bimodule_eq`: the result.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace InfinityCat
open Published2.DuskinNerve HigherCat HigherCat.Bridge
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst snd)

namespace ComparisonTheorems.TCPresentation

open Diagrams (restrictObj)
open Points (levelDiagram chainPlaces)

section Ends

/-- The multi-index of the 1-morphisms and of their ends. -/
abbrev edgeIndex (a : SimplexCategory) : Fin (1 + 1 + 1) → SimplexCategory :=
  (MultiSimplex.cons 2).obj (a, MultiSimplex.zero 2)

/-- The inclusion of an end. -/
abbrev edgeEndMap (e : Fin 2) : edgeIndex ⦋0⦌ ⟶ edgeIndex ⦋1⦌ :=
  (MultiSimplex.cons 2).map (X := (⦋0⦌, MultiSimplex.zero 2)) (Y := (⦋1⦌, MultiSimplex.zero 2))
    (SimplexCategory.δ e, 𝟙 _)

/-- The inclusion of the shapes of the ends. -/
theorem cellShapeMap_edgeEndMap_comp_fst (e : Fin 2) :
    cellShapeMap.{u} (edgeEndMap e) ≫ fst _ _ = fst _ _ ≫ endMap e :=
  CartesianMonoidalCategory.tensorHom_fst _ _

/-- The shape of the degeneration of an object. -/
theorem cellShapeMap_toZero_edgeIndex_comp_fst :
    cellShapeMap.{u} (MultiSimplex.toZero (edgeIndex ⦋0⦌)) ≫ fst _ _ = fst _ _ := by
  refine (CartesianMonoidalCategory.tensorHom_fst _ _).trans ?_
  have h : (fun _ => MultiSimplex.toZero (edgeIndex ⦋0⦌) 0 : (fun _ : Fin 1 => ⦋0⦌) ⟶
      fun _ => ⦋0⦌) = 𝟙 (fun _ : Fin 1 => (⦋0⦌ : SimplexCategory)) :=
    funext fun _ => Subsingleton.elim _ _
  exact (congrArg (fun f => fst (chainShape.{u} 0) Δ[0] ≫ (NDelta.overFunctor.{u} 1).map f) h).trans
    ((congrArg (fst _ _ ≫ ·) ((NDelta.overFunctor.{u} 1).map_id _)).trans (Category.comp_id _))

variable {k : Type w} [Field k]

/-- The restriction to an end of a diagram of constant chains that is constant there. -/
theorem constDiagram_comap_edgeEndMap {Z : Diagram (tensorObj (chainShape.{w + 2} 1) Δ[1])
    (RexOp.{w} k)} {e : Fin 2} {L : Diagram (chainShape.{w + 2} 0) (RexOp.{w} k)}
    (h : Z.comap (whiskerRight (endMap e) Δ[1]) = L.comap (fst _ Δ[1])) (l : SimplexCategory) :
    (Chains.constDiagram l (Z.comap (whiskerRight (fst _ _) Δ[1]))).comap
        (whiskerRight (cellShapeMap (edgeEndMap e)) Δ[1]) =
      (Chains.constDiagram l (L.comap (fst _ _))).comap (fst _ _) := by
  have h₁ : whiskerRight (cellShapeMap.{w + 2} (edgeEndMap e)) Δ[1] ≫ whiskerRight (fst _ _) Δ[1] =
      whiskerRight (fst _ _) Δ[1] ≫ whiskerRight (endMap e) Δ[1] :=
    (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans ((congrArg (whiskerRight · Δ[1])
      (cellShapeMap_edgeEndMap_comp_fst e)).trans (MonoidalCategory.comp_whiskerRight _ _ _))
  have h₂ : (Z.comap (whiskerRight (fst _ _) Δ[1])).comap
      (whiskerRight (cellShapeMap (edgeEndMap e)) Δ[1]) = (L.comap (fst _ _)).comap (fst _ _) :=
    (congrArg (fun f => Z.comap f) h₁).trans
      ((congrArg (Diagram.comap (whiskerRight (fst _ _) Δ[1])) h).trans
        (congrArg (fun f => L.comap f) (CartesianMonoidalCategory.whiskerRight_fst _ _)))
  exact congrArg (Chains.constDiagram l) h₂

variable {Y T : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} {i : T ⟶ Y}
  {x y : ((toGammaSpace T).level 1).Object} (z : (Hom x y).Object)

/-- The ends of a 1-morphism. -/
theorem map_edgeEndMap (e : Fin 2) : ((T.obj (1 : ℕ)).map (edgeEndMap e).op).app (op ⦋0⦌) z.1 =
    objectSimplex (![y, x] e) (MultiSimplex.zero 2) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) z.1)
    (toGammaSpace_level_map (A := T) 1 (edgeEndMap e).op)).symm.trans (map_hom_eq z e)

/-- The diagram at a place of a restriction of a diagram of constant chains. -/
theorem eval_reindex_constDiagram {K K' K'' : SSet.{u}} {B : Type*} [Bicategory B] (X : Diagram K B)
    (f : K' ⟶ K) (g : K'' ⟶ K') {l m : SimplexCategory} (v : m ⟶ l) (i : Fin (m.len + 1)) :
    Chains.eval i (Chains.reindex v ((Chains.constDiagram l (X.comap f)).comap g)) =
      X.comap (g ≫ f) :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => HEq.rfl

/-- The ends of the diagram of a 1-morphism. -/
theorem comap_endMap_eq {X : Diagram (chainShape.{w + 2} 1) (RexOp.{w} k)}
    (hX : partDiagram ι i (K := edgeIndex ⦋1⦌) z.1 = Chains.constDiagram ⦋0⦌ (X.comap (fst _ _)))
    (e : Fin 2) {L : Diagram (chainShape.{w + 2} 0) (RexOp.{w} k)}
    (hx : partDiagram ι i (K := MultiSimplex.zero 3) (![y, x] e) =
      Chains.constDiagram ⦋0⦌ (L.comap (fst _ _))) :
    X.comap (endMap e) = L := by
  have h := reindex_comap_eq (ι := ι) (i := i) (edgeEndMap e)
    (MultiSimplex.toZero (edgeIndex ⦋0⦌)) (map_hom_eq z e) hx
  rw [hX] at h
  refine eq_of_comap_fst_eq (L := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm 0) ?_
  refine (congrArg (fun f => X.comap f) (cellShapeMap_edgeEndMap_comp_fst e)).symm.trans ?_
  refine (eval_reindex_constDiagram X (fst _ _) (cellShapeMap (edgeEndMap e)) (edgeEndMap e 2)
    0).symm.trans ((congrArg (Chains.eval 0) h).trans ?_)
  exact (eval_reindex_constDiagram L (fst _ _) (cellShapeMap (MultiSimplex.toZero (edgeIndex ⦋0⦌)))
    (𝟙 _) 0).trans (congrArg (fun f => L.comap f) cellShapeMap_toZero_edgeIndex_comp_fst)

end Ends

section Cylinder

variable {k : Type w} [Field k] {K L : SSet.{w + 2}} {X X' : Diagrams K (RexOp.{w} k)} {τ : X ⟶ X'}
  {Z : Diagram (tensorObj K Δ[1]) (RexOp.{w} k)} (hZ : curry Z = arrowDiagram τ) (f : L ⟶ K)
  (l : SimplexCategory)

include hZ

/-- The start of the diagram of constant chains of a transformation. -/
theorem constDiagram_comap_ι₀ :
    (Chains.constDiagram l (Z.comap (whiskerRight f Δ[1]))).comap SSet.ι₀ =
      Chains.constDiagram l (X.as.comap f) := by
  have h : Z.comap SSet.ι₀ = X.as := by
    rw [comap_ι₀_eq, hZ]
    rfl
  exact congrArg (fun W => Chains.constDiagram l (Diagram.comap f W)) h

/-- The end of the diagram of constant chains of a transformation. -/
theorem constDiagram_comap_ι₁ :
    (Chains.constDiagram l (Z.comap (whiskerRight f Δ[1]))).comap SSet.ι₁ =
      Chains.constDiagram l (X'.as.comap f) := by
  have h : Z.comap SSet.ι₁ = X'.as := by
    rw [comap_ι₁_eq, hZ]
    rfl
  exact congrArg (fun W => Chains.constDiagram l (Diagram.comap f W)) h

/-- The 1-cells of a transformation by equivalences are equivalences over identities. -/
theorem isUnitCell_constDiagram (hs : ∀ s, (X.as.obj s).size = (X'.as.obj s).size)
    (hτ : KeepsIndices τ) (hτ' : ∀ s, (τ.app s).functor.IsEquivalence) (x : L _⦋0⦌) :
    IsUnitCell ((Chains.constDiagram l (Z.comap (whiskerRight f Δ[1]))).map
      (prodEdge (.id x) edge₁)) := by
  have key : ∀ {a b a' b' : RexOp.{w} k} (_ : a = a') (_ : b = b') {g : a ⟶ b} {g' : a' ⟶ b'},
      g ≍ g' → IsUnitCell (Chains.const l g') → IsUnitCell (Chains.const l g) := by
    rintro a b _ _ rfl rfl g _ ⟨⟩ h
    exact h
  have hE : ((prodEdge (.id x) edge₁).map (whiskerRight f Δ[1])).edge =
      (prodEdge (.id (f.app _ x)) edge₁).edge := Prod.ext (SSet.σ_naturality_apply f 0 x) rfl
  have hW {A : Type _} (F : Diagram Δ[1] (Diagrams K (RexOp.{w} k)) → A) := congrArg F hZ
  exact key (hW fun W => (W.obj (SSet.stdSimplex.obj₀Equiv.symm 0)).as.obj (f.app _ x))
    (hW fun W => (W.obj (SSet.stdSimplex.obj₀Equiv.symm 1)).as.obj (f.app _ x))
    ((Z.map_heq hE).trans (congr_arg_heq (fun W : Diagram Δ[1] (Diagrams K (RexOp.{w} k)) =>
      (W.map edge₁).app (f.app _ x)) hZ))
    (isUnitCell_const (hs _) (hτ' (f.app _ x)) (hτ _))

end Cylinder

section Main

variable {k : Type w} [Field k]
  {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι)

/-- The natural family of maps from the strings of finite tensor categories to the part of the space
of composite algebras on these categories. -/
abbrev labelTrans :
    BraidedDualizability.BrTensModel.Small.UTrans (normalMorita k).stringSpace.anchored
      (toGammaSpace (tensorPart ι)) :=
  tensorPartTrans hι (writesLevels_algebraTrans hι)

/-- The points of the ambient space that the strings give. -/
theorem app_labelTrans {K : Fin (1 + 1 + 1) → SimplexCategory}
    (x : ((normalMorita k).stringSpace.anchored.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌) :
    (((tensorPart.inclusion ι ≫ ι).app (1 : ℕ)).app (op K)).app _
      (((labelTrans hι).app (Canon.SegalGamma.mk 1, op K)).app _ x) = Points.vertexPoint x.1 :=
  app_algebraTrans hι x

variable [PerfectField k] {C D : FiniteTensorCat.{w, w, w + 1} k}

include hι

/-- The diagram of the image of a finite tensor category. -/
theorem partDiagram_obj (C : FiniteTensorCat.{w, w, w + 1} k) :
    partDiagram ι (tensorPart.inclusion ι) (K := MultiSimplex.zero 3)
      (onObject (levelTrans (labelTrans hι) 1) ((normalMoritaCellData k).cells.anchor.obj C) :) =
        Chains.constDiagram ⦋0⦌ ((levelDiagram (chainPlaces 0)
          (LevelData.ofCollage C.collage)).as.comap (fst _ _)) :=
  (congrArg cellDiagram (app_labelTrans hι _)).trans (cellDiagram_obj C)

/-- The diagram of the image of a finite bimodule category. -/
theorem partDiagram_bimodule (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    partDiagram ι (tensorPart.inclusion ι) (K := edgeIndex ⦋1⦌)
      (((levelTrans (labelTrans hι) 1).app _).app (op ⦋0⦌)
        ((normalMoritaCellData k).cells.anchor.bimodule M).1) =
      Chains.constDiagram ⦋0⦌ ((levelDiagram (chainPlaces 1) M.moritaLevel.1).as.comap (fst _ _)) :=
  (congrArg cellDiagram (app_labelTrans hι _)).trans (cellDiagram_bimodule M)

/-- **Every 1-morphism between the images of two finite tensor categories lies in the component of
the image of a finite bimodule category.** -/
theorem exists_π₀_mk_bimodule_eq (z : (Hom
      (onObject (levelTrans (labelTrans hι) 1) ((normalMoritaCellData k).cells.anchor.obj C))
      (onObject (levelTrans (labelTrans hι) 1)
        ((normalMoritaCellData k).cells.anchor.obj D))).Object) :
    ∃ M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier,
      SSet.π₀.mk (onObject (strictHom (levelTrans (labelTrans hι) 1) _ _)
        ((normalMoritaCellData k).cells.anchor.bimodule M)) = SSet.π₀.mk z := by
  obtain ⟨_, _, M, ⟨e⟩⟩ := exists_edge_bimodule hι (writesLevels_algebraTrans hι) z.1
  obtain ⟨X, hX⟩ := exists_constDiagram_eq
    (partDiagram ι (tensorPart.inclusion ι) (K := edgeIndex ⦋1⦌) z.1)
  obtain ⟨W, hW₀, hW₁, hW⟩ := exists_diagram_of_edge hι (i := tensorPart.inclusion ι)
    (K := edgeIndex ⦋1⦌) e
  obtain ⟨σ, hσ, hσ', hs⟩ := exists_trans_of_diagram (hW₀.trans (partDiagram_bimodule hι M))
    (hW₁.trans hX) hW
  obtain ⟨N, τ, hτ, hτ', hτE⟩ := exists_bimodule_of_ends M
    (congrArg Diagrams.mk (comap_endMap_eq z hX 1 (partDiagram_obj hι C)))
    (congrArg Diagrams.mk (comap_endMap_eq z hX 0 (partDiagram_obj hι D))) hσ hσ'
  obtain ⟨Z, hZ, hZE⟩ := exists_curry_eq_of_ends hτE
  let F : (Hom _ _).Object := onObject (strictHom (levelTrans (labelTrans hι) 1) _ _)
    ((normalMoritaCellData k).cells.anchor.bimodule N)
  obtain ⟨e', he'⟩ := exists_edge_of_diagram hι (isComponentInclusion_tensorPart ι (1 : ℕ))
    (K := edgeIndex ⦋1⦌) (y := F.1) (y' := z.1)
    (Z := Chains.constDiagram ⦋0⦌ (Z.comap (whiskerRight (fst _ _) Δ[1])))
    ((constDiagram_comap_ι₀ hZ _ _).trans (partDiagram_bimodule hι N).symm)
    ((constDiagram_comap_ι₁ hZ _ _).trans hX.symm) (isUnitCell_constDiagram hZ _ _ hs hτ hτ')
  refine ⟨N, π₀_mk_hom_eq e' fun i => ?_⟩
  have : IsIso (edgeEndMap i 2) := inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
  have he := he' (edgeEndMap i) (Chains.constDiagram ⦋0⦌
    (((levelDiagram (chainPlaces 1) N.moritaLevel.1).as.comap (endMap i)).comap (fst _ _)))
      ((map_edgeEndMap F i).trans (map_edgeEndMap z i).symm) (constDiagram_comap_edgeEndMap
        (hZE i) _)
  exact (congrArg (SSet.yonedaEquiv.symm e'.edge ≫ ·) (toGammaSpace_level_map (A := tensorPart ι) 1
    (edgeEndMap i).op)).trans (he.trans (congrArg SSet.const (map_edgeEndMap F i)))

end Main

end ComparisonTheorems.TCPresentation
