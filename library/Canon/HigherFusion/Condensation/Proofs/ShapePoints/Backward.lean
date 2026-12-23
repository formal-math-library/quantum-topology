import Canon.HigherFusion.Condensation.Condenses
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Filling
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Forward
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.SuspensionDesc
import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant

/-!
# Maps out of the presentation from condensations

In an injectively fibrant n-fold Segal space of Kan complexes, for every condensation of `a` onto
`b` there is a strict map out of the presentation of the walking condensation that sends `X` to `a`
and `Y` to `b`.

## Main results

* `HigherFusion.Condensation.exists_shapeMap`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Simplices face Hom objectSimplex identity)

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- A simplex in the first direction as a point of the level `(m, 0, …, 0)`. -/
def levelPoint (X : NUpleSimplicialSpace.{u} (n + 1)) {m : ℕ} (σ : Simplices X m) :
    (X.obj (op (firstIndex n ⦋m⦌))) _⦋0⦌ :=
  (((sliceIso X).hom.app (op ⦋m⦌)).app (op (zeroIndex n))).app (op ⦋0⦌) σ

/-- The point of a face is the face of the point. -/
theorem levelPoint_face {m : ℕ} (i : Fin (m + 2)) (σ : Simplices X (m + 1)) :
    levelPoint X (face i σ) =
      (X.map (firstHom n (SimplexCategory.δ i)).op).app (op ⦋0⦌) (levelPoint X σ) :=
  congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) σ)
    ((sliceIso X).hom.naturality (SimplexCategory.δ i).op)

/-- The ends of a strict morphism, in the levels. -/
theorem map_firstVertex_levelPoint {a b : X.Obj} (f : (Hom a b).Object) (v : Fin 2) :
    (X.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌) (levelPoint X f.1) = ![a, b] v := by
  have h : (X.map (firstHom n (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)).op).app (op ⦋0⦌)
      (levelPoint X f.1) = (X.map (toZero (firstIndex n ⦋0⦌)).op).app (op ⦋0⦌) (![a, b] v) := by
    have w := congrArg (fun t => t.app (op ⦋0⦌) f)
      (homι_sliceIso_ends_app a b (op (zeroIndex n)))
    have hid : ∀ x : X.Obj, (X.obj (op (firstIndex n ⦋0⦌))).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op ((X.map (toZero (firstIndex n ⦋0⦌)).op).app
          (op ⦋0⦌) x) = (X.map (toZero (firstIndex n ⦋0⦌)).op).app (op ⦋0⦌) x := fun x => by
      rw [SimplexCategory.const_eq_id, op_id]
      exact Functor.map_id_apply _ _ _
    fin_cases v
    · exact (congrArg Prod.fst w).trans (hid a)
    · exact (congrArg Prod.snd w).trans (hid b)
  have h' := congrArg ((X.map (firstVertex n (a := ⦋0⦌) 0).op).app (op ⦋0⦌)) h
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) _ = (X.map _ ≫ X.map _).app (op ⦋0⦌) _ at h'
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, firstVertex_comp_firstHom,
    firstVertex_comp_toZero, op_id, X.map_id] at h'
  exact h'

/-- The point of the identity morphism is the degenerate image of the object. -/
theorem levelPoint_identity (x : X.Obj) :
    levelPoint X (identity x).1 = (X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x := by
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = _
  rw [← X.map_comp]
  congr 4

/-- The long side of a triangle whose short sides are composable morphisms is a morphism. -/
theorem face_one_mem {a b c : X.Obj} {σ : Simplices X 2} {f : (Hom a b).Object}
    {g : (Hom b c).Object} (h₂ : face 2 σ = f.1) (h₀ : face 0 σ = g.1) :
    face 1 σ ∈ (Canon.MultiSimplicialSpace.homSubcomplex a c (zeroIndex n)).obj (op ⦋0⦌) := by
  have hf := f.2.1
  have hg := g.2.2
  rw [← h₂] at hf
  rw [← h₀] at hg
  have key : ∀ (i j : Fin 3) (k l : Fin 2),
      SimplexCategory.δ k ≫ SimplexCategory.δ i = SimplexCategory.δ l ≫ SimplexCategory.δ j →
      (((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.δ k).op).app
          (op (zeroIndex n))).app (op ⦋0⦌) (face i σ) =
        (((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.δ l).op).app
          (op (zeroIndex n))).app (op ⦋0⦌) (face j σ) := fun i j k l h =>
    congrArg (fun t => (t.app (op (zeroIndex n))).app (op ⦋0⦌) σ)
      (((Canon.MultiSimplicialSpace.slice X).map_comp _ _).symm.trans
        ((congrArg (fun t => (Canon.MultiSimplicialSpace.slice X).map (Quiver.Hom.op t)) h).trans
          ((Canon.MultiSimplicialSpace.slice X).map_comp _ _)))
  exact ⟨(congrArg (· ∈ (SSet.Subcomplex.ofSimplex (objectSimplex a (zeroIndex n))).obj (op ⦋0⦌))
      (key 2 1 1 1 (by decide))).mp hf,
    (congrArg (· ∈ (SSet.Subcomplex.ofSimplex (objectSimplex c (zeroIndex n))).obj (op ⦋0⦌))
      (key 0 1 0 0 (by decide))).mp hg⟩

/-- A map from the presentation with a given triangle and a given map one level down. -/
theorem exists_shapeMap_of_triangle {a b : X.Obj} {σ : Simplices X 2} {f : (Hom b a).Object}
    {h : (Hom b b).Object} (h₂ : face 2 σ = f.1) (h₁ : face 1 σ = h.1)
    (ψ : condensationPresentation.{u} n ⟶ Hom b b)
    (hψX : objMap ψ (condensationPresentationX n) = h)
    (hψY : objMap ψ (condensationPresentationY n) = identity b) :
    ∃ Ψ : condensationPresentation.{u} (n + 1) ⟶ X,
      objMap Ψ (condensationPresentationX (n + 1)) = a ∧ objMap Ψ (condensationPresentationY (n +
          1)) = b := by
  have hlong : ∀ (v : Fin 2) (w : Fin 3), (1 : Fin 3).succAbove v = w →
      (X.map (firstVertex n (a := ⦋2⦌) w).op).app (op ⦋0⦌) (levelPoint X σ) = b := by
    intro v w hw
    have e := map_firstVertex_levelPoint h v
    rw [← h₁, levelPoint_face] at e
    refine Eq.trans ?_ (e.trans (by fin_cases v <;> rfl))
    change _ = (X.map _ ≫ X.map _).app (op ⦋0⦌) _
    rw [← X.map_comp, ← op_comp, firstVertex_comp_firstHom, ← hw]
    rfl
  have hone : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) (levelPoint X σ) = a := by
    have e := map_firstVertex_levelPoint f 1
    rw [← h₂, levelPoint_face] at e
    refine Eq.trans ?_ e
    change _ = (X.map _ ≫ X.map _).app (op ⦋0⦌) _
    rw [← X.map_comp, ← op_comp, firstVertex_comp_firstHom]
    rfl
  let T : loopTriangle.{u} n ⟶ X := pushout.desc (representable.desc (levelPoint X σ))
    (representable.desc b) (by
      refine coprod.hom_ext ?_ ?_
      · rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, Category.id_comp, representableMap_desc,
          hlong 0 0 rfl]
      · rw [coprod.inr_desc_assoc, coprod.inr_desc_assoc, Category.id_comp, representableMap_desc,
          hlong 1 2 rfl])
  have hv : ∀ p : representable.{u} (zeroIndex n) ⟶ condensationPresentation.{u} n,
      generatorValue (suspendedArrow p ≫ suspensionDesc ψ) =
        levelPoint X (objMap ψ (generatorValue p)).1 := fun p =>
    (congrArg (((suspensionDesc ψ).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌))
      (generatorValue_desc _)).trans (suspensionDesc_suspendedPoint ψ _)
  let Ψ : condensationPresentation.{u} (n + 1) ⟶ X := pushout.desc T (suspensionDesc ψ) (by
    refine pushout.hom_ext ?_ ?_
    · rw [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inl_desc_assoc,
        Category.assoc, pushout.inl_desc, representableMap_desc]
      refine representable_hom_ext ?_
      rw [generatorValue_desc]
      refine Eq.trans ?_ (hv _).symm
      refine ((congrArg (fun z : (Hom b b).Object => levelPoint X z.1) hψX).trans ?_).symm
      rw [← h₁, levelPoint_face]
    · rw [loopTrianglePair, suspendedPair, pushout.inr_desc_assoc, pushout.inr_desc_assoc,
        Category.assoc]
      refine representable_hom_ext ?_
      rw [generatorValue_representableMap_comp]
      refine Eq.trans ?_ (hv _).symm
      refine ((congrArg (fun z : (Hom b b).Object => levelPoint X z.1) hψY).trans
        ((levelPoint_identity b).trans ?_)).symm
      refine congrArg ((X.map _).app (op ⦋0⦌)) ?_
      rw [show loopTriangleY n ≫ T = representable.desc b from pushout.inr_desc _ _ _,
        generatorValue_desc])
  refine ⟨Ψ, ?_, ?_⟩
  · refine (congrArg generatorValue ((Category.assoc _ _ _).trans
      (congrArg (loopTriangleX n ≫ ·) (pushout.inl_desc _ _ _)))).trans ?_
    rw [loopTriangleX, Category.assoc, pushout.inl_desc, representableMap_desc,
      generatorValue_desc, hone]
  · refine (congrArg generatorValue ((Category.assoc _ _ _).trans
      (congrArg (loopTriangleY n ≫ ·) (pushout.inl_desc _ _ _)))).trans ?_
    rw [loopTriangleY, pushout.inr_desc, generatorValue_desc]

/-- Every condensation in an injectively fibrant n-fold Segal space gives a map out of the
presentation of the walking condensation with the same ends. -/
theorem exists_shapeMap : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n},
    Canon.IsInjectivelyFibrant X → IsNFoldSegal X → (∀ K, SSet.KanComplex (X.obj K)) →
    ∀ {a b : X.Obj}, Condenses X a b →
      ∃ ψ : condensationPresentation.{u} n ⟶ X,
        objMap ψ (condensationPresentationX n) = a ∧ objMap ψ (condensationPresentationY n) = b
  | 0, X, _, _, _, a, b, ⟨e⟩ => by
    refine ⟨{ app := fun K => SSet.yonedaEquiv.symm e.edge ≫ X.map (toZero K.unop).op
              naturality := fun K L φ => ?_ }, ?_, ?_⟩
    · refine (Category.id_comp _).trans (Eq.symm ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((X.map_comp _ _).symm.trans (congrArg X.map
          (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))))))
    all_goals
      refine (congrArg (fun z => ((SSet.yonedaEquiv.symm e.edge) ≫
        X.map (toZero (zeroIndex 0)).op).app (op ⦋0⦌) z) (generatorValue_desc _)).trans ?_
      rw [hom_zeroIndex_ext (toZero (zeroIndex 0)) (𝟙 _), op_id, X.map_id, Category.comp_id]
    · refine Eq.trans ?_ e.src_eq
      exact congrArg (fun θ => (X.obj _).map (Quiver.Hom.op θ) e.edge) (by decide)
    · refine Eq.trans ?_ e.tgt_eq
      exact congrArg (fun θ => (X.obj _).map (Quiver.Hom.op θ) e.edge) (by decide)
  | n + 1, X, hI, hX, kX, a, b, ⟨⟨t, c⟩⟩ => by
    have hw : ∀ x y K, IsWeakEquivalence ((homTo X x y).app K) := isWeakEquivalence_homTo hI
    obtain ⟨g, hg⟩ := exists_π₀_mk_objMap_eq _ (hw b a) (objMap (X.compFirst b a b) t)
    obtain ⟨f, hf⟩ := exists_π₀_mk_objMap_eq _ (hw a b) (objMap (X.compSecond b a b) t)
    obtain ⟨σ, h₂, h₀⟩ := exists_triangle hI hX g f
    let h : (Hom b b).Object := ⟨face 1 σ, face_one_mem h₂ h₀⟩
    let t' : (X.compSpace b a b).Obj :=
      objMap (triTo b a b) (triObj σ (h := h) ⟨h₂, h₀, rfl⟩)
    have e₁ : objMap (X.compFirst b a b) t' = objMap (homTo X b a) g :=
      (congrArg (fun φ => objMap φ _) (triTo_comp_compFirst b a b)).trans
        (congrArg (objMap (homTo X b a)) (objMap_triFace₂_triObj _ _))
    have e₂ : objMap (X.compSecond b a b) t' = objMap (homTo X a b) f :=
      (congrArg (fun φ => objMap φ _) (triTo_comp_compSecond b a b)).trans
        (congrArg (objMap (homTo X a b)) (objMap_triFace₀_triObj _ _))
    have e₃ : objMap (X.compComposite b a b) t' = objMap (homTo X b b) h :=
      (congrArg (fun φ => objMap φ _) (triTo_comp_compComposite b a b)).trans
        (congrArg (objMap (homTo X b b)) (objMap_triFace₁_triObj _ _))
    have hcomp := π₀_mk_compComposite_congr hX t t'
      (hg.symm.trans (congrArg SSet.π₀.mk e₁).symm) (hf.symm.trans (congrArg SSet.π₀.mk e₂).symm)
    rw [e₃] at hcomp
    have hd := condenses_congr (hX.homSpace b b) (kanComplex_homSpace_obj kX b b) hcomp rfl ⟨c⟩
    rw [← objMap_homTo_identity] at hd
    have hH := Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom b b hI
    have kH : ∀ K, SSet.KanComplex ((Hom b b).obj K) := fun K =>
      have := Canon.mapSpace.kanComplex (X := Canon.mapSpace.uliftCorep K) hH
      kanComplex_of_isIso (Canon.mapSpace.evalUliftCorep K (Hom b b)).inv
    have sH : IsNFoldSegal (Hom b b) :=
      (isNFoldSegal_iff_of_levelwise (homTo X b b) kH (kanComplex_homSpace_obj kX b b) (hw b b)).2
        (hX.homSpace b b)
    obtain ⟨ψ, hψX, hψY⟩ := exists_shapeMap hH sH kH
      (condenses_of_levelwise (homTo X b b) sH (hX.homSpace b b) kH
        (kanComplex_homSpace_obj kX b b) (hw b b) hd)
    exact exists_shapeMap_of_triangle h₂ rfl ψ hψX hψY

end HigherFusion.Condensation
