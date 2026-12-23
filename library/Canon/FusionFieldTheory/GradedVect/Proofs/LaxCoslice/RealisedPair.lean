/-
Edges of the total simplicial space over lax triangles with squares, as realised arrows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairSides
import Canon.FusionFieldTheory.Proofs.LaxCoslice.BoxArrows

/-!
# Realised pairs of lax triangles

An edge of the total simplicial space of the décalage at the unit with sides a point over a
triangle and an edge over a square on its long side is, in the homotopy category of the
undercategory, the realised arrow of the lax triangle of the box. Two of these with a common
middle are a composable pair of realised arrows, moved along one isomorphism of the middle.

## Main results

* `HigherCat.HoPoint.arrow_comp_of_triangle`: a triangle composes arrows of edges.
* `FusionFieldTheory.Codiagonal.exists_realisedEdge`: one box.
* `FusionFieldTheory.Codiagonal.exists_realisedPair`: **two boxes with a common middle.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension

noncomputable section

namespace HigherCat.HoPoint

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}

/-- A triangle composes morphisms with the arrows of its short edges to one with that of its
long edge. -/
theorem arrow_comp_of_triangle {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r)
    (t : (Z _⦋2⦌) _⦋0⦌) (hf : arrow f = HoArrow.ofEdge ((Z.δ 2).app (op ⦋0⦌) t))
    (hg : arrow g = HoArrow.ofEdge ((Z.δ 0).app (op ⦋0⦌) t)) :
    arrow (f ≫ g) = HoArrow.ofEdge ((Z.δ 1).app (op ⦋0⦌) t) := by
  obtain ⟨w, hw⟩ := exists_arrow_eq (hZ := hZ) (HoArrow.ofEdge ((Z.δ 1).app (op ⦋0⦌) t))
    (p := p) (q := r)
    ((edgeSource_δ Z t 1).trans ((edgeSource_δ Z t 2).symm.trans
      (congrArg (fun w : HoArrow Z ↦ w.src) hf).symm))
    ((edgeTarget_δ Z t 1).trans ((edgeTarget_δ Z t 0).symm.trans
      (congrArg (fun w : HoArrow Z ↦ w.tgt) hg).symm))
  have h : f ≫ g = w := (isComposite_arrow_iff f g w).1 (by
    rw [hf, hg, hw]
    exact HoArrow.isComposite_of_triangle t)
  rw [h, hw]

end HigherCat.HoPoint

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (zeroFunctor)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (hC : IsSymmetricMonoidalComplete C) (r : ℕ)

/-- The points over the objects of the cells out of the unit. -/
abbrev underPoint :=
  HoPoint (isSegalSpace_space (isMarked_label hC (r : SegalGamma))
    (unitPoint C e (r : SegalGamma)) (op ⦋0⦌))

/-- The object of the undercategory of an object of the cells out of the unit. -/
def pointObject : underPoint e hC r ⥤ hoCat ((obj (decalage C)).obj (r : SegalGamma)) :=
  verticalFunctor (diagonalTotal C e r)
      (isSegalSpace_space (isMarked_label hC (r : SegalGamma)) (unitPoint C e r) (op ⦋0⦌))
      (isSegalSpace_under hC (r : SegalGamma)) ⋙
    HoPoint.map
      (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC (r : SegalGamma))).1)
      (lineZero _) ⋙
    strictInverse (zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma)))
      (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC (r : SegalGamma)))

variable {a b : LabelBicat hC (r : SegalGamma)}

/-- The isomorphism from the object of a point over an edge to the realised object of the edge. -/
def pointObjectIso (p : underPoint e hC r)
    (F : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a)
    (hp : (forgetFunctor (isMarked_label hC (r : SegalGamma)) (unitPoint C e r)).obj p =
      ⟨F.edge⟩) :
    (pointObject e hC r).obj p ≅ (realiseUnder e hC r).obj ⟨a, F⟩ :=
  (pointObject e hC r).mapIso
    (pointIso (isMarked_label hC (r : SegalGamma)) p (markAt_start _ rfl F) hp)

variable (t : levelPoint (unitSpace r e) 1) (x : ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌)
  (hx : edgeSource (unitSpace r e _⦋0⦌) x = levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t)
  {θ : levelPoint (pinned ((C.obj (r : SegalGamma)).cells 1)) 2}
  (hθ : (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
    (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t = θ)
  {k : ((pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
  (hk : (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
    (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) x = k)
  {F : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a} {g : a ⟶ b}
  {G : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ b}
  (e₀₁ : edgeOf _ θ 0 1 = F.edge) (e₁₂ : edgeOf _ θ 1 2 = g.edge)
  (hs : edgeSource (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) k = edgeOf _ θ 0 2)
  (ht : edgeTarget (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) k = G.edge)

include hx hθ hk e₀₁ e₁₂ hs ht in
/-- **One box.** An edge of the total simplicial space which is the long side of a triangle on
the horizontal arrow of a point over a triangle and the vertical one of an edge over a square on
its long side is the realised lax triangle, moved along the isomorphisms of its ends. -/
theorem exists_realisedEdge {p q : underPoint e hC r}
    (hp : ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩ = p)
    (hq : ⟨edgeTarget (unitSpace r e _⦋0⦌) x⟩ = q)
    (hpF : (forgetFunctor (isMarked_label hC (r : SegalGamma)) (unitPoint C e r)).obj p =
      ⟨F.edge⟩)
    (hqG : (forgetFunctor (isMarked_label hC (r : SegalGamma)) (unitPoint C e r)).obj q =
      ⟨G.edge⟩)
    (S : ((total (decalage C) r) _⦋2⦌) _⦋0⦌)
    (h₂ : ((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) S =
      ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((horizontalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) t))
    (h₀ : ((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) S =
      ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((verticalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) x)) :
    ∃ f : (pointObject e hC r).obj p ⟶ (pointObject e hC r).obj q,
      HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma))).map f) =
          HoArrow.ofEdge (((lineZero _).app (op ⦋1⦌)).app (op ⦋0⦌)
            (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) S)) ∧
        (edgeSource (total (decalage C) r) (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) S) =
            ((verticalFunctor (diagonalTotal C e r) (isSegalSpace_space
              (isMarked_label hC (r : SegalGamma)) (unitPoint C e r) (op ⦋0⦌))
              (isSegalSpace_under hC (r : SegalGamma))).obj p).point ∧
          edgeTarget (total (decalage C) r)
              (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) S) =
            ((verticalFunctor (diagonalTotal C e r) (isSegalSpace_space
              (isMarked_label hC (r : SegalGamma)) (unitPoint C e r) (op ⦋0⦌))
              (isSegalSpace_under hC (r : SegalGamma))).obj q).point) ∧
        f ≫ (pointObjectIso e hC r q G hqG).hom = (pointObjectIso e hC r p F hpF).hom ≫
          (realiseUnder e hC r).map (BicatCoslice.homMk (X := ⟨a, F⟩) (Y := ⟨b, G⟩) g
            (triangleValue (h := isMarked_label hC (r : SegalGamma)) (ω := θ) (i := 0) (j := 1)
              (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₁))
              (eqToHom (congrArg HoPoint.mk e₁₂))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht))) := by
  subst hp hq
  let h := isMarked_label hC (r : SegalGamma)
  let hL := isSegalSpace_under hC (r : SegalGamma)
  let φ := diagonalTotal C e r
  let V := verticalFunctor φ (isSegalSpace_space h (unitPoint C e r) (op ⦋0⦌)) hL
  let Ψ := HoPoint.map (hZ := hL)
      (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC (r : SegalGamma))).1)
      (lineZero _) ⋙
    strictInverse (zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma)))
      (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC (r : SegalGamma)))
  let hor := horizontalArrowOf (φ := φ)
    (hY₀ := isSegalSpace_space h (unitPoint C e r) (op ⦋0⦌)) hL
    (⟨t⟩ : HoPoint (isSegalSpace_space h (unitPoint C e r) (op ⦋1⦌)))
    (a := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) t⟩)
    (b := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) t⟩) rfl rfl
  let ver := V.map (HoPoint.edgeHom (q := ⟨edgeTarget (unitSpace r e _⦋0⦌) x⟩) x hx rfl)
  have harr : HoPoint.arrow (hor ≫ ver) =
      HoArrow.ofEdge (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) S) := by
    refine HoPoint.arrow_comp_of_triangle hor ver S ?_ ?_
    · exact (arrow_horizontalArrowOf φ _ rfl rfl).trans (congrArg HoArrow.ofEdge h₂.symm)
    · refine (HoPoint.arrow_map _ _).trans ((congrArg (HoArrow.map _)
        (HoPoint.arrow_edgeHom _ _ _)).trans ((HoArrow.map_ofEdge _ _).trans ?_))
      exact congrArg HoArrow.ofEdge h₀.symm
  refine ⟨Ψ.map (hor ≫ ver), ?_,
    ⟨(congrArg (fun w : HoArrow _ ↦ w.src) harr).symm,
      (congrArg (fun w : HoArrow _ ↦ w.tgt) harr).symm⟩, ?_⟩
  · exact ((arrow_map_strictInverse _ _ _).trans (HoPoint.arrow_map _ _)).trans
      ((congrArg (fun w ↦ HoArrow.map (lineZero _) w) harr).trans (HoArrow.map_ofEdge _ _))
  · have key := congrArg (fun w ↦ Ψ.map w) (horizontalArrow_comp_edgeHom h hL φ
      (fun c _ => isPath_label hC c) rfl t x hx hθ hk e₀₁ e₁₂ hs ht)
    simp only [Functor.map_comp] at key
    refine Eq.trans ?_ (key.trans ?_)
    · exact (congrArg (· ≫ _) (Ψ.map_comp hor ver)).trans (Category.assoc _ _ _)
    · exact congrArg (_ ≫ ·) (Ψ.map_comp _ _).symm

/-- **Two boxes with a common middle** give a composable pair of realised arrows, by one
isomorphism of the middle. -/
theorem exists_realisedPair {a₀ a₁ a₂ : LabelBicat hC (r : SegalGamma)}
    {G₀ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₀} {g₁ : a₀ ⟶ a₁}
    {G₁ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₁} {g₂ : a₁ ⟶ a₂}
    {G₂ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₂}
    (t : Fin 2 → levelPoint (unitSpace r e) 1)
    (x : Fin 2 → ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hx : ∀ j, edgeSource (unitSpace r e _⦋0⦌) (x j) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (t j))
    (hm : edgeTarget (unitSpace r e _⦋0⦌) (x 0) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (t 1))
    {θ : Fin 2 → levelPoint (pinned ((C.obj (r : SegalGamma)).cells 1)) 2}
    (hθ : ∀ j, (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (t j) = θ j)
    {k : Fin 2 → ((pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ∀ j, (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
      (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (x j) = k j)
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 0) =
      edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 1) =
      edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 1) = G₂.edge)
    (S : Fin 2 → ((total (decalage C) r) _⦋2⦌) _⦋0⦌)
    (hS : ∀ j, ((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) (S j) =
        ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((horizontalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) (t j)) ∧
      ((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) (S j) =
        ((diagonalTotal C e r).app (op ⦋1⦌)).app (op ⦋0⦌)
          (((verticalMap (unitSpace r e)).app (op ⦋1⦌)).app (op ⦋0⦌) (x j))) :
    ∃ (p q w : hoCat ((obj (decalage C)).obj (r : SegalGamma))) (f : p ⟶ q) (f' : q ⟶ w)
      (i₀ : p ≅ (realiseUnder e hC r).obj ⟨a₀, G₀⟩) (m : q ≅ (realiseUnder e hC r).obj ⟨a₁, G₁⟩)
      (i₁ : w ≅ (realiseUnder e hC r).obj ⟨a₂, G₂⟩),
      HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma))).map f) =
          HoArrow.ofEdge (((lineZero _).app (op ⦋1⦌)).app (op ⦋0⦌)
            (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) (S 0))) ∧
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma))).map f') =
          HoArrow.ofEdge (((lineZero _).app (op ⦋1⦌)).app (op ⦋0⦌)
            (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) (S 1))) ∧
        edgeTarget (total (decalage C) r)
            (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) (S 0)) =
          edgeSource (total (decalage C) r)
            (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) (S 1)) ∧
        f ≫ m.hom = i₀.hom ≫
          (realiseUnder e hC r).map (BicatCoslice.homMk (X := ⟨a₀, G₀⟩) (Y := ⟨a₁, G₁⟩) g₁
            (triangleValue (h := isMarked_label hC (r : SegalGamma)) (ω := θ 0) (i := 0) (j := 1)
              (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
              (eqToHom (congrArg HoPoint.mk e₀₁))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀))) ∧
        f' ≫ i₁.hom = m.hom ≫
          (realiseUnder e hC r).map (BicatCoslice.homMk (X := ⟨a₁, G₁⟩) (Y := ⟨a₂, G₂⟩) g₂
            (triangleValue (h := isMarked_label hC (r : SegalGamma)) (ω := θ 1) (i := 0) (j := 1)
              (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
              (eqToHom (congrArg HoPoint.mk e₁₁))
              (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁))) := by
  let q : underPoint e hC r := ⟨levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (t 1)⟩
  have hqm : (⟨edgeTarget (unitSpace r e _⦋0⦌) (x 0)⟩ : underPoint e hC r) = q :=
    congrArg HoPoint.mk hm
  have hq := forgetFunctor_start (isMarked_label hC (r : SegalGamma)) (t 1) (hθ 1) e₁₀
  obtain ⟨f, hf, hfv, hf'⟩ := exists_realisedEdge e hC r (t 0) (x 0) (hx 0) (hθ 0) (hk 0) e₀₀ e₀₁
    hs₀ ht₀ rfl hqm
    (forgetFunctor_start (isMarked_label hC (r : SegalGamma)) (t 0) (hθ 0) e₀₀) hq (S 0) (hS 0).1
    (hS 0).2
  obtain ⟨g, hg, hgv, hg'⟩ := exists_realisedEdge e hC r (t 1) (x 1) (hx 1) (hθ 1) (hk 1) e₁₀ e₁₁
    hs₁ ht₁ (p := q) rfl rfl hq
    (forgetFunctor_end (isMarked_label hC (r : SegalGamma)) (x 1) (hk 1) ht₁) (S 1) (hS 1).1
    (hS 1).2
  exact ⟨_, _, _, f, g, pointObjectIso e hC r _ G₀ _, pointObjectIso e hC r q G₁ hq,
    pointObjectIso e hC r _ G₂ _, hf, hg, hfv.2.trans hgv.1.symm, hf', hg'⟩

end FusionFieldTheory.Codiagonal
